module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Density Weight and 1-Lipschitz Integral Lower Bound

This module develops the analytic and algebraic preliminaries for minimising the measure of
small-difference pairs on a circle:

1. The symmetric density weight $W(\xi) = \sqrt{2\xi^2 - 2\xi + 1} = \sqrt{\xi^2 + (1 - \xi)^2}$,
   its positivity, symmetry $W(1 - \xi) = W(\xi)$, sharp upper and lower bounds on
   $[0, \frac{1}{2}]$ and $[0, 1]$, and the Minkowski-type lower bound
   $\sum_{i=1}^{k+1} W(\xi_i) \ge \sqrt{k^2 + 1}$ for densities summing to $1$.
2. Global Lipschitz and quadratic Taylor remainder bounds for $W(\xi)$:
   $|W(\xi') - W(\xi)| \le \sqrt{2}\,|\xi' - \xi|$ and
   $\bigl|W(\xi') - W(\xi) - \frac{2\xi - 1}{W(\xi)}(\xi' - \xi)\bigr| \le 3(\xi' - \xi)^2$.
3. The boundary functional value $\phi(\xi) = 1 + \frac{2\xi - 1}{W(\xi)}$ and the sharp integral
   lower bound $\int_0^\alpha h(x)\,\mathrm{d}x \ge \frac{2\alpha(W(\xi) + \xi - 1)}{\xi}$ for any
   $1$-Lipschitz function $h : [0, \alpha] \to \mathbb{R}$ satisfying $h(0) = h(\alpha) = \phi(\xi)$
   and $h(x) \ge \max\{\xi / W(\xi), \alpha\}$ on $[0, \alpha]$.

## Main declarations

- `smallDiffWeight`: the density weight $W(\xi) = \sqrt{2\xi^2 - 2\xi + 1}$.
- `two_mul_smallDiffWeight_le_two_sub`: the bound $2W(\xi) \le 2 - \xi$ for
  $\xi \in [0, \frac{1}{2}]$.
- `six_fifths_lt_smallDiffWeight_add_one_sub` and
  `smallDiffWeight_add_sub_one_le_five_sixths_sq`: the algebraic bounds
  $\frac{6}{5} < W(\xi) + 1 - \xi$ and $W(\xi) + \xi - 1 \le \frac{5}{6}\xi^2$ on
  $[0, \frac{1}{2}]$.
- `sqrt_add_one_le_sum_smallDiffWeight`: the inequality
  $\sqrt{k^2 + 1} \le \sum_i W(\xi_i)$ whenever $\sum_i \xi_i = 1$.
- `abs_smallDiffWeight_sub_linear_le`: the global quadratic Taylor remainder bound for
  $W(\xi)$.
- `smallDiffBoundaryVal`: the critical boundary value
  $\phi(\xi) = 1 + \frac{2\xi - 1}{W(\xi)}$.
- `le_intervalIntegral_of_lipschitzOnWith` and
  `le_setIntegral_Icc_of_lipschitzOnWith`: the integral lower bound for $1$-Lipschitz
  functions on $[0, \alpha]$.

## Source correspondence

From Sylwia Antoniuk and Christian Reiher, *Sets and partitions minimising small differences*,
`arXiv:2410.23868` (`main.tex`):

- Sum-of-weights step in the proof of `\label{thm:1}` (lines 406–415):
  `sqrt_add_one_le_sum_smallDiffWeight`.
- Section 2 definition of $W(\xi)$ and symmetry (lines 424–435):
  `smallDiffWeight`, `smallDiffWeight_eq_sqrt_add_sq`,
  `smallDiffWeight_one_sub`.
- `\label{f:21}` (Fact 2.1, lines 439–446):
  `two_mul_smallDiffWeight_le_two_sub`.
- Algebraic step in the proof of `\label{lemma:2}` (Lemma 2.4, lines 609–630):
  `six_fifths_lt_smallDiffWeight_add_one_sub`,
  `smallDiffWeight_add_sub_one_le_five_sixths_sq`.
- `\label{eq:3}` and positivity of $\phi$ (lines 663–682):
  `smallDiffBoundaryVal`, `smallDiffBoundaryVal_eq_mul_div`,
  `smallDiffBoundaryVal_pos`.
- `\label{lemma:3}` (Lemma 2.5, lines 645–931):
  `le_intervalIntegral_of_lipschitzOnWith`,
  `le_setIntegral_Icc_of_lipschitzOnWith`.
- Quadratic Taylor expansion of $W$ in the proofs of `\label{claim:1}` and `\label{claim:2}` inside
  `\label{prop:32}` (lines 1099–1106 and 1191–1197):
  `abs_smallDiffWeight_sub_le`, `abs_smallDiffWeight_sub_linear_le`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory

/-! ### Density weight $W(\xi)$ -/

/-- The density weight $W(\xi) = \sqrt{2\xi^2 - 2\xi + 1}$ governing the minimal measure of
small-difference pairs at density $\xi$. -/
noncomputable def smallDiffWeight (ξ : ℝ) : ℝ :=
  √(2 * ξ ^ 2 - 2 * ξ + 1)

/-- Unfolding identity for `smallDiffWeight`. -/
theorem smallDiffWeight_def (ξ : ℝ) : smallDiffWeight ξ = √(2 * ξ ^ 2 - 2 * ξ + 1) :=
  rfl

/-- Representation of `smallDiffWeight` as the Euclidean norm $\sqrt{\xi^2 + (1 - \xi)^2}$. -/
theorem smallDiffWeight_eq_sqrt_add_sq (ξ : ℝ) :
    smallDiffWeight ξ = √(ξ ^ 2 + (1 - ξ) ^ 2) := by
  rw [smallDiffWeight_def]
  congr 1
  ring

@[simp, grind =]
theorem smallDiffWeight_zero : smallDiffWeight 0 = 1 := by
  rw [smallDiffWeight_def]
  norm_num

@[simp, grind =]
theorem smallDiffWeight_one : smallDiffWeight 1 = 1 := by
  rw [smallDiffWeight_def]
  norm_num

/-- Symmetry of `smallDiffWeight` under complementation $\xi \mapsto 1 - \xi$. -/
@[simp, grind =]
theorem smallDiffWeight_one_sub (ξ : ℝ) : smallDiffWeight (1 - ξ) = smallDiffWeight ξ := by
  simp only [smallDiffWeight_def]
  congr 1
  ring

private lemma two_mul_sq_sub_two_mul_add_one_pos (ξ : ℝ) : 0 < 2 * ξ ^ 2 - 2 * ξ + 1 := by
  nlinarith [sq_nonneg (ξ - 1 / 2)]

/-- The square of $W(\xi)$ equals $2\xi^2 - 2\xi + 1$ for every real $\xi$. -/
theorem smallDiffWeight_sq (ξ : ℝ) : smallDiffWeight ξ ^ 2 = 2 * ξ ^ 2 - 2 * ξ + 1 :=
  Real.sq_sqrt (two_mul_sq_sub_two_mul_add_one_pos ξ).le

/-- The density weight $W(\xi)$ is strictly positive for every real $\xi$. -/
theorem smallDiffWeight_pos (ξ : ℝ) : 0 < smallDiffWeight ξ :=
  Real.sqrt_pos.mpr (two_mul_sq_sub_two_mul_add_one_pos ξ)

/-- The density weight $W(\xi)$ is nonnegative for every real $\xi$. -/
theorem smallDiffWeight_nonneg (ξ : ℝ) : 0 ≤ smallDiffWeight ξ :=
  (smallDiffWeight_pos ξ).le

/-- The density weight $W(\xi)$ is nonzero for every real $\xi$. -/
theorem smallDiffWeight_ne_zero (ξ : ℝ) : smallDiffWeight ξ ≠ 0 :=
  (smallDiffWeight_pos ξ).ne'

/-- Global lower bound $1 / \sqrt{2} \le W(\xi)$, attained at $\xi = 1 / 2$. -/
theorem inv_sqrt_two_le_smallDiffWeight (ξ : ℝ) : 1 / √2 ≤ smallDiffWeight ξ := by
  rw [smallDiffWeight_def, one_div, ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ξ - 1 / 2)])

/-- On the unit interval $[0, 1]$, the density weight $W(\xi)$ is at most $1$. -/
theorem smallDiffWeight_le_one {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) : smallDiffWeight ξ ≤ 1 := by
  rw [smallDiffWeight_def]
  exact Real.sqrt_le_one.mpr (by nlinarith)

/-- Global lower bound $1 - \xi \le W(\xi)$ for every real $\xi$. -/
theorem one_sub_le_smallDiffWeight (ξ : ℝ) : 1 - ξ ≤ smallDiffWeight ξ := by
  rw [smallDiffWeight_eq_sqrt_add_sq]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ξ])

/-- Strict lower bound $1 - \xi < W(\xi)$ whenever $\xi > 0$. -/
theorem one_sub_lt_smallDiffWeight {ξ : ℝ} (hξ : 0 < ξ) : 1 - ξ < smallDiffWeight ξ := by
  rcases lt_or_ge (1 - ξ) 0 with hneg | hnonneg
  · exact hneg.trans (smallDiffWeight_pos ξ)
  · rw [← Real.sqrt_sq hnonneg, smallDiffWeight_eq_sqrt_add_sq]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hξ])

/-- Global lower bound $\xi \le W(\xi)$ for every real $\xi$. -/
theorem le_smallDiffWeight (ξ : ℝ) : ξ ≤ smallDiffWeight ξ := by
  rw [smallDiffWeight_eq_sqrt_add_sq]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (1 - ξ)])

/-- Lower bound $\xi \le W(\xi)$ for nonnegative $\xi$. -/
theorem le_smallDiffWeight_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) : ξ ≤ smallDiffWeight ξ := by
  rw [smallDiffWeight_eq_sqrt_add_sq]
  conv_lhs => rw [← Real.sqrt_sq hξ]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (1 - ξ)))

/-- Continuity of `smallDiffWeight` on $\mathbb{R}$. -/
theorem continuous_smallDiffWeight : Continuous smallDiffWeight := by
  unfold smallDiffWeight
  fun_prop

/-! ### Algebraic estimates and Minkowski density sum bound -/

/-- For $\xi \in [0, \frac{1}{2}]$, the density weight satisfies $2W(\xi) \le 2 - \xi$. -/
theorem two_mul_smallDiffWeight_le_two_sub {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    2 * smallDiffWeight ξ ≤ 2 - ξ := by
  have hsq : (2 - ξ) ^ 2 - (2 * smallDiffWeight ξ) ^ 2 = ξ * (4 - 7 * ξ) := by
    linear_combination -4 * smallDiffWeight_sq ξ
  nlinarith [hξ.1, hξ.2, smallDiffWeight_pos ξ]

/-- For $\xi \in [0, \frac{1}{2}]$, one has $\frac{6}{5} < W(\xi) + 1 - \xi$. -/
theorem six_fifths_lt_smallDiffWeight_add_one_sub {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    6 / 5 < smallDiffWeight ξ + 1 - ξ := by
  have hW : 7 / 10 < smallDiffWeight ξ := by
    nlinarith [smallDiffWeight_sq ξ, smallDiffWeight_pos ξ, sq_nonneg (ξ - 1 / 2)]
  linarith [hξ.2]

/-- For $\xi \in [0, \frac{1}{2}]$, one has $W(\xi) + \xi - 1 \le \frac{5}{6}\xi^2$. -/
theorem smallDiffWeight_add_sub_one_le_five_sixths_sq {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    smallDiffWeight ξ + ξ - 1 ≤ 5 / 6 * ξ ^ 2 := by
  have hprod : (smallDiffWeight ξ + 1 - ξ) * (smallDiffWeight ξ + ξ - 1) = ξ ^ 2 := by
    linear_combination smallDiffWeight_sq ξ
  have hnonneg : 0 ≤ smallDiffWeight ξ + ξ - 1 := by
    linarith [one_sub_le_smallDiffWeight ξ]
  have hgt := six_fifths_lt_smallDiffWeight_add_one_sub hξ
  nlinarith

/-- Global upper bound $\xi + W(\xi) - 1 \le \xi^2$ for every real $\xi$. -/
theorem smallDiffWeight_add_sub_one_le_sq (ξ : ℝ) : ξ + smallDiffWeight ξ - 1 ≤ ξ ^ 2 := by
  have hsq : (1 - ξ + ξ ^ 2) ^ 2 - smallDiffWeight ξ ^ 2 = (ξ * (1 - ξ)) ^ 2 := by
    linear_combination -smallDiffWeight_sq ξ
  have hpos : 0 < 1 - ξ + ξ ^ 2 := by nlinarith [sq_nonneg (ξ - 1 / 2)]
  nlinarith [smallDiffWeight_pos ξ, sq_nonneg (ξ * (1 - ξ))]

/-- If $k + 1$ real numbers $\xi_i$ sum to $1$, then
$\sqrt{k^2 + 1} \le \sum_i W(\xi_i)$. -/
theorem sqrt_add_one_le_sum_smallDiffWeight {k : ℕ} {ξ : Fin (k + 1) → ℝ}
    (hsum : ∑ i, ξ i = 1) :
    √((k : ℝ) ^ 2 + 1) ≤ ∑ i, smallDiffWeight (ξ i) := by
  have hk_pos : 0 < (k : ℝ) ^ 2 + 1 := by positivity
  have hsqrt_pos : 0 < √((k : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr hk_pos
  have hterm : ∀ x : ℝ, x + (k : ℝ) * (1 - x) ≤ √((k : ℝ) ^ 2 + 1) * smallDiffWeight x := by
    intro x
    have hcs : (√((k : ℝ) ^ 2 + 1) * smallDiffWeight x) ^ 2 - (x + (k : ℝ) * (1 - x)) ^ 2 =
        ((k : ℝ) * x - (1 - x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk_pos.le, smallDiffWeight_sq]
      ring
    have hrhs_pos : 0 < √((k : ℝ) ^ 2 + 1) * smallDiffWeight x :=
      mul_pos hsqrt_pos (smallDiffWeight_pos x)
    nlinarith [sq_nonneg ((k : ℝ) * x - (1 - x))]
  have hsum_le : ∑ i : Fin (k + 1), (ξ i + (k : ℝ) * (1 - ξ i)) ≤
      ∑ i : Fin (k + 1), √((k : ℝ) ^ 2 + 1) * smallDiffWeight (ξ i) :=
    Finset.sum_le_sum fun i _ ↦ hterm (ξ i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one, hsum,
    ← Finset.mul_sum] at hsum_le
  have hmul : √((k : ℝ) ^ 2 + 1) * √((k : ℝ) ^ 2 + 1) ≤
      √((k : ℝ) ^ 2 + 1) * ∑ i, smallDiffWeight (ξ i) := by
    rw [Real.mul_self_sqrt hk_pos.le]
    linarith
  exact le_of_mul_le_mul_left hmul hsqrt_pos

/-! ### Global Lipschitz and quadratic Taylor remainder bounds for $W(\xi)$ -/

private lemma abs_two_mul_sub_one_le (ξ : ℝ) :
    |2 * ξ - 1| ≤ √2 * smallDiffWeight ξ := by
  have hsq : (√2 * smallDiffWeight ξ) ^ 2 - (2 * ξ - 1) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, smallDiffWeight_sq]
    ring
  have hpos : 0 < √2 * smallDiffWeight ξ := mul_pos (Real.sqrt_pos.mpr zero_lt_two)
    (smallDiffWeight_pos ξ)
  rw [abs_le]
  constructor <;> nlinarith

/-- Global $\sqrt{2}$-Lipschitz estimate $|W(\xi') - W(\xi)| \le \sqrt{2}\,|\xi' - \xi|$. -/
theorem abs_smallDiffWeight_sub_le (ξ ξ' : ℝ) :
    |smallDiffWeight ξ' - smallDiffWeight ξ| ≤ √2 * |ξ' - ξ| := by
  have hsum_pos : 0 < smallDiffWeight ξ' + smallDiffWeight ξ :=
    add_pos (smallDiffWeight_pos ξ') (smallDiffWeight_pos ξ)
  have hid : (smallDiffWeight ξ' - smallDiffWeight ξ) * (smallDiffWeight ξ' + smallDiffWeight ξ) =
      (ξ' - ξ) * ((2 * ξ' - 1) + (2 * ξ - 1)) := by
    linear_combination smallDiffWeight_sq ξ' - smallDiffWeight_sq ξ
  have habs : |smallDiffWeight ξ' - smallDiffWeight ξ| *
      (smallDiffWeight ξ' + smallDiffWeight ξ) ≤
      √2 * |ξ' - ξ| * (smallDiffWeight ξ' + smallDiffWeight ξ) := by
    calc
      |smallDiffWeight ξ' - smallDiffWeight ξ| * (smallDiffWeight ξ' + smallDiffWeight ξ)
        = |(smallDiffWeight ξ' - smallDiffWeight ξ) *
            (smallDiffWeight ξ' + smallDiffWeight ξ)| := by
          rw [abs_mul, abs_of_pos hsum_pos]
      _ = |ξ' - ξ| * |(2 * ξ' - 1) + (2 * ξ - 1)| := by rw [hid, abs_mul]
      _ ≤ |ξ' - ξ| * (|2 * ξ' - 1| + |2 * ξ - 1|) := by
          gcongr
          exact abs_add_le _ _
      _ ≤ |ξ' - ξ| * (√2 * smallDiffWeight ξ' + √2 * smallDiffWeight ξ) := by
          gcongr
          · exact abs_two_mul_sub_one_le ξ'
          · exact abs_two_mul_sub_one_le ξ
      _ = √2 * |ξ' - ξ| * (smallDiffWeight ξ' + smallDiffWeight ξ) := by ring
  exact le_of_mul_le_mul_right habs hsum_pos

/-- Global quadratic Taylor remainder bound for `smallDiffWeight`:
$\bigl|W(\xi') - W(\xi) - \frac{2\xi - 1}{W(\xi)}(\xi' - \xi)\bigr| \le 3(\xi' - \xi)^2$ for all
$\xi, \xi' \in \mathbb{R}$. -/
theorem abs_smallDiffWeight_sub_linear_le (ξ ξ' : ℝ) :
    |smallDiffWeight ξ' - smallDiffWeight ξ -
      (2 * ξ - 1) / smallDiffWeight ξ * (ξ' - ξ)| ≤ 3 * (ξ' - ξ) ^ 2 := by
  set W := smallDiffWeight ξ
  set W' := smallDiffWeight ξ'
  set d := ξ' - ξ
  have hW_pos : 0 < W := smallDiffWeight_pos ξ
  have hW'_pos : 0 < W' := smallDiffWeight_pos ξ'
  have hdenom_pos : 0 < (W' + W) * W := mul_pos (add_pos hW'_pos hW_pos) hW_pos
  have hid : (W' - W - (2 * ξ - 1) / W * d) * ((W' + W) * W) =
      2 * d ^ 2 * W - (2 * ξ - 1) * d * (W' - W) := by
    have hW_ne : W ≠ 0 := hW_pos.ne'
    have hdiff : W' ^ 2 - W ^ 2 = 2 * (2 * ξ - 1) * d + 2 * d ^ 2 := by
      dsimp [W, W', d]
      linear_combination smallDiffWeight_sq ξ' - smallDiffWeight_sq ξ
    calc
      (W' - W - (2 * ξ - 1) / W * d) * ((W' + W) * W)
        = (W' ^ 2 - W ^ 2) * W - (2 * ξ - 1) / W * W * d * (W' + W) := by ring
      _ = (2 * (2 * ξ - 1) * d + 2 * d ^ 2) * W - (2 * ξ - 1) * d * (W' + W) := by
          rw [hdiff, div_mul_cancel₀ _ hW_ne]
      _ = 2 * d ^ 2 * W - (2 * ξ - 1) * d * (W' - W) := by ring
  have hnum : |2 * d ^ 2 * W - (2 * ξ - 1) * d * (W' - W)| ≤ 4 * d ^ 2 * W := by
    have hd2W_nonneg : 0 ≤ d ^ 2 * W := mul_nonneg (sq_nonneg d) hW_pos.le
    have hprod : |(2 * ξ - 1) * d * (W' - W)| ≤ 2 * d ^ 2 * W := by
      calc
        |(2 * ξ - 1) * d * (W' - W)|
          = |2 * ξ - 1| * |d| * |W' - W| := by rw [abs_mul, abs_mul]
        _ ≤ (√2 * W) * |d| * (√2 * |d|) := by
            gcongr
            · exact abs_two_mul_sub_one_le ξ
            · exact abs_smallDiffWeight_sub_le ξ ξ'
        _ = (√2 * √2) * |d| ^ 2 * W := by ring
        _ = 2 * d ^ 2 * W := by rw [Real.mul_self_sqrt zero_le_two, sq_abs]
    have h1 : |2 * d ^ 2 * W - (2 * ξ - 1) * d * (W' - W)| ≤
        |2 * d ^ 2 * W| + |(2 * ξ - 1) * d * (W' - W)| := abs_sub _ _
    have h2 : |2 * d ^ 2 * W| = 2 * d ^ 2 * W := abs_of_nonneg (by linarith)
    linarith
  have hsum_ge : 4 ≤ 3 * (W' + W) := by
    have hW_ge : 1 / √2 ≤ W := inv_sqrt_two_le_smallDiffWeight ξ
    have hW'_ge : 1 / √2 ≤ W' := inv_sqrt_two_le_smallDiffWeight ξ'
    have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    have hinv_ge : 2 / 3 ≤ 1 / √2 := by
      rw [le_div_iff₀ hsqrt2_pos]
      nlinarith [Real.sq_sqrt zero_le_two]
    linarith
  have hmul : |W' - W - (2 * ξ - 1) / W * d| * ((W' + W) * W) ≤
      3 * d ^ 2 * ((W' + W) * W) := by
    have hd2W_nonneg : 0 ≤ d ^ 2 * W := mul_nonneg (sq_nonneg d) hW_pos.le
    calc
      |W' - W - (2 * ξ - 1) / W * d| * ((W' + W) * W)
        = |(W' - W - (2 * ξ - 1) / W * d) * ((W' + W) * W)| := by
          rw [abs_mul, abs_of_pos hdenom_pos]
      _ = |2 * d ^ 2 * W - (2 * ξ - 1) * d * (W' - W)| := by rw [hid]
      _ ≤ 4 * (d ^ 2 * W) := by linarith
      _ ≤ 3 * (W' + W) * (d ^ 2 * W) :=
          mul_le_mul_of_nonneg_right hsum_ge hd2W_nonneg
      _ = 3 * d ^ 2 * ((W' + W) * W) := by ring
  exact le_of_mul_le_mul_right hmul hdenom_pos

/-! ### Critical boundary value $\phi(\xi)$ and $1$-Lipschitz integral bound -/

/-- The critical boundary value $\phi(\xi) = 1 + \frac{2\xi - 1}{W(\xi)}$ arising from first-order
variations of the density functional $\xi + W(\xi) - 1$. -/
noncomputable def smallDiffBoundaryVal (ξ : ℝ) : ℝ :=
  1 + (2 * ξ - 1) / smallDiffWeight ξ

/-- Unfolding identity for `smallDiffBoundaryVal`. -/
theorem smallDiffBoundaryVal_def (ξ : ℝ) :
    smallDiffBoundaryVal ξ = 1 + (2 * ξ - 1) / smallDiffWeight ξ :=
  rfl

@[simp, grind =]
theorem smallDiffBoundaryVal_zero : smallDiffBoundaryVal 0 = 0 := by
  simp [smallDiffBoundaryVal_def]

@[simp, grind =]
theorem smallDiffBoundaryVal_one : smallDiffBoundaryVal 1 = 2 := by
  rw [smallDiffBoundaryVal_def, smallDiffWeight_one]
  norm_num

/-- Factorisation $\phi(\xi) = \frac{(W(\xi) + 1)(W(\xi) + \xi - 1)}{W(\xi)\xi}$ for $\xi \ne 0$. -/
theorem smallDiffBoundaryVal_eq_mul_div {ξ : ℝ} (hξ : ξ ≠ 0) :
    smallDiffBoundaryVal ξ =
      (smallDiffWeight ξ + 1) * (smallDiffWeight ξ + ξ - 1) / (smallDiffWeight ξ * ξ) := by
  have hW : smallDiffWeight ξ ≠ 0 := smallDiffWeight_ne_zero ξ
  rw [smallDiffBoundaryVal_def, eq_div_iff (mul_ne_zero hW hξ)]
  calc
    (1 + (2 * ξ - 1) / smallDiffWeight ξ) * (smallDiffWeight ξ * ξ)
      = (smallDiffWeight ξ + (2 * ξ - 1) / smallDiffWeight ξ * smallDiffWeight ξ) * ξ := by ring
    _ = (smallDiffWeight ξ + (2 * ξ - 1)) * ξ := by rw [div_mul_cancel₀ _ hW]
    _ = (smallDiffWeight ξ + 1) * (smallDiffWeight ξ + ξ - 1) := by
        linear_combination -smallDiffWeight_sq ξ

/-- Strict positivity of `smallDiffBoundaryVal` for $\xi > 0$. -/
theorem smallDiffBoundaryVal_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < smallDiffBoundaryVal ξ := by
  rw [smallDiffBoundaryVal_eq_mul_div hξ.ne']
  have hW : 0 < smallDiffWeight ξ := smallDiffWeight_pos ξ
  have hsub : 0 < smallDiffWeight ξ + ξ - 1 := by linarith [one_sub_lt_smallDiffWeight hξ]
  positivity

/-- Pointwise piecewise-linear integral lower bound on $[0, \alpha]$ for a $1$-Lipschitz function
with endpoint values $\phi$ and floor $\phi - t$ on $[t, \alpha - t]$. -/
private lemma integral_ge_of_tent_lower_bound {α φ t : ℝ} {h : ℝ → ℝ}
    (ht0 : 0 ≤ t) (htα : 2 * t ≤ α)
    (hlip : LipschitzOnWith 1 h (Set.Icc 0 α))
    (h0 : h 0 = φ) (hα_val : h α = φ)
    (hmid : ∀ x ∈ Set.Icc t (α - t), φ - t ≤ h x) :
    φ * α - α * t + t ^ 2 ≤ ∫ x in (0 : ℝ)..α, h x := by
  have hα : 0 ≤ α := by linarith
  have ht_le_sub : t ≤ α - t := by linarith
  have hsub_le_α : α - t ≤ α := by linarith
  have hcont : ContinuousOn h (Set.Icc 0 α) := hlip.continuousOn
  have hint_0_t : IntervalIntegrable h volume 0 t :=
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht0
  have hint_t_sub : IntervalIntegrable h volume t (α - t) :=
    (hcont.mono (Set.Icc_subset_Icc ht0 hsub_le_α)).intervalIntegrable_of_Icc ht_le_sub
  have hint_sub_α : IntervalIntegrable h volume (α - t) α :=
    (hcont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hsub_le_α
  have hint_0_sub : IntervalIntegrable h volume 0 (α - t) := hint_0_t.trans hint_t_sub
  have hsplit : ∫ x in (0 : ℝ)..α, h x =
      (∫ x in (0 : ℝ)..t, h x) + (∫ x in t..(α - t), h x) + ∫ x in (α - t)..α, h x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_sub hint_sub_α,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0_t hint_t_sub]
  have hleft_int : IntervalIntegrable (fun x ↦ φ - x) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hleft_le : φ * t - t ^ 2 / 2 ≤ ∫ x in (0 : ℝ)..t, h x := by
    have hmono : ∫ x in (0 : ℝ)..t, (φ - x) ≤ ∫ x in (0 : ℝ)..t, h x := by
      refine intervalIntegral.integral_mono_on ht0 hleft_int hint_0_t fun x hx ↦ ?_
      have hxIcc : x ∈ Set.Icc 0 α := ⟨hx.1, hx.2.trans (by linarith)⟩
      have hd := hlip.dist_le_mul 0 ⟨le_rfl, hα⟩ x hxIcc
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, h0, zero_sub, abs_neg,
        abs_of_nonneg hx.1] at hd
      linarith [le_abs_self (φ - h x)]
    have heval : ∫ x in (0 : ℝ)..t, (φ - x) = φ * t - t ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (u := fun x ↦ x) continuous_id 0 t),
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring
    linarith
  have hmid_le : (α - 2 * t) * (φ - t) ≤ ∫ x in t..(α - t), h x := by
    have hmono : ∫ x in t..(α - t), (φ - t) ≤ ∫ x in t..(α - t), h x :=
      intervalIntegral.integral_mono_on ht_le_sub intervalIntegrable_const hint_t_sub hmid
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hright_int : IntervalIntegrable (fun x ↦ φ - α + x) volume (α - t) α :=
    Continuous.intervalIntegrable (by fun_prop) (α - t) α
  have hright_le : φ * t - t ^ 2 / 2 ≤ ∫ x in (α - t)..α, h x := by
    have hmono : ∫ x in (α - t)..α, (φ - α + x) ≤ ∫ x in (α - t)..α, h x := by
      refine intervalIntegral.integral_mono_on hsub_le_α hright_int hint_sub_α fun x hx ↦ ?_
      have hxIcc : x ∈ Set.Icc 0 α := ⟨(by linarith : 0 ≤ α - t).trans hx.1, hx.2⟩
      have hd := hlip.dist_le_mul α ⟨hα, le_rfl⟩ x hxIcc
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, hα_val,
        abs_of_nonneg (sub_nonneg.mpr hx.2)] at hd
      linarith [le_abs_self (φ - h x)]
    have heval : ∫ x in (α - t)..α, (φ - α + x) = φ * t - t ^ 2 / 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          (Continuous.intervalIntegrable (u := fun x ↦ x) continuous_id (α - t) α),
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring
    linarith
  linarith

/-- Sharp interval-integral lower bound for a $1$-Lipschitz function
$h : [0, \alpha] \to \mathbb{R}$ with boundary values $h(0) = h(\alpha) = 1 + \frac{2\xi - 1}{W}$
and pointwise lower bound $h(x) \ge \max\{\xi / W(\xi), \alpha\}$ for $\xi \in (0, \frac{1}{2}]$. -/
theorem le_intervalIntegral_of_lipschitzOnWith {ξ α : ℝ} {h : ℝ → ℝ}
    (hξ : ξ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hα : 0 ≤ α)
    (hlip : LipschitzOnWith 1 h (Set.Icc 0 α))
    (h0 : h 0 = 1 + (2 * ξ - 1) / smallDiffWeight ξ)
    (hα_val : h α = 1 + (2 * ξ - 1) / smallDiffWeight ξ)
    (hlow : ∀ x ∈ Set.Icc 0 α, max (ξ / smallDiffWeight ξ) α ≤ h x) :
    2 * α * (smallDiffWeight ξ + ξ - 1) / ξ ≤ ∫ x in (0 : ℝ)..α, h x := by
  set W := smallDiffWeight ξ
  set φ := 1 + (2 * ξ - 1) / W
  have hξ_pos : 0 < ξ := hξ.1
  have hξ_le : ξ ≤ 1 / 2 := hξ.2
  have hξIcc : ξ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hξ_pos.le, hξ_le⟩
  have hW_pos : 0 < W := smallDiffWeight_pos ξ
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hsub_nonneg : 0 ≤ W + ξ - 1 := by linarith [one_sub_le_smallDiffWeight ξ]
  have hf21 : 2 * W ≤ 2 - ξ := two_mul_smallDiffWeight_le_two_sub hξIcc
  rcases le_total α (2 * (1 - (1 - ξ) / W)) with hcase1 | hgt1
  · -- First case: α ≤ 2 (1 - (1 - ξ) / W)
    have htent := integral_ge_of_tent_lower_bound (t := α / 2) (by positivity) (by linarith) hlip
      h0 hα_val fun x hx ↦ by
        have hx0 : x = α / 2 := le_antisymm (by linarith [hx.2]) hx.1
        subst hx0
        have hd := hlip.dist_le_mul 0 ⟨le_rfl, hα⟩ (α / 2) ⟨by positivity, by linarith⟩
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, h0, zero_sub, abs_neg,
          abs_of_nonneg (by positivity : 0 ≤ α / 2)] at hd
        linarith [le_abs_self (φ - h (α / 2))]
    have hφ_eq : φ = (W + 1) * (W + ξ - 1) / (W * ξ) := smallDiffBoundaryVal_eq_mul_div hξ_ne
    have halg : (φ * α - α * (α / 2) + (α / 2) ^ 2) - 2 * α * (W + ξ - 1) / ξ =
        α * ((2 * (1 - (1 - ξ) / W) - α) / 4 +
          (2 - ξ - 2 * W) * (W + ξ - 1) / (2 * W * ξ)) := by
      rw [hφ_eq]
      field_simp [hW_ne, hξ_ne]
      ring
    have hrhs_nonneg : 0 ≤ α * ((2 * (1 - (1 - ξ) / W) - α) / 4 +
        (2 - ξ - 2 * W) * (W + ξ - 1) / (2 * W * ξ)) := by
      have h1 : 0 ≤ 2 * (1 - (1 - ξ) / W) - α := sub_nonneg.mpr hcase1
      have h2 : 0 ≤ 2 - ξ - 2 * W := sub_nonneg.mpr hf21
      positivity
    linarith
  · rcases le_total α (ξ / W) with hcase2 | hcase3
    · -- Second case: 2 (1 - (1 - ξ) / W) ≤ α ≤ ξ / W
      set t := 1 - (1 - ξ) / W
      have ht_eq : t = (W + ξ - 1) / W := by
        dsimp [t]
        field_simp [hW_ne]
        ring
      have ht0 : 0 ≤ t := by
        rw [ht_eq]
        positivity
      have hφ_sub_t : φ - t = ξ / W := by
        dsimp [φ, t]
        field_simp [hW_ne]
        ring
      have htent := integral_ge_of_tent_lower_bound (t := t) ht0 hgt1 hlip h0 hα_val fun x hx ↦ by
        rw [hφ_sub_t]
        have hxIcc : x ∈ Set.Icc 0 α := ⟨ht0.trans hx.1, hx.2.trans (by linarith)⟩
        exact (le_max_left _ _).trans (hlow x hxIcc)
      have halg : (φ * α - α * t + t ^ 2) - 2 * α * (W + ξ - 1) / ξ =
          (ξ / W - α) * (W / ξ) * t ^ 2 := by
        have hW_sq : W ^ 2 = 2 * ξ ^ 2 - 2 * ξ + 1 := smallDiffWeight_sq ξ
        dsimp [φ]
        rw [ht_eq]
        field_simp [hW_ne, hξ_ne]
        linear_combination -α * W * hW_sq
      have hrhs_nonneg : 0 ≤ (ξ / W - α) * (W / ξ) * t ^ 2 := by
        have h1 : 0 ≤ ξ / W - α := sub_nonneg.mpr hcase2
        positivity
      linarith
    · -- Third case: ξ / W ≤ α
      have hα_le_φ : α ≤ φ := by
        have h0low := hlow 0 ⟨le_rfl, hα⟩
        rw [h0] at h0low
        exact (le_max_right _ _).trans h0low
      have htwo_t_le : 2 * (φ - α) ≤ α := by
        have hξ_le_αW : ξ ≤ α * W := (div_le_iff₀ hW_pos).mp hcase3
        have hWφ : 2 * W * φ = 2 * W + 4 * ξ - 2 := by
          dsimp [φ]
          field_simp [hW_ne]
          ring
        have hmul : 2 * W * φ ≤ 3 * α * W := by linarith
        nlinarith
      have htent := integral_ge_of_tent_lower_bound (t := φ - α) (sub_nonneg.mpr hα_le_φ)
        htwo_t_le hlip h0 hα_val fun x hx ↦ by
          have hxIcc : x ∈ Set.Icc 0 α :=
            ⟨(sub_nonneg.mpr hα_le_φ).trans hx.1, hx.2.trans (by linarith)⟩
          linarith [(le_max_right (ξ / W) α).trans (hlow x hxIcc)]
      have halg : (φ * α - α * (φ - α) + (φ - α) ^ 2) - 2 * α * (W + ξ - 1) / ξ =
          2 * (α - ξ / W) ^ 2 + 2 * (1 - 2 * ξ) * (W + ξ - 1) / (ξ * W) * (α - ξ / W) := by
        have hW_sq : W ^ 2 = 2 * ξ ^ 2 - 2 * ξ + 1 := smallDiffWeight_sq ξ
        dsimp [φ]
        field_simp [hW_ne, hξ_ne]
        linear_combination (ξ - 2 * α * W) * hW_sq
      have hrhs_nonneg : 0 ≤ 2 * (α - ξ / W) ^ 2 +
          2 * (1 - 2 * ξ) * (W + ξ - 1) / (ξ * W) * (α - ξ / W) := by
        have h1 : 0 ≤ α - ξ / W := sub_nonneg.mpr hcase3
        have h2 : 0 ≤ 1 - 2 * ξ := by linarith
        positivity
      linarith

/-- Set-integral form of `le_intervalIntegral_of_lipschitzOnWith` over `Set.Icc 0 α`. -/
theorem le_setIntegral_Icc_of_lipschitzOnWith {ξ α : ℝ} {h : ℝ → ℝ}
    (hξ : ξ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hα : 0 ≤ α)
    (hlip : LipschitzOnWith 1 h (Set.Icc 0 α))
    (h0 : h 0 = 1 + (2 * ξ - 1) / smallDiffWeight ξ)
    (hα_val : h α = 1 + (2 * ξ - 1) / smallDiffWeight ξ)
    (hlow : ∀ x ∈ Set.Icc 0 α, max (ξ / smallDiffWeight ξ) α ≤ h x) :
    2 * α * (smallDiffWeight ξ + ξ - 1) / ξ ≤ ∫ x in Set.Icc 0 α, h x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hα]
  exact le_intervalIntegral_of_lipschitzOnWith hξ hα hlip h0 hα_val hlow

end Papers.arxiv_2410_23868
