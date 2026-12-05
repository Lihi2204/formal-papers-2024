module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09584.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One-Dimensional Analyticity at Infinity and Derivative Stability

Formalization of the first half of the 1D analyticity-at-infinity theory from Tristram de Piro,
*Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`), proved under standard
Lean axioms:

1. `IsAnalyticAtInfinity.of_powerSeries`: constructor shrinking convergence radii so
   $x^{-1} \notin W$.
2. `isAnalyticAtInfinity_inv_abs_sub` (`\label{modulus}`): analyticity at infinity of
   $f_d(x) = |x - d|^{-1}$ on $\mathbb{R} \setminus \{d\}$ for all $d \in \mathbb{R}$.
3. `IsAnalyticAtInfinity.deriv`, `IsAnalyticAtInfinity.deriv_moderate_outside`, and
   `IsAnalyticAtInfinity.deriv_isModerateDecrease1D` (`\label{modulus2}`): stability of
   analyticity at infinity under differentiation and moderate decrease of $f'$.

## Main declarations

* `Papers.«arxiv-2403.09584».IsAnalyticAtInfinity.of_powerSeries`: power-series constructor.
* `Papers.«arxiv-2403.09584».isAnalyticAtInfinity_inv_abs_sub`: Lemma `modulus`.
* `Papers.«arxiv-2403.09584».IsAnalyticAtInfinity.deriv`,
  `Papers.«arxiv-2403.09584».IsAnalyticAtInfinity.deriv_isModerateDecrease1D`: Lemma `modulus2`.

## Source correspondence

* `\label{modulus}`: `isAnalyticAtInfinity_inv_abs_sub`.
* `\label{modulus2}`: `IsAnalyticAtInfinity.deriv`, `IsAnalyticAtInfinity.deriv_moderate_outside`,
  `IsAnalyticAtInfinity.deriv_isModerateDecrease1D`.
-/

open Filter Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### Bounded Set Exterior and Power Series Constructor -/

/-- Bound a bounded set of reals inside a closed interval `[-R, R]` with `R ≥ 1`. -/
lemma exists_radius_subset_closedBall {W : Set ℝ} (hW : Bornology.IsBounded W) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ y ∈ W, |y| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hW.subset_closedBall 0
  refine ⟨max R₀ 1, le_max_right _ _, fun y hy ↦ ?_⟩
  have hy₀ : |y| ≤ R₀ := by
    simpa [Real.norm_eq_abs, dist_zero_right] using hR₀ hy
  exact hy₀.trans (le_max_left _ _)

private lemma inv_mem_compl_of_abs_lt {W : Set ℝ} {R x : ℝ} (hR : 0 < R)
    (hW : ∀ y ∈ W, |y| ≤ R) (hx0 : x ≠ 0) (hx : |x| < R⁻¹) : x⁻¹ ∈ Wᶜ := by
  intro hxW
  have h1 : |x⁻¹| ≤ R := hW x⁻¹ hxW
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  have h2 : R < |x|⁻¹ := (lt_inv_comm₀ hxpos hR).mp hx
  rw [abs_inv] at h1
  linarith

/-- Construct `IsAnalyticAtInfinity W f` from smoothness on $W^c$ and convergent power series
expansions for $f(x^{-1})$ on $(0, \epsilon_1)$ and $(-\epsilon_2, 0)$, shrinking the intervals if
necessary so that $x^{-1} \notin W$. -/
theorem IsAnalyticAtInfinity.of_powerSeries {W : Set ℝ} {f : ℝ → ℝ}
    (hW_closed : IsClosed W) (hW_bdd : Bornology.IsBounded W)
    (hf_smooth : ContDiffOn ℝ ∞ f Wᶜ)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (a : ℕ → ℝ)
    (ha_sum : ∀ x ∈ Ioo 0 ε₁, Summable (fun n ↦ ‖a (n + 1) * x ^ (n + 1)‖))
    (ha_eq : ∀ x ∈ Ioo 0 ε₁, f x⁻¹ = ∑' n, a (n + 1) * x ^ (n + 1))
    {ε₂ : ℝ} (hε₂ : 0 < ε₂) (b : ℕ → ℝ)
    (hb_sum : ∀ x ∈ Ioo (-ε₂) 0, Summable (fun n ↦ ‖b (n + 1) * x ^ (n + 1)‖))
    (hb_eq : ∀ x ∈ Ioo (-ε₂) 0, f x⁻¹ = ∑' n, b (n + 1) * x ^ (n + 1)) :
    IsAnalyticAtInfinity W f := by
  obtain ⟨R, hR1, hWR⟩ := exists_radius_subset_closedBall hW_bdd
  have hRpos : 0 < R := by linarith
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hRpos
  refine ⟨hW_closed, hW_bdd, hf_smooth, ?_, ?_⟩
  · refine ⟨min ε₁ R⁻¹, lt_min hε₁ hRinv, a, fun x hx ↦ ?_⟩
    have hx₁ : x ∈ Ioo 0 ε₁ := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hxR : |x| < R⁻¹ := by
      rw [abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_right _ _)
    exact ⟨inv_mem_compl_of_abs_lt hRpos hWR hx.1.ne' hxR, ha_sum x hx₁, ha_eq x hx₁⟩
  · refine ⟨min ε₂ R⁻¹, lt_min hε₂ hRinv, b, fun x hx ↦ ?_⟩
    have hx₂ : x ∈ Ioo (-ε₂) 0 :=
      ⟨(neg_le_neg_iff.mpr (min_le_left _ _)).trans_lt hx.1, hx.2⟩
    have hxR : |x| < R⁻¹ := by
      rw [abs_of_neg hx.2]
      have : -min ε₂ R⁻¹ < x := hx.1
      linarith [min_le_right ε₂ R⁻¹]
    exact ⟨inv_mem_compl_of_abs_lt hRpos hWR hx.2.ne hxR, hb_sum x hx₂, hb_eq x hx₂⟩

/-! ### Analyticity at Infinity of $|x - d|^{-1}$ (`\label{modulus}`) -/

private lemma inv_abs_sub_inv_eq_of_pos {d x : ℝ} (hx0 : 0 < x)
    (hx : x < (|d| + 1)⁻¹) : |x⁻¹ - d|⁻¹ = x * (1 - d * x)⁻¹ := by
  have hd1 : 0 < |d| + 1 := by positivity
  have hdx_abs : |d * x| < 1 := by
    rw [abs_mul, abs_of_pos hx0]
    calc |d| * x ≤ |d| * (|d| + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hx.le (abs_nonneg d)
      _ < (|d| + 1) * (|d| + 1)⁻¹ :=
          mul_lt_mul_of_pos_right (lt_add_one |d|) (inv_pos.mpr hd1)
      _ = 1 := mul_inv_cancel₀ hd1.ne'
  have h1dx : 0 < 1 - d * x := by linarith [(abs_lt.mp hdx_abs).2]
  have hpos : 0 < x⁻¹ - d := by
    have : x⁻¹ - d = (1 - d * x) * x⁻¹ := by
      rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hx0.ne', mul_one]
    rw [this]
    exact mul_pos h1dx (inv_pos.mpr hx0)
  rw [abs_of_pos hpos]
  have : x⁻¹ - d = (1 - d * x) * x⁻¹ := by
    rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hx0.ne', mul_one]
  rw [this, mul_inv, inv_inv, mul_comm]

private lemma inv_abs_sub_inv_eq_of_neg {d x : ℝ} (hx0 : x < 0)
    (hx : -(|d| + 1)⁻¹ < x) : |x⁻¹ - d|⁻¹ = (-x) * (1 - d * x)⁻¹ := by
  have hd1 : 0 < |d| + 1 := by positivity
  have hnx : 0 < -x := neg_pos.mpr hx0
  have hdx_abs : |d * x| < 1 := by
    rw [abs_mul, abs_of_neg hx0]
    calc |d| * (-x) ≤ |d| * (|d| + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d)
      _ < (|d| + 1) * (|d| + 1)⁻¹ :=
          mul_lt_mul_of_pos_right (lt_add_one |d|) (inv_pos.mpr hd1)
      _ = 1 := mul_inv_cancel₀ hd1.ne'
  have h1dx : 0 < 1 - d * x := by linarith [(abs_lt.mp hdx_abs).2]
  have hneg : x⁻¹ - d < 0 := by
    have : x⁻¹ - d = (1 - d * x) * x⁻¹ := by
      rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hx0.ne, mul_one]
    rw [this]
    exact mul_neg_of_pos_of_neg h1dx (inv_lt_zero.mpr hx0)
  rw [abs_of_neg hneg]
  have : -(x⁻¹ - d) = (1 - d * x) * (-x)⁻¹ := by
    rw [inv_neg, mul_neg, sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hx0.ne, mul_one, neg_sub]
  rw [this, mul_inv, inv_inv, mul_comm]

private lemma contDiffOn_inv_abs_sub (d : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ |x - d|⁻¹) {d}ᶜ := by
  have hcompl : ({d} : Set ℝ)ᶜ = Iio d ∪ Ioi d := by
    ext x
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [hcompl]
  refine (contDiffOn_union_iff_of_isOpen isOpen_Iio isOpen_Ioi).mpr ⟨?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun x : ℝ ↦ -(x - d)⁻¹) (Iio d) :=
      ((contDiff_id.sub contDiff_const).contDiffOn.inv
        (fun x hx ↦ sub_ne_zero.mpr (ne_of_lt hx))).neg
    refine h1.congr fun x hx ↦ ?_
    rw [abs_of_neg (sub_neg.mpr hx), inv_neg]
  · have h2 : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (x - d)⁻¹) (Ioi d) :=
      (contDiff_id.sub contDiff_const).contDiffOn.inv
        (fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx))
    refine h2.congr fun x hx ↦ ?_
    rw [abs_of_pos (sub_pos.mpr hx)]

/-- Lemma `\label{modulus}`: For every $d \in \mathbb{R}$, the function $f_d(x) = |x - d|^{-1}$ is
analytic at infinity on $\mathbb{R} \setminus \{d\}$, with geometric series expansions
$\sum_{n=0}^\infty d^n x^{n+1}$ on $(0, (|d| + 1)^{-1})$ and
$\sum_{n=0}^\infty (-d^n) x^{n+1}$ on $(-(|d| + 1)^{-1}, 0)$. -/
theorem isAnalyticAtInfinity_inv_abs_sub (d : ℝ) :
    IsAnalyticAtInfinity {d} (fun x ↦ |x - d|⁻¹) := by
  have hd1 : 0 < |d| + 1 := by positivity
  refine IsAnalyticAtInfinity.of_powerSeries isClosed_singleton Bornology.isBounded_singleton
    (contDiffOn_inv_abs_sub d) (inv_pos.mpr hd1) (fun n ↦ d ^ (n - 1)) ?_ ?_
    (inv_pos.mpr hd1) (fun n ↦ -(d ^ (n - 1))) ?_ ?_
  · intro x hx
    have hdx : ‖d * x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
      calc |d| * x ≤ |d| * (|d| + 1)⁻¹ := mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg d)
        _ < (|d| + 1) * (|d| + 1)⁻¹ :=
            mul_lt_mul_of_pos_right (lt_add_one |d|) (inv_pos.mpr hd1)
        _ = 1 := mul_inv_cancel₀ hd1.ne'
    have hgeom : Summable (fun n ↦ ‖x‖ * ‖(d * x) ^ n‖) :=
      (summable_geometric_of_norm_lt_one hdx).norm.mul_left ‖x‖
    refine hgeom.congr fun n ↦ ?_
    simp only [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow]
    rw [pow_succ', mul_pow]
    ring
  · intro x hx
    have hdx : ‖d * x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
      calc |d| * x ≤ |d| * (|d| + 1)⁻¹ := mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg d)
        _ < (|d| + 1) * (|d| + 1)⁻¹ :=
            mul_lt_mul_of_pos_right (lt_add_one |d|) (inv_pos.mpr hd1)
        _ = 1 := mul_inv_cancel₀ hd1.ne'
    rw [inv_abs_sub_inv_eq_of_pos hx.1 hx.2,
      ← (hasSum_geometric_of_norm_lt_one hdx).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Nat.add_sub_cancel]
    rw [pow_succ', mul_pow]
    ring
  · intro x hx
    have hdx : ‖d * x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_neg hx.2]
      calc |d| * (-x) ≤ |d| * (|d| + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith [hx.1]) (abs_nonneg d)
        _ < (|d| + 1) * (|d| + 1)⁻¹ :=
            mul_lt_mul_of_pos_right (lt_add_one |d|) (inv_pos.mpr hd1)
        _ = 1 := mul_inv_cancel₀ hd1.ne'
    have hgeom : Summable (fun n ↦ ‖-x‖ * ‖(d * x) ^ n‖) :=
      (summable_geometric_of_norm_lt_one hdx).norm.mul_left ‖-x‖
    refine hgeom.congr fun n ↦ ?_
    simp only [Nat.add_sub_cancel, Real.norm_eq_abs, abs_neg, abs_mul, abs_pow]
    rw [pow_succ', mul_pow]
    ring
  · intro x hx
    have hdx : ‖d * x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_neg hx.2]
      calc |d| * (-x) ≤ |d| * (|d| + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith [hx.1]) (abs_nonneg d)
        _ < (|d| + 1) * (|d| + 1)⁻¹ :=
            mul_lt_mul_of_pos_right (lt_add_one |d|) (inv_pos.mpr hd1)
        _ = 1 := mul_inv_cancel₀ hd1.ne'
    rw [inv_abs_sub_inv_eq_of_neg hx.2 hx.1,
      ← (hasSum_geometric_of_norm_lt_one hdx).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Nat.add_sub_cancel]
    rw [pow_succ', mul_pow]
    ring

/-! ### Power Series Estimates, Termwise Differentiation, and Lowest-Order Factorization -/

/-- Bound the terms $|c(n+1)| |x_0|^{n+1}$ uniformly when the power series converges at $x_0$. -/
lemma exists_coeff_bound_of_summable {c : ℕ → ℝ} {x₀ : ℝ}
    (hsum : Summable (fun n ↦ ‖c (n + 1) * x₀ ^ (n + 1)‖)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |c (n + 1)| * |x₀| ^ (n + 1) ≤ M := by
  have hb : BddAbove (range (fun n ↦ ‖c (n + 1) * x₀ ^ (n + 1)‖)) :=
    hsum.tendsto_atTop_zero.bddAbove_range
  obtain ⟨M₀, hM₀⟩ := hb
  refine ⟨max M₀ 0, le_max_right _ _, fun n ↦ ?_⟩
  have hn : ‖c (n + 1) * x₀ ^ (n + 1)‖ ≤ M₀ := hM₀ (mem_range_self n)
  simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hn.trans (le_max_left _ _)

private lemma summable_nat_add_one_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * q ^ n) := by
  let q' : ℝ := (q + 1) / 2
  have hqq' : q < q' := by change q < (q + 1) / 2; linarith
  have hq'1 : q' < 1 := by change (q + 1) / 2 < 1; linarith
  have hq'0 : 0 < q' := hq0.trans hqq'
  let δ : ℝ := q' / q - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hq0).mpr hqq')
  let A : ℝ := max 1 δ⁻¹
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAδ : 1 ≤ A * δ := (inv_le_iff_one_le_mul₀ hδ).mp (le_max_right _ _)
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hneg2 : (-2 : ℝ) ≤ δ := by change (-2 : ℝ) ≤ q' / q - 1; linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hq'0.le hq'1).mul_left A)
  have hbern : 1 + (n : ℝ) * δ ≤ (q' / q) ^ n := by
    simpa [δ] using one_add_mul_le_pow hneg2 n
  have hlin : (n : ℝ) + 1 ≤ A * (q' / q) ^ n := by
    calc (n : ℝ) + 1 = (n : ℝ) * 1 + 1 := by ring
      _ ≤ (n : ℝ) * (A * δ) + A := by gcongr
      _ = A * (1 + (n : ℝ) * δ) := by ring
      _ ≤ A * (q' / q) ^ n := mul_le_mul_of_nonneg_left hbern hA0
  calc ((n : ℝ) + 1) * q ^ n ≤ A * (q' / q) ^ n * q ^ n :=
        mul_le_mul_of_nonneg_right hlin (pow_nonneg hq0.le n)
    _ = A * q' ^ n := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hq0.ne')]

/-- Absolute convergence of the termwise differentiated power series on $|x| \le r < |x_0|$. -/
lemma summable_deriv_powerSeries {c : ℕ → ℝ} {x₀ r x : ℝ}
    (hx₀ : x₀ ≠ 0) (hsum : Summable (fun n ↦ ‖c (n + 1) * x₀ ^ (n + 1)‖))
    (hr0 : 0 < r) (hr : r < |x₀|) (hx : |x| ≤ r) :
    Summable (fun n : ℕ ↦ ‖(((n : ℝ) + 1) * c (n + 1)) * x ^ n‖) := by
  obtain ⟨M, _, hM⟩ := exists_coeff_bound_of_summable hsum
  have hx₀_pos : 0 < |x₀| := abs_pos.mpr hx₀
  have hq0 : 0 < r / |x₀| := div_pos hr0 hx₀_pos
  have hq1 : r / |x₀| < 1 := (div_lt_one hx₀_pos).mpr hr
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_one_mul_pow hq0 hq1).mul_left (M * |x₀|⁻¹))
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hpow : |x| ^ n ≤ (r / |x₀|) ^ n * |x₀| ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hx₀_pos.ne')]
    exact pow_le_pow_left₀ (abs_nonneg x) hx n
  have hcancel : |x₀| * |x₀|⁻¹ = 1 := mul_inv_cancel₀ hx₀_pos.ne'
  calc ((n : ℝ) + 1) * |c (n + 1)| * |x| ^ n
      ≤ ((n : ℝ) + 1) * |c (n + 1)| * ((r / |x₀|) ^ n * |x₀| ^ n) := by gcongr
    _ = |c (n + 1)| * |x₀| ^ n * 1 * (((n : ℝ) + 1) * (r / |x₀|) ^ n) := by ring
    _ = |c (n + 1)| * |x₀| ^ n * (|x₀| * |x₀|⁻¹) * (((n : ℝ) + 1) * (r / |x₀|) ^ n) := by
        rw [hcancel]
    _ = (|c (n + 1)| * |x₀| ^ (n + 1)) * |x₀|⁻¹ * (((n : ℝ) + 1) * (r / |x₀|) ^ n) := by
        rw [pow_succ']
        ring
    _ ≤ M * |x₀|⁻¹ * (((n : ℝ) + 1) * (r / |x₀|) ^ n) := by gcongr; exact hM n

private lemma hasDerivAt_powerSeries {c : ℕ → ℝ} {x₀ r x : ℝ}
    (hx₀ : x₀ ≠ 0) (hsum : Summable (fun n ↦ ‖c (n + 1) * x₀ ^ (n + 1)‖))
    (hr0 : 0 < r) (hr : r < |x₀|) (hx : x ∈ Ioo (-r) r) :
    HasDerivAt (fun y ↦ ∑' n : ℕ, c (n + 1) * y ^ (n + 1))
      (∑' n : ℕ, (((n : ℝ) + 1) * c (n + 1)) * x ^ n) x := by
  obtain ⟨M, _, hM⟩ := exists_coeff_bound_of_summable hsum
  have hx₀_pos : 0 < |x₀| := abs_pos.mpr hx₀
  have hq0 : 0 < r / |x₀| := div_pos hr0 hx₀_pos
  have hq1 : r / |x₀| < 1 := (div_lt_one hx₀_pos).mpr hr
  let u : ℕ → ℝ := fun n ↦ M * |x₀|⁻¹ * (((n : ℝ) + 1) * (r / |x₀|) ^ n)
  have hu : Summable u := (summable_nat_add_one_mul_pow hq0 hq1).mul_left (M * |x₀|⁻¹)
  refine hasDerivAt_tsum_of_isPreconnected
    (g' := fun (n : ℕ) y ↦ (((n : ℝ) + 1) * c (n + 1)) * y ^ n)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun (n : ℕ) y _ ↦ ?_) (fun n y hy ↦ ?_)
    (mem_Ioo.mpr ⟨neg_lt_zero.mpr hr0, hr0⟩) (by simp) hx
  · have hp : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1)) (((n : ℝ) + 1) * y ^ n) y := by
      convert hasDerivAt_pow (n + 1) y using 2
      · push_cast
        rfl
      · rfl
    have hmul := hp.const_mul (c (n + 1))
    rwa [← mul_assoc, mul_comm (c (n + 1)) ((n : ℝ) + 1)] at hmul
  · have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), u]
    have hpow : |y| ^ n ≤ (r / |x₀|) ^ n * |x₀| ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hx₀_pos.ne')]
      exact pow_le_pow_left₀ (abs_nonneg y) hyr n
    have hcancel : |x₀| * |x₀|⁻¹ = 1 := mul_inv_cancel₀ hx₀_pos.ne'
    calc ((n : ℝ) + 1) * |c (n + 1)| * |y| ^ n
        ≤ ((n : ℝ) + 1) * |c (n + 1)| * ((r / |x₀|) ^ n * |x₀| ^ n) := by gcongr
      _ = |c (n + 1)| * |x₀| ^ n * 1 * (((n : ℝ) + 1) * (r / |x₀|) ^ n) := by ring
      _ = |c (n + 1)| * |x₀| ^ n * (|x₀| * |x₀|⁻¹) * (((n : ℝ) + 1) * (r / |x₀|) ^ n) := by
          rw [hcancel]
      _ = (|c (n + 1)| * |x₀| ^ (n + 1)) * |x₀|⁻¹ * (((n : ℝ) + 1) * (r / |x₀|) ^ n) := by
          rw [pow_succ']
          ring
      _ ≤ M * |x₀|⁻¹ * (((n : ℝ) + 1) * (r / |x₀|) ^ n) := by gcongr; exact hM n

private lemma deriv_comp_inv_eq {W : Set ℝ} {f : ℝ → ℝ} (hW : IsClosed W)
    (hf : ContDiffOn ℝ ∞ f Wᶜ) {x : ℝ} (hx0 : x ≠ 0) (hxW : x⁻¹ ∈ Wᶜ) :
    _root_.deriv (fun y ↦ f y⁻¹) x = -(_root_.deriv f x⁻¹) / x ^ 2 := by
  have hf_diff : DifferentiableAt ℝ f x⁻¹ :=
    (hf.differentiableOn (by simp)).differentiableAt (hW.isOpen_compl.mem_nhds hxW)
  have hcomp : HasDerivAt (fun y ↦ f y⁻¹) (_root_.deriv f x⁻¹ * (-(x ^ 2)⁻¹)) x :=
    hf_diff.hasDerivAt.comp x (hasDerivAt_inv hx0)
  rw [hcomp.deriv]
  ring

/-! ### Differentiation and Moderate Decrease (`\label{modulus2}`) -/

private lemma deriv_powerSeries_zero_first {W : Set ℝ} {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity W f) :
    ContDiffOn ℝ ∞ (_root_.deriv f) Wᶜ ∧
    (∃ ε₁ > 0, ∃ a' : ℕ → ℝ, a' 1 = 0 ∧ ∀ x ∈ Ioo 0 ε₁,
      x⁻¹ ∈ Wᶜ ∧ Summable (fun n ↦ ‖a' (n + 1) * x ^ (n + 1)‖) ∧
      _root_.deriv f x⁻¹ = ∑' n, a' (n + 1) * x ^ (n + 1)) ∧
    (∃ ε₂ > 0, ∃ b' : ℕ → ℝ, b' 1 = 0 ∧ ∀ x ∈ Ioo (-ε₂) 0,
      x⁻¹ ∈ Wᶜ ∧ Summable (fun n ↦ ‖b' (n + 1) * x ^ (n + 1)‖) ∧
      _root_.deriv f x⁻¹ = ∑' n, b' (n + 1) * x ^ (n + 1)) := by
  obtain ⟨hW_closed, _, hf_smooth, ⟨ε₁, hε₁, a, ha⟩, ⟨ε₂, hε₂, b, hb⟩⟩ := hf
  have hf'_smooth : ContDiffOn ℝ ∞ (_root_.deriv f) Wᶜ :=
    hf_smooth.deriv_of_isOpen (m := ∞) hW_closed.isOpen_compl (by simp)
  refine ⟨hf'_smooth, ?_, ?_⟩
  · refine ⟨ε₁ / 2, half_pos hε₁, fun k ↦ -((k - 1 : ℕ) : ℝ) * a (k - 1), by simp, fun x hx ↦ ?_⟩
    have hx_big : x ∈ Ioo 0 ε₁ := ⟨hx.1, hx.2.trans (half_lt_self hε₁)⟩
    obtain ⟨hxW, _, _⟩ := ha x hx_big
    let x₀ : ℝ := 3 * ε₁ / 4
    have hx₀_mem : x₀ ∈ Ioo 0 ε₁ := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    have hx₀_ne : x₀ ≠ 0 := by dsimp [x₀]; linarith
    have hx₀_abs : |x₀| = x₀ := abs_of_pos hx₀_mem.1
    have hr0 : 0 < ε₁ / 2 := half_pos hε₁
    have hr : ε₁ / 2 < |x₀| := by rw [hx₀_abs]; dsimp [x₀]; linarith
    have hx_le : |x| ≤ ε₁ / 2 := by rw [abs_of_pos hx.1]; exact hx.2.le
    have hsum_d : Summable (fun n : ℕ ↦ ‖(((n : ℝ) + 1) * a (n + 1)) * x ^ n‖) :=
      summable_deriv_powerSeries hx₀_ne (ha x₀ hx₀_mem).2.1 hr0 hr hx_le
    have hsum_shift_norm : Summable (fun n : ℕ ↦ ‖(-(n : ℝ) * a n) * x ^ (n + 1)‖) := by
      refine (summable_nat_add_iff 1).mp ((hsum_d.mul_left (|x| ^ 2)).congr fun m ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
      have hp : |x| ^ (m + 1 + 1) = |x| ^ 2 * |x| ^ m := by
        rw [← pow_add]
        ring_nf
      rw [hp]
      push_cast
      ring
    refine ⟨hxW, hsum_shift_norm.congr fun n ↦ by simp, ?_⟩
    · have hderiv_sum : _root_.deriv (fun y ↦ ∑' n : ℕ, a (n + 1) * y ^ (n + 1)) x =
          ∑' n : ℕ, (((n : ℝ) + 1) * a (n + 1)) * x ^ n :=
        (hasDerivAt_powerSeries hx₀_ne (ha x₀ hx₀_mem).2.1 hr0 hr
          ⟨by linarith [hx.1], hx.2⟩).deriv
      have hev : (fun y ↦ f y⁻¹) =ᶠ[𝓝 x] (fun y ↦ ∑' n : ℕ, a (n + 1) * y ^ (n + 1)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_big] with y hy
        exact (ha y hy).2.2
      have h1 : -(_root_.deriv f x⁻¹) / x ^ 2 =
          ∑' n : ℕ, (((n : ℝ) + 1) * a (n + 1)) * x ^ n := by
        rw [← deriv_comp_inv_eq hW_closed hf_smooth hx.1.ne' hxW, hev.deriv_eq, hderiv_sum]
      have h2 : _root_.deriv f x⁻¹ =
          -x ^ 2 * ∑' n : ℕ, (((n : ℝ) + 1) * a (n + 1)) * x ^ n := by
        have := congr_arg (fun z ↦ -x ^ 2 * z) h1
        have hcancel : -x ^ 2 * (-(_root_.deriv f x⁻¹) / x ^ 2) = _root_.deriv f x⁻¹ := by
          field_simp [hx.1.ne']
        rwa [hcancel] at this
      rw [h2, ← tsum_mul_left]
      have h0 := hsum_shift_norm.of_norm.tsum_eq_zero_add
      simp only [CharP.cast_eq_zero, neg_zero, zero_mul, zero_add] at h0
      simp only [Nat.add_sub_cancel]
      rw [h0]
      refine tsum_congr fun n ↦ ?_
      push_cast
      ring
  · refine ⟨ε₂ / 2, half_pos hε₂, fun k ↦ -((k - 1 : ℕ) : ℝ) * b (k - 1), by simp, fun x hx ↦ ?_⟩
    have hx_big : x ∈ Ioo (-ε₂) 0 := ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨hxW, _, _⟩ := hb x hx_big
    let x₀ : ℝ := -(3 * ε₂ / 4)
    have hx₀_mem : x₀ ∈ Ioo (-ε₂) 0 := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    have hx₀_ne : x₀ ≠ 0 := by dsimp [x₀]; linarith
    have hx₀_abs : |x₀| = 3 * ε₂ / 4 := by
      dsimp [x₀]; rw [abs_of_neg (by linarith), neg_neg]
    have hr0 : 0 < ε₂ / 2 := half_pos hε₂
    have hr : ε₂ / 2 < |x₀| := by rw [hx₀_abs]; linarith
    have hx_le : |x| ≤ ε₂ / 2 := by rw [abs_of_neg hx.2]; linarith [hx.1]
    have hsum_d : Summable (fun n : ℕ ↦ ‖(((n : ℝ) + 1) * b (n + 1)) * x ^ n‖) :=
      summable_deriv_powerSeries hx₀_ne (hb x₀ hx₀_mem).2.1 hr0 hr hx_le
    have hsum_shift_norm : Summable (fun n : ℕ ↦ ‖(-(n : ℝ) * b n) * x ^ (n + 1)‖) := by
      refine (summable_nat_add_iff 1).mp ((hsum_d.mul_left (|x| ^ 2)).congr fun m ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
      have hp : |x| ^ (m + 1 + 1) = |x| ^ 2 * |x| ^ m := by
        rw [← pow_add]
        ring_nf
      rw [hp]
      push_cast
      ring
    refine ⟨hxW, hsum_shift_norm.congr fun n ↦ by simp, ?_⟩
    · have hderiv_sum : _root_.deriv (fun y ↦ ∑' n : ℕ, b (n + 1) * y ^ (n + 1)) x =
          ∑' n : ℕ, (((n : ℝ) + 1) * b (n + 1)) * x ^ n :=
        (hasDerivAt_powerSeries hx₀_ne (hb x₀ hx₀_mem).2.1 hr0 hr
          ⟨hx.1, by linarith [hx.2]⟩).deriv
      have hev : (fun y ↦ f y⁻¹) =ᶠ[𝓝 x] (fun y ↦ ∑' n : ℕ, b (n + 1) * y ^ (n + 1)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_big] with y hy
        exact (hb y hy).2.2
      have h1 : -(_root_.deriv f x⁻¹) / x ^ 2 =
          ∑' n : ℕ, (((n : ℝ) + 1) * b (n + 1)) * x ^ n := by
        rw [← deriv_comp_inv_eq hW_closed hf_smooth hx.2.ne hxW, hev.deriv_eq, hderiv_sum]
      have h2 : _root_.deriv f x⁻¹ =
          -x ^ 2 * ∑' n : ℕ, (((n : ℝ) + 1) * b (n + 1)) * x ^ n := by
        have := congr_arg (fun z ↦ -x ^ 2 * z) h1
        have hcancel : -x ^ 2 * (-(_root_.deriv f x⁻¹) / x ^ 2) = _root_.deriv f x⁻¹ := by
          field_simp [hx.2.ne]
        rwa [hcancel] at this
      rw [h2, ← tsum_mul_left]
      have h0 := hsum_shift_norm.of_norm.tsum_eq_zero_add
      simp only [CharP.cast_eq_zero, neg_zero, zero_mul, zero_add] at h0
      simp only [Nat.add_sub_cancel]
      rw [h0]
      refine tsum_congr fun n ↦ ?_
      push_cast
      ring

/-- Lemma `\label{modulus2}` (analyticity of the derivative): If $f$ is analytic at infinity on
$\mathbb{R} \setminus W$, then $f'$ is also analytic at infinity on $\mathbb{R} \setminus W$, with
series coefficients $-(n) a_n$ and $-(n) b_n$ (vanishing for $n = 0$). -/
theorem IsAnalyticAtInfinity.deriv {W : Set ℝ} {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity W f) : IsAnalyticAtInfinity W (_root_.deriv f) := by
  obtain ⟨hf'_smooth, ⟨ε₁, hε₁, a', _, ha'⟩, ⟨ε₂, hε₂, b', _, hb'⟩⟩ :=
    deriv_powerSeries_zero_first hf
  exact ⟨hf.1, hf.2.1, hf'_smooth, ⟨ε₁, hε₁, a', ha'⟩, ⟨ε₂, hε₂, b', hb'⟩⟩

private lemma powerSeries_sq_bound_of_first_zero {c : ℕ → ℝ} {x₀ r : ℝ}
    (hx₀ : x₀ ≠ 0) (hsum : Summable (fun n ↦ ‖c (n + 1) * x₀ ^ (n + 1)‖))
    (hc1 : c 1 = 0) (hr0 : 0 < r) (hr : r < |x₀|) :
    ∃ C > 0, ∀ x : ℝ, |x| ≤ r → |∑' n, c (n + 1) * x ^ (n + 1)| ≤ C * x ^ 2 := by
  obtain ⟨M, _, hM⟩ := exists_coeff_bound_of_summable hsum
  have hx₀_pos : 0 < |x₀| := abs_pos.mpr hx₀
  have hq0 : 0 < r / |x₀| := div_pos hr0 hx₀_pos
  have hq1 : r / |x₀| < 1 := (div_lt_one hx₀_pos).mpr hr
  let u : ℕ → ℝ := fun m ↦ M * |x₀|⁻¹ ^ 2 * (r / |x₀|) ^ m
  have hu : Summable u :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (M * |x₀|⁻¹ ^ 2))
  have husum_nonneg : 0 ≤ tsum (L := SummationFilter.unconditional ℕ) u :=
    tsum_nonneg (L := SummationFilter.unconditional ℕ) (fun m ↦ by positivity)
  refine ⟨∑' m, u m + 1, by linarith, fun x hx ↦ ?_⟩
  have hsumm_x : Summable (fun n ↦ c (n + 1) * x ^ (n + 1)) := by
    have h1 := summable_deriv_powerSeries hx₀ hsum hr0 hr hx
    refine ((h1.mul_left |x|).of_norm_bounded (fun n ↦ ?_)).of_norm
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |c (n + 1)| * |x| ^ (n + 1)),
      abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc |c (n + 1)| * |x| ^ (n + 1)
        = |x| * (1 * |c (n + 1)| * |x| ^ n) := by rw [pow_succ']; ring
      _ ≤ |x| * (((n : ℝ) + 1) * |c (n + 1)| * |x| ^ n) := by gcongr
  rw [hsumm_x.tsum_eq_zero_add]
  simp only [zero_add, hc1, zero_mul]
  have hshift : Summable (fun m ↦ ‖c (m + 2) * x ^ (m + 2)‖) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsumm_x.norm
  calc |∑' m, c (m + 2) * x ^ (m + 2)|
      ≤ ∑' m, ‖c (m + 2) * x ^ (m + 2)‖ := norm_tsum_le_tsum_norm hshift
    _ ≤ ∑' m, u m * x ^ 2 := by
        refine hshift.tsum_le_tsum (fun m ↦ ?_) (hu.mul_right (x ^ 2))
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, u]
        have hpow : |x| ^ m ≤ (r / |x₀|) ^ m * |x₀| ^ m := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hx₀_pos.ne')]
          exact pow_le_pow_left₀ (abs_nonneg x) hx m
        have hx2 : |x| ^ (m + 2) = |x| ^ m * x ^ 2 := by
          rw [pow_add, sq_abs]
        have hx₀2 : |x₀| ^ (m + 2) = |x₀| ^ m * |x₀| ^ 2 := by
          rw [pow_add]
        have hcancel : |x₀| ^ 2 * |x₀|⁻¹ ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hx₀_pos.ne', one_pow]
        calc |c (m + 2)| * |x| ^ (m + 2)
            = |c (m + 2)| * |x| ^ m * x ^ 2 := by rw [hx2, mul_assoc]
          _ ≤ |c (m + 2)| * ((r / |x₀|) ^ m * |x₀| ^ m) * x ^ 2 := by gcongr
          _ = (|c (m + 2)| * |x₀| ^ (m + 2)) * |x₀|⁻¹ ^ 2 * (r / |x₀|) ^ m * x ^ 2 := by
              rw [hx₀2]
              calc |c (m + 2)| * ((r / |x₀|) ^ m * |x₀| ^ m) * x ^ 2
                  = |c (m + 2)| * |x₀| ^ m * 1 * (r / |x₀|) ^ m * x ^ 2 := by ring
                _ = |c (m + 2)| * |x₀| ^ m * (|x₀| ^ 2 * |x₀|⁻¹ ^ 2) *
                      (r / |x₀|) ^ m * x ^ 2 := by rw [hcancel]
                _ = |c (m + 2)| * (|x₀| ^ m * |x₀| ^ 2) * |x₀|⁻¹ ^ 2 *
                      (r / |x₀|) ^ m * x ^ 2 := by ring
          _ ≤ M * |x₀|⁻¹ ^ 2 * (r / |x₀|) ^ m * x ^ 2 := by gcongr; exact hM (m + 1)
    _ = (∑' m, u m) * x ^ 2 := tsum_mul_right
    _ ≤ (∑' m, u m + 1) * x ^ 2 := by gcongr; linarith

/-- Outside a sufficiently large radius $R \ge 1$, the derivative of a function analytic at
infinity satisfies $|f'(x)| \le C / |x|^2$. -/
theorem IsAnalyticAtInfinity.deriv_moderate_outside {W : Set ℝ} {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity W f) :
    ∃ R ≥ 1, ∃ C > 0, ∀ x : ℝ, R < |x| → |_root_.deriv f x| ≤ C / |x| ^ 2 := by
  obtain ⟨_, ⟨ε₁, hε₁, a', ha'1, ha'⟩, ⟨ε₂, hε₂, b', hb'1, hb'⟩⟩ :=
    deriv_powerSeries_zero_first hf
  obtain ⟨C₁, hC₁, hbound₁⟩ := powerSeries_sq_bound_of_first_zero
    (x₀ := 3 * ε₁ / 4) (by linarith) (ha' (3 * ε₁ / 4) ⟨by linarith, by linarith⟩).2.1
    ha'1 (half_pos hε₁) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨C₂, hC₂, hbound₂⟩ := powerSeries_sq_bound_of_first_zero
    (x₀ := -(3 * ε₂ / 4)) (by linarith) (hb' (-(3 * ε₂ / 4)) ⟨by linarith, by linarith⟩).2.1
    hb'1 (half_pos hε₂)
    (by rw [abs_of_neg (by linarith), neg_neg]; linarith)
  let r₁ : ℝ := ε₁ / 2
  let r₂ : ℝ := ε₂ / 2
  have hr₁ : 0 < r₁ := half_pos hε₁
  have hr₂ : 0 < r₂ := half_pos hε₂
  refine ⟨max 1 (max r₁⁻¹ r₂⁻¹), le_max_left _ _, max C₁ C₂, lt_max_of_lt_left hC₁, fun x hx ↦ ?_⟩
  have hx1 : 1 < |x| := (le_max_left _ _).trans_lt hx
  have hx0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans hx1)
  have hxr₁ : r₁⁻¹ < |x| := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
  have hxr₂ : r₂⁻¹ < |x| := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · have hinv_mem : x⁻¹ ∈ Ioo (-ε₂) 0 := by
      refine ⟨?_, inv_lt_zero.mpr hxneg⟩
      have h1 : |x⁻¹| < r₂ := by
        rw [abs_inv]
        exact (inv_lt_comm₀ hr₂ (abs_pos.mpr hx0)).mp hxr₂
      rw [abs_of_neg (inv_lt_zero.mpr hxneg)] at h1
      dsimp [r₂] at h1
      linarith
    have hinv_le : |x⁻¹| ≤ r₂ := by
      rw [abs_inv]
      exact ((inv_lt_comm₀ hr₂ (abs_pos.mpr hx0)).mp hxr₂).le
    calc |_root_.deriv f x|
        = |_root_.deriv f (x⁻¹)⁻¹| := by rw [inv_inv]
      _ = |∑' n, b' (n + 1) * (x⁻¹) ^ (n + 1)| := by rw [(hb' x⁻¹ hinv_mem).2.2]
      _ ≤ C₂ * (x⁻¹) ^ 2 := hbound₂ x⁻¹ hinv_le
      _ = C₂ / |x| ^ 2 := by rw [inv_pow, sq_abs, div_eq_mul_inv]
      _ ≤ max C₁ C₂ / |x| ^ 2 := by gcongr; exact le_max_right _ _
  · have hxr₁' : r₁⁻¹ < x := by rwa [abs_of_pos hxpos] at hxr₁
    have hinv_mem : x⁻¹ ∈ Ioo 0 ε₁ := by
      refine ⟨inv_pos.mpr hxpos, ?_⟩
      have h1 : x⁻¹ < r₁ := (inv_lt_comm₀ hr₁ hxpos).mp hxr₁'
      dsimp [r₁] at h1
      linarith
    have hinv_le : |x⁻¹| ≤ r₁ := by
      rw [abs_of_pos (inv_pos.mpr hxpos)]
      exact ((inv_lt_comm₀ hr₁ hxpos).mp hxr₁').le
    calc |_root_.deriv f x|
        = |_root_.deriv f (x⁻¹)⁻¹| := by rw [inv_inv]
      _ = |∑' n, a' (n + 1) * (x⁻¹) ^ (n + 1)| := by rw [(ha' x⁻¹ hinv_mem).2.2]
      _ ≤ C₁ * (x⁻¹) ^ 2 := hbound₁ x⁻¹ hinv_le
      _ = C₁ / |x| ^ 2 := by rw [inv_pow, sq_abs, div_eq_mul_inv]
      _ ≤ max C₁ C₂ / |x| ^ 2 := by gcongr; exact le_max_left _ _

/-- Extend an exterior decay bound $|g(x)| \le C_0 / |x|^p$ for $|x| > R$ to $|x| > 1$ using
continuity on $W^c$ whenever $W \subseteq (-1, 1)$. -/
lemma extend_decay_to_gt_one {W : Set ℝ} {g : ℝ → ℝ} (p : ℕ)
    (hg_cont : ContinuousOn g Wᶜ) (hW : W ⊆ Ioo (-1) 1)
    {R C₀ : ℝ} (hC₀ : 0 < C₀)
    (hdecay : ∀ x : ℝ, R < |x| → |g x| ≤ C₀ / |x| ^ p) :
    ∃ C > 0, ∀ x : ℝ, 1 < |x| → |g x| ≤ C / |x| ^ p := by
  have hsub_neg : Icc (-R) (-1) ⊆ Wᶜ := fun x hx hxW ↦ by
    have := (hW hxW).1
    linarith [hx.2]
  have hsub_pos : Icc 1 R ⊆ Wᶜ := fun x hx hxW ↦ by
    have := (hW hxW).2
    linarith [hx.1]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono hsub_neg)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono hsub_pos)
  let M : ℝ := max (max M₁ M₂) 0
  let C : ℝ := max C₀ (M * R ^ p) + 1
  have hM0 : 0 ≤ M := le_max_right _ _
  have hC : 0 < C := by
    dsimp [C]
    linarith [le_max_left C₀ (M * R ^ p)]
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  by_cases hxR : R < |x|
  · exact (hdecay x hxR).trans (div_le_div_of_nonneg_right
      ((le_max_left C₀ (M * R ^ p)).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
  · push Not at hxR
    have hx_le_M : |g x| ≤ M := by
      rcases lt_or_gt_of_ne (abs_pos.mp (zero_lt_one.trans hx)) with hxneg | hxpos
      · rw [abs_of_neg hxneg] at hx hxR
        have hxmem : x ∈ Icc (-R) (-1) := ⟨by linarith, by linarith⟩
        have h1 : |g x| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ x hxmem
        exact h1.trans ((le_max_left M₁ M₂).trans (le_max_left (max M₁ M₂) 0))
      · rw [abs_of_pos hxpos] at hx hxR
        have hxmem : x ∈ Icc 1 R := ⟨hx.le, hxR⟩
        have h2 : |g x| ≤ M₂ := by simpa [Real.norm_eq_abs] using hM₂ x hxmem
        exact h2.trans ((le_max_right M₁ M₂).trans (le_max_left (max M₁ M₂) 0))
    have hxp : |x| ^ p ≤ R ^ p := pow_le_pow_left₀ (abs_nonneg x) hxR p
    have hxp_pos : 0 < |x| ^ p := pow_pos (zero_lt_one.trans hx) p
    rw [le_div_iff₀ hxp_pos]
    calc |g x| * |x| ^ p ≤ M * R ^ p := by gcongr
      _ ≤ max C₀ (M * R ^ p) := le_max_right _ _
      _ ≤ C := le_add_of_nonneg_right zero_le_one

/-- Lemma `\label{modulus2}` (moderate decrease): If $f$ is analytic at infinity on
$\mathbb{R} \setminus W$ with $W \subseteq (-1, 1)$, then $f'$ is of moderate decrease on
$\mathbb{R}$. -/
theorem IsAnalyticAtInfinity.deriv_isModerateDecrease1D {W : Set ℝ} {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity W f) (hW : W ⊆ Ioo (-1) 1) :
    IsModerateDecrease1D (_root_.deriv f) := by
  obtain ⟨_, _, C₀, hC₀, hdecay⟩ := hf.deriv_moderate_outside
  exact extend_decay_to_gt_one 2 (IsAnalyticAtInfinity.deriv hf).2.2.1.continuousOn hW hC₀ hdecay

/-- Corollary of `\label{modulus2}` when $W = \emptyset$: if $f$ is analytic at infinity on
$\mathbb{R}$, then $f'$ is of moderate decrease. -/
theorem IsAnalyticAtInfinity.deriv_isModerateDecrease1D_of_empty {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity ∅ f) : IsModerateDecrease1D (_root_.deriv f) :=
  hf.deriv_isModerateDecrease1D (empty_subset _)

end Papers.arxiv_2403_09584
