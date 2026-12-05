module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Xie, Zhiyuan Li, "Implicit Bias of
   AdamW: $\ell_\infty$ Norm Constrained Optimization", arXiv:2404.04454 (v1),
   https://arxiv.org/abs/2404.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04454.AdamWDefs
public import Papers.arxiv_2404_04454.NsdWdKKT
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2404_04454.NsdWdConvex
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Constant-LR AdamW Iterate Norm Bound, $\beta_1 > \beta_2$ Counterexample, and Synthetic Example

This module formalizes the finite-horizon coordinatewise iterate norm bound for constant
learning-rate `AdamW`, the one-dimensional counterexample showing that `AdamW` iterates can
converge outside the $\ell_\infty$-ball of radius $\lambda^{-1}$ when $\beta_1 > \beta_2$, and the
synthetic diagonal quadratic objective comparing smoothness and norm geometry between $\ell_2$ and
$\ell_\infty$ steepest descent from Xie and Li (`arXiv:2404.04454v1`), using only standard Lean
axioms.

## Main declarations

* `adamw_const_lr_unroll`, `adamLogRatioMax`, `adamw_const_lr_iterate_norm_bound_eq_beta`,
  `adamw_const_lr_iterate_norm_bound_of_le`, `adamw_const_lr_iterate_norm_bound`,
  `adamw_const_lr_norm_bound`, `iterate_norm_bound_large_lr_counterexample`: constant-LR unrolling,
  finite-horizon coordinatewise and $\ell_\infty$-norm bounds, and necessity of `lam * η ≤ 1`.
* `IsUnconstrainedInitAdamW`, `counterexampleTarget`, `counterexampleLoss`,
  `counterexample_closed_form`, `exists_lr_counterexampleTarget_gt_inv`,
  `counterexample_beta1_gt_beta2_exists`, `counterexample_numerical_check`: trajectory and non-KKT
  limit outside the $\lambda^{-1}$-ball when $\beta_1 > \beta_2$.
* `syntheticLossL2`, `syntheticLossLinf`, `convexOn_syntheticLossL2`, `convexOn_syntheticLossLinf`,
  `fderiv_syntheticLossL2_apply`, `fderiv_syntheticLossLinf_apply`, `coordGrad_syntheticLossLinf`,
  `hasLipschitzGradWrt_syntheticLossL2`, `smoothnessConst_syntheticLossL2`,
  `hasLipschitzGradWrt_syntheticLossLinf`, `smoothnessConst_syntheticLossLinf`,
  `sum_two_div_sq_lt_pi_sq_div_three`, `sum_two_div_sq_le_pi_sq_div_three`,
  `hasLipschitzGradWrt_syntheticLossLinf_pi_sq_div_three`, `synthetic_ones_norm_comparison`,
  `synthetic_suboptimality_bound_linf`, `synthetic_suboptimality_bound_l2`: synthetic diagonal
  quadratic objective, exact smoothness constants, $\zeta(2)$ bound, and $O(1/t)$ vs. $O(d/t)$ rate
  comparison.

## Source correspondence

* `sections/adamw.tex` (`\label{lem:iterate_norm_bound}`, lines 39–45) and `sections/ANSDW.tex`
  (`\label{sec:iterate_norm_bound}`, lines 144–187): Part 1.
* `sections/ANSDW.tex` (`\label{sec:counter_example}`, lines 108–143): Part 2.
* `sections/warm_up.tex` (`\label{eq:synthetic_example}`, lines 55–60) and
  `sections/experiments.tex` (`\label{sec:synthetic_exp}`, lines 75–90): Part 3.

## Formalization Notes

* `arXiv:2404.04454v1`, `sections/adamw.tex:39-44` and
  `sections/ANSDW.tex:149-185`: `ANSDW.tex:149-150` writes $+ \sum$ instead of $- \sum$ before
  applying the triangle inequality, and `adamw.tex:39-44` omits `0 ≤ η`, `lam * η ≤ 1` (noted at
  `adamw.tex:45` and used in `ANSDW.tex:152,179`), `1 - lam * η - β₁ ≠ 0`, and `0 < v 1 j`.
  `iterate_norm_bound_large_lr_counterexample` shows that the bound fails when `1 < lam * η`.
* `arXiv:2404.04454v1`, `sections/ANSDW.tex:111`: the chosen
  initial moments satisfy $|m_0| / \sqrt{v_0} = \lambda |\tilde{x}| > 1$ whenever
  $|\tilde{x}| > \lambda^{-1}$; `IsUnconstrainedInitAdamW` captures this initialization faithfully.
-/

namespace Papers.arxiv_2404_04454

public section

noncomputable section

open Set Filter Topology

/-! ### Part 1: Constant-LR AdamW Iterate Norm Bound -/

section IterateNormBound

variable {ι : Type*}

/-- Unrolling the coordinatewise `AdamW` update with constant learning rate `η` expresses `x T j`
in terms of the damped initial coordinate `(1 - lam * η) ^ T * x 0 j` and the discounted history
of scalar `Adam` ratios. -/
theorem adamw_const_lr_unroll {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam η : ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWRecurrence L β₁ β₂ lam (fun _ ↦ η) x m v) (T : ℕ) (j : ι) :
    x T j =
      (1 - lam * η) ^ T * x 0 j -
        ∑ t ∈ Finset.Icc 1 T,
          (η * (1 - lam * η) ^ (T - t)) * adamRatio (m t j) (v t j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [h.x_succ T j, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1), Nat.sub_self, pow_zero,
      mul_one]
    have hsum :
        (1 - lam * η) *
            ∑ t ∈ Finset.Icc 1 T, (η * (1 - lam * η) ^ (T - t)) * adamRatio (m t j) (v t j) =
          ∑ t ∈ Finset.Icc 1 T,
            (η * (1 - lam * η) ^ (T + 1 - t)) * adamRatio (m t j) (v t j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hsub : T + 1 - t = (T - t) + 1 := by
        have := (Finset.mem_Icc.mp ht).2
        omega
      rw [hsub, pow_succ]
      ring
    have hp : (1 - lam * η) * ((1 - lam * η) ^ T * x 0 j) = (1 - lam * η) ^ (T + 1) * x 0 j := by
      rw [pow_succ']
      ring
    linarith [hsum, hp]

private theorem lam_mul_sum_weights_eq (lam η : ℝ) (T : ℕ) :
    lam * (∑ t ∈ Finset.Icc 1 T, η * (1 - lam * η) ^ (T - t)) = 1 - (1 - lam * η) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1), Nat.sub_self, pow_zero, mul_one]
    have hshift :
        ∑ t ∈ Finset.Icc 1 T, η * (1 - lam * η) ^ (T + 1 - t) =
          (1 - lam * η) * ∑ t ∈ Finset.Icc 1 T, η * (1 - lam * η) ^ (T - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hsub : T + 1 - t = (T - t) + 1 := by
        have := (Finset.mem_Icc.mp ht).2
        omega
      rw [hsub, pow_succ]
      ring
    rw [hshift]
    calc
      lam * ((1 - lam * η) * (∑ t ∈ Finset.Icc 1 T, η * (1 - lam * η) ^ (T - t)) + η)
          = (1 - lam * η) * (lam * ∑ t ∈ Finset.Icc 1 T, η * (1 - lam * η) ^ (T - t)) +
              lam * η := by ring
      _ = (1 - lam * η) * (1 - (1 - lam * η) ^ T) + lam * η := by rw [ih]
      _ = 1 - (1 - lam * η) ^ (T + 1) := by rw [pow_succ']; ring

private theorem sub_mul_sum_Icc_pow (r b : ℝ) (N : ℕ) :
    (r - b) * (∑ k ∈ Finset.Icc 1 N, r ^ (N - k) * b ^ (k - 1)) = r ^ N - b ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.sub_self, pow_zero, one_mul,
      Nat.add_sub_cancel]
    have hshift :
        ∑ k ∈ Finset.Icc 1 N, r ^ (N + 1 - k) * b ^ (k - 1) =
          r * ∑ k ∈ Finset.Icc 1 N, r ^ (N - k) * b ^ (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : N + 1 - k = (N - k) + 1 := by
        have := (Finset.mem_Icc.mp hk).2
        omega
      rw [hsub, pow_succ]
      ring
    rw [hshift]
    calc
      (r - b) * (r * (∑ k ∈ Finset.Icc 1 N, r ^ (N - k) * b ^ (k - 1)) + b ^ N)
          = r * ((r - b) * ∑ k ∈ Finset.Icc 1 N, r ^ (N - k) * b ^ (k - 1)) +
              (r - b) * b ^ N := by ring
      _ = r * (r ^ N - b ^ N) + (r - b) * b ^ N := by rw [ih]
      _ = r ^ (N + 1) - b ^ (N + 1) := by rw [pow_succ', pow_succ']; ring

private theorem sum_Icc_pow_eq_div {r b : ℝ} (hne : r - b ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, r ^ (N - k) * b ^ (k - 1) = (r ^ N - b ^ N) / (r - b) := by
  apply eq_div_of_mul_eq hne
  rw [mul_comm]
  exact sub_mul_sum_Icc_pow r b N

/-- Maximum of `|Real.log (v t j / v 1 j)|` over `t ∈ Finset.Icc 1 T` (`0` when `T = 0`). -/
def adamLogRatioMax (v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) (T : ℕ) (j : ι) : ℝ :=
  (((Finset.Icc 1 T).sup fun t ↦ Real.toNNReal |Real.log (v t j / v 1 j)| : NNReal) : ℝ)

/-- Defining formula for `adamLogRatioMax`. -/
theorem adamLogRatioMax_def (v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) (T : ℕ) (j : ι) :
    adamLogRatioMax v T j =
      (((Finset.Icc 1 T).sup fun t ↦ Real.toNNReal |Real.log (v t j / v 1 j)| : NNReal) : ℝ) := by
  rfl

/-- Evaluation of `adamLogRatioMax` at horizon `T = 0`. -/
@[simp, grind =]
theorem adamLogRatioMax_zero (v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) (j : ι) :
    adamLogRatioMax v 0 j = 0 := by
  simp [adamLogRatioMax_def]

/-- Nonnegativity of `adamLogRatioMax`. -/
theorem adamLogRatioMax_nonneg (v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) (T : ℕ) (j : ι) :
    0 ≤ adamLogRatioMax v T j := by
  rw [adamLogRatioMax_def]
  exact NNReal.coe_nonneg _

/-- Every logarithmic second-moment ratio on `Finset.Icc 1 T` is bounded by `adamLogRatioMax`. -/
theorem abs_log_div_le_adamLogRatioMax (v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) (T : ℕ) (j : ι)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    |Real.log (v t j / v 1 j)| ≤ adamLogRatioMax v T j := by
  rw [adamLogRatioMax_def]
  have hle :=
    Finset.le_sup (f := fun s ↦ Real.toNNReal |Real.log (v s j / v 1 j)|) ht
  have hcoe :
      ((Real.toNNReal |Real.log (v t j / v 1 j)| : NNReal) : ℝ) ≤
        (((Finset.Icc 1 T).sup fun s ↦ Real.toNNReal |Real.log (v s j / v 1 j)| : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Upper-bound characterization of `adamLogRatioMax` for nonnegative bounds `C`. -/
@[simp, grind =]
theorem adamLogRatioMax_le_iff {v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {T : ℕ} {j : ι} {C : ℝ}
    (hC : 0 ≤ C) :
    adamLogRatioMax v T j ≤ C ↔
      ∀ t ∈ Finset.Icc 1 T, |Real.log (v t j / v 1 j)| ≤ C := by
  constructor
  · intro h t ht
    exact (abs_log_div_le_adamLogRatioMax v T j ht).trans h
  · intro h
    rw [adamLogRatioMax_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro t ht
    exact Real.toNNReal_le_toNNReal (h t ht)

/-- Sharp coordinatewise contraction bound for constant-step-size `AdamW` in the equal-momentum
regime `β₁ = β₂ = β`: `lam * |x T j| - 1 ≤ (1 - lam * η) ^ T * (lam * |x 0 j| - 1)`. -/
theorem adamw_const_lr_iterate_norm_bound_eq_beta {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β lam η : ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hlam : 0 < lam) (hη : 0 ≤ η) (hlamη : lam * η ≤ 1)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (h : IsAdamWRecurrence L β β lam (fun _ ↦ η) x m v) (T : ℕ) (j : ι) :
    lam * |x T j| - 1 ≤ (1 - lam * η) ^ T * (lam * |x 0 j| - 1) := by
  have hr : 0 ≤ 1 - lam * η := sub_nonneg.mpr hlamη
  have hpt := abs_adamRatio_le_one_of_eq hβ₀ hβ₁ (h.isAdamScalarSeq_coord j)
  have hsum_le :
      |∑ t ∈ Finset.Icc 1 T,
          (η * (1 - lam * η) ^ (T - t)) * adamRatio (m t j) (v t j)| ≤
        ∑ t ∈ Finset.Icc 1 T, η * (1 - lam * η) ^ (T - t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hη (pow_nonneg hr _))]
    exact mul_le_of_le_one_right (mul_nonneg hη (pow_nonneg hr _))
      (hpt t (Finset.mem_Icc.mp ht).1)
  have htri :
      |x T j| ≤
        (1 - lam * η) ^ T * |x 0 j| +
          ∑ t ∈ Finset.Icc 1 T, η * (1 - lam * η) ^ (T - t) := by
    rw [adamw_const_lr_unroll h T j]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr T)]
    exact add_le_add le_rfl hsum_le
  have hmul := mul_le_mul_of_nonneg_left htri hlam.le
  linarith [hmul, lam_mul_sum_weights_eq lam η T]

private theorem log_remainder_sum_le {β₁ β₂ lam η C : ℝ} {v : ℕ → ℝ} {T : ℕ}
    (hlam : 0 < lam) (hη : 0 < η) (hlamη : lam * η ≤ 1)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hdenom : 1 - lam * η - β₁ ≠ 0) (hC : 0 ≤ C)
    (hlog : ∀ t ∈ Finset.Icc 1 T, |Real.log (v t / v 1)| ≤ C) :
    ((β₂ - β₁) * (1 - β₁)) / (1 - β₂) *
        (∑ t ∈ Finset.Icc 2 T,
          ((η * (1 - lam * η) ^ (T - t)) * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
            ∑ i ∈ Finset.Icc 1 (T - t),
              (η * (1 - lam * η) ^ (T - (t + i))) * β₁ ^ (i - 1)) *
          Real.log (v t / v 1)) ≤
      2 * C * η * (β₂ - β₁) / ((1 - β₂) * |1 - lam * η - β₁|) := by
  set r : ℝ := 1 - lam * η
  have hr : 0 ≤ r := sub_nonneg.mpr hlamη
  have h1β₁_pos : 0 < 1 - β₁ := sub_pos.mpr (lt_of_le_of_lt hβ₁₂ hβ₂)
  have h1β₂_pos : 0 < 1 - β₂ := sub_pos.mpr hβ₂
  have hβ₂₁_nn : 0 ≤ β₂ - β₁ := sub_nonneg.mpr hβ₁₂
  have habs_pos : 0 < |r - β₁| := abs_pos.mpr hdenom
  by_cases hT2 : 2 ≤ T
  · let α : ℕ → ℝ := fun t ↦
      (η * r ^ (T - t)) * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
        ∑ i ∈ Finset.Icc 1 (T - t), (η * r ^ (T - (t + i))) * β₁ ^ (i - 1)
    have hα_bound : ∀ t ∈ Finset.Icc 2 T, |α t| ≤
        lam * η ^ 2 * r ^ (T - t) / ((1 - β₁) * |r - β₁|) +
          η * r ^ (T - t) * β₁ ^ (t - 1) / (1 - β₁) + η * β₁ ^ (T - t) / |r - β₁| := by
      intro t ht
      have hinner : ∑ i ∈ Finset.Icc 1 (T - t), (η * r ^ (T - (t + i))) * β₁ ^ (i - 1) =
          η * ((r ^ (T - t) - β₁ ^ (T - t)) / (r - β₁)) := by
        rw [← sum_Icc_pow_eq_div hdenom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hsub : T - (t + i) = (T - t) - i := by
          have := (Finset.mem_Icc.mp ht).2; have := (Finset.mem_Icc.mp hi).2; omega
        rw [hsub]; ring
      have hα_eq : α t = -(lam * η ^ 2 * r ^ (T - t)) / ((1 - β₁) * (r - β₁)) -
          η * r ^ (T - t) * β₁ ^ (t - 1) / (1 - β₁) + η * β₁ ^ (T - t) / (r - β₁) := by
        dsimp [α]; rw [hinner]
        have hr_def : r = 1 - lam * η := rfl
        field_simp [h1β₁_pos.ne', hdenom]; rw [hr_def]; ring
      rw [hα_eq]
      refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq ?_
      have h1 : |-(lam * η ^ 2 * r ^ (T - t)) / ((1 - β₁) * (r - β₁))| =
          lam * η ^ 2 * r ^ (T - t) / ((1 - β₁) * |r - β₁|) := by
        rw [neg_div, abs_neg, abs_div,
          abs_of_nonneg (mul_nonneg (mul_nonneg hlam.le (sq_nonneg η)) (pow_nonneg hr _)),
          abs_mul, abs_of_pos h1β₁_pos]
      have h2 : |η * r ^ (T - t) * β₁ ^ (t - 1) / (1 - β₁)| =
          η * r ^ (T - t) * β₁ ^ (t - 1) / (1 - β₁) :=
        abs_of_nonneg (div_nonneg
          (mul_nonneg (mul_nonneg hη.le (pow_nonneg hr _)) (pow_nonneg hβ₁ _)) h1β₁_pos.le)
      have h3 : |η * β₁ ^ (T - t) / (r - β₁)| = η * β₁ ^ (T - t) / |r - β₁| := by
        rw [abs_div, abs_of_nonneg (mul_nonneg hη.le (pow_nonneg hβ₁ _))]
      rw [h1, h2, h3]
    set M : ℕ := T - 1
    have hTM : T = M + 1 := by omega
    have hreindex : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.Icc 2 T, f t = ∑ k ∈ Finset.Icc 1 M, f (k + 1) := by
      intro f; rw [hTM]
      refine Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ _ ↦ ?_)
        (fun k hk ↦ ⟨k + 1, ?_, by omega⟩) (fun t ht ↦ ?_)
      · rw [Finset.mem_Icc] at ht ⊢; omega
      · rw [Finset.mem_Icc] at ht₁ ht₂; omega
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at ht; rw [show t - 1 + 1 = t by omega]
    have hS1 : ∑ t ∈ Finset.Icc 2 T, lam * η ^ 2 * r ^ (T - t) / ((1 - β₁) * |r - β₁|) =
        η * (1 - r ^ M) / ((1 - β₁) * |r - β₁|) := by
      rw [hreindex, ← Finset.sum_div]; congr 1
      rw [← lam_mul_sum_weights_eq lam η M, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [show T - (k + 1) = M - k by omega]; ring
    have hS2 : ∑ t ∈ Finset.Icc 2 T, η * r ^ (T - t) * β₁ ^ (t - 1) / (1 - β₁) ≤
        β₁ * η * (r ^ M + β₁ ^ M) / ((1 - β₁) * |r - β₁|) := by
      rw [hreindex, ← Finset.sum_div]
      have hnum_eq : ∑ k ∈ Finset.Icc 1 M, η * r ^ (T - (k + 1)) * β₁ ^ (k + 1 - 1) =
          β₁ * η * ((r ^ M - β₁ ^ M) / (r - β₁)) := by
        rw [← sum_Icc_pow_eq_div hdenom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkpow : β₁ ^ (k + 1 - 1) = β₁ * β₁ ^ (k - 1) := by
          rw [Nat.add_sub_cancel]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [show T - (k + 1) = M - k by omega, hkpow]; ring
      rw [hnum_eq]
      have hquot_le : (r ^ M - β₁ ^ M) / (r - β₁) ≤ (r ^ M + β₁ ^ M) / |r - β₁| := by
        refine (le_abs_self _).trans ?_; rw [abs_div]
        refine (div_le_div_of_nonneg_right (abs_sub _ _) habs_pos.le).trans_eq ?_
        rw [abs_of_nonneg (pow_nonneg hr M), abs_of_nonneg (pow_nonneg hβ₁ M)]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquot_le (mul_nonneg hβ₁ hη.le)) h1β₁_pos.le).trans_eq ?_
      field_simp [h1β₁_pos.ne', habs_pos.ne']
    have hS3 : ∑ t ∈ Finset.Icc 2 T, η * β₁ ^ (T - t) / |r - β₁| =
        η * (1 - β₁ ^ M) / ((1 - β₁) * |r - β₁|) := by
      rw [hreindex, ← Finset.sum_div]
      have hsymm : ∑ k ∈ Finset.Icc 1 M, β₁ ^ (M - k) =
          ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) ^ (M - j) * β₁ ^ (j - 1) := by
        refine Finset.sum_bij (fun k _ ↦ M + 1 - k) (fun k hk ↦ ?_)
          (fun k₁ hk₁ k₂ hk₂ _ ↦ ?_) (fun j hj ↦ ⟨M + 1 - j, ?_, ?_⟩) (fun k hk ↦ ?_)
        · rw [Finset.mem_Icc] at hk ⊢; omega
        · rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · rw [Finset.mem_Icc] at hj ⊢; omega
        · rw [Finset.mem_Icc] at hj; omega
        · rw [Finset.mem_Icc] at hk; simp [show M + 1 - k - 1 = M - k by omega]
      have hlhs : ∑ k ∈ Finset.Icc 1 M, η * β₁ ^ (T - (k + 1)) =
          η * ∑ k ∈ Finset.Icc 1 M, β₁ ^ (M - k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [show T - (k + 1) = M - k by omega]
      rw [hlhs, hsymm, sum_Icc_pow_eq_div h1β₁_pos.ne', one_pow]
      field_simp [h1β₁_pos.ne', habs_pos.ne']
    have hsum_α_log : ∑ t ∈ Finset.Icc 2 T, α t * Real.log (v t / v 1) ≤
        C * (2 * η / ((1 - β₁) * |r - β₁|)) := by
      have h1 : ∑ t ∈ Finset.Icc 2 T, α t * Real.log (v t / v 1) ≤
          C * ∑ t ∈ Finset.Icc 2 T, |α t| := by
        rw [mul_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun t ht ↦ (le_abs_self _).trans ?_
        have ht1 : t ∈ Finset.Icc 1 T := by rw [Finset.mem_Icc] at ht ⊢; omega
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hlog t ht1) (abs_nonneg _)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
      have hsplit := Finset.sum_le_sum hα_bound
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hS1, hS3] at hsplit
      have hsum_le : ∑ t ∈ Finset.Icc 2 T, |α t| ≤
          (2 * η - η * (1 - β₁) * (r ^ M + β₁ ^ M)) / ((1 - β₁) * |r - β₁|) := by
        have hcomb : η * (1 - r ^ M) / ((1 - β₁) * |r - β₁|) +
            β₁ * η * (r ^ M + β₁ ^ M) / ((1 - β₁) * |r - β₁|) +
            η * (1 - β₁ ^ M) / ((1 - β₁) * |r - β₁|) =
          (2 * η - η * (1 - β₁) * (r ^ M + β₁ ^ M)) / ((1 - β₁) * |r - β₁|) := by ring
        linarith [hsplit, hS2, hcomb]
      refine hsum_le.trans (div_le_div_of_nonneg_right ?_ (mul_pos h1β₁_pos habs_pos).le)
      linarith [mul_nonneg (mul_nonneg hη.le h1β₁_pos.le)
        (add_nonneg (pow_nonneg hr M) (pow_nonneg hβ₁ M))]
    refine (mul_le_mul_of_nonneg_left hsum_α_log
      (div_nonneg (mul_nonneg hβ₂₁_nn h1β₁_pos.le) h1β₂_pos.le)).trans_eq ?_
    field_simp [h1β₁_pos.ne', h1β₂_pos.ne', habs_pos.ne']
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) hη.le) hβ₂₁_nn)
      (mul_nonneg h1β₂_pos.le habs_pos.le)

/-- Coordinatewise finite-horizon iterate bound for constant-step-size `AdamW` with any majorant
`C ≥ 0` bounding `|Real.log (v t j / v 1 j)|` on `1 ≤ t ≤ T`. -/
theorem adamw_const_lr_iterate_norm_bound_of_le {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam η C : ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {T : ℕ} {j : ι}
    (hlam : 0 < lam) (hη : 0 ≤ η) (hlamη : lam * η ≤ 1)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hdenom : 1 - lam * η - β₁ ≠ 0) (hv₁ : 0 < v 1 j)
    (hC : 0 ≤ C) (hlog : ∀ t ∈ Finset.Icc 1 T, |Real.log (v t j / v 1 j)| ≤ C)
    (h : IsAdamWRecurrence L β₁ β₂ lam (fun _ ↦ η) x m v) :
    lam * |x T j| - 1 ≤
      (1 - lam * η) ^ T * lam * |x 0 j| +
        lam * η * (β₂ - β₁) * (2 * C + β₁ ^ T + (1 - lam * η) ^ T) /
          (2 * (1 - β₂) * |1 - lam * η - β₁|) := by
  set r : ℝ := 1 - lam * η
  have hr : 0 ≤ r := sub_nonneg.mpr hlamη
  have h1β₂_pos : 0 < 1 - β₂ := sub_pos.mpr hβ₂
  have habs_pos : 0 < |r - β₁| := abs_pos.mpr hdenom
  have hβ₂₁_nn : 0 ≤ β₂ - β₁ := sub_nonneg.mpr hβ₁₂
  have hrhs_extra_nn : 0 ≤ lam * η * (β₂ - β₁) * (2 * C + β₁ ^ T + r ^ T) /
      (2 * (1 - β₂) * |r - β₁|) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam.le hη) hβ₂₁_nn)
      (add_nonneg (add_nonneg (mul_nonneg zero_le_two hC) (pow_nonneg hβ₁ T)) (pow_nonneg hr T)))
      (mul_nonneg (mul_nonneg zero_le_two h1β₂_pos.le) habs_pos.le)
  rcases hη.eq_or_lt with rfl | hη_pos
  · have hunroll := adamw_const_lr_unroll h T j
    simp only [mul_zero, sub_zero, one_pow, zero_mul, Finset.sum_const_zero] at hunroll
    rw [hunroll, show lam * (0 : ℝ) * (β₂ - β₁) * (2 * C + β₁ ^ T + r ^ T) /
      (2 * (1 - β₂) * |r - β₁|) = 0 by ring, show r = 1 by simp [r], one_pow, one_mul, add_zero]
    linarith
  · cases T with
    | zero =>
      simp only [pow_zero, one_mul] at hrhs_extra_nn ⊢; linarith [hrhs_extra_nn]
    | succ T' =>
      set T : ℕ := T' + 1
      let w : ℕ → ℝ := fun t ↦ η * r ^ (T - t)
      set S : ℝ := ∑ t ∈ Finset.Icc 1 T, w t
      have hlamS : lam * S = 1 - r ^ T := lam_mul_sum_weights_eq lam η T
      have hr_lt_one : r < 1 := by linarith [mul_pos hlam hη_pos, show r = 1 - lam * η from rfl]
      have hlamS_pos : 0 < lam * S := by
        linarith [hlamS, pow_lt_one₀ hr hr_lt_one (show T ≠ 0 from Nat.succ_ne_zero T')]
      have hS_pos : 0 < S := pos_of_mul_pos_right hlamS_pos hlam.le
      have hlamS_le_one : lam * S ≤ 1 := by linarith [hlamS, pow_nonneg hr T]
      have hamort := abs_sum_mul_adamRatio_div_le hβ₁ hβ₁₂ hβ₂ hv₁
        (h.isAdamScalarSeq_coord j) (fun _ _ ↦ mul_nonneg hη_pos.le (pow_nonneg hr _)) hS_pos
      have hterm2 : (β₂ - β₁) / (1 - β₂) * (∑ t ∈ Finset.Icc 1 T, w t * β₁ ^ (t - 1)) ≤
          (β₂ - β₁) * η * (β₁ ^ T + r ^ T) / ((1 - β₂) * |r - β₁|) := by
        have hsum_eq : ∑ t ∈ Finset.Icc 1 T, w t * β₁ ^ (t - 1) =
            η * ((r ^ T - β₁ ^ T) / (r - β₁)) := by
          rw [← sum_Icc_pow_eq_div hdenom, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by dsimp [w]; ring
        rw [hsum_eq, show (β₂ - β₁) / (1 - β₂) * (η * ((r ^ T - β₁ ^ T) / (r - β₁))) =
          ((β₂ - β₁) / (1 - β₂) * η) * ((r ^ T - β₁ ^ T) / (r - β₁)) by ring]
        have hquot_le : (r ^ T - β₁ ^ T) / (r - β₁) ≤ (β₁ ^ T + r ^ T) / |r - β₁| := by
          refine (le_abs_self _).trans ?_; rw [abs_div]
          refine (div_le_div_of_nonneg_right (abs_sub _ _) habs_pos.le).trans_eq ?_
          rw [abs_of_nonneg (pow_nonneg hr T), abs_of_nonneg (pow_nonneg hβ₁ T), add_comm]
        refine (mul_le_mul_of_nonneg_left hquot_le
          (mul_nonneg (div_nonneg hβ₂₁_nn h1β₂_pos.le) hη_pos.le)).trans_eq ?_
        field_simp [h1β₂_pos.ne', habs_pos.ne']
      have hterm3 : ((β₂ - β₁) * (1 - β₁)) / (1 - β₂) *
          ∑ t ∈ Finset.Icc 2 T, (w t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
            ∑ i ∈ Finset.Icc 1 (T - t), w (t + i) * β₁ ^ (i - 1)) *
              Real.log (v t j / v 1 j) ≤
          2 * C * η * (β₂ - β₁) / ((1 - β₂) * |r - β₁|) :=
        log_remainder_sum_le hlam hη_pos hlamη hβ₁ hβ₁₂ hβ₂ hdenom hC hlog
      set A : ℝ := (β₂ - β₁) * η * (2 * C + β₁ ^ T + r ^ T) / ((1 - β₂) * |r - β₁|)
      have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg (mul_nonneg hβ₂₁_nn hη_pos.le)
        (add_nonneg (add_nonneg (mul_nonneg zero_le_two hC) (pow_nonneg hβ₁ T)) (pow_nonneg hr T)))
        (mul_nonneg h1β₂_pos.le habs_pos.le)
      have hrad_le : 1 + (β₂ - β₁) / (1 - β₂) * ((∑ t ∈ Finset.Icc 1 T, w t * β₁ ^ (t - 1)) / S) +
          ((β₂ - β₁) * (1 - β₁)) / ((1 - β₂) * S) *
            ∑ t ∈ Finset.Icc 2 T, (w t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
              ∑ i ∈ Finset.Icc 1 (T - t), w (t + i) * β₁ ^ (i - 1)) * Real.log (v t j / v 1 j) ≤
          1 + A / S := by
        have hA_split : (β₂ - β₁) * η * (β₁ ^ T + r ^ T) / ((1 - β₂) * |r - β₁|) +
            2 * C * η * (β₂ - β₁) / ((1 - β₂) * |r - β₁|) = A := by dsimp [A]; ring
        have hnum_le : (β₂ - β₁) / (1 - β₂) * (∑ t ∈ Finset.Icc 1 T, w t * β₁ ^ (t - 1)) +
            ((β₂ - β₁) * (1 - β₁)) / (1 - β₂) *
              ∑ t ∈ Finset.Icc 2 T, (w t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
                ∑ i ∈ Finset.Icc 1 (T - t), w (t + i) * β₁ ^ (i - 1)) *
                  Real.log (v t j / v 1 j) ≤ A := by linarith [hterm2, hterm3, hA_split]
        have hdiv := div_le_div_of_nonneg_right hnum_le hS_pos.le
        have hrew : (β₂ - β₁) / (1 - β₂) * ((∑ t ∈ Finset.Icc 1 T, w t * β₁ ^ (t - 1)) / S) +
            ((β₂ - β₁) * (1 - β₁)) / ((1 - β₂) * S) *
              ∑ t ∈ Finset.Icc 2 T, (w t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
                ∑ i ∈ Finset.Icc 1 (T - t), w (t + i) * β₁ ^ (i - 1)) * Real.log (v t j / v 1 j) =
          ((β₂ - β₁) / (1 - β₂) * (∑ t ∈ Finset.Icc 1 T, w t * β₁ ^ (t - 1)) +
            ((β₂ - β₁) * (1 - β₁)) / (1 - β₂) *
              ∑ t ∈ Finset.Icc 2 T, (w t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
                ∑ i ∈ Finset.Icc 1 (T - t), w (t + i) * β₁ ^ (i - 1)) *
                  Real.log (v t j / v 1 j)) / S := by field_simp [hS_pos.ne', h1β₂_pos.ne']
        linarith [hdiv, hrew]
      have hsqrt_le := hamort.trans (Real.sqrt_le_sqrt hrad_le)
      have hsum_abs_le : lam * |∑ t ∈ Finset.Icc 1 T, w t * adamRatio (m t j) (v t j)| ≤
          1 + lam * A / 2 := by
        have h1 : lam * |∑ t ∈ Finset.Icc 1 T, w t * adamRatio (m t j) (v t j)| ≤
            (lam * S) * Real.sqrt (1 + A / S) := by
          have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hS_pos).mp hsqrt_le) hlam.le
          linarith [hmul, show lam * (Real.sqrt (1 + A / S) * S) =
            (lam * S) * Real.sqrt (1 + A / S) by ring]
        refine h1.trans ?_
        have hrad_nn : 0 ≤ 1 + A / S := add_nonneg zero_le_one (div_nonneg hA_nn hS_pos.le)
        have hrhs_nn : 0 ≤ 1 + lam * A / 2 :=
          add_nonneg zero_le_one (div_nonneg (mul_nonneg hlam.le hA_nn) zero_le_two)
        have hsq : ((lam * S) * Real.sqrt (1 + A / S)) ^ 2 ≤ (1 + lam * A / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_nn, show (lam * S) ^ 2 * (1 + A / S) =
            (lam * S) ^ 2 + (lam * S) * (lam * A) by field_simp [hS_pos.ne']]
          have hls2 : (lam * S) ^ 2 ≤ 1 := by nlinarith [hlamS_pos, hlamS_le_one]
          have hlsa := mul_le_of_le_one_left (mul_nonneg hlam.le hA_nn) hlamS_le_one
          nlinarith [sq_nonneg (lam * A / 2)]
        exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2
      have htri : |x T j| ≤ r ^ T * |x 0 j| +
          |∑ t ∈ Finset.Icc 1 T, w t * adamRatio (m t j) (v t j)| := by
        rw [adamw_const_lr_unroll h T j]
        refine (abs_sub _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg (pow_nonneg hr T)]
      have hmul := mul_le_mul_of_nonneg_left htri hlam.le
      have hA_half : lam * A / 2 =
          lam * η * (β₂ - β₁) * (2 * C + β₁ ^ T + r ^ T) / (2 * (1 - β₂) * |r - β₁|) := by
        dsimp [A]; field_simp [h1β₂_pos.ne', habs_pos.ne']
      linarith [hmul, hsum_abs_le, hA_half,
        show lam * (r ^ T * |x 0 j|) = r ^ T * lam * |x 0 j| by ring]

/-- Coordinatewise finite-horizon iterate bound for constant-step-size `AdamW` stated directly in
terms of `C = adamLogRatioMax v T j = max_{1 ≤ t ≤ T} |Real.log (v t j / v 1 j)|`. -/
theorem adamw_const_lr_iterate_norm_bound {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam η : ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {T : ℕ} (j : ι)
    (hlam : 0 < lam) (hη : 0 ≤ η) (hlamη : lam * η ≤ 1)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hdenom : 1 - lam * η - β₁ ≠ 0) (hv₁ : 0 < v 1 j)
    (h : IsAdamWRecurrence L β₁ β₂ lam (fun _ ↦ η) x m v) :
    lam * |x T j| - 1 ≤
      (1 - lam * η) ^ T * lam * |x 0 j| +
        lam * η * (β₂ - β₁) *
            (2 * adamLogRatioMax v T j + β₁ ^ T + (1 - lam * η) ^ T) /
          (2 * (1 - β₂) * |1 - lam * η - β₁|) :=
  adamw_const_lr_iterate_norm_bound_of_le hlam hη hlamη hβ₁ hβ₁₂ hβ₂ hdenom hv₁
    (adamLogRatioMax_nonneg v T j) (fun _ ht ↦ abs_log_div_le_adamLogRatioMax v T j ht) h

/-- Global $\ell_\infty$-norm bound for constant-step-size `AdamW` when every coordinate satisfies
`0 < v 1 j` and `|Real.log (v t j / v 1 j)| ≤ C` on `1 ≤ t ≤ T`. -/
theorem adamw_const_lr_norm_bound [Fintype ι] {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam η C : ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {T : ℕ}
    (hlam : 0 < lam) (hη : 0 ≤ η) (hlamη : lam * η ≤ 1)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hdenom : 1 - lam * η - β₁ ≠ 0) (hv₁ : ∀ j : ι, 0 < v 1 j)
    (hC : 0 ≤ C) (hlog : ∀ j : ι, ∀ t ∈ Finset.Icc 1 T, |Real.log (v t j / v 1 j)| ≤ C)
    (h : IsAdamWRecurrence L β₁ β₂ lam (fun _ ↦ η) x m v) :
    lam * ‖x T‖ - 1 ≤
      (1 - lam * η) ^ T * lam * ‖x 0‖ +
        lam * η * (β₂ - β₁) * (2 * C + β₁ ^ T + (1 - lam * η) ^ T) /
          (2 * (1 - β₂) * |1 - lam * η - β₁|) := by
  set B : ℝ :=
    (1 - lam * η) ^ T * lam * ‖x 0‖ +
      lam * η * (β₂ - β₁) * (2 * C + β₁ ^ T + (1 - lam * η) ^ T) /
        (2 * (1 - β₂) * |1 - lam * η - β₁|)
  have hr : 0 ≤ 1 - lam * η := sub_nonneg.mpr hlamη
  have hB_nn : 0 ≤ (1 + B) / lam := by
    refine div_nonneg (add_nonneg zero_le_one ?_) hlam.le
    refine add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr T) hlam.le) (norm_nonneg _)) ?_
    refine div_nonneg ?_
      (mul_nonneg (mul_nonneg zero_le_two (sub_pos.mpr hβ₂).le) (abs_pos.mpr hdenom).le)
    refine mul_nonneg (mul_nonneg (mul_nonneg hlam.le hη) (sub_nonneg.mpr hβ₁₂)) ?_
    exact add_nonneg (add_nonneg (mul_nonneg zero_le_two hC) (pow_nonneg hβ₁ T)) (pow_nonneg hr T)
  have hnorm_le : ‖x T‖ ≤ (1 + B) / lam := by
    rw [norm_piLp_top_le_iff hB_nn]
    intro j
    have hj := adamw_const_lr_iterate_norm_bound_of_le hlam hη hlamη hβ₁ hβ₁₂ hβ₂ hdenom
      (hv₁ j) hC (hlog j) h
    have hx0j : |x 0 j| ≤ ‖x 0‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x 0) j
    have hmono :
        (1 - lam * η) ^ T * lam * |x 0 j| ≤ (1 - lam * η) ^ T * lam * ‖x 0‖ :=
      mul_le_mul_of_nonneg_left hx0j (mul_nonneg (pow_nonneg hr T) hlam.le)
    have hlam_xt : lam * |x T j| ≤ 1 + B := by linarith [hj, hmono]
    rwa [le_div_iff₀ hlam, mul_comm]
  linarith [(le_div_iff₀ hlam).mp hnorm_le]

/-- Concrete one-dimensional trajectory showing that the constant-step-size iterate bound fails
when `1 < lam * η`: for `L x = x 0`, `β₁ = β₂ = 1 / 2`, `lam = 1`, `η = 2`, `x₀ = 1`, and `T = 1`,
all other hypotheses hold (`0 < v 1 0`, `1 - lam * η - β₁ ≠ 0`, `C = 0`), yet
`lam * |x 1 0| - 1 > (1 - lam * η) ^ 1 * lam * |x 0 0|`. -/
theorem iterate_norm_bound_large_lr_counterexample :
    ∃ (L : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) → ℝ)
      (β₁ β₂ lam η : ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) L ∧
      ConvexOn ℝ Set.univ L ∧
      0 < lam ∧ 0 < η ∧ 1 < lam * η ∧
      0 ≤ β₁ ∧ β₁ ≤ β₂ ∧ β₂ < 1 ∧
      1 - lam * η - β₁ ≠ 0 ∧
      0 < v 1 0 ∧
      IsAdamWTraj L β₁ β₂ lam (fun _ ↦ η) x m v ∧
      (1 - lam * η) ^ (1 : ℕ) * lam * |x 0 0| +
          lam * η * (β₂ - β₁) *
              (2 * adamLogRatioMax v 1 0 + β₁ ^ (1 : ℕ) + (1 - lam * η) ^ (1 : ℕ)) /
            (2 * (1 - β₂) * |1 - lam * η - β₁|) <
        lam * |x 1 0| - 1 := by
  let e0 : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  let L : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) → ℝ := fun x ↦ e0 x
  let x₀ : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp ⊤ (fun _ ↦ (1 : ℝ))
  let traj := adamWTraj L (1 / 2) (1 / 2) 1 (fun _ ↦ 2) x₀
  let x : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := fun t ↦ (traj t).1
  let m : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := fun t ↦ (traj t).2.1
  let v : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := fun t ↦ (traj t).2.2
  have hgrad : ∀ z : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ), coordGrad L z 0 = 1 := by
    intro z
    rw [coordGrad_apply_eq_fderiv_single, show fderiv ℝ L z = e0 from e0.hasFDerivAt.fderiv]
    simp [e0]
  have htraj : IsAdamWTraj L (1 / 2) (1 / 2) 1 (fun _ ↦ 2) x m v :=
    adamWTraj_isAdamWTraj L (1 / 2) (1 / 2) 1 (fun _ ↦ 2) x₀
  have hm1 : m 1 0 = 1 / 2 := by
    have hm := htraj.recurrence.m_succ 0 0
    have hm0 : m 0 0 = 0 := by simp [m, traj]
    rw [hm0, hgrad (x 0)] at hm
    linarith
  have hv1 : v 1 0 = 1 / 2 := by
    have hv := htraj.recurrence.v_succ 0 0
    have hv0 : v 0 0 = 0 := by simp [v, traj]
    rw [hv0, hgrad (x 0)] at hv
    linarith
  have hx0 : x 0 0 = 1 := by simp [x, traj, x₀]
  have hx1 : x 1 0 = -1 - (1 / 2 : ℝ) / Real.sqrt (1 / 2) * 2 := by
    have hx := htraj.recurrence.x_succ 0 0
    rw [hx0, hm1, hv1, adamRatio_def] at hx
    linarith
  refine ⟨L, 1 / 2, 1 / 2, 1, 2, x, m, v, e0.contDiff, e0.toLinearMap.convexOn convex_univ,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hv1]; norm_num, htraj, ?_⟩
  have hpos_ratio : 0 < (1 / 2 : ℝ) / Real.sqrt (1 / 2) * 2 := by positivity
  have habs_x1 : |x 1 0| > 1 := by
    rw [abs_of_neg (by linarith [hx1, hpos_ratio])]
    linarith [hx1, hpos_ratio]
  have habs_x0 : |x 0 0| = 1 := by rw [hx0]; norm_num
  rw [habs_x0]
  have hrhs_eq :
      (1 - (1 : ℝ) * 2) ^ (1 : ℕ) * 1 * 1 +
        1 * 2 * (1 / 2 - 1 / 2) *
            (2 * adamLogRatioMax v 1 0 + (1 / 2 : ℝ) ^ (1 : ℕ) + (1 - 1 * 2) ^ (1 : ℕ)) /
          (2 * (1 - 1 / 2) * |1 - 1 * 2 - 1 / 2|) = -1 := by ring
  linarith [hrhs_eq, habs_x1]

end IterateNormBound

/-! ### Part 2: Counterexample When `β₁ > β₂` -/

section CounterexampleBeta1GtBeta2

/-- Recurrence predicate for `AdamW` with parameters `(β₁, β₂, lam)` and step-size schedule `η`
allowing arbitrary initial momentum `m 0` and any nonnegative initial second moment `0 ≤ v 0 j`
(without requiring `|m 0 j| ≤ Real.sqrt (v 0 j)`). -/
def IsUnconstrainedInitAdamW {ι : Type*} (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) : Prop :=
  (∀ j : ι, 0 ≤ v 0 j) ∧
    (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
    (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
    (∀ t : ℕ, ∀ j : ι,
      x (t + 1) j =
        (1 - lam * η (t + 1)) * x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j))

/-- Defining equivalence for `IsUnconstrainedInitAdamW`. -/
theorem isUnconstrainedInitAdamW_def {ι : Type*} (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    IsUnconstrainedInitAdamW L β₁ β₂ lam η x m v ↔
      (∀ j : ι, 0 ≤ v 0 j) ∧
        (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
        (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j =
            (1 - lam * η (t + 1)) * x t j -
              η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j)) := by
  rfl

/-- Characterization of `IsUnconstrainedInitAdamW`. -/
@[simp, grind =]
theorem isUnconstrainedInitAdamW_iff {ι : Type*} {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    IsUnconstrainedInitAdamW L β₁ β₂ lam η x m v ↔
      (∀ j : ι, 0 ≤ v 0 j) ∧
        (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
        (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j =
            (1 - lam * η (t + 1)) * x t j -
              η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j)) := by
  rfl

/-- Every `IsAdamWRecurrence` also satisfies `IsUnconstrainedInitAdamW`. -/
theorem IsAdamWRecurrence.to_isUnconstrainedInitAdamW {ι : Type*}
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} (h : IsAdamWRecurrence L β₁ β₂ lam η x m v) :
    IsUnconstrainedInitAdamW L β₁ β₂ lam η x m v := by
  rw [isUnconstrainedInitAdamW_iff]
  exact ⟨h.v0_nonneg, h.m_succ, h.v_succ, h.x_succ⟩

/-- Target fixed point `xTilde` of the one-dimensional `AdamW` counterexample for `β₁ > β₂`. -/
def counterexampleTarget (β₁ β₂ lam η : ℝ) : ℝ :=
  -(1 / lam) *
    (((1 - β₁) / (1 - lam * η - β₁)) /
      Real.sqrt ((1 - β₂) / ((1 - lam * η) ^ 2 - β₂)))

/-- Unapplied defining formula for `counterexampleTarget`. -/
theorem counterexampleTarget_def :
    counterexampleTarget = fun β₁ β₂ lam η ↦
      -(1 / lam) *
        (((1 - β₁) / (1 - lam * η - β₁)) /
          Real.sqrt ((1 - β₂) / ((1 - lam * η) ^ 2 - β₂))) := by
  rfl

/-- Applied evaluation formula for `counterexampleTarget`. -/
@[simp, grind =]
theorem counterexampleTarget_apply (β₁ β₂ lam η : ℝ) :
    counterexampleTarget β₁ β₂ lam η =
      -(1 / lam) *
        (((1 - β₁) / (1 - lam * η - β₁)) /
          Real.sqrt ((1 - β₂) / ((1 - lam * η) ^ 2 - β₂))) := by
  rfl

/-- One-dimensional quadratic loss `(1 / 2) * (x 0 - xTilde) ^ 2` on
`PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)`. -/
def counterexampleLoss (xTilde : ℝ) (x : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (x 0 - xTilde) ^ 2

/-- Unapplied defining formula for `counterexampleLoss`. -/
theorem counterexampleLoss_def (xTilde : ℝ) :
    counterexampleLoss xTilde = fun x ↦ (1 / 2 : ℝ) * (x 0 - xTilde) ^ 2 := by
  rfl

/-- Evaluation formula for `counterexampleLoss`. -/
@[simp, grind =]
theorem counterexampleLoss_apply (xTilde : ℝ) (x : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)) :
    counterexampleLoss xTilde x = (1 / 2 : ℝ) * (x 0 - xTilde) ^ 2 := by
  rfl

private def piLpProjCLM (p : ENNReal) {d : ℕ} (i : Fin d) :
    PiLp p (fun _ : Fin d ↦ ℝ) →L[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).continuous

private theorem piLpProjCLM_apply (p : ENNReal) {d : ℕ} (i : Fin d)
    (x : PiLp p (fun _ : Fin d ↦ ℝ)) :
    piLpProjCLM p i x = x i := by
  rfl

private theorem hasFDerivAt_weighted_sq (p : ENNReal) [Fact (1 ≤ p)] {d : ℕ}
    (i : Fin d) (w c : ℝ) (x : PiLp p (fun _ : Fin d ↦ ℝ)) :
    HasFDerivAt (fun z : PiLp p (fun _ : Fin d ↦ ℝ) ↦ w * (z i - c) ^ 2)
      ((2 * w * (x i - c)) • piLpProjCLM p i) x := by
  have hsub := ((piLpProjCLM p i).hasFDerivAt (x := x)).sub_const c
  have hmul := (hsub.pow 2).const_mul w
  have hclm : w • ((2 • ((piLpProjCLM p i) x - c) ^ (2 - 1)) • piLpProjCLM p i) =
      (2 * w * (x i - c)) • piLpProjCLM p i := by
    rw [smul_smul, nsmul_eq_mul, Nat.cast_ofNat, piLpProjCLM_apply]
    congr 1
    ring
  rwa [hclm] at hmul

/-- Smoothness (`ContDiff ℝ ⊤`) of `counterexampleLoss xTilde`. -/
theorem contDiff_counterexampleLoss (xTilde : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (counterexampleLoss xTilde) := by
  rw [counterexampleLoss_def]
  exact contDiff_const.mul (((piLpProjCLM ⊤ (0 : Fin 1)).contDiff.sub contDiff_const).pow 2)

/-- Convexity of `counterexampleLoss xTilde` on the entire space. -/
theorem convexOn_counterexampleLoss (xTilde : ℝ) :
    ConvexOn ℝ Set.univ (counterexampleLoss xTilde) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [counterexampleLoss_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdiff :
      a * ((1 / 2 : ℝ) * (x 0 - xTilde) ^ 2) + b * ((1 / 2 : ℝ) * (y 0 - xTilde) ^ 2) -
        (1 / 2 : ℝ) * (a * x 0 + b * y 0 - xTilde) ^ 2 =
      (1 / 2 : ℝ) * (a * b * (x 0 - y 0) ^ 2) := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  linarith [hdiff, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]

/-- Exact coordinate derivative of `counterexampleLoss xTilde`:
`coordGrad (counterexampleLoss xTilde) x 0 = x 0 - xTilde`. -/
theorem coordGrad_counterexampleLoss (xTilde : ℝ) (x : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)) :
    coordGrad (counterexampleLoss xTilde) x 0 = x 0 - xTilde := by
  rw [coordGrad_apply_eq_fderiv_single]
  have hloss : HasFDerivAt (counterexampleLoss xTilde)
      ((2 * (1 / 2 : ℝ) * (x 0 - xTilde)) • piLpProjCLM ⊤ (0 : Fin 1)) x := by
    rw [counterexampleLoss_def]
    exact hasFDerivAt_weighted_sq ⊤ (0 : Fin 1) (1 / 2 : ℝ) xTilde x
  rw [hloss.fderiv]
  simp [piLpProjCLM_apply]

private theorem counterexample_adamRatio_eq {β₁ β₂ lam η s : ℝ}
    (hlam : 0 < lam) (hβ₂₁ : β₂ < β₁) (hβ₁ : β₁ < 1) (hr₂ : β₂ < (1 - lam * η) ^ 2)
    (hs : 0 < s) :
    adamRatio (((1 - β₁) / (1 - lam * η - β₁)) * s)
      (((1 - β₂) / ((1 - lam * η) ^ 2 - β₂)) * s ^ 2) =
      -lam * counterexampleTarget β₁ β₂ lam η := by
  have hcv_pos : 0 < (1 - β₂) / ((1 - lam * η) ^ 2 - β₂) :=
    div_pos (sub_pos.mpr (lt_trans hβ₂₁ hβ₁)) (sub_pos.mpr hr₂)
  rw [adamRatio_def, Real.sqrt_mul hcv_pos.le, Real.sqrt_sq hs.le, counterexampleTarget_apply]
  have hsqrt_ne : Real.sqrt ((1 - β₂) / ((1 - lam * η) ^ 2 - β₂)) ≠ 0 :=
    (Real.sqrt_pos.mpr hcv_pos).ne'
  field_simp [hlam.ne', hsqrt_ne, hs.ne']

/-- Closed-form trajectory theorem for the `β₁ > β₂` counterexample: for any initialization
`x 0 0 > xTilde` with the matching geometric initial moments, every unconstrained-init `AdamW`
trajectory satisfies `m t 0 = ((1 - β₁) / (1 - lam * η - β₁)) * (1 - lam * η) ^ t * g₁`,
`v t 0 = ((1 - β₂) / ((1 - lam * η) ^ 2 - β₂)) * (1 - lam * η) ^ (2 * t) * g₁ ^ 2`,
`adamRatio (m t 0) (v t 0) = -lam * xTilde`, and
`x t 0 - xTilde = (1 - lam * η) ^ t * (x 0 0 - xTilde)` for all `t : ℕ`. -/
theorem counterexample_closed_form {β₁ β₂ lam η : ℝ}
    (hlam : 0 < lam) (hβ₂ : 0 ≤ β₂) (hβ₂₁ : β₂ < β₁) (hβ₁ : β₁ < 1)
    (hr₁ : β₁ < 1 - lam * η) (hr₂ : β₂ < (1 - lam * η) ^ 2)
    {x m v : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)}
    (hx₀ : counterexampleTarget β₁ β₂ lam η < x 0 0)
    (hm₀ : m 0 0 =
      ((1 - β₁) / (1 - lam * η - β₁)) * (x 0 0 - counterexampleTarget β₁ β₂ lam η))
    (hv₀ : v 0 0 =
      ((1 - β₂) / ((1 - lam * η) ^ 2 - β₂)) * (x 0 0 - counterexampleTarget β₁ β₂ lam η) ^ 2)
    (hrec : IsUnconstrainedInitAdamW (counterexampleLoss (counterexampleTarget β₁ β₂ lam η))
      β₁ β₂ lam (fun _ ↦ η) x m v) :
    let xTilde := counterexampleTarget β₁ β₂ lam η
    let g₁ := x 0 0 - xTilde
    ∀ t : ℕ,
      m t 0 = ((1 - β₁) / (1 - lam * η - β₁)) * (1 - lam * η) ^ t * g₁ ∧
      v t 0 = ((1 - β₂) / ((1 - lam * η) ^ 2 - β₂)) * (1 - lam * η) ^ (2 * t) * g₁ ^ 2 ∧
      adamRatio (m t 0) (v t 0) = -lam * xTilde ∧
      x t 0 - xTilde = (1 - lam * η) ^ t * g₁ := by
  intro xTilde g₁
  set r : ℝ := 1 - lam * η
  have hr_pos : 0 < r := lt_of_le_of_lt (le_trans hβ₂ hβ₂₁.le) hr₁
  have hg₁_pos : 0 < g₁ := sub_pos.mpr hx₀
  set cm : ℝ := (1 - β₁) / (r - β₁)
  set cv : ℝ := (1 - β₂) / (r ^ 2 - β₂)
  obtain ⟨_, hm_step, hv_step, hx_step⟩ := isUnconstrainedInitAdamW_iff.mp hrec
  intro t
  induction t with
  | zero =>
    have hm0' : m 0 0 = cm * r ^ 0 * g₁ := by rw [pow_zero, mul_one]; exact hm₀
    have hv0' : v 0 0 = cv * r ^ (2 * 0) * g₁ ^ 2 := by rw [mul_zero, pow_zero, mul_one]; exact hv₀
    refine ⟨hm0', hv0', ?_, by rw [pow_zero, one_mul]⟩
    rw [hm0', hv0', show cm * r ^ 0 * g₁ = cm * g₁ by ring,
      show cv * r ^ (2 * 0) * g₁ ^ 2 = cv * g₁ ^ 2 by ring]
    exact counterexample_adamRatio_eq hlam hβ₂₁ hβ₁ hr₂ hg₁_pos
  | succ t ih =>
    obtain ⟨hmt, hvt, _, hxt⟩ := ih
    have hgrad_t : coordGrad (counterexampleLoss xTilde) (x t) 0 = r ^ t * g₁ := by
      rw [coordGrad_counterexampleLoss, hxt]
    have hm_next : m (t + 1) 0 = cm * r ^ (t + 1) * g₁ := by
      rw [hm_step t 0, hmt, hgrad_t]
      dsimp [cm]
      field_simp [(sub_pos.mpr hr₁).ne']
      rw [pow_succ']
      ring
    have hv_next : v (t + 1) 0 = cv * r ^ (2 * (t + 1)) * g₁ ^ 2 := by
      rw [hv_step t 0, hvt, hgrad_t]
      dsimp [cv]
      rw [show (r ^ t * g₁) ^ 2 = r ^ (2 * t) * g₁ ^ 2 by rw [mul_pow, ← pow_mul, mul_comm t 2]]
      field_simp [(sub_pos.mpr hr₂).ne']
      rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]
      ring
    have hratio_next : adamRatio (m (t + 1) 0) (v (t + 1) 0) = -lam * xTilde := by
      rw [show m (t + 1) 0 = cm * (r ^ (t + 1) * g₁) by rw [hm_next]; ring,
        show v (t + 1) 0 = cv * (r ^ (t + 1) * g₁) ^ 2 by
          rw [hv_next, mul_pow, ← pow_mul, mul_comm (t + 1) 2]; ring]
      exact counterexample_adamRatio_eq hlam hβ₂₁ hβ₁ hr₂
        (mul_pos (pow_pos hr_pos (t + 1)) hg₁_pos)
    have hx_next : x (t + 1) 0 - xTilde = r ^ (t + 1) * g₁ := by
      rw [hx_step t 0, hratio_next, show x t 0 = xTilde + r ^ t * g₁ by linarith [hxt], pow_succ']
      dsimp [r]
      ring
    exact ⟨hm_next, hv_next, hratio_next, hx_next⟩

/-- Whenever `0 < lam` and `0 ≤ β₂ < β₁ < 1`, for every sufficiently small `η > 0` the fixed
point `counterexampleTarget β₁ β₂ lam η` satisfies `β₁ < 1 - lam * η`, `β₂ < (1 - lam * η) ^ 2`,
and `lam⁻¹ < |counterexampleTarget β₁ β₂ lam η|`. -/
theorem exists_lr_counterexampleTarget_gt_inv {β₁ β₂ lam : ℝ}
    (hlam : 0 < lam) (hβ₂ : 0 ≤ β₂) (hβ₂₁ : β₂ < β₁) (hβ₁ : β₁ < 1) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      β₁ < 1 - lam * η ∧
      β₂ < (1 - lam * η) ^ 2 ∧
      lam⁻¹ < |counterexampleTarget β₁ β₂ lam η| := by
  set a : ℝ := 1 - β₁
  set b : ℝ := 1 - β₂
  have ha_pos : 0 < a := sub_pos.mpr hβ₁
  have ha_lt_one : a < 1 := by linarith [lt_of_le_of_lt hβ₂ hβ₂₁, show a = 1 - β₁ from rfl]
  have hba_pos : 0 < b - a := by linarith [show b - a = β₁ - β₂ by ring]
  have ha2_lt_a : a ^ 2 < a := by nlinarith
  have hba2_pos : 0 < b - a ^ 2 := by linarith
  have hb_pos : 0 < b := by linarith
  set ε₀ : ℝ := min a (min (b / 2) (2 * a * (b - a) / (b - a ^ 2)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min ha_pos (lt_min (half_pos hb_pos)
      (div_pos (mul_pos (mul_pos zero_lt_two ha_pos) hba_pos) hba2_pos))
  refine ⟨ε₀ / lam, div_pos hε₀_pos hlam, fun η hη_pos hη_lt ↦ ?_⟩
  set ε : ℝ := lam * η
  have hε_pos : 0 < ε := mul_pos hlam hη_pos
  have hε_lt_ε₀ : ε < ε₀ := by
    have := (lt_div_iff₀ hlam).mp hη_lt
    linarith [show η * lam = ε by ring]
  have hε_lt_a : ε < a := lt_of_lt_of_le hε_lt_ε₀ (min_le_left _ _)
  have hε_lt_b2 : ε < b / 2 :=
    lt_of_lt_of_le hε_lt_ε₀ ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_frac : ε < 2 * a * (b - a) / (b - a ^ 2) :=
    lt_of_lt_of_le hε_lt_ε₀ ((min_le_right _ _).trans (min_le_right _ _))
  have hr₁ : β₁ < 1 - lam * η := by change β₁ < 1 - ε; linarith [show a = 1 - β₁ from rfl]
  have hr₂ : β₂ < (1 - lam * η) ^ 2 := by
    have hdiff : (1 - ε) ^ 2 - β₂ = b - 2 * ε + ε ^ 2 := by dsimp [b]; ring
    change β₂ < (1 - ε) ^ 2
    nlinarith [sq_nonneg ε]
  refine ⟨hr₁, hr₂, ?_⟩
  have hd₁_pos : 0 < 1 - ε - β₁ := sub_pos.mpr hr₁
  have hd₂_pos : 0 < (1 - ε) ^ 2 - β₂ := sub_pos.mpr hr₂
  have hcv_pos : 0 < (1 - β₂) / ((1 - ε) ^ 2 - β₂) := div_pos hb_pos hd₂_pos
  have hcm_pos : 0 < (1 - β₁) / (1 - ε - β₁) := div_pos ha_pos hd₁_pos
  have hsq_gt : (1 - β₂) / ((1 - ε) ^ 2 - β₂) < ((1 - β₁) / (1 - ε - β₁)) ^ 2 := by
    rw [div_pow, div_lt_div_iff₀ hd₂_pos (sq_pos_of_pos hd₁_pos)]
    have hpoly : (1 - β₁) ^ 2 * ((1 - ε) ^ 2 - β₂) - (1 - β₂) * (1 - ε - β₁) ^ 2 =
        ε * (2 * a * (b - a) - ε * (b - a ^ 2)) := by dsimp [a, b]; ring
    linarith [hpoly, mul_pos hε_pos (sub_pos.mpr ((lt_div_iff₀ hba2_pos).mp hε_lt_frac))]
  have hsqrt_lt : Real.sqrt ((1 - β₂) / ((1 - ε) ^ 2 - β₂)) < (1 - β₁) / (1 - ε - β₁) := by
    rw [← Real.sqrt_sq hcm_pos.le]
    exact Real.sqrt_lt_sqrt hcv_pos.le hsq_gt
  have hratio_gt_one := (one_lt_div (Real.sqrt_pos.mpr hcv_pos)).mpr hsqrt_lt
  rw [counterexampleTarget_apply]
  change lam⁻¹ < |-(1 / lam) *
    (((1 - β₁) / (1 - ε - β₁)) / Real.sqrt ((1 - β₂) / ((1 - ε) ^ 2 - β₂)))|
  rw [neg_mul, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hlam),
    abs_of_pos (lt_trans zero_lt_one hratio_gt_one), one_div]
  exact lt_mul_of_one_lt_right (inv_pos.mpr hlam) hratio_gt_one

/-- Complete necessity theorem for `β₁ ≤ β₂`: for any `0 < lam` and `0 ≤ β₂ < β₁ < 1`, there exist
a smooth convex loss `L` on `PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)`, a constant positive learning rate `η`
(hence non-increasing with divergent sum), an unconstrained-init `AdamW` trajectory `(x, m, v)`,
and a limit point `xInf` with `x t → xInf`, `lam⁻¹ < ‖xInf‖`, and `¬ IsNormBallKKT L lam xInf`.
-/
theorem counterexample_beta1_gt_beta2_exists {β₁ β₂ lam : ℝ}
    (hlam : 0 < lam) (hβ₂ : 0 ≤ β₂) (hβ₂₁ : β₂ < β₁) (hβ₁ : β₁ < 1) :
    ∃ (η : ℝ) (xTilde : ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ))
      (xInf : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)),
      0 < η ∧
      Antitone (fun _ : ℕ ↦ η) ∧
      Tendsto (fun T : ℕ ↦ ∑ _t ∈ Finset.Icc 1 T, η) atTop atTop ∧
      IsUnconstrainedInitAdamW (counterexampleLoss xTilde) β₁ β₂ lam (fun _ ↦ η) x m v ∧
      Tendsto x atTop (𝓝 xInf) ∧
      lam⁻¹ < ‖xInf‖ ∧
      ¬ IsNormBallKKT (counterexampleLoss xTilde) lam xInf := by
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_lr_counterexampleTarget_gt_inv hlam hβ₂ hβ₂₁ hβ₁
  let η : ℝ := η₀ / 2
  have hη_pos : 0 < η := half_pos hη₀_pos
  obtain ⟨hr₁, hr₂, hgt_inv⟩ := hη₀ η hη_pos (half_lt_self hη₀_pos)
  let xTilde : ℝ := counterexampleTarget β₁ β₂ lam η
  set r : ℝ := 1 - lam * η
  have hr_pos : 0 < r := lt_of_le_of_lt (le_trans hβ₂ hβ₂₁.le) hr₁
  have hr_lt_one : r < 1 := by
    have : 0 < lam * η := mul_pos hlam hη_pos
    linarith [show r = 1 - lam * η from rfl]
  set cm : ℝ := (1 - β₁) / (r - β₁)
  set cv : ℝ := (1 - β₂) / (r ^ 2 - β₂)
  have hcv_pos : 0 < cv := div_pos (sub_pos.mpr (lt_trans hβ₂₁ hβ₁)) (sub_pos.mpr hr₂)
  let x : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := fun t ↦ WithLp.toLp ⊤ (fun _ ↦ xTilde + r ^ t)
  let m : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := fun t ↦ WithLp.toLp ⊤ (fun _ ↦ cm * r ^ t)
  let v : ℕ → PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := fun t ↦ WithLp.toLp ⊤ (fun _ ↦ cv * r ^ (2 * t))
  let xInf : PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp ⊤ (fun _ ↦ xTilde)
  have hrec :
      IsUnconstrainedInitAdamW (counterexampleLoss xTilde) β₁ β₂ lam (fun _ ↦ η) x m v := by
    rw [isUnconstrainedInitAdamW_iff]
    refine ⟨fun j ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      change 0 ≤ cv * r ^ 0; positivity
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      have hgrad : coordGrad (counterexampleLoss xTilde) (x t) 0 = r ^ t := by
        rw [coordGrad_counterexampleLoss]; change (xTilde + r ^ t) - xTilde = r ^ t; ring
      rw [hgrad]
      change cm * r ^ (t + 1) = β₁ * (cm * r ^ t) + (1 - β₁) * r ^ t
      dsimp [cm]; field_simp [(sub_pos.mpr hr₁).ne']; rw [pow_succ']; ring
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      have hgrad : coordGrad (counterexampleLoss xTilde) (x t) 0 = r ^ t := by
        rw [coordGrad_counterexampleLoss]; change (xTilde + r ^ t) - xTilde = r ^ t; ring
      rw [hgrad]
      change cv * r ^ (2 * (t + 1)) = β₂ * (cv * r ^ (2 * t)) + (1 - β₂) * (r ^ t) ^ 2
      dsimp [cv]; rw [show (r ^ t) ^ 2 = r ^ (2 * t) by rw [← pow_mul, mul_comm t 2]]
      field_simp [(sub_pos.mpr hr₂).ne']; rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]; ring
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      have hratio : adamRatio (cm * r ^ (t + 1)) (cv * r ^ (2 * (t + 1))) = -lam * xTilde := by
        rw [show r ^ (2 * (t + 1)) = (r ^ (t + 1)) ^ 2 by rw [mul_comm 2 (t + 1), pow_mul]]
        exact counterexample_adamRatio_eq hlam hβ₂₁ hβ₁ hr₂ (pow_pos hr_pos (t + 1))
      change xTilde + r ^ (t + 1) =
        (1 - lam * η) * (xTilde + r ^ t) -
          η * adamRatio (cm * r ^ (t + 1)) (cv * r ^ (2 * (t + 1)))
      rw [hratio, pow_succ']; dsimp [r]; ring
  have htend_sum : Tendsto (fun T : ℕ ↦ ∑ _t ∈ Finset.Icc 1 T, η) atTop atTop := by
    rw [show (fun T : ℕ ↦ ∑ _t ∈ Finset.Icc 1 T, η) = fun T : ℕ ↦ (T : ℝ) * η by ext T; simp]
    exact Tendsto.atTop_mul_const hη_pos tendsto_natCast_atTop_atTop
  have htend_x : Tendsto x atTop (𝓝 xInf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hr_tend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one
    rw [Metric.tendsto_atTop] at hr_tend
    obtain ⟨N, hN⟩ := hr_tend ε hε
    refine ⟨N, fun t ht ↦ ?_⟩
    have hdist : dist (x t) xInf = r ^ t := by
      rw [dist_eq_norm, PiLp.norm_eq_ciSup]
      have hcoord : ∀ j : Fin 1, ‖(x t - xInf) j‖ = r ^ t := fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        change ‖(xTilde + r ^ t) - xTilde‖ = r ^ t
        rw [add_sub_cancel_left, Real.norm_of_nonneg (pow_nonneg hr_pos.le t)]
      simp only [hcoord, ciSup_const]
    rw [hdist]
    have hNt := hN t ht
    rwa [dist_zero_right, Real.norm_of_nonneg (pow_nonneg hr_pos.le t)] at hNt
  have hnorm_xInf : ‖xInf‖ = |xTilde| := by
    rw [PiLp.norm_eq_ciSup]
    have hcoord : ∀ j : Fin 1, ‖xInf j‖ = |xTilde| := fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim j 0; exact Real.norm_eq_abs xTilde
    simp only [hcoord, ciSup_const]
  have hgt_norm : lam⁻¹ < ‖xInf‖ := by rwa [hnorm_xInf]
  have hnot_kkt : ¬ IsNormBallKKT (counterexampleLoss xTilde) lam xInf := by
    intro hkkt
    obtain ⟨_, _, hle, _, _⟩ := isNormBallKKT_def _ _ _ |>.mp hkkt
    linarith
  exact ⟨η, xTilde, x, m, v, xInf, hη_pos, antitone_const, htend_sum, hrec, htend_x, hgt_norm,
    hnot_kkt⟩

/-- Concrete numerical verification of the `β₁ > β₂` counterexample at `β₁ = 99 / 100`,
`β₂ = 9 / 10`, `lam = 1 / 10`, and `η = 1 / 100`: the fixed point satisfies
`10.999 < |counterexampleTarget (99 / 100) (9 / 10) (1 / 10) (1 / 100)| < 11`, exceeding the
$\ell_\infty$-ball radius `lam⁻¹ = 10`. -/
theorem counterexample_numerical_check :
    (1 / (1 / 10 : ℝ)) <
        |counterexampleTarget (99 / 100) (9 / 10) (1 / 10) (1 / 100)| ∧
      (10999 / 1000 : ℝ) <
        |counterexampleTarget (99 / 100) (9 / 10) (1 / 10) (1 / 100)| ∧
      |counterexampleTarget (99 / 100) (9 / 10) (1 / 10) (1 / 100)| < 11 := by
  have hval :
      |counterexampleTarget (99 / 100) (9 / 10) (1 / 10) (1 / 100)| =
        (100 / 9 : ℝ) / Real.sqrt (100000 / 98001) := by
    rw [counterexampleTarget_apply]
    have h1 : (1 - (99 / 100 : ℝ)) / (1 - (1 / 10) * (1 / 100) - 99 / 100) = 10 / 9 := by norm_num
    have h2 : (1 - (9 / 10 : ℝ)) / ((1 - (1 / 10) * (1 / 100)) ^ 2 - 9 / 10) =
        100000 / 98001 := by norm_num
    have h3 : -(1 / (1 / 10 : ℝ)) = -10 := by norm_num
    rw [h1, h2, h3, neg_mul, abs_neg]
    have hpos : 0 < (10 : ℝ) * ((10 / 9) / Real.sqrt (100000 / 98001)) := by positivity
    rw [abs_of_pos hpos]
    ring
  rw [hval]
  have hs_pos : 0 < Real.sqrt (100000 / 98001 : ℝ) := by positivity
  have hlow : (10999 / 1000 : ℝ) < (100 / 9 : ℝ) / Real.sqrt (100000 / 98001) := by
    rw [lt_div_iff₀ hs_pos]
    have hsq :
        ((10999 / 1000 : ℝ) * Real.sqrt (100000 / 98001)) ^ 2 < (100 / 9 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 100000 / 98001)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hhigh : (100 / 9 : ℝ) / Real.sqrt (100000 / 98001) < 11 := by
    rw [div_lt_iff₀ hs_pos]
    have hsq : (100 / 9 : ℝ) ^ 2 < ((11 : ℝ) * Real.sqrt (100000 / 98001)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 100000 / 98001)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  exact ⟨by linarith, hlow, hhigh⟩

end CounterexampleBeta1GtBeta2

/-! ### Part 3: Synthetic Diagonal Quadratic Example -/

section SyntheticQuadraticExample

/-- Synthetic diagonal quadratic objective `∑ i : Fin d, (x i - xStar i) ^ 2 / (i + 1) ^ 2` on
`EuclideanSpace ℝ (Fin d)` ($\ell_2$ norm). -/
def syntheticLossL2 {d : ℕ} (xStar : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (x i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2

/-- Unapplied defining formula for `syntheticLossL2`. -/
theorem syntheticLossL2_def {d : ℕ} (xStar : Fin d → ℝ) :
    syntheticLossL2 xStar = fun x ↦
      ∑ i : Fin d, (x i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2 := by
  rfl

/-- Evaluation formula for `syntheticLossL2`. -/
@[simp, grind =]
theorem syntheticLossL2_apply {d : ℕ} (xStar : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    syntheticLossL2 xStar x =
      ∑ i : Fin d, (x i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2 := by
  rfl

/-- Synthetic diagonal quadratic objective `∑ i : Fin d, (x i - xStar i) ^ 2 / (i + 1) ^ 2` on
`PiLp ⊤ (fun _ : Fin d ↦ ℝ)` ($\ell_\infty$ norm). -/
def syntheticLossLinf {d : ℕ} (xStar : Fin d → ℝ) (x : PiLp ⊤ (fun _ : Fin d ↦ ℝ)) : ℝ :=
  ∑ i : Fin d, (x i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2

/-- Unapplied defining formula for `syntheticLossLinf`. -/
theorem syntheticLossLinf_def {d : ℕ} (xStar : Fin d → ℝ) :
    syntheticLossLinf xStar = fun x ↦
      ∑ i : Fin d, (x i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2 := by
  rfl

/-- Evaluation formula for `syntheticLossLinf`. -/
@[simp, grind =]
theorem syntheticLossLinf_apply {d : ℕ} (xStar : Fin d → ℝ) (x : PiLp ⊤ (fun _ : Fin d ↦ ℝ)) :
    syntheticLossLinf xStar x =
      ∑ i : Fin d, (x i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2 := by
  rfl

private theorem convexOn_piLp_synthetic (p : ENNReal) {d : ℕ} (xStar : Fin d → ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦
        ∑ i : Fin d, (x i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hd_pos : 0 < ((i.1 : ℝ) + 1) ^ 2 := by positivity
  have hdiff :
      a * (x i - xStar i) ^ 2 + b * (y i - xStar i) ^ 2 -
        (a * x i + b * y i - xStar i) ^ 2 = a * b * (x i - y i) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  have hnum : (a * x i + b * y i - xStar i) ^ 2 ≤
      a * (x i - xStar i) ^ 2 + b * (y i - xStar i) ^ 2 := by
    linarith [hdiff, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
  exact (div_le_div_of_nonneg_right hnum hd_pos.le).trans_eq (by ring)

/-- Convexity of `syntheticLossL2 xStar` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_syntheticLossL2 {d : ℕ} (xStar : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (syntheticLossL2 xStar) := by
  rw [syntheticLossL2_def]
  exact convexOn_piLp_synthetic 2 xStar

/-- Convexity of `syntheticLossLinf xStar` on `PiLp ⊤ (fun _ : Fin d ↦ ℝ)`. -/
theorem convexOn_syntheticLossLinf {d : ℕ} (xStar : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (syntheticLossLinf xStar) := by
  rw [syntheticLossLinf_def]
  exact convexOn_piLp_synthetic ⊤ xStar

private theorem hasFDerivAt_piLp_synthetic (p : ENNReal) [Fact (1 ≤ p)] {d : ℕ}
    (xStar : Fin d → ℝ) (x : PiLp p (fun _ : Fin d ↦ ℝ)) :
    HasFDerivAt
      (fun z : PiLp p (fun _ : Fin d ↦ ℝ) ↦
        ∑ i : Fin d, (z i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2)
      (∑ i : Fin d,
        ((2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i)) • piLpProjCLM p i) x := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt
        (fun z : PiLp p (fun _ : Fin d ↦ ℝ) ↦ (z i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2)
        (((2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i)) • piLpProjCLM p i) x := by
    intro i _
    have hw := hasFDerivAt_weighted_sq p i ((((i.1 : ℝ) + 1) ^ 2)⁻¹) (xStar i) x
    have hfn : (fun z : PiLp p (fun _ : Fin d ↦ ℝ) ↦
        (((i.1 : ℝ) + 1) ^ 2)⁻¹ * (z i - xStar i) ^ 2) =
        fun z ↦ (z i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2 := by
      ext z; ring
    have hclm : 2 * (((i.1 : ℝ) + 1) ^ 2)⁻¹ * (x i - xStar i) =
        (2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i) := by ring
    rwa [hfn, hclm] at hw
  simpa [Finset.sum_fn] using HasFDerivAt.sum hterm

/-- Explicit Fréchet derivative formula for `syntheticLossL2 xStar` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem fderiv_syntheticLossL2_apply {d : ℕ} (xStar : Fin d → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (syntheticLossL2 xStar) x v =
      ∑ i : Fin d, (2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i) * v i := by
  have hf : fderiv ℝ (syntheticLossL2 xStar) x =
      ∑ i : Fin d, ((2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i)) • piLpProjCLM 2 i := by
    rw [syntheticLossL2_def]
    exact (hasFDerivAt_piLp_synthetic 2 xStar x).fderiv
  rw [hf, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, piLpProjCLM_apply]

/-- Explicit Fréchet derivative formula for `syntheticLossLinf xStar` on
`PiLp ⊤ (fun _ : Fin d ↦ ℝ)`. -/
theorem fderiv_syntheticLossLinf_apply {d : ℕ} (xStar : Fin d → ℝ)
    (x v : PiLp ⊤ (fun _ : Fin d ↦ ℝ)) :
    fderiv ℝ (syntheticLossLinf xStar) x v =
      ∑ i : Fin d, (2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i) * v i := by
  have hf : fderiv ℝ (syntheticLossLinf xStar) x =
      ∑ i : Fin d, ((2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i)) • piLpProjCLM ⊤ i := by
    rw [syntheticLossLinf_def]
    exact (hasFDerivAt_piLp_synthetic ⊤ xStar x).fderiv
  rw [hf, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, piLpProjCLM_apply]

/-- Coordinatewise gradient formula for `syntheticLossLinf xStar`. -/
theorem coordGrad_syntheticLossLinf {d : ℕ} (xStar : Fin d → ℝ)
    (x : PiLp ⊤ (fun _ : Fin d ↦ ℝ)) (i : Fin d) :
    coordGrad (syntheticLossLinf xStar) x i =
      (2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i) := by
  rw [coordGrad_apply_eq_fderiv_single, fderiv_syntheticLossLinf_apply]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans ?_
  · simp [hji]
  · simp

/-- `syntheticLossL2 xStar` has `2`-Lipschitz gradient with respect to the $\ell_2$ norm for every
dimension `d`. -/
theorem hasLipschitzGradWrt_syntheticLossL2 {d : ℕ} (xStar : Fin d → ℝ) :
    HasLipschitzGradWrt 2 (syntheticLossL2 xStar) := by
  rw [hasLipschitzGradWrt_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [syntheticLossL2_def]
    exact (hasFDerivAt_piLp_synthetic 2 xStar x).differentiableAt
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, fderiv_syntheticLossL2_apply,
      fderiv_syntheticLossL2_apply, ← Finset.sum_sub_distrib]
    have hdiff :
        (∑ i : Fin d, ((2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i) * v i -
          (2 / ((i.1 : ℝ) + 1) ^ 2) * (y i - xStar i) * v i)) =
          ∑ i : Fin d, (2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - y i) * v i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    have hsq : (∑ i : Fin d, |x i - y i| * |v i|) ^ 2 ≤ (‖x - y‖ * ‖v‖) ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ |x i - y i|) (fun i ↦ |v i|)).trans_eq ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    have hcs := (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    have h1 : |∑ i : Fin d, (2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - y i) * v i| ≤
        2 * ∑ i : Fin d, |x i - y i| * |v i| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hpos : 0 ≤ 2 / ((i.1 : ℝ) + 1) ^ 2 := by positivity
      rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hpos]
      have hge1 : (1 : ℝ) ≤ ((i.1 : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)]
        nlinarith
      exact mul_le_mul_of_nonneg_right (div_le_self zero_le_two hge1)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith [h1, mul_le_mul_of_nonneg_left hcs zero_le_two]

/-- For every nonzero dimension `1 ≤ d`, the exact $\ell_2$ smoothness constant of
`syntheticLossL2 xStar` equals `2`. -/
theorem smoothnessConst_syntheticLossL2 {d : ℕ} (hd : 1 ≤ d) (xStar : Fin d → ℝ) :
    smoothnessConst (syntheticLossL2 xStar) = 2 := by
  have hle := smoothnessConst_le zero_lt_two (hasLipschitzGradWrt_syntheticLossL2 xStar)
  have hne : {H : ℝ | 0 < H ∧ HasLipschitzGradWrt H (syntheticLossL2 xStar)}.Nonempty :=
    ⟨2, zero_lt_two, hasLipschitzGradWrt_syntheticLossL2 xStar⟩
  refine le_antisymm hle (le_smoothnessConst_of_forall hne fun H _ hH ↦ ?_)
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine (Finset.sum_eq_single i0 (fun j _ hj ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ i0)).elim)).trans ?_
      · simp [e0, hj]
      · simp [e0]
    nlinarith [norm_nonneg e0]
  have heval :
      (fderiv ℝ (syntheticLossL2 xStar) e0 - fderiv ℝ (syntheticLossL2 xStar) 0) e0 = 2 := by
    rw [FunLike.coe_sub, Pi.sub_apply, fderiv_syntheticLossL2_apply,
      fderiv_syntheticLossL2_apply, ← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single i0 (fun j _ hj ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ i0)).elim)).trans ?_
    · have hj0 : e0 j = 0 := by simp [e0, hj]
      simp [hj0]
    · have hi0 : e0 i0 = 1 := by simp [e0]
      have hi0_val : (i0.1 : ℝ) = 0 := by simp [i0]
      rw [hi0, PiLp.zero_apply, hi0_val]
      ring
  have hop := (fderiv ℝ (syntheticLossL2 xStar) e0 -
    fderiv ℝ (syntheticLossL2 xStar) 0).le_opNorm e0
  have hlip := hH.norm_fderiv_sub_le e0 0
  rw [heval, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num, he0_norm, mul_one] at hop
  rw [sub_zero, he0_norm, mul_one] at hlip
  exact hop.trans hlip

/-- `syntheticLossLinf xStar` has `(∑ i : Fin d, 2 / (i + 1) ^ 2)`-Lipschitz gradient with respect
to the $\ell_\infty$ norm for every dimension `d`. -/
theorem hasLipschitzGradWrt_syntheticLossLinf {d : ℕ} (xStar : Fin d → ℝ) :
    HasLipschitzGradWrt (∑ i : Fin d, (2 : ℝ) / ((i.1 : ℝ) + 1) ^ 2)
      (syntheticLossLinf xStar) := by
  set H_d : ℝ := ∑ i : Fin d, (2 : ℝ) / ((i.1 : ℝ) + 1) ^ 2
  have hHd_nn : 0 ≤ H_d := Finset.sum_nonneg fun i _ ↦ by positivity
  rw [hasLipschitzGradWrt_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [syntheticLossLinf_def]
    exact (hasFDerivAt_piLp_synthetic ⊤ xStar x).differentiableAt
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hHd_nn (norm_nonneg _)) fun v ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, fderiv_syntheticLossLinf_apply,
      fderiv_syntheticLossLinf_apply, ← Finset.sum_sub_distrib]
    have hdiff :
        (∑ i : Fin d, ((2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - xStar i) * v i -
          (2 / ((i.1 : ℝ) + 1) ^ 2) * (y i - xStar i) * v i)) =
          ∑ i : Fin d, (2 / ((i.1 : ℝ) + 1) ^ 2) * (x i - y i) * v i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff, show H_d * ‖x - y‖ * ‖v‖ =
      ∑ i : Fin d, (2 / ((i.1 : ℝ) + 1) ^ 2) * (‖x - y‖ * ‖v‖) by rw [← Finset.sum_mul, mul_assoc]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hpos : 0 ≤ 2 / ((i.1 : ℝ) + 1) ^ 2 := by positivity
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hpos]
    have hxy : |x i - y i| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
    have hv : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    exact mul_le_mul_of_nonneg_left (mul_le_mul hxy hv (abs_nonneg _) (norm_nonneg _)) hpos

/-- Exact $\ell_\infty$ smoothness constant of `syntheticLossLinf xStar`: for every `d : ℕ`
(and in particular for `1 ≤ d`), `smoothnessConst (syntheticLossLinf xStar)` equals the trace
`∑ i : Fin d, 2 / (i + 1) ^ 2` of its diagonal Hessian. -/
theorem smoothnessConst_syntheticLossLinf {d : ℕ} (xStar : Fin d → ℝ) :
    smoothnessConst (syntheticLossLinf xStar) =
      ∑ i : Fin d, (2 : ℝ) / ((i.1 : ℝ) + 1) ^ 2 := by
  cases d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (smoothnessConst_nonneg _)
    rw [zero_add]
    exact smoothnessConst_le hε
      ((hasLipschitzGradWrt_syntheticLossLinf xStar).mono (by simp [hε.le]))
  | succ d' =>
    set H_d : ℝ := ∑ i : Fin (d' + 1), (2 : ℝ) / ((i.1 : ℝ) + 1) ^ 2
    have hHd_pos : 0 < H_d :=
      Finset.sum_pos' (fun i _ ↦ by positivity) ⟨⟨0, by omega⟩, Finset.mem_univ _, by norm_num⟩
    have hle := smoothnessConst_le hHd_pos (hasLipschitzGradWrt_syntheticLossLinf xStar)
    have hne : {H : ℝ | 0 < H ∧ HasLipschitzGradWrt H (syntheticLossLinf xStar)}.Nonempty :=
      ⟨H_d, hHd_pos, hasLipschitzGradWrt_syntheticLossLinf xStar⟩
    refine le_antisymm hle (le_smoothnessConst_of_forall hne fun H _ hH ↦ ?_)
    let ones : PiLp ⊤ (fun _ : Fin (d' + 1) ↦ ℝ) := WithLp.toLp ⊤ (fun _ ↦ (1 : ℝ))
    have hones_norm : ‖ones‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      have hcoord : ∀ i : Fin (d' + 1), ‖ones i‖ = 1 := fun _ ↦ by simp [ones]
      simp only [hcoord, ciSup_const]
    have heval : (fderiv ℝ (syntheticLossLinf xStar) ones -
        fderiv ℝ (syntheticLossLinf xStar) 0) ones = H_d := by
      rw [FunLike.coe_sub, Pi.sub_apply, fderiv_syntheticLossLinf_apply,
        fderiv_syntheticLossLinf_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (2 / ((i.1 : ℝ) + 1) ^ 2) * (1 - xStar i) * 1 -
        (2 / ((i.1 : ℝ) + 1) ^ 2) * (0 - xStar i) * 1 = 2 / ((i.1 : ℝ) + 1) ^ 2
      ring
    have hop := (fderiv ℝ (syntheticLossLinf xStar) ones -
      fderiv ℝ (syntheticLossLinf xStar) 0).le_opNorm ones
    have hlip := hH.norm_fderiv_sub_le ones 0
    rw [heval, Real.norm_eq_abs, abs_of_pos hHd_pos, hones_norm, mul_one] at hop
    rw [sub_zero, hones_norm, mul_one] at hlip
    exact hop.trans hlip

/-- Strict dimension-free upper bound `∑ i : Fin d, 2 / (i + 1) ^ 2 < π ^ 2 / 3` deduced from
Euler's identity `∑' n : ℕ, 1 / n ^ 2 = π ^ 2 / 6`. -/
theorem sum_two_div_sq_lt_pi_sq_div_three (d : ℕ) :
    (∑ i : Fin d, (2 : ℝ) / ((i.1 : ℝ) + 1) ^ 2) < Real.pi ^ 2 / 3 := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by dsimp [f]; positivity
  have hsum_le : ∑ n ∈ Finset.range (d + 2), f n ≤ Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum (Finset.range (d + 2)) (fun n _ ↦ hf_nn n)
  have hexpand :
      ∑ n ∈ Finset.range (d + 2), f n =
        (∑ i : Fin d, (1 : ℝ) / ((i.1 : ℝ) + 1) ^ 2) + f (d + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hf0 : f 0 = 0 := by simp [f]
    have hfin :
        ∑ k ∈ Finset.range d, f (k + 1) = ∑ i : Fin d, (1 : ℝ) / ((i.1 : ℝ) + 1) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [f]
    rw [hf0, add_zero, hfin]
  have hnext_pos : 0 < f (d + 1) := by dsimp [f]; positivity
  have htwo_eq :
      (∑ i : Fin d, (2 : ℝ) / ((i.1 : ℝ) + 1) ^ 2) =
        2 * ∑ i : Fin d, (1 : ℝ) / ((i.1 : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hsum_le, hexpand, hnext_pos, htwo_eq]

/-- Dimension-free upper bound `∑ i : Fin d, 2 / (i + 1) ^ 2 ≤ π ^ 2 / 3`. -/
theorem sum_two_div_sq_le_pi_sq_div_three (d : ℕ) :
    (∑ i : Fin d, (2 : ℝ) / ((i.1 : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 3 :=
  (sum_two_div_sq_lt_pi_sq_div_three d).le

/-- Uniform `(π ^ 2 / 3)`-Lipschitz gradient bound for `syntheticLossLinf xStar` in every
dimension `d : ℕ`. -/
theorem hasLipschitzGradWrt_syntheticLossLinf_pi_sq_div_three {d : ℕ} (xStar : Fin d → ℝ) :
    HasLipschitzGradWrt (Real.pi ^ 2 / 3) (syntheticLossLinf xStar) :=
  (hasLipschitzGradWrt_syntheticLossLinf xStar).mono (sum_two_div_sq_le_pi_sq_div_three d)

/-- Norm-ratio witness for the all-ones minimizer `xStar = fun _ : Fin d ↦ 1` (`1 ≤ d`): its
$\ell_\infty$ norm is `1`, whereas its $\ell_2$ norm is `Real.sqrt d`. -/
theorem synthetic_ones_norm_comparison {d : ℕ} (hd : 1 ≤ d) :
    let xStar : Fin d → ℝ := fun _ ↦ 1
    ‖(WithLp.toLp ⊤ xStar : PiLp ⊤ (fun _ : Fin d ↦ ℝ))‖ = 1 ∧
      ‖(WithLp.toLp 2 xStar : EuclideanSpace ℝ (Fin d))‖ = Real.sqrt (d : ℝ) := by
  intro xStar
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, ?_⟩
  · rw [PiLp.norm_eq_ciSup]
    have hcoord : ∀ i : Fin d, ‖(WithLp.toLp ⊤ xStar : PiLp ⊤ (fun _ : Fin d ↦ ℝ)) i‖ = 1 :=
      fun _ ↦ by simp [xStar]
    simp only [hcoord, ciSup_const]
  · rw [EuclideanSpace.norm_eq]
    congr 1
    simp [xStar]

/-- Dimension-free `O(1 / t)` suboptimality bound `(8 * π ^ 2 / 3) / (t + 2)` for $\ell_\infty$
normalized steepest descent with weight decay (`lam = 1`, `x 0 = 0`) on `syntheticLossLinf` when
`‖xStar‖_∞ ≤ 1`. -/
theorem synthetic_suboptimality_bound_linf {d : ℕ} {xStar : Fin d → ℝ}
    (hxStar : ‖(WithLp.toLp ⊤ xStar : PiLp ⊤ (fun _ : Fin d ↦ ℝ))‖ ≤ 1)
    {x Δ : ℕ → PiLp ⊤ (fun _ : Fin d ↦ ℝ)} (hx0 : x 0 = 0)
    (hseq : IsNsdWdSeq (syntheticLossLinf xStar) 1 (fun t : ℕ ↦ 2 / (1 * ((t : ℝ) + 1))) x Δ)
    (t : ℕ) (ht : 1 ≤ t) :
    syntheticLossLinf xStar (x t) ≤ (8 * Real.pi ^ 2 / 3) / ((t : ℝ) + 2) := by
  let xStarLp : PiLp ⊤ (fun _ : Fin d ↦ ℝ) := WithLp.toLp ⊤ xStar
  have hxStar' : ‖xStarLp‖ ≤ (1 : ℝ)⁻¹ := by simpa [xStarLp] using hxStar
  have hval0 : syntheticLossLinf xStar xStarLp = 0 := by
    rw [syntheticLossLinf_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (xStar i - xStar i) ^ 2 / ((i.1 : ℝ) + 1) ^ 2 = 0
    simp
  have hsub := nsdWd_suboptimality_le_div zero_lt_one (by positivity : 0 ≤ Real.pi ^ 2 / 3)
    (convexOn_syntheticLossLinf xStar)
    (hasLipschitzGradWrt_syntheticLossLinf_pi_sq_div_three xStar) hxStar' hseq t ht
  rw [hval0, sub_zero, hx0, norm_zero, inv_one, max_eq_right zero_le_one] at hsub
  exact hsub.trans_eq (by ring)

/-- `O(d / t)` suboptimality bound `16 * d / (t + 2)` for $\ell_2$ normalized steepest descent
with weight decay (`lam = (Real.sqrt d)⁻¹`, `x 0 = 0`) on `syntheticLossL2` for the all-ones
target `xStar = fun _ : Fin d ↦ 1` (`1 ≤ d`), exceeding the dimension-free $\ell_\infty$ bound by
a linear factor of `d`. -/
theorem synthetic_suboptimality_bound_l2 {d : ℕ} (hd : 1 ≤ d)
    {x Δ : ℕ → EuclideanSpace ℝ (Fin d)} (hx0 : x 0 = 0)
    (hseq : IsNsdWdSeq (syntheticLossL2 (fun _ : Fin d ↦ (1 : ℝ))) (Real.sqrt (d : ℝ))⁻¹
      (fun t : ℕ ↦ 2 / ((Real.sqrt (d : ℝ))⁻¹ * ((t : ℝ) + 1))) x Δ)
    (t : ℕ) (ht : 1 ≤ t) :
    syntheticLossL2 (fun _ : Fin d ↦ (1 : ℝ)) (x t) ≤ 16 * (d : ℝ) / ((t : ℝ) + 2) := by
  let xStar : Fin d → ℝ := fun _ ↦ 1
  let xStarL2 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 xStar
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlam : 0 < (Real.sqrt (d : ℝ))⁻¹ := inv_pos.mpr hsqrt_pos
  have hxStar_norm : ‖xStarL2‖ ≤ ((Real.sqrt (d : ℝ))⁻¹)⁻¹ := by
    rw [inv_inv, (synthetic_ones_norm_comparison hd).2]
  have hval0 : syntheticLossL2 xStar xStarL2 = 0 := by
    rw [syntheticLossL2_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ((1 : ℝ) - 1) ^ 2 / ((i.1 : ℝ) + 1) ^ 2 = 0
    simp
  have hsub := nsdWd_suboptimality_le_div hlam zero_le_two
    (convexOn_syntheticLossL2 xStar) (hasLipschitzGradWrt_syntheticLossL2 xStar)
    hxStar_norm hseq t ht
  rw [hval0, sub_zero, hx0, norm_zero, inv_inv, max_eq_right hsqrt_pos.le] at hsub
  refine hsub.trans_eq ?_
  have ht2_ne : (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hsqrt_pos.ne', ht2_ne]
  rw [Real.sq_sqrt hd_pos.le]
  ring

end SyntheticQuadraticExample

end

end

end Papers.arxiv_2404_04454
