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
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Implicit Bias of AdamW: Convergence to $\ell_\infty$-Constrained KKT Points

This module formalizes the main implicit-bias analysis of deterministic `AdamW` from Xie and Li
(`arXiv:2404.04454v1`), proving that under any non-increasing learning-rate schedule with
divergent sum and momentum parameters `0 ≤ β₁ ≤ β₂ < 1`, every convergent trajectory of `AdamW`
on a continuously differentiable objective `L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ` converges to a
Karush-Kuhn-Tucker (KKT) point of the $\ell_\infty$-norm constrained problem
`min_{‖x‖_∞ ≤ λ⁻¹} L x`, and hence to a constrained global minimizer when `L` is convex, using
only standard Lean axioms.

## Main declarations

* `tendsto_ema_of_tendsto`, `tendsto_ema_sq_of_tendsto`, `tendsto_adamRatio_of_tendsto_ne_zero`,
  `tendsto_mul_adamRatio_of_tendsto_ne_zero`, `tendsto_abs_adamRatio_of_tendsto_ne_zero`:
  exponential moving average limit lemmas and sign-convergence of `adamRatio` along coordinates
  with nonzero limiting gradient.
* `abs_limit_weightedAvg_adamRatio_le_one_of_tendsto_zero`: amortized Cesàro bound showing that
  for any scalar Adam sequence with `0 ≤ β₁ ≤ β₂ < 1`, non-increasing step sizes with divergent
  sum, and `v t → 0`, any limit of the `η`-weighted average of `adamRatio (m t) (v t)` has
  absolute value at most `1` (handling arbitrary valid initial moments and arbitrary first
  nonzero gradient times without auxiliary positivity assumptions).
* `adamWUpdateVec`, `adamW_tendsto_weightedAvg`, `adamW_fderiv_apply_neg_smul_eq_norm`,
  `adamW_sum_coordGrad_mul_neg_eq_sum_abs`, `adamW_norm_neg_smul_le_one`,
  `adamW_converged_point_properties`, `isAdamWTraj_converged_point_properties`: asymptotic
  weighted update, dual-norm attainment, and $\ell_\infty$ unit-ball properties at any converged
  point of `AdamW`.
* `isNormBallKKT_of_tendsto_adamW`, `isNormBallKKT_of_tendsto_isAdamWTraj`,
  `isNormBallKKT_of_tendsto_adamWTraj`, `isMinOn_of_tendsto_adamW_of_convexOn`,
  `isMinOn_of_tendsto_isAdamWTraj_of_convexOn`, `isMinOn_of_tendsto_adamWTraj_of_convexOn`: main
  implicit-bias theorem for `AdamW` in both general non-convex and convex regimes.
* `adamW_converges_to_kkt_witness`: concrete two-dimensional non-vacuity witness on
  `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` starting strictly outside the feasible $\ell_\infty$ ball and
  converging to a boundary KKT minimizer.

## Source correspondence

* `tendsto_ema_of_tendsto`, `tendsto_adamRatio_of_tendsto_ne_zero`,
  `abs_limit_weightedAvg_adamRatio_le_one_of_tendsto_zero`: `sections/ANSDW.tex`, §B.2
  (lines 37–106).
* `adamWUpdateVec`, `adamW_converged_point_properties`: `sections/adamw.tex`, §4
  (`\label{lem:property_converged_point}`, lines 5–12) and `sections/ANSDW.tex`, §B.2
  (lines 37–106).
* `isNormBallKKT_of_tendsto_adamW`, `isMinOn_of_tendsto_adamW_of_convexOn`:
  `sections/intro.tex`, §1 (`\label{thm:main}`, lines 27–33).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04454

open Set Filter Topology

/-! ### Exponential moving average convergence -/

section EmaLimit

/-- An exponential moving average `m (t + 1) = β * m t + (1 - β) * g t` with discount factor
`0 ≤ β < 1` converges to the same limit `gInf` as its driving sequence `g`. -/
theorem tendsto_ema_of_tendsto {β gInf : ℝ} {g m : ℕ → ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hm : ∀ t : ℕ, m (t + 1) = β * m t + (1 - β) * g t)
    (hg : Tendsto g atTop (𝓝 gInf)) :
    Tendsto m atTop (𝓝 gInf) := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  have hstep : ∀ k : ℕ, |m (N + k) - gInf| ≤ β ^ k * |m N - gInf| + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have hrec : m (N + (k + 1)) - gInf =
          β * (m (N + k) - gInf) + (1 - β) * (g (N + k) - gInf) := by
        rw [← Nat.add_assoc, hm (N + k)]
        ring
      have hgNk : |g (N + k) - gInf| ≤ ε / 2 := by
        have hlt := hN (N + k) (Nat.le_add_right N k)
        rw [Real.dist_eq] at hlt
        exact hlt.le
      calc
        |m (N + (k + 1)) - gInf|
            = |β * (m (N + k) - gInf) + (1 - β) * (g (N + k) - gInf)| := by rw [hrec]
        _ ≤ |β * (m (N + k) - gInf)| + |(1 - β) * (g (N + k) - gInf)| := abs_add_le _ _
        _ = β * |m (N + k) - gInf| + (1 - β) * |g (N + k) - gInf| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hβ₀, abs_of_nonneg h1β]
        _ ≤ β * (β ^ k * |m N - gInf| + ε / 2) + (1 - β) * (ε / 2) := by
            exact add_le_add (mul_le_mul_of_nonneg_left ih hβ₀)
              (mul_le_mul_of_nonneg_left hgNk h1β)
        _ = β ^ (k + 1) * |m N - gInf| + ε / 2 := by
            rw [pow_succ']
            ring
  have hpow : Tendsto (fun k : ℕ ↦ β ^ k * |m N - gInf|) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const |m N - gInf|
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨N + K, fun t ht ↦ ?_⟩
  have hNt : N ≤ t := le_trans (Nat.le_add_right N K) ht
  have hKt : K ≤ t - N := by omega
  have ht_eq : N + (t - N) = t := Nat.add_sub_of_le hNt
  have hpow_lt : β ^ (t - N) * |m N - gInf| < ε / 2 := by
    have hd := hK (t - N) hKt
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg hβ₀ _) (abs_nonneg _))] at hd
    exact hd
  rw [Real.dist_eq, ← ht_eq]
  linarith [hstep (t - N)]

/-- A second-moment exponential moving average `v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2` with
`0 ≤ β₂ < 1` converges to `gInf ^ 2` whenever `g t → gInf`. -/
theorem tendsto_ema_sq_of_tendsto {β₂ gInf : ℝ} {g v : ℕ → ℝ}
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hv : ∀ t : ℕ, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2)
    (hg : Tendsto g atTop (𝓝 gInf)) :
    Tendsto v atTop (𝓝 (gInf ^ 2)) :=
  tendsto_ema_of_tendsto hβ₂₀ hβ₂₁ hv (hg.pow 2)

/-- When `g t → gInf` with `gInf ≠ 0`, the scalar Adam update ratio `adamRatio (m t) (v t)` driven
by `g` with parameters `0 ≤ β₁ < 1` and `0 ≤ β₂ < 1` converges to the sign
`if 0 < gInf then 1 else -1` of `gInf`. -/
theorem tendsto_adamRatio_of_tendsto_ne_zero {β₁ β₂ gInf : ℝ} {g m v : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hm : ∀ t : ℕ, m (t + 1) = β₁ * m t + (1 - β₁) * g t)
    (hv : ∀ t : ℕ, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2)
    (hg : Tendsto g atTop (𝓝 gInf)) (hgInf : gInf ≠ 0) :
    Tendsto (fun t : ℕ ↦ adamRatio (m t) (v t)) atTop
      (𝓝 (if 0 < gInf then (1 : ℝ) else -1)) := by
  have hm_lim : Tendsto m atTop (𝓝 gInf) :=
    tendsto_ema_of_tendsto hβ₁₀ hβ₁₁ hm hg
  have hv_lim : Tendsto v atTop (𝓝 (gInf ^ 2)) :=
    tendsto_ema_sq_of_tendsto hβ₂₀ hβ₂₁ hv hg
  have hsqrt_lim : Tendsto (fun t : ℕ ↦ Real.sqrt (v t)) atTop (𝓝 |gInf|) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hv_lim)
  have hdiv_lim : Tendsto (fun t : ℕ ↦ m t / Real.sqrt (v t)) atTop (𝓝 (gInf / |gInf|)) :=
    hm_lim.div hsqrt_lim (abs_ne_zero.mpr hgInf)
  have hrew : (fun t : ℕ ↦ adamRatio (m t) (v t)) = fun t : ℕ ↦ m t / Real.sqrt (v t) := by
    ext t
    exact adamRatio_def (m t) (v t)
  have hsign : gInf / |gInf| = if 0 < gInf then (1 : ℝ) else -1 := by
    split_ifs with hpos
    · rw [abs_of_pos hpos, div_self hpos.ne']
    · have hneg : gInf < 0 := lt_of_le_of_ne (not_lt.mp hpos) hgInf
      rw [abs_of_neg hneg, div_neg, div_self hneg.ne]
  rw [hrew, ← hsign]
  exact hdiv_lim

/-- Under the hypotheses of `tendsto_adamRatio_of_tendsto_ne_zero`, the product
`gInf * adamRatio (m t) (v t)` converges to `|gInf|`. -/
theorem tendsto_mul_adamRatio_of_tendsto_ne_zero {β₁ β₂ gInf : ℝ} {g m v : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hm : ∀ t : ℕ, m (t + 1) = β₁ * m t + (1 - β₁) * g t)
    (hv : ∀ t : ℕ, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2)
    (hg : Tendsto g atTop (𝓝 gInf)) (hgInf : gInf ≠ 0) :
    Tendsto (fun t : ℕ ↦ gInf * adamRatio (m t) (v t)) atTop (𝓝 |gInf|) := by
  have hlim :=
    (tendsto_adamRatio_of_tendsto_ne_zero hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hm hv hg hgInf).const_mul gInf
  have hval : gInf * (if 0 < gInf then (1 : ℝ) else -1) = |gInf| := by
    split_ifs with hpos
    · rw [mul_one, abs_of_pos hpos]
    · have hneg : gInf < 0 := lt_of_le_of_ne (not_lt.mp hpos) hgInf
      rw [mul_neg_one, abs_of_neg hneg]
  rwa [hval] at hlim

/-- Under the hypotheses of `tendsto_adamRatio_of_tendsto_ne_zero`, the magnitude
`|adamRatio (m t) (v t)|` converges to `1`. -/
theorem tendsto_abs_adamRatio_of_tendsto_ne_zero {β₁ β₂ gInf : ℝ} {g m v : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hm : ∀ t : ℕ, m (t + 1) = β₁ * m t + (1 - β₁) * g t)
    (hv : ∀ t : ℕ, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2)
    (hg : Tendsto g atTop (𝓝 gInf)) (hgInf : gInf ≠ 0) :
    Tendsto (fun t : ℕ ↦ |adamRatio (m t) (v t)|) atTop (𝓝 1) := by
  have hlim := (tendsto_adamRatio_of_tendsto_ne_zero hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hm hv hg hgInf).abs
  have hval : |(if 0 < gInf then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> norm_num
  rwa [hval] at hlim

end EmaLimit

/-! ### Amortized Cesàro bound along zero-limit second-moment sequences -/

section ZeroGradAmortizedBound

/-- Finite arithmetico-geometric partial sum upper bound: for `0 ≤ r < 1` and any `N : ℕ`,
`∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2`. -/
private theorem sum_range_mul_pow_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hid : ∀ n : ℕ,
      (1 - r) ^ 2 * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k =
        r - r ^ (n + 1) - (n : ℝ) * (1 - r) * r ^ n := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hle : (1 - r) ^ 2 * ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r := by
    rw [hid N]
    have hp1 : 0 ≤ r ^ (N + 1) := pow_nonneg hr₀ (N + 1)
    have hp2 : 0 ≤ (N : ℝ) * (1 - r) * r ^ N :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) h1r.le) (pow_nonneg hr₀ N)
    linarith
  exact (le_div_iff₀' (sq_pos_of_pos h1r)).mpr hle

/-- Geometric sum bound on `Finset.Icc 1 M` with shifted exponent `i - 1`. -/
private theorem sum_Icc_pow_sub_one_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (M : ℕ) :
    ∑ i ∈ Finset.Icc 1 M, r ^ (i - 1) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hbij : ∑ i ∈ Finset.Icc 1 M, r ^ (i - 1) = ∑ k ∈ Finset.range M, r ^ k := by
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ hab
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      simp
  rw [hbij, le_div_iff₀' h1r]
  have hgeom := geom_sum_mul_neg r M
  have hpow : 0 ≤ r ^ M := pow_nonneg hr₀ M
  linarith

/-- Weighted geometric sum bound under a non-increasing step-size schedule on `Set.Ici 1`. -/
private theorem sum_Icc_eta_mul_pow_le {β₁ : ℝ} {η : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_anti : AntitoneOn η (Set.Ici 1)) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1) ≤ η 1 / (1 - β₁) := by
  have hη1 : 0 ≤ η 1 := hη_nonneg 1 le_rfl
  calc
    ∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)
        ≤ ∑ t ∈ Finset.Icc 1 T, η 1 * β₁ ^ (t - 1) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          exact mul_le_mul_of_nonneg_right
            (hη_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht1) ht1)
            (pow_nonneg hβ₁₀ _)
    _ = η 1 * ∑ t ∈ Finset.Icc 1 T, β₁ ^ (t - 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ η 1 * (1 / (1 - β₁)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_pow_sub_one_le hβ₁₀ hβ₁₁ T) hη1
    _ = η 1 / (1 - β₁) := by ring

/-- Upper, lower, and absolute-value bounds on the log-weight coefficient
`α_{T, t} = η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) - ∑ i ∈ Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)`
for `0 ≤ β₁ < 1` and a non-increasing nonnegative step-size schedule `η` on `Set.Ici 1`. -/
private theorem alpha_coeff_bounds {β₁ : ℝ} {η : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1)
    (hη_nonneg : ∀ s : ℕ, 1 ≤ s → 0 ≤ η s)
    (hη_anti : AntitoneOn η (Set.Ici 1)) (T : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    let α := η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
      ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1);
    -(β₁ ^ (t - 1) / (1 - β₁) * η (t + 1)) ≤ α ∧
      α ≤ η t / (1 - β₁) ∧
      |α| ≤ η t / (1 - β₁) := by
  intro α
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have hηt : 0 ≤ η t := hη_nonneg t ht
  have hηt1 : 0 ≤ η (t + 1) := hη_nonneg (t + 1) (by omega)
  have hpow_le : β₁ ^ (t - 1) ≤ 1 := pow_le_one₀ hβ₁₀ hβ₁₁.le
  have hpow_nn : 0 ≤ β₁ ^ (t - 1) := pow_nonneg hβ₁₀ (t - 1)
  have htail_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (hη_nonneg (t + i) (by omega)) (pow_nonneg hβ₁₀ _)
  have hupper : α ≤ η t / (1 - β₁) := by
    have h1 : η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) ≤ η t * (1 / (1 - β₁)) := by
      refine mul_le_mul_of_nonneg_left ?_ hηt
      exact div_le_div_of_nonneg_right (by linarith) h1β₁.le
    dsimp only [α]
    linarith [show η t * (1 / (1 - β₁)) = η t / (1 - β₁) by ring]
  have hlower : -(β₁ ^ (t - 1) / (1 - β₁) * η (t + 1)) ≤ α := by
    have hη_step : η (t + 1) ≤ η t :=
      hη_anti (mem_Ici.mpr ht) (mem_Ici.mpr (by omega)) (Nat.le_succ t)
    have hfrac_nn : 0 ≤ (1 - β₁ ^ (t - 1)) / (1 - β₁) :=
      div_nonneg (sub_nonneg.mpr hpow_le) h1β₁.le
    have hhead :
        η (t + 1) * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) ≤
          η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) :=
      mul_le_mul_of_nonneg_right hη_step hfrac_nn
    have htail_le :
        ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1) ≤
          η (t + 1) * (1 / (1 - β₁)) := by
      calc
        ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)
            ≤ ∑ i ∈ Finset.Icc 1 (T - t), η (t + 1) * β₁ ^ (i - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
              have hle_i : η (t + i) ≤ η (t + 1) :=
                hη_anti (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)
              exact mul_le_mul_of_nonneg_right hle_i (pow_nonneg hβ₁₀ _)
        _ = η (t + 1) * ∑ i ∈ Finset.Icc 1 (T - t), β₁ ^ (i - 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ η (t + 1) * (1 / (1 - β₁)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_pow_sub_one_le hβ₁₀ hβ₁₁ (T - t)) hηt1
    have halg :
        η (t + 1) * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) - η (t + 1) * (1 / (1 - β₁)) =
          -(β₁ ^ (t - 1) / (1 - β₁) * η (t + 1)) := by
      have hne : 1 - β₁ ≠ 0 := h1β₁.ne'
      field_simp
      ring
    dsimp only [α]
    linarith
  have habs : |α| ≤ η t / (1 - β₁) := by
    rw [abs_le]
    refine ⟨?_, hupper⟩
    have hη_step : η (t + 1) ≤ η t :=
      hη_anti (mem_Ici.mpr ht) (mem_Ici.mpr (by omega)) (Nat.le_succ t)
    have hprod_le : β₁ ^ (t - 1) * η (t + 1) ≤ 1 * η t :=
      mul_le_mul hpow_le hη_step hηt1 zero_le_one
    have hdiv_le : β₁ ^ (t - 1) / (1 - β₁) * η (t + 1) ≤ η t / (1 - β₁) := by
      calc
        β₁ ^ (t - 1) / (1 - β₁) * η (t + 1)
            = (β₁ ^ (t - 1) * η (t + 1)) / (1 - β₁) := by ring
        _ ≤ (1 * η t) / (1 - β₁) := div_le_div_of_nonneg_right hprod_le h1β₁.le
        _ = η t / (1 - β₁) := by ring
    linarith
  exact ⟨hlower, hupper, habs⟩

/-- Logarithmic decay lower bound `((t - 1 : ℕ) : ℝ) * log β₂ ≤ log (v t / v 1)` for any scalar
Adam sequence with `0 < β₂ < 1` and `0 < v 1`. -/
private theorem log_v_div_v1_ge {β₁ β₂ : ℝ} {v g m : ℕ → ℝ}
    (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1) (hv₁ : 0 < v 1)
    (hseq : IsAdamScalarSeq β₁ β₂ v g m) {t : ℕ} (ht : 1 ≤ t) :
    ((t - 1 : ℕ) : ℝ) * Real.log β₂ ≤ Real.log (v t / v 1) := by
  have hv_rec := ((isAdamScalarSeq_iff β₁ β₂ v g m).mp hseq).2.1
  have hv_ge : β₂ ^ (t - 1) * v 1 ≤ v t := by
    induction t, ht using Nat.le_induction with
    | base =>
      simp
    | succ k hk ih =>
      have hstep := hv_rec (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hg_nn : 0 ≤ (1 - β₂) * g (k + 1) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hβ₂₁.le) (sq_nonneg _)
      have hmul : β₂ * (β₂ ^ (k - 1) * v 1) ≤ β₂ * v k :=
        mul_le_mul_of_nonneg_left ih hβ₂₀.le
      have hexp : k + 1 - 1 = k - 1 + 1 := by omega
      rw [hexp, pow_succ']
      linarith
  have hvt_pos : 0 < v t := v_pos_of_pos hβ₂₀ hβ₂₁.le hv₁ hseq t ht
  have hdiv_ge : β₂ ^ (t - 1) ≤ v t / v 1 := (le_div_iff₀ hv₁).mpr hv_ge
  have hlog := Real.log_le_log (pow_pos hβ₂₀ (t - 1)) hdiv_ge
  rwa [Real.log_pow] at hlog

/-- Uniform constant bound inside the square-root amortized inequality when `0 ≤ β₁ < β₂ < 1`,
`0 < v 1`, and `v t → 0`. -/
private theorem exists_const_bound_of_v1_pos {β₁ β₂ : ℝ} {v g m η : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ < β₂) (hβ₂₁ : β₂ < 1) (hv₁ : 0 < v 1)
    (hseq : IsAdamScalarSeq β₁ β₂ v g m)
    (hv_lim : Tendsto v atTop (𝓝 0))
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_anti : AntitoneOn η (Set.Ici 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ,
      0 < ∑ t ∈ Finset.Icc 1 T, η t →
        |∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| /
            (∑ t ∈ Finset.Icc 1 T, η t) ≤
          Real.sqrt (1 + C / ∑ t ∈ Finset.Icc 1 T, η t) := by
  have hβ₁₁ : β₁ < 1 := lt_trans hβ₁₂ hβ₂₁
  have hβ₂₀ : 0 < β₂ := lt_of_le_of_lt hβ₁₀ hβ₁₂
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hβ_diff : 0 ≤ β₂ - β₁ := sub_nonneg.mpr hβ₁₂.le
  have hlogβ₂_neg : Real.log β₂ < 0 := Real.log_neg hβ₂₀ hβ₂₁
  have hneg_log_pos : 0 < -Real.log β₂ := neg_pos.mpr hlogβ₂_neg
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hv_lim (v 1) hv₁
  let t' : ℕ := max N₀ 2
  let C_log : ℝ :=
    (∑ t ∈ Finset.Icc 2 t', η t / (1 - β₁) * |Real.log (v t / v 1)|) +
      (-Real.log β₂) * η 1 * β₁ / (1 - β₁) ^ 3
  have hη1 : 0 ≤ η 1 := hη_nonneg 1 le_rfl
  have hC_log_nn : 0 ≤ C_log := by
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun t ht ↦ ?_
      have ht1 : 1 ≤ t := by
        have ht2 := (Finset.mem_Icc.mp ht).1
        omega
      exact mul_nonneg (div_nonneg (hη_nonneg t ht1) h1β₁.le) (abs_nonneg _)
    · positivity
  let C : ℝ :=
    (β₂ - β₁) / (1 - β₂) * (η 1 / (1 - β₁)) +
      ((β₂ - β₁) * (1 - β₁)) / (1 - β₂) * C_log
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun T hS_pos ↦ ?_⟩
  set S : ℝ := ∑ t ∈ Finset.Icc 1 T, η t
  have hη_Icc : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t := fun t ht ↦
    hη_nonneg t (Finset.mem_Icc.mp ht).1
  have hamort := abs_sum_mul_adamRatio_div_le hβ₁₀ hβ₁₂.le hβ₂₁ hv₁ hseq hη_Icc hS_pos
  refine hamort.trans (Real.sqrt_le_sqrt ?_)
  have hterm1 : ∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1) ≤ η 1 / (1 - β₁) :=
    sum_Icc_eta_mul_pow_le hβ₁₀ hβ₁₁ hη_nonneg hη_anti T
  have hlog_sum_le :
      ∑ t ∈ Finset.Icc 2 T,
        (η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
          ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)) *
        Real.log (v t / v 1) ≤ C_log := by
    let α : ℕ → ℝ := fun t ↦
      η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
        ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)
    let f_head : ℕ → ℝ := fun t ↦
      if t ≤ t' then η t / (1 - β₁) * |Real.log (v t / v 1)| else 0
    let f_tail : ℕ → ℝ := fun t ↦
      ((-Real.log β₂) * η 1 / (1 - β₁)) * (((t - 1 : ℕ) : ℝ) * β₁ ^ (t - 1))
    have hpt : ∀ t ∈ Finset.Icc 2 T, α t * Real.log (v t / v 1) ≤ f_head t + f_tail t := by
      intro t ht
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      have ht1 : 1 ≤ t := by omega
      obtain ⟨hα_lo, _, hα_abs⟩ := alpha_coeff_bounds hβ₁₀ hβ₁₁ hη_nonneg hη_anti T ht1
      have htail_nn : 0 ≤ f_tail t := by
        dsimp only [f_tail]
        positivity
      by_cases htt' : t ≤ t'
      · have hhead_eq : f_head t = η t / (1 - β₁) * |Real.log (v t / v 1)| := by
          simp only [f_head, htt', ↓reduceIte]
        rw [hhead_eq]
        have habs_prod :
            α t * Real.log (v t / v 1) ≤ η t / (1 - β₁) * |Real.log (v t / v 1)| := by
          calc
            α t * Real.log (v t / v 1)
                ≤ |α t * Real.log (v t / v 1)| := le_abs_self _
            _ = |α t| * |Real.log (v t / v 1)| := abs_mul _ _
            _ ≤ η t / (1 - β₁) * |Real.log (v t / v 1)| :=
                mul_le_mul_of_nonneg_right hα_abs (abs_nonneg _)
        linarith
      · have hhead_eq : f_head t = 0 := by
          simp only [f_head, htt', ↓reduceIte]
        rw [hhead_eq, zero_add]
        have htN₀ : N₀ ≤ t := le_trans (le_max_left N₀ 2) (by omega)
        have hvt_pos : 0 < v t := v_pos_of_pos hβ₂₀ hβ₂₁.le hv₁ hseq t ht1
        have hvt_lt : v t < v 1 := by
          have hd := hN₀ t htN₀
          rw [Real.dist_eq, sub_zero, abs_of_pos hvt_pos] at hd
          exact hd
        have hlog_nonpos : Real.log (v t / v 1) ≤ 0 :=
          Real.log_nonpos (div_pos hvt_pos hv₁).le ((div_le_one hv₁).mpr hvt_lt.le)
        have hlog_ge : ((t - 1 : ℕ) : ℝ) * Real.log β₂ ≤ Real.log (v t / v 1) :=
          log_v_div_v1_ge hβ₂₀ hβ₂₁ hv₁ hseq ht1
        have hneg_coeff_nonpos : -(β₁ ^ (t - 1) / (1 - β₁) * η (t + 1)) ≤ 0 := by
          have hnn : 0 ≤ β₁ ^ (t - 1) / (1 - β₁) * η (t + 1) :=
            mul_nonneg (div_nonneg (pow_nonneg hβ₁₀ _) h1β₁.le)
              (hη_nonneg (t + 1) (by omega))
          linarith
        have h1 := mul_le_mul_of_nonpos_right hα_lo hlog_nonpos
        have h2 := mul_le_mul_of_nonpos_left hlog_ge hneg_coeff_nonpos
        have hη_le1 : η (t + 1) ≤ η 1 :=
          hη_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega)
        calc
          α t * Real.log (v t / v 1)
              ≤ (-(β₁ ^ (t - 1) / (1 - β₁) * η (t + 1))) * Real.log (v t / v 1) := h1
          _ ≤ (-(β₁ ^ (t - 1) / (1 - β₁) * η (t + 1))) *
                (((t - 1 : ℕ) : ℝ) * Real.log β₂) := h2
          _ = ((-Real.log β₂) * η (t + 1) / (1 - β₁)) *
                (((t - 1 : ℕ) : ℝ) * β₁ ^ (t - 1)) := by ring
          _ ≤ f_tail t := by
              dsimp only [f_tail]
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ₁₀ _))
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hη_le1 hneg_log_pos.le) h1β₁.le
    have hsum_head :
        ∑ t ∈ Finset.Icc 2 T, f_head t ≤
          ∑ t ∈ Finset.Icc 2 t', η t / (1 - β₁) * |Real.log (v t / v 1)| := by
      have hflt :
          ∑ t ∈ Finset.Icc 2 T, f_head t =
            ∑ t ∈ (Finset.Icc 2 T).filter (fun s ↦ s ≤ t'),
              η t / (1 - β₁) * |Real.log (v t / v 1)| := by
        rw [← Finset.sum_filter]
      rw [hflt]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        exact ⟨ht.1.1, ht.2⟩
      · intro t ht _
        have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
        exact mul_nonneg (div_nonneg (hη_nonneg t (by omega)) h1β₁.le) (abs_nonneg _)
    have hsum_tail :
        ∑ t ∈ Finset.Icc 2 T, f_tail t ≤
          (-Real.log β₂) * η 1 * β₁ / (1 - β₁) ^ 3 := by
      have hsub_Icc :
          ∑ t ∈ Finset.Icc 2 T, f_tail t ≤ ∑ t ∈ Finset.Icc 1 T, f_tail t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro t ht
          simp only [Finset.mem_Icc] at ht ⊢
          exact ⟨by omega, ht.2⟩
        · intro t _ _
          dsimp only [f_tail]
          positivity
      have hbij :
          ∑ t ∈ Finset.Icc 1 T, (((t - 1 : ℕ) : ℝ) * β₁ ^ (t - 1)) =
            ∑ k ∈ Finset.range T, (k : ℝ) * β₁ ^ k := by
        symm
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]
          omega
        · intro a _ b _ hab
          omega
        · intro t ht
          rw [Finset.mem_Icc] at ht
          exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          simp
      calc
        ∑ t ∈ Finset.Icc 2 T, f_tail t
            ≤ ∑ t ∈ Finset.Icc 1 T, f_tail t := hsub_Icc
        _ = ((-Real.log β₂) * η 1 / (1 - β₁)) *
              ∑ t ∈ Finset.Icc 1 T, (((t - 1 : ℕ) : ℝ) * β₁ ^ (t - 1)) := by
              dsimp only [f_tail]
              rw [← Finset.mul_sum]
        _ = ((-Real.log β₂) * η 1 / (1 - β₁)) *
              ∑ k ∈ Finset.range T, (k : ℝ) * β₁ ^ k := by rw [hbij]
        _ ≤ ((-Real.log β₂) * η 1 / (1 - β₁)) * (β₁ / (1 - β₁) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (sum_range_mul_pow_le hβ₁₀ hβ₁₁ T) ?_
              positivity
        _ = (-Real.log β₂) * η 1 * β₁ / (1 - β₁) ^ 3 := by
              have hne : 1 - β₁ ≠ 0 := h1β₁.ne'
              field_simp
    calc
      ∑ t ∈ Finset.Icc 2 T, α t * Real.log (v t / v 1)
          ≤ ∑ t ∈ Finset.Icc 2 T, (f_head t + f_tail t) := Finset.sum_le_sum hpt
      _ = (∑ t ∈ Finset.Icc 2 T, f_head t) + ∑ t ∈ Finset.Icc 2 T, f_tail t :=
          Finset.sum_add_distrib
      _ ≤ C_log := add_le_add hsum_head hsum_tail
  have h1 :
      (β₂ - β₁) / (1 - β₂) * ((∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)) / S) ≤
        ((β₂ - β₁) / (1 - β₂) * (η 1 / (1 - β₁))) / S := by
    have hc : 0 ≤ (β₂ - β₁) / (1 - β₂) := div_nonneg hβ_diff h1β₂.le
    calc
      (β₂ - β₁) / (1 - β₂) * ((∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)) / S)
          = ((β₂ - β₁) / (1 - β₂) * ∑ t ∈ Finset.Icc 1 T, η t * β₁ ^ (t - 1)) / S := by ring
      _ ≤ ((β₂ - β₁) / (1 - β₂) * (η 1 / (1 - β₁))) / S :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hterm1 hc) hS_pos.le
  have h2 :
      ((β₂ - β₁) * (1 - β₁)) / ((1 - β₂) * S) *
        (∑ t ∈ Finset.Icc 2 T,
          (η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
            ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)) *
          Real.log (v t / v 1)) ≤
        (((β₂ - β₁) * (1 - β₁)) / (1 - β₂) * C_log) / S := by
    have hc : 0 ≤ ((β₂ - β₁) * (1 - β₁)) / ((1 - β₂) * S) := by positivity
    calc
      ((β₂ - β₁) * (1 - β₁)) / ((1 - β₂) * S) *
          (∑ t ∈ Finset.Icc 2 T,
            (η t * ((1 - β₁ ^ (t - 1)) / (1 - β₁)) -
              ∑ i ∈ Finset.Icc 1 (T - t), η (t + i) * β₁ ^ (i - 1)) *
            Real.log (v t / v 1))
          ≤ ((β₂ - β₁) * (1 - β₁)) / ((1 - β₂) * S) * C_log :=
          mul_le_mul_of_nonneg_left hlog_sum_le hc
      _ = (((β₂ - β₁) * (1 - β₁)) / (1 - β₂) * C_log) / S := by
          have hne1 : 1 - β₂ ≠ 0 := h1β₂.ne'
          have hne2 : S ≠ 0 := hS_pos.ne'
          field_simp
  have hC_div :
      ((β₂ - β₁) / (1 - β₂) * (η 1 / (1 - β₁))) / S +
        (((β₂ - β₁) * (1 - β₁)) / (1 - β₂) * C_log) / S = C / S := by
    dsimp only [C]
    ring
  linarith

/-- In any scalar Adam sequence with `0 < β₂ < 1`, if `v t = 0` at some step `t`, then `m t = 0`
as well. -/
private theorem m_eq_zero_of_v_eq_zero {β₁ β₂ : ℝ} {v g m : ℕ → ℝ}
    (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1)
    (hseq : IsAdamScalarSeq β₁ β₂ v g m) {t : ℕ} (hvt : v t = 0) :
    m t = 0 := by
  have hseq' := (isAdamScalarSeq_iff β₁ β₂ v g m).mp hseq
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hv_unroll := v_ge_pow_add_sum hβ₂₀.le hseq t
  rw [hvt] at hv_unroll
  have hpow_v0_nn : 0 ≤ β₂ ^ t * v 0 := mul_nonneg (pow_nonneg hβ₂₀.le t) hseq'.1
  have hsum_g_nn : 0 ≤ ∑ i ∈ Finset.range t, β₂ ^ i * g (t - i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hβ₂₀.le i) (sq_nonneg _)
  have hterm_g_nn : 0 ≤ (1 - β₂) * ∑ i ∈ Finset.range t, β₂ ^ i * g (t - i) ^ 2 :=
    mul_nonneg h1β₂.le hsum_g_nn
  have hv0_eq : v 0 = 0 := by
    have hle : β₂ ^ t * v 0 ≤ 0 := by linarith
    have hzero : β₂ ^ t * v 0 = 0 := le_antisymm hle hpow_v0_nn
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero t hβ₂₀.ne')
  have hm0_eq : m 0 = 0 := by
    have hm0 := hseq'.2.2.1
    rw [hv0_eq, Real.sqrt_zero] at hm0
    exact abs_nonpos_iff.mp hm0
  have hsum_g_eq : ∑ i ∈ Finset.range t, β₂ ^ i * g (t - i) ^ 2 = 0 := by
    have hle : (1 - β₂) * ∑ i ∈ Finset.range t, β₂ ^ i * g (t - i) ^ 2 ≤ 0 := by linarith
    have hzero := le_antisymm hle hterm_g_nn
    exact (mul_eq_zero.mp hzero).resolve_left h1β₂.ne'
  have hg_zero : ∀ i ∈ Finset.range t, g (t - i) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (pow_nonneg hβ₂₀.le i) (sq_nonneg (g (t - i))))).mp hsum_g_eq
    intro i hi
    have hi_eq := (mul_eq_zero.mp (hall i hi)).resolve_left (pow_ne_zero i hβ₂₀.ne')
    exact sq_eq_zero_iff.mp hi_eq
  rw [m_eq_pow_add_sum hseq t, hm0_eq, mul_zero, zero_add]
  have hsum_m_eq : ∑ i ∈ Finset.range t, β₁ ^ i * g (t - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hg_zero i hi, mul_zero]
  rw [hsum_m_eq, mul_zero]

/-- Shifting a scalar Adam sequence forward by `d` steps preserves `IsAdamScalarSeq` whenever
`d = 0` or `v d = 0` (with `0 < β₂ < 1`). -/
private theorem isAdamScalarSeq_shift {β₁ β₂ : ℝ} {v g m : ℕ → ℝ}
    (hβ₂₀ : 0 < β₂) (hβ₂₁ : β₂ < 1)
    (hseq : IsAdamScalarSeq β₁ β₂ v g m) (d : ℕ) (hd : d = 0 ∨ v d = 0) :
    IsAdamScalarSeq β₁ β₂ (fun k ↦ v (d + k)) (fun k ↦ g (d + k)) (fun k ↦ m (d + k)) := by
  have hseq' := (isAdamScalarSeq_iff β₁ β₂ v g m).mp hseq
  rw [isAdamScalarSeq_iff]
  refine ⟨v_nonneg hβ₂₀.le hβ₂₁.le hseq d, ?_, ?_, ?_⟩
  · intro k hk
    have hsub : d + k - 1 = d + (k - 1) := by omega
    rw [← hsub]
    exact hseq'.2.1 (d + k) (by omega)
  · rcases hd with rfl | hvd
    · simpa using hseq'.2.2.1
    · have hmd : m d = 0 := m_eq_zero_of_v_eq_zero hβ₂₀ hβ₂₁ hseq hvd
      simp [hvd, hmd]
  · intro k hk
    have hsub : d + k - 1 = d + (k - 1) := by omega
    rw [← hsub]
    exact hseq'.2.2.2 (d + k) (by omega)

/-- Splitting `∑ t ∈ Finset.Icc 1 (d + K), f t` into `Finset.Icc 1 d` plus the shifted sum over
`Finset.Icc 1 K`. -/
private theorem sum_Icc_add_shift {M : Type*} [AddCommMonoid M] (d K : ℕ) (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 (d + K), f t =
      (∑ t ∈ Finset.Icc 1 d, f t) + ∑ k ∈ Finset.Icc 1 K, f (d + k) := by
  have hunion : Finset.Icc 1 (d + K) = Finset.Icc 1 d ∪ Finset.Icc (d + 1) (d + K) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) (d + K)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  symm
  refine Finset.sum_bij (fun k _ ↦ d + k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    exact ⟨t - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Zero-limit second-moment Cesàro bound: for any scalar Adam sequence `(v, g, m)` with
`0 ≤ β₁ ≤ β₂ < 1`, `v t → 0`, and any non-increasing nonnegative step-size schedule `η` on
`Set.Ici 1` with `∑_{t=1}^T η t → ∞`, if the `η`-weighted average of `adamRatio (m t) (v t)`
converges to `uInf`, then `|uInf| ≤ 1`. -/
theorem abs_limit_weightedAvg_adamRatio_le_one_of_tendsto_zero
    {β₁ β₂ uInf : ℝ} {v g m η : ℕ → ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hseq : IsAdamScalarSeq β₁ β₂ v g m)
    (hv_lim : Tendsto v atTop (𝓝 0))
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hu : Tendsto
      (fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t))
      atTop (𝓝 uInf)) :
    |uInf| ≤ 1 := by
  have hu_abs :
      Tendsto
        (fun T : ℕ ↦
          |(∑ t ∈ Finset.Icc 1 T, η t)⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)|)
        atTop (𝓝 |uInf|) :=
    hu.abs
  rcases eq_or_lt_of_le hβ₁₂ with rfl | hlt
  · have hpt := abs_adamRatio_le_one_of_eq hβ₁₀ hβ₂₁ hseq
    have hev : ∀ᶠ T : ℕ in atTop,
        |(∑ t ∈ Finset.Icc 1 T, η t)⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| ≤
          1 := by
      filter_upwards [tendsto_atTop.mp hη_sum 1] with T hT
      let S : ℝ := ∑ t ∈ Finset.Icc 1 T, η t
      have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hT
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hS_pos.le)]
      have hnum : |∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| ≤ S := by
        calc
          |∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)|
              ≤ ∑ t ∈ Finset.Icc 1 T, |η t * adamRatio (m t) (v t)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ t ∈ Finset.Icc 1 T, η t * |adamRatio (m t) (v t)| := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [abs_mul, abs_of_nonneg (hη_nonneg t (Finset.mem_Icc.mp ht).1)]
          _ ≤ ∑ t ∈ Finset.Icc 1 T, η t := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
              exact mul_le_of_le_one_right (hη_nonneg t ht1) (hpt t ht1)
      calc
        S⁻¹ * |∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)|
            ≤ S⁻¹ * S := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hS_pos.le)
        _ = 1 := inv_mul_cancel₀ hS_pos.ne'
    exact le_of_tendsto hu_abs hev
  · classical
    have hβ₂₀ : 0 < β₂ := lt_of_le_of_lt hβ₁₀ hlt
    by_cases hex : ∃ t : ℕ, 1 ≤ t ∧ 0 < v t
    · let t₀ : ℕ := Nat.find hex
      have ht₀_spec : 1 ≤ t₀ ∧ 0 < v t₀ := Nat.find_spec hex
      let d : ℕ := t₀ - 1
      have hd_succ : d + 1 = t₀ := Nat.sub_add_cancel ht₀_spec.1
      have hv_before : ∀ s : ℕ, 1 ≤ s → s < t₀ → v s = 0 := by
        intro s hs1 hslt
        have hnot := Nat.find_min hex hslt
        have hnpos : v s ≤ 0 := not_lt.mp fun hpos ↦ hnot ⟨hs1, hpos⟩
        exact le_antisymm hnpos (v_nonneg hβ₂₀.le hβ₂₁.le hseq s)
      have hd_zero_or_vd : d = 0 ∨ v d = 0 := by
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · exact Or.inr (hv_before d (by omega) (by omega))
      let v' : ℕ → ℝ := fun k ↦ v (d + k)
      let g' : ℕ → ℝ := fun k ↦ g (d + k)
      let m' : ℕ → ℝ := fun k ↦ m (d + k)
      let η' : ℕ → ℝ := fun k ↦ η (d + k)
      have hseq' : IsAdamScalarSeq β₁ β₂ v' g' m' :=
        isAdamScalarSeq_shift hβ₂₀ hβ₂₁ hseq d hd_zero_or_vd
      have hv'1 : 0 < v' 1 := by
        dsimp only [v']
        rw [hd_succ]
        exact ht₀_spec.2
      have hv'_lim : Tendsto v' atTop (𝓝 0) :=
        hv_lim.comp (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩)
      have hη'_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ η' k := fun k hk ↦
        hη_nonneg (d + k) (by omega)
      have hη'_anti : AntitoneOn η' (Set.Ici 1) := by
        intro a ha b hb hab
        exact hη_anti (mem_Ici.mpr (by have := mem_Ici.mp ha; omega))
          (mem_Ici.mpr (by have := mem_Ici.mp hb; omega)) (by omega)
      obtain ⟨C, _, hC_bound⟩ :=
        exists_const_bound_of_v1_pos hβ₁₀ hlt hβ₂₁ hv'1 hseq' hv'_lim hη'_nonneg hη'_anti
      let S_pref : ℝ := ∑ t ∈ Finset.Icc 1 d, η t
      have hS_pref_nn : 0 ≤ S_pref :=
        Finset.sum_nonneg fun t ht ↦ hη_nonneg t (Finset.mem_Icc.mp ht).1
      have hS'_tendsto : Tendsto (fun T : ℕ ↦ ∑ k ∈ Finset.Icc 1 (T - d), η' k) atTop atTop := by
        rw [tendsto_atTop]
        intro B
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hη_sum (B + S_pref))
        refine eventually_atTop.mpr ⟨max N₁ d, fun T hT ↦ ?_⟩
        have hTN₁ : N₁ ≤ T := le_trans (le_max_left _ _) hT
        have hdT : d ≤ T := le_trans (le_max_right _ _) hT
        have hsplit := sum_Icc_add_shift d (T - d) η
        rw [Nat.add_sub_of_le hdT] at hsplit
        have hge := hN₁ T hTN₁
        linarith
      have hupper_lim :
          Tendsto
            (fun T : ℕ ↦ Real.sqrt (1 + C / ∑ k ∈ Finset.Icc 1 (T - d), η' k))
            atTop (𝓝 1) := by
        have hdiv0 :
            Tendsto (fun T : ℕ ↦ C / ∑ k ∈ Finset.Icc 1 (T - d), η' k) atTop (𝓝 0) := by
          have hinv0 :
              Tendsto (fun T : ℕ ↦ (∑ k ∈ Finset.Icc 1 (T - d), η' k)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp hS'_tendsto
          simpa only [div_eq_mul_inv, mul_zero] using hinv0.const_mul C
        have hadd1 :
            Tendsto (fun T : ℕ ↦ 1 + C / ∑ k ∈ Finset.Icc 1 (T - d), η' k) atTop (𝓝 1) := by
          simpa only [add_zero] using tendsto_const_nhds.add hdiv0
        simpa only [Function.comp_def, Real.sqrt_one] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp hadd1)
      have hev_le : ∀ᶠ T : ℕ in atTop,
          |(∑ t ∈ Finset.Icc 1 T, η t)⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| ≤
            Real.sqrt (1 + C / ∑ k ∈ Finset.Icc 1 (T - d), η' k) := by
        filter_upwards [eventually_ge_atTop d, tendsto_atTop.mp hS'_tendsto 1] with T hdT hS'1
        let S' : ℝ := ∑ k ∈ Finset.Icc 1 (T - d), η' k
        let S : ℝ := ∑ t ∈ Finset.Icc 1 T, η t
        have hS'_pos : 0 < S' := lt_of_lt_of_le zero_lt_one hS'1
        have hS_eq : S = S_pref + S' := by
          have hsplit := sum_Icc_add_shift d (T - d) η
          rw [Nat.add_sub_of_le hdT] at hsplit
          exact hsplit
        have hS_ge_S' : S' ≤ S := by linarith
        have hS_pos : 0 < S := lt_of_lt_of_le hS'_pos hS_ge_S'
        have hpref_num_zero :
            ∑ t ∈ Finset.Icc 1 d, η t * adamRatio (m t) (v t) = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have ht_mem := Finset.mem_Icc.mp ht
          have hvt0 : v t = 0 := hv_before t ht_mem.1 (by omega)
          rw [hvt0, adamRatio_zero_right, mul_zero]
        have hnum_eq :
            ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t) =
              ∑ k ∈ Finset.Icc 1 (T - d), η' k * adamRatio (m' k) (v' k) := by
          have hsplit := sum_Icc_add_shift d (T - d) (fun t ↦ η t * adamRatio (m t) (v t))
          rw [Nat.add_sub_of_le hdT, hpref_num_zero, zero_add] at hsplit
          exact hsplit
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hS_pos.le), hnum_eq]
        calc
          S⁻¹ * |∑ k ∈ Finset.Icc 1 (T - d), η' k * adamRatio (m' k) (v' k)|
              = |∑ k ∈ Finset.Icc 1 (T - d), η' k * adamRatio (m' k) (v' k)| / S := by
                rw [div_eq_inv_mul]
          _ ≤ |∑ k ∈ Finset.Icc 1 (T - d), η' k * adamRatio (m' k) (v' k)| / S' :=
              div_le_div_of_nonneg_left (abs_nonneg _) hS'_pos hS_ge_S'
          _ ≤ Real.sqrt (1 + C / S') := hC_bound (T - d) hS'_pos
      exact le_of_tendsto_of_tendsto hu_abs hupper_lim hev_le
    · have hv_all_zero : ∀ t : ℕ, 1 ≤ t → v t = 0 := by
        intro t ht1
        have hnpos : v t ≤ 0 := not_lt.mp fun hpos ↦ hex ⟨t, ht1, hpos⟩
        exact le_antisymm hnpos (v_nonneg hβ₂₀.le hβ₂₁.le hseq t)
      have hev0 : ∀ᶠ T : ℕ in atTop,
          |(∑ t ∈ Finset.Icc 1 T, η t)⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t)| ≤
            1 := by
        filter_upwards with T
        have hsum0 : ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t) (v t) = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          rw [hv_all_zero t (Finset.mem_Icc.mp ht).1, adamRatio_zero_right, mul_zero]
        rw [hsum0, mul_zero, abs_zero]
        exact zero_le_one
      exact le_of_tendsto hu_abs hev0

end ZeroGradAmortizedBound

/-! ### Asymptotic properties of converged AdamW points -/

section ConvergedPointProperties

variable {ι : Type*}

/-- Coordinatewise `AdamW` update vector `j ↦ adamRatio (m t j) (v t j)` in
`PiLp ⊤ (fun _ : ι ↦ ℝ)` at step `t`. -/
def adamWUpdateVec (m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) :
    PiLp ⊤ (fun _ : ι ↦ ℝ) :=
  WithLp.toLp ⊤ fun j ↦ adamRatio (m t j) (v t j)

/-- Defining formula for `adamWUpdateVec`. -/
theorem adamWUpdateVec_def (m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    adamWUpdateVec m v = fun t ↦ WithLp.toLp ⊤ fun j ↦ adamRatio (m t j) (v t j) := by
  rfl

/-- Coordinate evaluation of `adamWUpdateVec`. -/
@[simp, grind =]
theorem adamWUpdateVec_apply (m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    adamWUpdateVec m v t j = adamRatio (m t j) (v t j) := by
  rfl

/-- Along any convergent `AdamW` recurrence with nonnegative step sizes whose partial sums
diverge, the `η`-weighted average of the update vectors `adamWUpdateVec m v t` converges to
`-lam • xInf`. -/
theorem adamW_tendsto_weightedAvg [Finite ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    Tendsto
      (fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • adamWUpdateVec m v t)
      atTop (𝓝 (-lam • xInf)) := by
  let _ := Fintype.ofFinite ι
  have hwd : ∀ t : ℕ,
      x (t + 1) = (1 - lam * η (t + 1)) • x t - η (t + 1) • adamWUpdateVec m v (t + 1) := by
    intro t
    have hstep := hrec.eq_sub_succ t
    rwa [adamWUpdateVec_def]
  exact tendsto_weightedAvg_of_wd_recurrence hwd hη_nonneg hη_sum hx

/-- Coordinatewise `η`-weighted average convergence of `adamRatio (m t j) (v t j)` to
`-lam * xInf j` along a convergent `AdamW` recurrence. -/
theorem adamW_tendsto_weightedAvg_coord [Finite ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) (j : ι) :
    Tendsto
      (fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t j) (v t j))
      atTop (𝓝 (-lam * xInf j)) := by
  have hvec := adamW_tendsto_weightedAvg hη_nonneg hη_sum hrec hx
  have hproj : Continuous (fun w : PiLp ⊤ (fun _ : ι ↦ ℝ) ↦ w j) :=
    PiLp.continuous_apply ⊤ (fun _ : ι ↦ ℝ) j
  have hcoord := hproj.continuousAt.tendsto.comp hvec
  have hrew :
      ((fun w : PiLp ⊤ (fun _ : ι ↦ ℝ) ↦ w j) ∘
        fun T : ℕ ↦
          (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • adamWUpdateVec m v t) =
      fun T : ℕ ↦
        (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ *
          ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t j) (v t j) := by
    ext T
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul]
  have hrhs : (-lam • xInf) j = -lam * xInf j := by
    simp [PiLp.smul_apply, smul_eq_mul]
  rwa [hrew, hrhs] at hcoord

/-- At any coordinate `j` where `coordGrad L xInf j ≠ 0`, the scaled limit coordinate
`-lam * xInf j` of a convergent `AdamW` trajectory on a `C¹` objective equals
`if 0 < coordGrad L xInf j then 1 else -1`. -/
theorem adamW_neg_mul_eq_sign_of_coordGrad_ne_zero [Fintype ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf))
    {j : ι} (hj : coordGrad L xInf j ≠ 0) :
    -lam * xInf j = if 0 < coordGrad L xInf j then (1 : ℝ) else -1 := by
  have hg_lim : Tendsto (fun t : ℕ ↦ coordGrad L (x t) j) atTop (𝓝 (coordGrad L xInf j)) :=
    (continuous_coordGrad_of_contDiff hL j).continuousAt.tendsto.comp hx
  have hratio_lim :=
    tendsto_adamRatio_of_tendsto_ne_zero
      (g := fun t ↦ coordGrad L (x t) j) (m := fun t ↦ m t j) (v := fun t ↦ v t j)
      hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁
      (fun t ↦ hrec.m_succ t j) (fun t ↦ hrec.v_succ t j) hg_lim hj
  have hcesaro :=
    tendsto_weightedAvg_of_tendsto hratio_lim hη_nonneg hη_sum
  have hcesaro_mul :
      Tendsto
        (fun T : ℕ ↦
          (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ * ∑ t ∈ Finset.Icc 1 T, η t * adamRatio (m t j) (v t j))
        atTop (𝓝 (if 0 < coordGrad L xInf j then (1 : ℝ) else -1)) := by
    simpa only [smul_eq_mul] using hcesaro
  have hcoord := adamW_tendsto_weightedAvg_coord hη_nonneg hη_sum hrec hx j
  exact tendsto_nhds_unique hcoord hcesaro_mul

/-- Coordinatewise $\ell_1$-alignment identity at a converged point `xInf` of `AdamW`:
`∑ j, coordGrad L xInf j * (-lam * xInf j) = ∑ j, |coordGrad L xInf j|`. -/
theorem adamW_sum_coordGrad_mul_neg_eq_sum_abs [Fintype ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    ∑ j : ι, coordGrad L xInf j * (-lam * xInf j) = ∑ j : ι, |coordGrad L xInf j| := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : coordGrad L xInf j = 0
  · simp [hj]
  · rw [adamW_neg_mul_eq_sign_of_coordGrad_ne_zero hL hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁
        hη_nonneg hη_sum hrec hx hj]
    split_ifs with hpos
    · rw [mul_one, abs_of_pos hpos]
    · have hneg : coordGrad L xInf j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj
      rw [mul_neg_one, abs_of_neg hneg]

/-- Dual-norm attainment at a converged point `xInf` of `AdamW`:
`fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖`. -/
theorem adamW_fderiv_apply_neg_smul_eq_norm [Fintype ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖ := by
  rw [fderiv_apply_eq_sum_coordGrad, opNorm_fderiv_eq_sum_abs_coordGrad]
  have hsmul :
      ∑ j : ι, coordGrad L xInf j * (-lam • xInf) j =
        ∑ j : ι, coordGrad L xInf j * (-lam * xInf j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul]
  rw [hsmul]
  exact adamW_sum_coordGrad_mul_neg_eq_sum_abs hL hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hη_nonneg hη_sum hrec hx

/-- Unit $\ell_\infty$-norm bound `‖-lam • xInf‖ ≤ 1` at any converged point `xInf` of `AdamW`
under `0 ≤ β₁ ≤ β₂ < 1` and a non-increasing step-size schedule `η` on `Set.Ici 1` with divergent
sum. -/
theorem adamW_norm_neg_smul_le_one [Fintype ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    ‖-lam • xInf‖ ≤ 1 := by
  have hβ₁₁ : β₁ < 1 := lt_of_le_of_lt hβ₁₂ hβ₂₁
  have hβ₂₀ : 0 ≤ β₂ := le_trans hβ₁₀ hβ₁₂
  rw [norm_piLp_top_le_iff zero_le_one]
  intro j
  have hsmul : (-lam • xInf) j = -lam * xInf j := by
    simp [PiLp.smul_apply, smul_eq_mul]
  rw [hsmul]
  by_cases hj : coordGrad L xInf j = 0
  · have hg_lim : Tendsto (fun t : ℕ ↦ coordGrad L (x t) j) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hj] using
        (continuous_coordGrad_of_contDiff hL j).continuousAt.tendsto.comp hx
    have hv_lim : Tendsto (fun t : ℕ ↦ v t j) atTop (𝓝 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        tendsto_ema_sq_of_tendsto (g := fun t ↦ coordGrad L (x t) j) (v := fun t ↦ v t j)
          hβ₂₀ hβ₂₁ (fun t ↦ hrec.v_succ t j) hg_lim
    have hcoord := adamW_tendsto_weightedAvg_coord hη_nonneg hη_sum hrec hx j
    exact abs_limit_weightedAvg_adamRatio_le_one_of_tendsto_zero
      hβ₁₀ hβ₁₂ hβ₂₁ (hrec.isAdamScalarSeq_coord j) hv_lim hη_nonneg hη_anti hη_sum hcoord
  · rw [adamW_neg_mul_eq_sign_of_coordGrad_ne_zero hL hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁
        hη_nonneg hη_sum hrec hx hj]
    split_ifs <;> norm_num

/-- Complete asymptotic characterization of any converged point `xInf` of `AdamW`:
(1) the `η`-weighted average of `adamWUpdateVec m v t` converges to `-lam • xInf`;
(2) `fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖`; and
(3) `‖-lam • xInf‖ ≤ 1`. -/
theorem adamW_converged_point_properties [Fintype ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    Tendsto
        (fun T : ℕ ↦
          (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • adamWUpdateVec m v t)
        atTop (𝓝 (-lam • xInf)) ∧
      fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖ ∧
      ‖-lam • xInf‖ ≤ 1 := by
  have hβ₁₁ : β₁ < 1 := lt_of_le_of_lt hβ₁₂ hβ₂₁
  have hβ₂₀ : 0 ≤ β₂ := le_trans hβ₁₀ hβ₁₂
  exact ⟨adamW_tendsto_weightedAvg hη_nonneg hη_sum hrec hx,
    adamW_fderiv_apply_neg_smul_eq_norm hL hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hη_nonneg hη_sum hrec hx,
    adamW_norm_neg_smul_le_one hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg hη_anti hη_sum hrec hx⟩

/-- Specialization of `adamW_converged_point_properties` to zero-initialized `AdamW` trajectories
(`IsAdamWTraj`). -/
theorem isAdamWTraj_converged_point_properties [Fintype ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (htraj : IsAdamWTraj L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    Tendsto
        (fun T : ℕ ↦
          (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • adamWUpdateVec m v t)
        atTop (𝓝 (-lam • xInf)) ∧
      fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖ ∧
      ‖-lam • xInf‖ ≤ 1 :=
  adamW_converged_point_properties hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg hη_anti hη_sum htraj.recurrence hx

/-- Specialization of `adamW_converged_point_properties` when `η` is globally antitone on `ℕ`. -/
theorem adamW_converged_point_properties_of_antitone [Fintype ι]
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : Antitone η)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    Tendsto
        (fun T : ℕ ↦
          (∑ t ∈ Finset.Icc 1 T, η t)⁻¹ • ∑ t ∈ Finset.Icc 1 T, η t • adamWUpdateVec m v t)
        atTop (𝓝 (-lam • xInf)) ∧
      fderiv ℝ L xInf (-lam • xInf) = ‖fderiv ℝ L xInf‖ ∧
      ‖-lam • xInf‖ ≤ 1 :=
  adamW_converged_point_properties hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg
    (hη_anti.antitoneOn (Set.Ici 1)) hη_sum hrec hx

end ConvergedPointProperties

/-! ### Main implicit-bias theorem: KKT stationarity and convex constrained optimality -/

section MainTheorem

variable {ι : Type*} [Fintype ι]

/-- Main implicit-bias theorem for `AdamW` (`IsAdamWRecurrence` form): for any continuously
differentiable objective `L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ`, weight decay `0 < lam`, momentum
parameters `0 ≤ β₁ ≤ β₂ < 1`, and non-increasing nonnegative learning-rate schedule `η` on
`Set.Ici 1` with `∑_{t=1}^T η t → ∞`, if an `AdamW` trajectory converges to `xInf`, then `xInf`
is a KKT point of the $\ell_\infty$-norm constrained problem `min_{‖x‖_∞ ≤ lam⁻¹} L x`. -/
theorem isNormBallKKT_of_tendsto_adamW
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} (hlam : 0 < lam) {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    IsNormBallKKT L lam xInf := by
  obtain ⟨_, hatt, hnorm⟩ :=
    adamW_converged_point_properties hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg hη_anti hη_sum hrec hx
  have hx_le : ‖xInf‖ ≤ lam⁻¹ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hlam.le] at hnorm
    calc
      ‖xInf‖ = lam⁻¹ * (lam * ‖xInf‖) := by field_simp [hlam.ne']
      _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hlam.le)
      _ = lam⁻¹ := mul_one _
  exact (isNormBallKKT_iff hlam).mpr ⟨hx_le, hatt⟩

/-- Main implicit-bias theorem for zero-initialized `AdamW` trajectories (`IsAdamWTraj` form). -/
theorem isNormBallKKT_of_tendsto_isAdamWTraj
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} (hlam : 0 < lam) {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (htraj : IsAdamWTraj L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    IsNormBallKKT L lam xInf :=
  isNormBallKKT_of_tendsto_adamW hlam hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg hη_anti hη_sum
    htraj.recurrence hx

/-- Specialization of `isNormBallKKT_of_tendsto_isAdamWTraj` to globally antitone learning-rate
schedules `Antitone η`. -/
theorem isNormBallKKT_of_tendsto_isAdamWTraj_of_antitone
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} (hlam : 0 < lam) {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : Antitone η)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (htraj : IsAdamWTraj L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    IsNormBallKKT L lam xInf :=
  isNormBallKKT_of_tendsto_isAdamWTraj hlam hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg
    (hη_anti.antitoneOn (Set.Ici 1)) hη_sum htraj hx

/-- Main implicit-bias theorem stated directly for the deterministic rollout `adamWTraj` from any
initialization `x₀`. -/
theorem isNormBallKKT_of_tendsto_adamWTraj
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} (hlam : 0 < lam)
    {η : ℕ → ℝ} {x₀ xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hL : ContDiff ℝ 1 L) (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hx : Tendsto (fun t : ℕ ↦ (adamWTraj L β₁ β₂ lam η x₀ t).1) atTop (𝓝 xInf)) :
    IsNormBallKKT L lam xInf :=
  isNormBallKKT_of_tendsto_isAdamWTraj hlam hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg hη_anti hη_sum
    (adamWTraj_isAdamWTraj L β₁ β₂ lam η x₀) hx

/-- Convex implicit-bias theorem for `AdamW` (`IsAdamWRecurrence` form): if `L` is convex on
`Set.univ` in addition to being `C¹`, then any limit point `xInf` of `AdamW` minimizes `L` over
the closed $\ell_\infty$ ball `Metric.closedBall 0 lam⁻¹`. -/
theorem isMinOn_of_tendsto_adamW_of_convexOn
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} (hlam : 0 < lam) {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hconv : ConvexOn ℝ univ L) (hL : ContDiff ℝ 1 L)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    IsMinOn L (Metric.closedBall 0 lam⁻¹) xInf :=
  (isNormBallKKT_of_tendsto_adamW hlam hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg hη_anti hη_sum
    hrec hx).isMinOn_of_convexOn hconv (hL.differentiable_one xInf)

/-- Convex implicit-bias theorem for zero-initialized `AdamW` trajectories
(`IsAdamWTraj` form). -/
theorem isMinOn_of_tendsto_isAdamWTraj_of_convexOn
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} (hlam : 0 < lam) {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hconv : ConvexOn ℝ univ L) (hL : ContDiff ℝ 1 L)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (htraj : IsAdamWTraj L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    IsMinOn L (Metric.closedBall 0 lam⁻¹) xInf :=
  isMinOn_of_tendsto_adamW_of_convexOn hlam hconv hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg hη_anti hη_sum
    htraj.recurrence hx

/-- Specialization of `isMinOn_of_tendsto_isAdamWTraj_of_convexOn` to globally antitone
learning-rate schedules `Antitone η`. -/
theorem isMinOn_of_tendsto_isAdamWTraj_of_convexOn_of_antitone
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} (hlam : 0 < lam) {η : ℕ → ℝ}
    {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} {xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hconv : ConvexOn ℝ univ L) (hL : ContDiff ℝ 1 L)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : Antitone η)
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (htraj : IsAdamWTraj L β₁ β₂ lam η x m v) (hx : Tendsto x atTop (𝓝 xInf)) :
    IsMinOn L (Metric.closedBall 0 lam⁻¹) xInf :=
  isMinOn_of_tendsto_isAdamWTraj_of_convexOn hlam hconv hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg
    (hη_anti.antitoneOn (Set.Ici 1)) hη_sum htraj hx

/-- Convex implicit-bias theorem stated directly for the deterministic rollout `adamWTraj` from
any initialization `x₀`. -/
theorem isMinOn_of_tendsto_adamWTraj_of_convexOn
    {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ} {β₁ β₂ lam : ℝ} (hlam : 0 < lam)
    {η : ℕ → ℝ} {x₀ xInf : PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (hconv : ConvexOn ℝ univ L) (hL : ContDiff ℝ 1 L)
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hη_nonneg : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t) (hη_anti : AntitoneOn η (Set.Ici 1))
    (hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop)
    (hx : Tendsto (fun t : ℕ ↦ (adamWTraj L β₁ β₂ lam η x₀ t).1) atTop (𝓝 xInf)) :
    IsMinOn L (Metric.closedBall 0 lam⁻¹) xInf :=
  isMinOn_of_tendsto_isAdamWTraj_of_convexOn hlam hconv hL hβ₁₀ hβ₁₂ hβ₂₁ hη_nonneg hη_anti
    hη_sum (adamWTraj_isAdamWTraj L β₁ β₂ lam η x₀) hx

end MainTheorem

/-! ### Non-vacuity witness on a two-dimensional $\ell_\infty$ space -/

section NonVacuityWitness

/-- Two-dimensional convex `C¹` witness loss `L (x₀, x₁) = -2 * x₀ + (1 / 2) * x₁ ^ 2` on
`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`, whose unconstrained objective is unbounded below along coordinate
`0` and uniquely minimized on the unit $\ell_\infty$ ball at `(1, 0)`. -/
private def witnessLoss (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) : ℝ :=
  -2 * x 0 + (1 / 2) * x 1 ^ 2

private theorem witnessLoss_hasFDerivAt (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    HasFDerivAt witnessLoss
      (((-2 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)) +
        ((x 1) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)))
      x := by
  let π₀ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let π₁ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  have hπ₁ : ∀ w : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ), π₁ w = w 1 := fun _ ↦ rfl
  have h1 : HasFDerivAt (fun z : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ (-2 : ℝ) * π₀ z)
      ((-2 : ℝ) • π₀) x :=
    (π₀.hasFDerivAt (x := x)).const_mul (-2 : ℝ)
  have hpow : HasFDerivAt (fun z : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ π₁ z ^ 2)
      (((2 : ℕ) • π₁ x ^ (2 - 1)) • π₁) x :=
    (π₁.hasFDerivAt (x := x)).pow 2
  have h2 : HasFDerivAt (fun z : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ (1 / 2 : ℝ) * π₁ z ^ 2)
      ((x 1) • π₁) x := by
    have hmul := hpow.const_mul (1 / 2 : ℝ)
    have hlin : (1 / 2 : ℝ) • (((2 : ℕ) • π₁ x ^ (2 - 1)) • π₁) = (x 1) • π₁ := by
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hπ₁]
      ring
    rwa [hlin] at hmul
  exact h1.add h2

private theorem witnessLoss_contDiff : ContDiff ℝ 1 witnessLoss := by
  let π₀ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let π₁ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  change ContDiff ℝ 1 (fun x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ (-2 : ℝ) * π₀ x + (1 / 2) * π₁ x ^ 2)
  exact (ContDiff.mul contDiff_const π₀.contDiff).add
    (ContDiff.mul contDiff_const (π₁.contDiff.pow 2))

private theorem witnessLoss_convexOn : ConvexOn ℝ univ witnessLoss := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change -2 * (a * x 0 + b * y 0) + (1 / 2) * (a * x 1 + b * y 1) ^ 2 ≤
    a * (-2 * x 0 + (1 / 2) * x 1 ^ 2) + b * (-2 * y 0 + (1 / 2) * y 1 ^ 2)
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  nlinarith [sq_nonneg (x 1 - y 1), mul_nonneg ha hb]

private theorem witnessLoss_coordGrad_zero (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    coordGrad witnessLoss x 0 = -2 := by
  rw [coordGrad_apply_eq_fderiv_single, (witnessLoss_hasFDerivAt x).fderiv]
  simp

private theorem witnessLoss_coordGrad_one (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :
    coordGrad witnessLoss x 1 = x 1 := by
  rw [coordGrad_apply_eq_fderiv_single, (witnessLoss_hasFDerivAt x).fderiv]
  simp

/-- Concrete non-vacuity witness on `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`: there exist a `C¹` globally
convex objective `L`, hyperparameters `0 < β₁ < β₂ < 1` and `0 < lam`, an antitone divergent
learning-rate schedule `η`, an initial point outside the feasible ball (`‖x 0‖ > lam⁻¹`), and a
zero-initialized `AdamW` rollout `(x, m, v)` converging to a point `xInf` with both active
nonzero-gradient and zero-gradient coordinates such that `IsNormBallKKT L lam xInf` and
`IsMinOn L (Metric.closedBall 0 lam⁻¹) xInf` hold. -/
theorem adamW_converges_to_kkt_witness :
    ∃ (L : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) → ℝ)
      (β₁ β₂ lam : ℝ) (η : ℕ → ℝ)
      (x m v : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))
      (xInf : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
      ContDiff ℝ 1 L ∧
      ConvexOn ℝ univ L ∧
      0 < lam ∧ 0 < β₁ ∧ β₁ < β₂ ∧ β₂ < 1 ∧
      (∀ t : ℕ, 1 ≤ t → 0 ≤ η t) ∧
      Antitone η ∧
      Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop ∧
      IsAdamWTraj L β₁ β₂ lam η x m v ∧
      lam⁻¹ < ‖x 0‖ ∧
      coordGrad L xInf 0 ≠ 0 ∧
      coordGrad L xInf 1 = 0 ∧
      Tendsto x atTop (𝓝 xInf) ∧
      IsNormBallKKT L lam xInf ∧
      IsMinOn L (Metric.closedBall 0 lam⁻¹) xInf := by
  let L := witnessLoss
  let β₁ : ℝ := 1 / 2
  let β₂ : ℝ := 3 / 4
  let lam : ℝ := 1
  let η : ℕ → ℝ := fun _ ↦ 1 / 2
  let x₀ : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![2, 0]
  let xInf : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![1, 0]
  let traj := adamWTraj L β₁ β₂ lam η x₀
  let x : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun t ↦ (traj t).1
  let m : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun t ↦ (traj t).2.1
  let v : ℕ → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := fun t ↦ (traj t).2.2
  have htraj : IsAdamWTraj L β₁ β₂ lam η x m v :=
    adamWTraj_isAdamWTraj L β₁ β₂ lam η x₀
  have hrec : IsAdamWRecurrence L β₁ β₂ lam η x m v := htraj.recurrence
  have hlam : 0 < lam := by norm_num [lam]
  have hβ₁ : 0 < β₁ := by norm_num [β₁]
  have hβ₁₂ : β₁ < β₂ := by norm_num [β₁, β₂]
  have hβ₂ : β₂ < 1 := by norm_num [β₂]
  have hη_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ η t := fun _ _ ↦ by norm_num [η]
  have hη_anti : Antitone η := antitone_const
  have hη_sum : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) atTop atTop := by
    have hsum_eq : (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, η t) = fun T : ℕ ↦ (T : ℝ) * (1 / 2) := by
      ext T
      simp [η]
    rw [hsum_eq]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hcoord1_zero : ∀ t : ℕ, x t 1 = 0 ∧ m t 1 = 0 ∧ v t 1 = 0 := by
    intro t
    induction t with
    | zero =>
      simp [x, m, v, traj, x₀]
    | succ t ih =>
      have hg1 : coordGrad L (x t) 1 = 0 := by
        rw [witnessLoss_coordGrad_one, ih.1]
      have hm1 : m (t + 1) 1 = 0 := by
        rw [hrec.m_succ t 1, ih.2.1, hg1]
        ring
      have hv1 : v (t + 1) 1 = 0 := by
        rw [hrec.v_succ t 1, ih.2.2, hg1]
        ring
      have hx1 : x (t + 1) 1 = 0 := by
        rw [hrec.x_succ t 1, ih.1, hm1, hv1, adamRatio_zero_left]
        ring
      exact ⟨hx1, hm1, hv1⟩
  have hx0_lim : Tendsto (fun t : ℕ ↦ x t 0) atTop (𝓝 1) := by
    have hg0 : Tendsto (fun t : ℕ ↦ coordGrad L (x t) 0) atTop (𝓝 (-2 : ℝ)) := by
      have hconst : (fun t : ℕ ↦ coordGrad L (x t) 0) = fun _ : ℕ ↦ (-2 : ℝ) := by
        ext t
        exact witnessLoss_coordGrad_zero (x t)
      rw [hconst]
      exact tendsto_const_nhds
    have hratio0 :=
      tendsto_adamRatio_of_tendsto_ne_zero
        (g := fun t ↦ coordGrad L (x t) 0) (m := fun t ↦ m t 0) (v := fun t ↦ v t 0)
        hβ₁.le (lt_trans hβ₁₂ hβ₂) (by norm_num [β₂] : (0 : ℝ) ≤ β₂) hβ₂
        (fun t ↦ hrec.m_succ t 0) (fun t ↦ hrec.v_succ t 0) hg0 (by norm_num)
    have hsign : (if (0 : ℝ) < -2 then (1 : ℝ) else -1) = -1 := by norm_num
    rw [hsign] at hratio0
    have hshift :
        Tendsto (fun t : ℕ ↦ -adamRatio (m (t + 1) 0) (v (t + 1) 0)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (hratio0.comp (tendsto_add_atTop_nat 1)).neg
    have hema_x0 : ∀ t : ℕ,
        x (t + 1) 0 = (1 / 2 : ℝ) * x t 0 + (1 - 1 / 2 : ℝ) *
          (-adamRatio (m (t + 1) 0) (v (t + 1) 0)) := by
      intro t
      rw [hrec.x_succ t 0]
      dsimp only [lam, η]
      ring
    exact tendsto_ema_of_tendsto (by norm_num) (by norm_num) hema_x0 hshift
  have hx1_lim : Tendsto (fun t : ℕ ↦ x t 1) atTop (𝓝 0) := by
    have hconst : (fun t : ℕ ↦ x t 1) = fun _ : ℕ ↦ (0 : ℝ) := by
      ext t
      exact (hcoord1_zero t).1
    rw [hconst]
    exact tendsto_const_nhds
  have hx_lim : Tendsto x atTop (𝓝 xInf) := by
    have hpi : Tendsto (fun t : ℕ ↦ (x t).ofLp) atTop (𝓝 xInf.ofLp) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa [xInf] using hx0_lim
      · simpa [xInf] using hx1_lim
    simpa only [Function.comp_def] using
      (PiLp.continuous_toLp ⊤ (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hpi
  have hx0_norm : lam⁻¹ < ‖x 0‖ := by
    have hge : |(x 0) 0| ≤ ‖x 0‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x 0) 0
    have hx0_eq : x 0 = x₀ := adamWTraj_x_zero L β₁ β₂ lam η x₀
    have hval : |(x 0) 0| = 2 := by
      rw [hx0_eq]
      simp [x₀]
    have hinv : lam⁻¹ = 1 := by norm_num [lam]
    linarith
  have hKKT : IsNormBallKKT L lam xInf :=
    isNormBallKKT_of_tendsto_isAdamWTraj_of_antitone hlam witnessLoss_contDiff
      hβ₁.le hβ₁₂.le hβ₂ hη_nn hη_anti hη_sum htraj hx_lim
  have hMin : IsMinOn L (Metric.closedBall 0 lam⁻¹) xInf :=
    isMinOn_of_tendsto_isAdamWTraj_of_convexOn_of_antitone hlam witnessLoss_convexOn
      witnessLoss_contDiff hβ₁.le hβ₁₂.le hβ₂ hη_nn hη_anti hη_sum htraj hx_lim
  refine ⟨L, β₁, β₂, lam, η, x, m, v, xInf,
    witnessLoss_contDiff, witnessLoss_convexOn,
    hlam, hβ₁, hβ₁₂, hβ₂, hη_nn, hη_anti, hη_sum, htraj, hx0_norm, ?_, ?_, hx_lim, hKKT, hMin⟩
  · rw [witnessLoss_coordGrad_zero]
    norm_num
  · rw [witnessLoss_coordGrad_one]
    simp [xInf]

end NonVacuityWitness

end Papers.arxiv_2404_04454

end

end
