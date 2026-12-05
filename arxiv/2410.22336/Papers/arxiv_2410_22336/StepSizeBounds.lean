module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Xia, Yanhao Zhang, Zhihan Zhu,
   "Lipschitz-free Projected Subgradient Method with Time-varying Step-size", arXiv:2410.22336,
   https://arxiv.org/abs/2410.22336, DOI: https://doi.org/10.1007/s40305-025-00629-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22336.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Size Monotonicity, Telescoping Descent, and Discrete Power-Sum Bounds

Intermediate inequalities for `arXiv:2410.22336` (Xia, Zhang, Zhu):

- Bounds and monotonicity for `cumGradScale`, `lipschitzFreeStepSize`, and the weight-to-stepsize
  ratio `weakErgodicWeight R a g k s / lipschitzFreeStepSize R a g s` (`\eqref{Monetone}`).
- One-step subgradient + metric projection descent inequality (`\eqref{ineq1}`) and weighted
  telescoping sum bound (`\eqref{sum}`).
- Discrete power-sum and harmonic comparison bounds for `s^{-1/2}`, `s^{-1}`, `s^{k/2}`, and
  `s^{(k-1)/2}`.
-/

public section

namespace Papers.arxiv_2410_22336

open Finset
open scoped RealInnerProductSpace

section StepSizeMonotonicity

variable {H : Type*} [NormedAddCommGroup H]

/-- Lower bound `‖g j‖ * j^{(1-a)/2} ≤ cumGradScale a g s` for `j ∈ Icc 1 s`. -/
theorem mul_rpow_le_cumGradScale (a : ℝ) (g : ℕ → H) {s j : ℕ} (hj : j ∈ Icc 1 s) :
    ‖g j‖ * (j : ℝ) ^ ((1 - a) / 2) ≤ cumGradScale a g s := by
  have hs : 1 ≤ s := (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2
  rw [cumGradScale_eq_maxWeightedSubgradNorm a g hs, maxWeightedSubgradNorm_def]
  simp only [hs, ↓reduceDIte]
  exact le_sup' (fun i ↦ ‖g i‖ * (i : ℝ) ^ ((1 - a) / 2)) hj

/-- `cumGradScale a g s` is strictly positive whenever some `j ∈ Icc 1 s` has `g j ≠ 0`. -/
theorem cumGradScale_pos_of_exists_ne_zero (a : ℝ) (g : ℕ → H) {s : ℕ}
    (hex : ∃ j ∈ Icc 1 s, g j ≠ 0) : 0 < cumGradScale a g s := by
  obtain ⟨j, hj, hgj⟩ := hex
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : 0 < ‖g j‖ * (j : ℝ) ^ ((1 - a) / 2) :=
    mul_pos (norm_pos_iff.mpr hgj) (Real.rpow_pos_of_pos hj_pos _)
  exact hterm.trans_le (mul_rpow_le_cumGradScale a g hj)

/-- Upper bound `cumGradScale a g s ≤ maxSubgradNorm g t * s^{(1-a)/2}` for `a ≤ 1` and
`s ∈ Icc 1 t`. -/
theorem cumGradScale_le_maxSubgradNorm_mul {a : ℝ} (ha : a ≤ 1) (g : ℕ → H) {t s : ℕ}
    (hs : s ∈ Icc 1 t) :
    cumGradScale a g s ≤ maxSubgradNorm g t * (s : ℝ) ^ ((1 - a) / 2) := by
  have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
  have hst : s ≤ t := (mem_Icc.mp hs).2
  rw [cumGradScale_eq_maxWeightedSubgradNorm a g hs1, maxWeightedSubgradNorm_def]
  simp only [hs1, ↓reduceDIte, sup'_le_iff]
  intro j hj
  have hj_mem : j ∈ Icc 1 t := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hst⟩
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjs : (j : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (mem_Icc.mp hj).2
  have hexp : 0 ≤ (1 - a) / 2 := by linarith
  have hnorm : ‖g j‖ ≤ maxSubgradNorm g t := norm_le_maxSubgradNorm g hj_mem
  have hrpow : (j : ℝ) ^ ((1 - a) / 2) ≤ (s : ℝ) ^ ((1 - a) / 2) :=
    Real.rpow_le_rpow hj_nonneg hjs hexp
  exact mul_le_mul hnorm hrpow (Real.rpow_nonneg hj_nonneg _) (maxSubgradNorm_nonneg g t)

/-- `lipschitzFreeStepSize R a g s` is nonnegative when `0 ≤ R`. -/
theorem lipschitzFreeStepSize_nonneg {R : ℝ} (hR : 0 ≤ R) (a : ℝ) (g : ℕ → H) (s : ℕ) :
    0 ≤ lipschitzFreeStepSize R a g s := by
  rw [lipschitzFreeStepSize_def]
  exact div_nonneg hR
    (mul_nonneg (cumGradScale_nonneg a g s) (Real.rpow_nonneg (Nat.cast_nonneg s) _))

/-- `lipschitzFreeStepSize R a g s` is strictly positive when `0 < R`, `1 ≤ s`, and
`0 < cumGradScale a g s`. -/
theorem lipschitzFreeStepSize_pos {R : ℝ} (hR : 0 < R) (a : ℝ) (g : ℕ → H) {s : ℕ} (hs : 1 ≤ s)
    (hG : 0 < cumGradScale a g s) : 0 < lipschitzFreeStepSize R a g s := by
  rw [lipschitzFreeStepSize_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos hR (mul_pos hG (Real.rpow_pos_of_pos hs_pos _))

/-- For `0 ≤ R`, `0 ≤ a`, and `1 ≤ s₁ ≤ s₂` with `0 < cumGradScale a g s₁`, the step-size
sequence `lipschitzFreeStepSize R a g` is nonincreasing: `η_{s₂} ≤ η_{s₁}`. -/
theorem lipschitzFreeStepSize_anti {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (g : ℕ → H) {s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) (hG₁ : 0 < cumGradScale a g s₁) :
    lipschitzFreeStepSize R a g s₂ ≤ lipschitzFreeStepSize R a g s₁ := by
  rw [lipschitzFreeStepSize_def, lipschitzFreeStepSize_def]
  have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden₁_pos : 0 < cumGradScale a g s₁ * (s₁ : ℝ) ^ (a / 2) :=
    mul_pos hG₁ (Real.rpow_pos_of_pos hs₁_pos _)
  have hG_le : cumGradScale a g s₁ ≤ cumGradScale a g s₂ := cumGradScale_mono a g hs
  have hrpow_le : (s₁ : ℝ) ^ (a / 2) ≤ (s₂ : ℝ) ^ (a / 2) :=
    Real.rpow_le_rpow hs₁_pos.le (Nat.cast_le.mpr hs) (by linarith)
  have hden_le :
      cumGradScale a g s₁ * (s₁ : ℝ) ^ (a / 2) ≤ cumGradScale a g s₂ * (s₂ : ℝ) ^ (a / 2) :=
    mul_le_mul hG_le hrpow_le (Real.rpow_nonneg hs₁_pos.le _) (cumGradScale_nonneg a g s₂)
  exact div_le_div_of_nonneg_left hR hden₁_pos hden_le

/-- `weakErgodicWeight R a g k s` is nonnegative when `0 ≤ R`. -/
theorem weakErgodicWeight_nonneg {R : ℝ} (hR : 0 ≤ R) (a : ℝ) (g : ℕ → H) (k : ℝ) (s : ℕ) :
    0 ≤ weakErgodicWeight R a g k s := by
  rw [weakErgodicWeight_def]
  split_ifs with hk
  · exact one_div_nonneg.mpr (Real.rpow_nonneg (lipschitzFreeStepSize_nonneg hR a g s) _)
  · exact Real.rpow_nonneg (Nat.cast_nonneg s) _

/-- `weakErgodicWeight R a g k s` is strictly positive when `0 < R`, `1 ≤ s`, and
`0 < cumGradScale a g s`. -/
theorem weakErgodicWeight_pos {R : ℝ} (hR : 0 < R) (a : ℝ) (g : ℕ → H) (k : ℝ) {s : ℕ}
    (hs : 1 ≤ s) (hG : 0 < cumGradScale a g s) : 0 < weakErgodicWeight R a g k s := by
  rw [weakErgodicWeight_def]
  split_ifs with hk
  · exact one_div_pos.mpr (Real.rpow_pos_of_pos (lipschitzFreeStepSize_pos hR a g hs hG) _)
  · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _

/-- Monotonicity of `w_s^{(k)} / η_s` (`\eqref{Monetone}`): for `0 < R`, `0 ≤ a`, `-1 ≤ k`,
`2 ≤ s`, and `0 < cumGradScale a g (s - 1)`,
`w_{s-1}^{(k)} / η_{s-1} ≤ w_s^{(k)} / η_s`. -/
theorem weakErgodicWeight_div_stepSize_mono {R a k : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hk : -1 ≤ k)
    (g : ℕ → H) {s : ℕ} (hs : 2 ≤ s) (hG : 0 < cumGradScale a g (s - 1)) :
    weakErgodicWeight R a g k (s - 1) / lipschitzFreeStepSize R a g (s - 1) ≤
      weakErgodicWeight R a g k s / lipschitzFreeStepSize R a g s := by
  set η₁ := lipschitzFreeStepSize R a g (s - 1)
  set η₂ := lipschitzFreeStepSize R a g s
  have hs1 : 1 ≤ s - 1 := by omega
  have hη₁_pos : 0 < η₁ := lipschitzFreeStepSize_pos hR a g hs1 hG
  have hη₂_pos : 0 < η₂ :=
    lipschitzFreeStepSize_pos hR a g (by omega) (hG.trans_le (cumGradScale_mono a g (by omega)))
  have hη_le : η₂ ≤ η₁ := lipschitzFreeStepSize_anti hR.le ha g hs1 (by omega) hG
  by_cases hk0 : k ≤ 0
  · rw [weakErgodicWeight_of_le_zero R a g hk0 (s - 1), weakErgodicWeight_of_le_zero R a g hk0 s]
    have h1 : (1 / η₁ ^ k) / η₁ = (η₁⁻¹) ^ (k + 1) := by
      rw [one_div, ← Real.inv_rpow hη₁_pos.le, div_eq_mul_inv,
        Real.rpow_add_one (inv_ne_zero hη₁_pos.ne')]
    have h2 : (1 / η₂ ^ k) / η₂ = (η₂⁻¹) ^ (k + 1) := by
      rw [one_div, ← Real.inv_rpow hη₂_pos.le, div_eq_mul_inv,
        Real.rpow_add_one (inv_ne_zero hη₂_pos.ne')]
    rw [h1, h2]
    have hinv_le : η₁⁻¹ ≤ η₂⁻¹ := inv_anti₀ hη₂_pos hη_le
    exact Real.rpow_le_rpow (inv_nonneg.mpr hη₁_pos.le) hinv_le (by linarith)
  · push Not at hk0
    rw [weakErgodicWeight_of_pos R a g hk0 (s - 1), weakErgodicWeight_of_pos R a g hk0 s]
    have hrpow_le : ((s - 1 : ℕ) : ℝ) ^ (k / 2) ≤ (s : ℝ) ^ (k / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by linarith)
    exact div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg s) _) hrpow_le hη₂_pos hη_le

end StepSizeMonotonicity

section OneStepAndTelescoping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step subgradient + metric projection descent bound (`\eqref{ineq1}`):
if `g_s ∈ ∂f(x_s)`, `x_{s+1} = projOn 𝒳 (x_s - η_s • g_s)`, `x^* ∈ 𝒳`, and `0 < η_s`, then
`f(x_s) - f(x^*) ≤ (1 / (2 η_s)) (‖x_s - x^*‖^2 - ‖x_{s+1} - x^*‖^2) + (η_s / 2) ‖g_s‖^2`. -/
theorem subgrad_proj_step_le {f : H → ℝ} {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) {xStar x_s g_s x_next : H}
    (hxStar : xStar ∈ 𝒳) (hg : g_s ∈ convexSubdiff f x_s) {η_s : ℝ} (hη : 0 < η_s)
    (hnext : x_next = projOn 𝒳 (x_s - η_s • g_s)) :
    f x_s - f xStar ≤
      (1 / (2 * η_s)) * (‖x_s - xStar‖ ^ 2 - ‖x_next - xStar‖ ^ 2) + (η_s / 2) * ‖g_s‖ ^ 2 := by
  set y_next := x_s - η_s • g_s
  have hsub : f x_s - f xStar ≤ ⟪g_s, x_s - xStar⟫ := by
    have h1 := (mem_convexSubdiff_iff.mp hg) xStar
    have h2 : ⟪xStar - x_s, g_s⟫ = -⟪g_s, x_s - xStar⟫ := by
      rw [real_inner_comm, show xStar - x_s = -(x_s - xStar) by abel, inner_neg_right]
    linarith
  have hinner_id :
      ⟪g_s, x_s - xStar⟫ =
        (1 / (2 * η_s)) * (‖x_s - xStar‖ ^ 2 - ‖y_next - xStar‖ ^ 2) + (η_s / 2) * ‖g_s‖ ^ 2 := by
    have hsq :
        ‖y_next - xStar‖ ^ 2 =
          ‖x_s - xStar‖ ^ 2 - 2 * η_s * ⟪g_s, x_s - xStar⟫ + η_s ^ 2 * ‖g_s‖ ^ 2 := by
      have hrew : y_next - xStar = (x_s - xStar) - η_s • g_s := by dsimp [y_next]; abel
      rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le,
        real_inner_comm]
      ring
    have hη_ne : η_s ≠ 0 := hη.ne'
    rw [hsq]
    field_simp
    ring
  have hproj : ‖x_next - xStar‖ ^ 2 ≤ ‖y_next - xStar‖ ^ 2 := by
    rw [hnext]
    exact norm_projOn_sub_sq_le h𝒳_ne h𝒳_closed h𝒳_conv y_next hxStar
  have hcoeff_nonneg : 0 ≤ 1 / (2 * η_s) := by positivity
  have hproj_scaled :
      (1 / (2 * η_s)) * (‖x_s - xStar‖ ^ 2 - ‖y_next - xStar‖ ^ 2) ≤
        (1 / (2 * η_s)) * (‖x_s - xStar‖ ^ 2 - ‖x_next - xStar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoeff_nonneg
  linarith

/-- Weighted telescoping sum bound (`\eqref{sum}`) over `s ∈ Icc r t` (`1 ≤ r ≤ t`):
when `0 < η s`, `0 ≤ w s`, `w s / η s` is nondecreasing on `Icc r t`, and `‖x s - xStar‖ ≤ R` for
all `s ∈ Icc r t`,
`∑ s ∈ Icc r t, w s * (f (x s) - f xStar) ≤
  (R^2 * w t) / (2 * η t) + ∑ s ∈ Icc r t, (w s * η s / 2) * ‖g s‖^2`. -/
theorem weighted_telescoping_bound {f : H → ℝ} {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) {xStar : H} (hxStar : xStar ∈ 𝒳)
    {R : ℝ} (hR : 0 ≤ R) {η w : ℕ → ℝ} {g x : ℕ → H} {r t : ℕ} (hrt : r ≤ t)
    (hη_pos : ∀ s ∈ Icc r t, 0 < η s) (hw_nonneg : ∀ s ∈ Icc r t, 0 ≤ w s)
    (hmono : ∀ s ∈ Icc (r + 1) t, w (s - 1) / η (s - 1) ≤ w s / η s)
    (hball : ∀ s ∈ Icc r t, ‖x s - xStar‖ ≤ R)
    (hstep : ∀ s ∈ Icc r t, g s ∈ convexSubdiff f (x s) ∧ x (s + 1) = projOn 𝒳 (x s - η s • g s)) :
    ∑ s ∈ Icc r t, w s * (f (x s) - f xStar) ≤
      (R ^ 2 * w t) / (2 * η t) + ∑ s ∈ Icc r t, (w s * η s / 2) * ‖g s‖ ^ 2 := by
  suffices hinv :
      ∑ s ∈ Icc r t, w s * (f (x s) - f xStar) ≤
        (R ^ 2 * w t) / (2 * η t) - (w t / (2 * η t)) * ‖x (t + 1) - xStar‖ ^ 2 +
          ∑ s ∈ Icc r t, (w s * η s / 2) * ‖g s‖ ^ 2 by
    have hrem : 0 ≤ (w t / (2 * η t)) * ‖x (t + 1) - xStar‖ ^ 2 := by
      have ht_mem : t ∈ Icc r t := mem_Icc.mpr ⟨hrt, le_rfl⟩
      have := hw_nonneg t ht_mem
      have := hη_pos t ht_mem
      positivity
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrt
  induction m with
  | zero =>
    simp only [add_zero, Icc_self, sum_singleton]
    have hr_mem : r ∈ Icc r r := mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    have h1 := subgrad_proj_step_le h𝒳_ne h𝒳_closed h𝒳_conv hxStar (hstep r hr_mem).1
      (hη_pos r hr_mem) (hstep r hr_mem).2
    have h2 := mul_le_mul_of_nonneg_left h1 (hw_nonneg r hr_mem)
    have hxr_sq : ‖x r - xStar‖ ^ 2 ≤ R ^ 2 := by
      have := hball r hr_mem
      nlinarith [norm_nonneg (x r - xStar)]
    have hcoeff : 0 ≤ w r / (2 * η r) :=
      div_nonneg (hw_nonneg r hr_mem) (by linarith [hη_pos r hr_mem])
    have halg :
        w r * ((1 / (2 * η r)) * (‖x r - xStar‖ ^ 2 - ‖x (r + 1) - xStar‖ ^ 2) +
            (η r / 2) * ‖g r‖ ^ 2) =
          (w r / (2 * η r)) * ‖x r - xStar‖ ^ 2 - (w r / (2 * η r)) * ‖x (r + 1) - xStar‖ ^ 2 +
            (w r * η r / 2) * ‖g r‖ ^ 2 := by
      ring
    have hR_bound : (w r / (2 * η r)) * ‖x r - xStar‖ ^ 2 ≤ (R ^ 2 * w r) / (2 * η r) := by
      calc (w r / (2 * η r)) * ‖x r - xStar‖ ^ 2
          ≤ (w r / (2 * η r)) * R ^ 2 := mul_le_mul_of_nonneg_left hxr_sq hcoeff
        _ = (R ^ 2 * w r) / (2 * η r) := by ring
    linarith
  | succ m ih =>
    set u := r + m
    have hru : r ≤ u := Nat.le_add_right r m
    have h_sub : ∀ s ∈ Icc r u, s ∈ Icc r (u + 1) := fun s hs ↦
      mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.le_succ u)⟩
    have ih' := ih hru (fun s hs ↦ hη_pos s (h_sub s hs)) (fun s hs ↦ hw_nonneg s (h_sub s hs))
      (fun s hs ↦ hmono s
        (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.le_succ u)⟩))
      (fun s hs ↦ hball s (h_sub s hs)) (fun s hs ↦ hstep s (h_sub s hs))
    rw [show r + (m + 1) = u + 1 by ring, sum_Icc_succ_top (by omega : r ≤ u + 1),
      sum_Icc_succ_top (by omega : r ≤ u + 1)]
    have hu1_mem : u + 1 ∈ Icc r (u + 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hstep_u1 := subgrad_proj_step_le h𝒳_ne h𝒳_closed h𝒳_conv hxStar (hstep (u + 1) hu1_mem).1
      (hη_pos (u + 1) hu1_mem) (hstep (u + 1) hu1_mem).2
    have hstep_scaled := mul_le_mul_of_nonneg_left hstep_u1 (hw_nonneg (u + 1) hu1_mem)
    have hmono_u1 : w u / η u ≤ w (u + 1) / η (u + 1) := by
      have h := hmono (u + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      simpa using h
    have hdiff_nonneg : 0 ≤ (w (u + 1) / (2 * η (u + 1)) - w u / (2 * η u)) := by
      have hhalf :
          w (u + 1) / (2 * η (u + 1)) - w u / (2 * η u) =
            (1 / 2) * (w (u + 1) / η (u + 1) - w u / η u) := by
        ring
      linarith
    have hxu1_sq : ‖x (u + 1) - xStar‖ ^ 2 ≤ R ^ 2 := by
      have := hball (u + 1) hu1_mem
      nlinarith [norm_nonneg (x (u + 1) - xStar)]
    have hjump :
        (w (u + 1) / (2 * η (u + 1)) - w u / (2 * η u)) * ‖x (u + 1) - xStar‖ ^ 2 ≤
          (w (u + 1) / (2 * η (u + 1)) - w u / (2 * η u)) * R ^ 2 :=
      mul_le_mul_of_nonneg_left hxu1_sq hdiff_nonneg
    have halg1 :
        w (u + 1) *
            ((1 / (2 * η (u + 1))) *
                (‖x (u + 1) - xStar‖ ^ 2 - ‖x (u + 1 + 1) - xStar‖ ^ 2) +
              (η (u + 1) / 2) * ‖g (u + 1)‖ ^ 2) =
          (w (u + 1) / (2 * η (u + 1))) * ‖x (u + 1) - xStar‖ ^ 2 -
            (w (u + 1) / (2 * η (u + 1))) * ‖x (u + 1 + 1) - xStar‖ ^ 2 +
            (w (u + 1) * η (u + 1) / 2) * ‖g (u + 1)‖ ^ 2 := by
      ring
    have halg2 :
        (R ^ 2 * w u) / (2 * η u) + (w (u + 1) / (2 * η (u + 1)) - w u / (2 * η u)) * R ^ 2 =
          (R ^ 2 * w (u + 1)) / (2 * η (u + 1)) := by
      ring
    linarith

end OneStepAndTelescoping

section DiscretePowerSums

/-- Upper bound `∑_{s=1}^t s^{-1/2} ≤ 2 √t` (used in Theorem 1, line 316). -/
theorem sum_rpow_neg_half_le (t : ℕ) :
    ∑ s ∈ Icc 1 t, (s : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_t_le : Real.sqrt (t : ℝ) ≤ Real.sqrt ((t + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
    have hsqrt_pos : 0 < Real.sqrt ((t + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr ht1_pos
    have hdiff_mul :
        (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt (t : ℝ)) *
          (Real.sqrt ((t + 1 : ℕ) : ℝ) + Real.sqrt (t : ℝ)) = 1 := by
      have hsq1 : Real.sqrt ((t + 1 : ℕ) : ℝ) ^ 2 = ((t + 1 : ℕ) : ℝ) := Real.sq_sqrt ht1_pos.le
      have hsq0 : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
      have hsub1 : ((t + 1 : ℕ) : ℝ) - (t : ℝ) = 1 := by push_cast; ring
      nlinarith
    have hsum_pos : 0 < Real.sqrt ((t + 1 : ℕ) : ℝ) + Real.sqrt (t : ℝ) := by
      linarith [Real.sqrt_nonneg (t : ℝ)]
    have hdiff_pos : 0 < Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt (t : ℝ) := by
      nlinarith
    have hstep :
        ((t + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) ≤
          2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt (t : ℝ)) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht1_pos.le,
        ← Real.sqrt_eq_rpow, inv_le_comm₀ hsqrt_pos (by linarith)]
      have hdiv :
          (2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - Real.sqrt (t : ℝ)))⁻¹ =
            (Real.sqrt ((t + 1 : ℕ) : ℝ) + Real.sqrt (t : ℝ)) / 2 := by
        field_simp
        linarith
      rw [hdiv]
      linarith
    linarith

/-- Lower bound `2 (√(t + 1) - 1) ≤ ∑_{s=1}^t s^{-1/2}` (used in `\eqref{Nessub}` / Remark 6). -/
theorem two_mul_sqrt_sub_one_le_sum_rpow_neg_half (t : ℕ) :
    2 * (Real.sqrt ((t + 1 : ℕ) : ℝ) - 1) ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (-1 / 2 : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht2_pos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_le : Real.sqrt ((t + 1 : ℕ) : ℝ) ≤ Real.sqrt ((t + 2 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
    have hsqrt_pos : 0 < Real.sqrt ((t + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr ht1_pos
    have hdiff_mul :
        (Real.sqrt ((t + 2 : ℕ) : ℝ) - Real.sqrt ((t + 1 : ℕ) : ℝ)) *
          (Real.sqrt ((t + 2 : ℕ) : ℝ) + Real.sqrt ((t + 1 : ℕ) : ℝ)) = 1 := by
      have hsq2 : Real.sqrt ((t + 2 : ℕ) : ℝ) ^ 2 = ((t + 2 : ℕ) : ℝ) := Real.sq_sqrt ht2_pos.le
      have hsq1 : Real.sqrt ((t + 1 : ℕ) : ℝ) ^ 2 = ((t + 1 : ℕ) : ℝ) := Real.sq_sqrt ht1_pos.le
      have hsub1 : ((t + 2 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      nlinarith
    have hdiff_pos : 0 < Real.sqrt ((t + 2 : ℕ) : ℝ) - Real.sqrt ((t + 1 : ℕ) : ℝ) := by
      nlinarith [Real.sqrt_nonneg ((t + 2 : ℕ) : ℝ)]
    have hstep :
        2 * (Real.sqrt ((t + 2 : ℕ) : ℝ) - Real.sqrt ((t + 1 : ℕ) : ℝ)) ≤
          ((t + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht1_pos.le,
        ← Real.sqrt_eq_rpow, le_inv_comm₀ (by linarith) hsqrt_pos]
      have hdiv :
          (2 * (Real.sqrt ((t + 2 : ℕ) : ℝ) - Real.sqrt ((t + 1 : ℕ) : ℝ)))⁻¹ =
            (Real.sqrt ((t + 2 : ℕ) : ℝ) + Real.sqrt ((t + 1 : ℕ) : ℝ)) / 2 := by
        field_simp
        linarith
      rw [hdiv]
      linarith
    linarith

/-- Harmonic series upper bound `∑_{s=1}^t s⁻¹ ≤ 1 + Real.log t` for `1 ≤ t`
(used in `\eqref{Nessub}` / Remark 6). -/
theorem sum_inv_le_one_add_log {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Icc 1 t, (s : ℝ)⁻¹ ≤ 1 + Real.log (t : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by ring, sum_Icc_succ_top (by omega : 1 ≤ (1 + m) + 1)]
    have ih' := ih (by omega)
    set u := 1 + m
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio_pos : 0 < (u : ℝ) / ((u + 1 : ℕ) : ℝ) := div_pos hu_pos hu1_pos
    have hlog := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div hu_pos.ne' hu1_pos.ne'] at hlog
    have hstep : (((u + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) := by
      have hrew : (u : ℝ) / ((u + 1 : ℕ) : ℝ) - 1 = -(((u + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast
        field_simp
        ring
      linarith
    linarith

/-- Lower bound `2^{-(k+1)/2} * t^{(k+1)/2} ≤ ∑_{s=1}^t s^{k/2}` for `k > -1` and `1 ≤ t`
(used in Remark 8). -/
theorem two_rpow_mul_rpow_le_sum_rpow_half {k : ℝ} (hk : -1 < k) {t : ℕ} (ht : 1 ≤ t) :
    (2 : ℝ) ^ (-(k + 1) / 2) * (t : ℝ) ^ ((k + 1) / 2) ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := by
  by_cases hk0 : 0 ≤ k
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · simp only [Icc_self, sum_singleton, Nat.cast_one, Real.one_rpow, mul_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    · set m := t / 2
      have hm1 : 1 ≤ m := by omega
      have hmt : m < t := by omega
      have hsub : Icc (m + 1) t ⊆ Icc 1 t := fun s hs ↦
        mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega, (mem_Icc.mp hs).2⟩
      have hsum_ge :
          ∑ s ∈ Icc (m + 1) t, (s : ℝ) ^ (k / 2) ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) :=
        sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) _
      have hhalf_le : (t : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
        have : t ≤ 2 * m + 1 := by omega
        have : (t : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
        push_cast
        linarith
      have hterm : ∀ s ∈ Icc (m + 1) t, ((t : ℝ) / 2) ^ (k / 2) ≤ (s : ℝ) ^ (k / 2) := by
        intro s hs
        have hms : ((m + 1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (mem_Icc.mp hs).1
        exact Real.rpow_le_rpow (by positivity) (hhalf_le.trans hms) (by linarith)
      have hcard : (t : ℝ) / 2 ≤ ((t - m : ℕ) : ℝ) := by
        have : t ≤ 2 * (t - m) := by omega
        have : (t : ℝ) ≤ 2 * ((t - m : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hhalf_ge1 : (1 : ℝ) ≤ (t : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
        linarith
      have hsqrt_ge1 : (1 : ℝ) ≤ ((t : ℝ) / 2) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow hhalf_ge1 (by norm_num)
      calc (2 : ℝ) ^ (-(k + 1) / 2) * (t : ℝ) ^ ((k + 1) / 2)
          = ((t : ℝ) / 2) ^ ((k + 1) / 2) := by
            have h1 : (2 : ℝ) ^ (-(k + 1) / 2) = ((2 : ℝ)⁻¹) ^ ((k + 1) / 2) := by
              rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 1
              ring
            rw [h1, mul_comm, ← Real.mul_rpow ht_pos.le (by positivity), ← div_eq_mul_inv]
        _ = ((t : ℝ) / 2) ^ (1 / 2 : ℝ) * ((t : ℝ) / 2) ^ (k / 2) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1
            ring
        _ ≤ ((t : ℝ) / 2) * ((t : ℝ) / 2) ^ (k / 2) := by
            have : ((t : ℝ) / 2) ^ (1 / 2 : ℝ) ≤ (t : ℝ) / 2 := by
              calc ((t : ℝ) / 2) ^ (1 / 2 : ℝ)
                  ≤ ((t : ℝ) / 2) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hhalf_ge1 (by norm_num)
                _ = (t : ℝ) / 2 := Real.rpow_one _
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (by positivity) _)
        _ ≤ ((t - m : ℕ) : ℝ) * ((t : ℝ) / 2) ^ (k / 2) :=
            mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)
        _ = ∑ _s ∈ Icc (m + 1) t, ((t : ℝ) / 2) ^ (k / 2) := by
            simp [Nat.card_Icc]
        _ ≤ ∑ s ∈ Icc (m + 1) t, (s : ℝ) ^ (k / 2) := sum_le_sum hterm
        _ ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := hsum_ge
  · push Not at hk0
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hsum_ge : (t : ℝ) ^ ((k + 1) / 2) ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := by
      have hterm : ∀ s ∈ Icc 1 t, (t : ℝ) ^ (k / 2) ≤ (s : ℝ) ^ (k / 2) := by
        intro s hs
        have hs_pos : (0 : ℝ) < (s : ℝ) :=
          Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)
        exact Real.rpow_le_rpow_of_nonpos hs_pos (Nat.cast_le.mpr (mem_Icc.mp hs).2) (by linarith)
      calc (t : ℝ) ^ ((k + 1) / 2)
          = (t : ℝ) ^ (1 / 2 : ℝ) * (t : ℝ) ^ (k / 2) := by
            rw [← Real.rpow_add ht_pos]
            congr 1
            ring
        _ ≤ (t : ℝ) * (t : ℝ) ^ (k / 2) := by
            have : (t : ℝ) ^ (1 / 2 : ℝ) ≤ (t : ℝ) := by
              calc (t : ℝ) ^ (1 / 2 : ℝ)
                  ≤ (t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
                _ = (t : ℝ) := Real.rpow_one _
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ht_pos.le _)
        _ = ∑ _s ∈ Icc 1 t, (t : ℝ) ^ (k / 2) := by simp [Nat.card_Icc]
        _ ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := sum_le_sum hterm
    have hle1 : (2 : ℝ) ^ (-(k + 1) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc (2 : ℝ) ^ (-(k + 1) / 2) * (t : ℝ) ^ ((k + 1) / 2)
        ≤ 1 * (t : ℝ) ^ ((k + 1) / 2) :=
          mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg ht_pos.le _)
      _ = (t : ℝ) ^ ((k + 1) / 2) := one_mul _
      _ ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := hsum_ge

/-- Upper bound `∑_{s=1}^t s^{(k-1)/2} ≤ max (2 / (k + 1)) 1 * t^{(k+1)/2}` for `k > -1` and
`1 ≤ t` (used in Remark 8). -/
theorem sum_rpow_sub_one_half_le {k : ℝ} (hk : -1 < k) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) ≤ max (2 / (k + 1)) 1 * (t : ℝ) ^ ((k + 1) / 2) := by
  by_cases hk1 : k ≤ 1
  · have hmul_le :
        ((k + 1) / 2) * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) ≤ (t : ℝ) ^ ((k + 1) / 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction m with
      | zero =>
        simp
        linarith
      | succ m ih =>
        rw [show 1 + (m + 1) = (1 + m) + 1 by ring,
          sum_Icc_succ_top (by omega : 1 ≤ (1 + m) + 1)]
        have ih' := ih (by omega)
        set u := 1 + m
        have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
        have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        set q : ℝ := (k + 1) / 2
        have hq0 : 0 ≤ q := by dsimp [q]; linarith
        have hq1 : q ≤ 1 := by dsimp [q]; linarith
        have hgm := Real.geom_mean_le_arith_mean2_weighted hq0 (by linarith : 0 ≤ 1 - q)
          (div_nonneg hu_pos.le hu1_pos.le) zero_le_one (by ring : q + (1 - q) = 1)
        simp only [Real.one_rpow, mul_one] at hgm
        rw [Real.div_rpow hu_pos.le hu1_pos.le,
          div_le_iff₀ (Real.rpow_pos_of_pos hu1_pos q)] at hgm
        have hexp_eq :
            ((u + 1 : ℕ) : ℝ) ^ q = ((u + 1 : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) ^ ((k - 1) / 2) := by
          have : q = ((k - 1) / 2) + 1 := by dsimp [q]; ring
          rw [this, Real.rpow_add_one hu1_pos.ne']
          ring
        have hstep :
            q * ((u + 1 : ℕ) : ℝ) ^ ((k - 1) / 2) ≤ ((u + 1 : ℕ) : ℝ) ^ q - (u : ℝ) ^ q := by
          have hgm_expanded :
              (u : ℝ) ^ q ≤
                (q * (u : ℝ) + (1 - q) * ((u + 1 : ℕ) : ℝ)) *
                  ((u + 1 : ℕ) : ℝ) ^ ((k - 1) / 2) := by
            calc (u : ℝ) ^ q
                ≤ (q * ((u : ℝ) / ((u + 1 : ℕ) : ℝ)) + (1 - q)) * ((u + 1 : ℕ) : ℝ) ^ q := hgm
              _ = (q * ((u : ℝ) / ((u + 1 : ℕ) : ℝ)) + (1 - q)) *
                    (((u + 1 : ℕ) : ℝ) * ((u + 1 : ℕ) : ℝ) ^ ((k - 1) / 2)) := by rw [hexp_eq]
              _ = (q * (u : ℝ) + (1 - q) * ((u + 1 : ℕ) : ℝ)) *
                    ((u + 1 : ℕ) : ℝ) ^ ((k - 1) / 2) := by
                  field_simp [hu1_pos.ne']
          have hdiff_id :
              ((u + 1 : ℕ) : ℝ) ^ q -
                (q * (u : ℝ) + (1 - q) * ((u + 1 : ℕ) : ℝ)) *
                  ((u + 1 : ℕ) : ℝ) ^ ((k - 1) / 2) =
                q * (((u + 1 : ℕ) : ℝ) - (u : ℝ)) * ((u + 1 : ℕ) : ℝ) ^ ((k - 1) / 2) := by
            rw [hexp_eq]
            ring
          have hsub1 : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by push_cast; ring
          rw [hsub1, mul_one] at hdiff_id
          linarith
        rw [mul_add]
        dsimp [q] at hstep ih' ⊢
        linarith
    have hk1_pos : 0 < k + 1 := by linarith
    have hdiv :
        ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) ≤ (2 / (k + 1)) * (t : ℝ) ^ ((k + 1) / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk1_pos]
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg t) _))
  · push Not at hk1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_le : ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) ≤ (t : ℝ) ^ ((k + 1) / 2) := by
      have hterm : ∀ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) ≤ (t : ℝ) ^ ((k - 1) / 2) := by
        intro s hs
        exact Real.rpow_le_rpow (Nat.cast_nonneg s)
          (Nat.cast_le.mpr (mem_Icc.mp hs).2) (by linarith)
      calc ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)
          ≤ ∑ _s ∈ Icc 1 t, (t : ℝ) ^ ((k - 1) / 2) := sum_le_sum hterm
        _ = (t : ℝ) * (t : ℝ) ^ ((k - 1) / 2) := by simp [Nat.card_Icc]
        _ = (t : ℝ) ^ ((k + 1) / 2) := by
            rw [show (k + 1) / 2 = (k - 1) / 2 + 1 by ring, Real.rpow_add_one ht_pos.ne']
            ring
    exact hsum_le.trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_right (2 / (k + 1)) 1)
        (Real.rpow_nonneg ht_pos.le _))

end DiscretePowerSums

end Papers.arxiv_2410_22336

end
