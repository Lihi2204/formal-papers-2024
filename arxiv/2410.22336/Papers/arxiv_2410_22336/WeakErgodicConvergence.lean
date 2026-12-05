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

public import Papers.arxiv_2410_22336.StepSizeBounds

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Ergodic and Weak Ergodic Convergence Theorems

Main convergence theorems of Yong Xia, Yanhao Zhang, and Zhihan Zhu,
*Lipschitz-free Projected Subgradient Method with Time-varying Step-size* (`arXiv:2410.22336`):

- **Theorem 2**: `weak_ergodic_convergence_hilbert` (in any real Hilbert
  space) and `weak_ergodic_convergence` (in `EuclideanSpace ℝ (Fin n)`), proving for every fixed
  `a ∈ [0, 1]` and `k ≥ -1` the weak ergodic bound (`\eqref{WeakConvergence}`):
  $$f\left(\frac{\sum_{s=1}^t w_s^{(k)} x_s}{\sum_{s=1}^t w_s^{(k)}}\right) - f(x^*)
    \le \frac{t^{\frac{k+1}{2}} + \sum_{s=1}^t s^{\frac{k-1}{2}}}{2 \sum_{s=1}^t s^{\frac{k}{2}}}
        R \max_{s=1,\dots,t} \|g_s\|.$$
- **Theorem 1**: `ergodic_convergence_hilbert` and `ergodic_convergence`,
  proving for every fixed `a ∈ [0, 1]` the optimal ergodic bound (`\eqref{conver}`):
  $$f\left(\frac{\sum_{s=1}^t x_s}{t}\right) - f(x^*)
    \le \frac{3R}{2\sqrt{t}} \max_{s=1,\dots,t} \|g_s\|,$$
  both unconditionally and as the `k = 0` specialization of Theorem 2.
-/

public section

namespace Papers.arxiv_2410_22336

open Finset
open scoped RealInnerProductSpace

section HelperEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Jensen's inequality weighted by nonnegative weights `w` with strictly positive sum over
`Icc 1 t`: `(∑_{s=1}^t w_s) * (f (weightedErgodicAvg w x t) - f xStar)` is at most
`∑_{s=1}^t w_s * (f (x s) - f xStar)`. -/
private lemma sum_weights_mul_sub_le {f : H → ℝ} {𝒳 : Set H} (hf : ConvexOn ℝ 𝒳 f)
    {w : ℕ → ℝ} {x : ℕ → H} {t : ℕ} (hx_mem : ∀ s ∈ Icc 1 t, x s ∈ 𝒳)
    (hw_nonneg : ∀ s ∈ Icc 1 t, 0 ≤ w s) (hW_pos : 0 < ∑ s ∈ Icc 1 t, w s) (xStar : H) :
    (∑ s ∈ Icc 1 t, w s) * (f (weightedErgodicAvg w x t) - f xStar) ≤
      ∑ s ∈ Icc 1 t, w s * (f (x s) - f xStar) := by
  set W := ∑ s ∈ Icc 1 t, w s
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hnorm_nonneg : ∀ s ∈ Icc 1 t, 0 ≤ w s / W := fun s hs ↦
    div_nonneg (hw_nonneg s hs) hW_pos.le
  have hnorm_sum : ∑ s ∈ Icc 1 t, w s / W = 1 := by
    rw [← sum_div, div_self hW_ne]
  have havg_eq : ∑ s ∈ Icc 1 t, (w s / W) • x s = weightedErgodicAvg w x t := by
    rw [weightedErgodicAvg_def]
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [← smul_sum]
  have hjensen := hf.map_sum_le hnorm_nonneg hnorm_sum hx_mem
  rw [havg_eq] at hjensen
  have hmul : W * f (weightedErgodicAvg w x t) ≤ ∑ s ∈ Icc 1 t, w s * f (x s) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen hW_pos.le
    rw [mul_sum] at h1
    simp_rw [smul_eq_mul] at h1
    have hsimp : ∑ s ∈ Icc 1 t, W * (w s / W * f (x s)) = ∑ s ∈ Icc 1 t, w s * f (x s) := by
      refine sum_congr rfl fun s _ ↦ ?_
      field_simp
    linarith
  have hsub_sum :
      ∑ s ∈ Icc 1 t, w s * (f (x s) - f xStar) =
        (∑ s ∈ Icc 1 t, w s * f (x s)) - W * f xStar := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    dsimp [W]
  dsimp [W]
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Key algebraic ratio estimate `\eqref{s1}` for the `-1 ≤ k ≤ 0` branch of Theorem 2 when
`0 < R` and `g 1 ≠ 0`. -/
private lemma nonpos_k_ratio_bound {R a k : ℝ} (hR : 0 < R) (ha1 : a ≤ 1)
    (hk_lo : -1 ≤ k) (hk_hi : k ≤ 0) {g : ℕ → H} (hg1 : g 1 ≠ 0) {t : ℕ} (ht : 1 ≤ t) :
    ((R ^ 2 * weakErgodicWeight R a g k t) / (2 * lipschitzFreeStepSize R a g t) +
        ∑ s ∈ Icc 1 t,
          (weakErgodicWeight R a g k s * lipschitzFreeStepSize R a g s / 2) * ‖g s‖ ^ 2) /
      (∑ s ∈ Icc 1 t, weakErgodicWeight R a g k s) ≤
      (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
        (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * R * maxSubgradNorm g t := by
  set M := maxSubgradNorm g t
  have hM_pos : 0 < M := by
    have h1 : ‖g 1‖ ≤ M := norm_le_maxSubgradNorm g (left_mem_Icc.mpr ht)
    exact (norm_pos_iff.mpr hg1).trans_le h1
  have hG_pos : ∀ s ∈ Icc 1 t, 0 < cumGradScale a g s := fun s hs ↦
    cumGradScale_pos_of_exists_ne_zero a g ⟨1, mem_Icc.mpr ⟨le_rfl, (mem_Icc.mp hs).1⟩, hg1⟩
  have hD_pos : ∀ s ∈ Icc 1 t, 0 < cumGradScale a g s * (s : ℝ) ^ (a / 2) := by
    intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)
    exact mul_pos (hG_pos s hs) (Real.rpow_pos_of_pos hs_pos _)
  have hw_eq : ∀ s ∈ Icc 1 t,
      weakErgodicWeight R a g k s =
        R ^ (-k) * (cumGradScale a g s * (s : ℝ) ^ (a / 2)) ^ k := by
    intro s hs
    set D := cumGradScale a g s * (s : ℝ) ^ (a / 2)
    have hD : 0 < D := hD_pos s hs
    rw [weakErgodicWeight_of_le_zero R a g hk_hi s, lipschitzFreeStepSize_def]
    have hη_pos : 0 < R / D := div_pos hR hD
    rw [one_div, ← Real.inv_rpow hη_pos.le, inv_div, Real.div_rpow hD.le hR.le,
      div_eq_mul_inv, ← Real.rpow_neg hR.le, mul_comm]
  have hterm1_eq :
      (R ^ 2 * weakErgodicWeight R a g k t) / (2 * lipschitzFreeStepSize R a g t) =
        (R ^ (1 - k) / 2) * (cumGradScale a g t * (t : ℝ) ^ (a / 2)) ^ (k + 1) := by
    have ht_mem : t ∈ Icc 1 t := right_mem_Icc.mpr ht
    set Dt := cumGradScale a g t * (t : ℝ) ^ (a / 2)
    have hDt : 0 < Dt := hD_pos t ht_mem
    rw [hw_eq t ht_mem, lipschitzFreeStepSize_def]
    have hR_split : R ^ 2 * R ^ (-k) / R = R ^ (1 - k) := by
      have h1 : R ^ 2 * R ^ (-k) = R ^ (2 + -k) := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]
        norm_num
      rw [h1, ← Real.rpow_sub_one hR.ne']
      congr 1
      ring
    have hDt_split : Dt ^ k * Dt = Dt ^ (k + 1) := by
      rw [Real.rpow_add_one hDt.ne']
    calc (R ^ 2 * (R ^ (-k) * Dt ^ k)) / (2 * (R / Dt))
        = ((R ^ 2 * R ^ (-k)) / R) * (Dt ^ k * Dt) / 2 := by field_simp [hR.ne', hDt.ne']
      _ = (R ^ (1 - k) / 2) * Dt ^ (k + 1) := by rw [hR_split, hDt_split]; ring
  have hterm2_eq : ∀ s ∈ Icc 1 t,
      (weakErgodicWeight R a g k s * lipschitzFreeStepSize R a g s / 2) * ‖g s‖ ^ 2 =
        (R ^ (1 - k) / 2) * (‖g s‖ ^ 2 * (cumGradScale a g s * (s : ℝ) ^ (a / 2)) ^ (k - 1)) := by
    intro s hs
    set D := cumGradScale a g s * (s : ℝ) ^ (a / 2)
    have hD : 0 < D := hD_pos s hs
    rw [hw_eq s hs, lipschitzFreeStepSize_def]
    have hR_split : R ^ (-k) * R = R ^ (1 - k) := by
      rw [← Real.rpow_add_one hR.ne']
      congr 1
      ring
    have hD_split : D ^ k / D = D ^ (k - 1) := by
      rw [Real.rpow_sub_one hD.ne']
    calc (R ^ (-k) * D ^ k * (R / D) / 2) * ‖g s‖ ^ 2
        = ((R ^ (-k) * R) / 2) * (‖g s‖ ^ 2 * (D ^ k / D)) := by field_simp [hD.ne']
      _ = (R ^ (1 - k) / 2) * (‖g s‖ ^ 2 * D ^ (k - 1)) := by rw [hR_split, hD_split]
  have hDt_le : cumGradScale a g t * (t : ℝ) ^ (a / 2) ≤ M * (t : ℝ) ^ (1 / 2 : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG_le := cumGradScale_le_maxSubgradNorm_mul ha1 g (right_mem_Icc.mpr ht)
    calc cumGradScale a g t * (t : ℝ) ^ (a / 2)
        ≤ (M * (t : ℝ) ^ ((1 - a) / 2)) * (t : ℝ) ^ (a / 2) :=
          mul_le_mul_of_nonneg_right hG_le (Real.rpow_nonneg ht_pos.le _)
      _ = M * ((t : ℝ) ^ ((1 - a) / 2) * (t : ℝ) ^ (a / 2)) := by ring
      _ = M * (t : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add ht_pos]
          congr 2
          ring
  have hhead_le :
      (cumGradScale a g t * (t : ℝ) ^ (a / 2)) ^ (k + 1) ≤
        M ^ (k + 1) * (t : ℝ) ^ ((k + 1) / 2) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (cumGradScale a g t * (t : ℝ) ^ (a / 2)) ^ (k + 1)
        ≤ (M * (t : ℝ) ^ (1 / 2 : ℝ)) ^ (k + 1) :=
          Real.rpow_le_rpow (hD_pos t (right_mem_Icc.mpr ht)).le hDt_le (by linarith)
      _ = M ^ (k + 1) * ((t : ℝ) ^ (1 / 2 : ℝ)) ^ (k + 1) :=
          Real.mul_rpow hM_pos.le (Real.rpow_nonneg ht_pos.le _)
      _ = M ^ (k + 1) * (t : ℝ) ^ ((k + 1) / 2) := by
          rw [← Real.rpow_mul ht_pos.le]
          congr 2
          ring
  have hsum_num_le :
      ∑ s ∈ Icc 1 t, ‖g s‖ ^ 2 * (cumGradScale a g s * (s : ℝ) ^ (a / 2)) ^ (k - 1) ≤
        M ^ (k + 1) * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) := by
    rw [mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)
    rcases eq_or_lt_of_le (norm_nonneg (g s)) with hgs0 | hgs_pos
    · rw [← hgs0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hs_pos.le _)
    · have hD_ge : ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ) ≤ cumGradScale a g s * (s : ℝ) ^ (a / 2) := by
        have hGs := mul_rpow_le_cumGradScale a g (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, le_rfl⟩)
        calc ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)
            = (‖g s‖ * (s : ℝ) ^ ((1 - a) / 2)) * (s : ℝ) ^ (a / 2) := by
              rw [mul_assoc, ← Real.rpow_add hs_pos]
              congr 2
              ring
          _ ≤ cumGradScale a g s * (s : ℝ) ^ (a / 2) :=
              mul_le_mul_of_nonneg_right hGs (Real.rpow_nonneg hs_pos.le _)
      have hrpow_le :
          (cumGradScale a g s * (s : ℝ) ^ (a / 2)) ^ (k - 1) ≤
            (‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)) ^ (k - 1) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hgs_pos (Real.rpow_pos_of_pos hs_pos _)) hD_ge
          (by linarith)
      have hgs_bound : ‖g s‖ ^ (k + 1) ≤ M ^ (k + 1) :=
        Real.rpow_le_rpow hgs_pos.le (norm_le_maxSubgradNorm g hs) (by linarith)
      calc ‖g s‖ ^ 2 * (cumGradScale a g s * (s : ℝ) ^ (a / 2)) ^ (k - 1)
          ≤ ‖g s‖ ^ 2 * (‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)
        _ = (‖g s‖ ^ 2 * ‖g s‖ ^ (k - 1)) * ((s : ℝ) ^ (1 / 2 : ℝ)) ^ (k - 1) := by
            rw [Real.mul_rpow hgs_pos.le (Real.rpow_nonneg hs_pos.le _)]
            ring
        _ = ‖g s‖ ^ (k + 1) * (s : ℝ) ^ ((k - 1) / 2) := by
            have hg_exp : ‖g s‖ ^ 2 * ‖g s‖ ^ (k - 1) = ‖g s‖ ^ (k + 1) := by
              rw [← Real.rpow_natCast ‖g s‖ 2, ← Real.rpow_add hgs_pos]
              congr 1
              norm_num
              ring
            rw [hg_exp, ← Real.rpow_mul hs_pos.le]
            congr 2
            ring
        _ ≤ M ^ (k + 1) * (s : ℝ) ^ ((k - 1) / 2) :=
            mul_le_mul_of_nonneg_right hgs_bound (Real.rpow_nonneg hs_pos.le _)
  have hden_ge :
      R ^ (-k) * M ^ k * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) ≤
        ∑ s ∈ Icc 1 t, weakErgodicWeight R a g k s := by
    rw [mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    rw [hw_eq s hs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR.le _)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)
    have hDs_le : cumGradScale a g s * (s : ℝ) ^ (a / 2) ≤ M * (s : ℝ) ^ (1 / 2 : ℝ) := by
      have hGs := cumGradScale_le_maxSubgradNorm_mul ha1 g hs
      calc cumGradScale a g s * (s : ℝ) ^ (a / 2)
          ≤ (M * (s : ℝ) ^ ((1 - a) / 2)) * (s : ℝ) ^ (a / 2) :=
            mul_le_mul_of_nonneg_right hGs (Real.rpow_nonneg hs_pos.le _)
        _ = M * ((s : ℝ) ^ ((1 - a) / 2) * (s : ℝ) ^ (a / 2)) := by ring
        _ = M * (s : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hs_pos]
            congr 2
            ring
    calc M ^ k * (s : ℝ) ^ (k / 2)
        = (M * (s : ℝ) ^ (1 / 2 : ℝ)) ^ k := by
          rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hs_pos.le]
          congr 2
          ring
      _ ≤ (cumGradScale a g s * (s : ℝ) ^ (a / 2)) ^ k :=
          Real.rpow_le_rpow_of_nonpos (hD_pos s hs) hDs_le hk_hi
  have hden_pos : 0 < R ^ (-k) * M ^ k * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) := by
    have hsum_pos : 0 < ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) :=
      sum_pos (fun s hs ↦ Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)) _) (nonempty_Icc.mpr ht)
    positivity
  have hnum_le :
      (R ^ 2 * weakErgodicWeight R a g k t) / (2 * lipschitzFreeStepSize R a g t) +
          ∑ s ∈ Icc 1 t,
            (weakErgodicWeight R a g k s * lipschitzFreeStepSize R a g s / 2) * ‖g s‖ ^ 2 ≤
        (R ^ (1 - k) / 2) * M ^ (k + 1) *
          ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) := by
    rw [hterm1_eq, sum_congr rfl hterm2_eq, ← mul_sum]
    have hR_nonneg : 0 ≤ R ^ (1 - k) / 2 := by positivity
    calc (R ^ (1 - k) / 2) * (cumGradScale a g t * (t : ℝ) ^ (a / 2)) ^ (k + 1) +
          (R ^ (1 - k) / 2) *
            ∑ s ∈ Icc 1 t, ‖g s‖ ^ 2 * (cumGradScale a g s * (s : ℝ) ^ (a / 2)) ^ (k - 1)
        = (R ^ (1 - k) / 2) *
            ((cumGradScale a g t * (t : ℝ) ^ (a / 2)) ^ (k + 1) +
              ∑ s ∈ Icc 1 t, ‖g s‖ ^ 2 * (cumGradScale a g s * (s : ℝ) ^ (a / 2)) ^ (k - 1)) := by
            ring
      _ ≤ (R ^ (1 - k) / 2) *
            (M ^ (k + 1) * (t : ℝ) ^ ((k + 1) / 2) +
              M ^ (k + 1) * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hhead_le hsum_num_le) hR_nonneg
      _ = (R ^ (1 - k) / 2) * M ^ (k + 1) *
            ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) := by ring
  have hnum_nonneg :
      0 ≤ (R ^ (1 - k) / 2) * M ^ (k + 1) *
        ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) := by
    have hsum_nn : 0 ≤ ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) :=
      sum_nonneg fun s _ ↦ Real.rpow_nonneg (Nat.cast_nonneg s) _
    positivity
  calc ((R ^ 2 * weakErgodicWeight R a g k t) / (2 * lipschitzFreeStepSize R a g t) +
          ∑ s ∈ Icc 1 t,
            (weakErgodicWeight R a g k s * lipschitzFreeStepSize R a g s / 2) * ‖g s‖ ^ 2) /
        (∑ s ∈ Icc 1 t, weakErgodicWeight R a g k s)
      ≤ ((R ^ (1 - k) / 2) * M ^ (k + 1) *
            ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2))) /
          (R ^ (-k) * M ^ k * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2)) :=
        div_le_div₀ hnum_nonneg hnum_le hden_pos hden_ge
    _ = (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * R * M := by
        have hR_cancel : R ^ (1 - k) / R ^ (-k) = R := by
          rw [← Real.rpow_sub hR]
          ring_nf
          exact Real.rpow_one R
        have hM_cancel : M ^ (k + 1) / M ^ k = M := by
          rw [← Real.rpow_sub hM_pos]
          ring_nf
          exact Real.rpow_one M
        calc ((R ^ (1 - k) / 2) * M ^ (k + 1) *
              ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2))) /
            (R ^ (-k) * M ^ k * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))
            = (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
                (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) *
              (R ^ (1 - k) / R ^ (-k)) * (M ^ (k + 1) / M ^ k) := by
              field_simp
          _ = (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
                (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * R * M := by
              rw [hR_cancel, hM_cancel]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Key algebraic ratio estimate `\eqref{s2}` for the `k > 0` branch of Theorem 2 when
`0 < R` and `0 < maxSubgradNorm g t`. -/
private lemma pos_k_ratio_bound {R a k : ℝ} (hR : 0 < R) (ha1 : a ≤ 1) (hk : 0 < k)
    {g : ℕ → H} {t : ℕ} (ht : 1 ≤ t) (hM_pos : 0 < maxSubgradNorm g t) :
    ((R ^ 2 * weakErgodicWeight R a g k t) / (2 * lipschitzFreeStepSize R a g t) +
        ∑ s ∈ Icc 1 t,
          (weakErgodicWeight R a g k s * lipschitzFreeStepSize R a g s / 2) * ‖g s‖ ^ 2) /
      (∑ s ∈ Icc 1 t, weakErgodicWeight R a g k s) ≤
      (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
        (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * R * maxSubgradNorm g t := by
  set M := maxSubgradNorm g t
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwt : weakErgodicWeight R a g k t = (t : ℝ) ^ (k / 2) := weakErgodicWeight_of_pos R a g hk t
  have hterm1_le :
      (R ^ 2 * weakErgodicWeight R a g k t) / (2 * lipschitzFreeStepSize R a g t) ≤
        (R / 2) * ((t : ℝ) ^ ((k + 1) / 2) * M) := by
    rw [hwt, lipschitzFreeStepSize_def]
    have hGt_le := cumGradScale_le_maxSubgradNorm_mul ha1 g (right_mem_Icc.mpr ht)
    have hEq :
        (R ^ 2 * (t : ℝ) ^ (k / 2)) / (2 * (R / (cumGradScale a g t * (t : ℝ) ^ (a / 2)))) =
          (R / 2) * ((t : ℝ) ^ (k / 2) * (cumGradScale a g t * (t : ℝ) ^ (a / 2))) := by
      field_simp [hR.ne']
    rw [hEq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (t : ℝ) ^ (k / 2) * (cumGradScale a g t * (t : ℝ) ^ (a / 2))
        ≤ (t : ℝ) ^ (k / 2) * ((M * (t : ℝ) ^ ((1 - a) / 2)) * (t : ℝ) ^ (a / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hGt_le (Real.rpow_nonneg ht_pos.le _))
            (Real.rpow_nonneg ht_pos.le _)
      _ = ((t : ℝ) ^ (k / 2) * ((t : ℝ) ^ ((1 - a) / 2) * (t : ℝ) ^ (a / 2))) * M := by ring
      _ = (t : ℝ) ^ ((k + 1) / 2) * M := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
          congr 2
          ring
  have hterm2_le :
      ∑ s ∈ Icc 1 t,
          (weakErgodicWeight R a g k s * lipschitzFreeStepSize R a g s / 2) * ‖g s‖ ^ 2 ≤
        (R / 2) * (M * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)
    rw [weakErgodicWeight_of_pos R a g hk s, lipschitzFreeStepSize_def]
    rcases eq_or_lt_of_le (norm_nonneg (g s)) with hgs0 | hgs_pos
    · rw [← hgs0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · have hGs_pos : 0 < cumGradScale a g s :=
        cumGradScale_pos_of_exists_ne_zero a g ⟨s, right_mem_Icc.mpr (mem_Icc.mp hs).1,
          norm_pos_iff.mp hgs_pos⟩
      have hGs_ge : ‖g s‖ * (s : ℝ) ^ ((1 - a) / 2) ≤ cumGradScale a g s :=
        mul_rpow_le_cumGradScale a g (right_mem_Icc.mpr (mem_Icc.mp hs).1)
      have hGs_den_pos : 0 < cumGradScale a g s * (s : ℝ) ^ (a / 2) :=
        mul_pos hGs_pos (Real.rpow_pos_of_pos hs_pos _)
      have hgs_den_pos : 0 < ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ) :=
        mul_pos hgs_pos (Real.rpow_pos_of_pos hs_pos _)
      have hden_ge : ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ) ≤ cumGradScale a g s * (s : ℝ) ^ (a / 2) := by
        calc ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)
            = (‖g s‖ * (s : ℝ) ^ ((1 - a) / 2)) * (s : ℝ) ^ (a / 2) := by
              rw [mul_assoc, ← Real.rpow_add hs_pos]
              congr 2
              ring
          _ ≤ cumGradScale a g s * (s : ℝ) ^ (a / 2) :=
              mul_le_mul_of_nonneg_right hGs_ge (Real.rpow_nonneg hs_pos.le _)
      have hstep_alg :
          ((s : ℝ) ^ (k / 2) * (R / (cumGradScale a g s * (s : ℝ) ^ (a / 2))) / 2) * ‖g s‖ ^ 2 =
            (R / 2) *
              (((s : ℝ) ^ (k / 2) * ‖g s‖ ^ 2) / (cumGradScale a g s * (s : ℝ) ^ (a / 2))) := by
        ring
      rw [hstep_alg]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((s : ℝ) ^ (k / 2) * ‖g s‖ ^ 2) / (cumGradScale a g s * (s : ℝ) ^ (a / 2))
          ≤ ((s : ℝ) ^ (k / 2) * ‖g s‖ ^ 2) / (‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hgs_den_pos hden_ge
        _ = ‖g s‖ * ((s : ℝ) ^ (k / 2) / (s : ℝ) ^ (1 / 2 : ℝ)) := by
            field_simp [hgs_pos.ne']
        _ = ‖g s‖ * (s : ℝ) ^ ((k - 1) / 2) := by
            rw [← Real.rpow_sub hs_pos]
            congr 2
            ring
        _ ≤ M * (s : ℝ) ^ ((k - 1) / 2) :=
            mul_le_mul_of_nonneg_right (norm_le_maxSubgradNorm g hs) (Real.rpow_nonneg hs_pos.le _)
  have hden_eq :
      ∑ s ∈ Icc 1 t, weakErgodicWeight R a g k s = ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) :=
    sum_congr rfl fun s _ ↦ weakErgodicWeight_of_pos R a g hk s
  have hden_pos : 0 < ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2) :=
    sum_pos (fun s hs ↦ Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)) _) (nonempty_Icc.mpr ht)
  rw [hden_eq]
  have hnum_le :
      (R ^ 2 * weakErgodicWeight R a g k t) / (2 * lipschitzFreeStepSize R a g t) +
          ∑ s ∈ Icc 1 t,
            (weakErgodicWeight R a g k s * lipschitzFreeStepSize R a g s / 2) * ‖g s‖ ^ 2 ≤
        (R / 2) * M * ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) := by
    linarith [show (R / 2) * ((t : ℝ) ^ ((k + 1) / 2) * M) +
        (R / 2) * (M * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) =
      (R / 2) * M * ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) by ring]
  calc ((R ^ 2 * weakErgodicWeight R a g k t) / (2 * lipschitzFreeStepSize R a g t) +
          ∑ s ∈ Icc 1 t,
            (weakErgodicWeight R a g k s * lipschitzFreeStepSize R a g s / 2) * ‖g s‖ ^ 2) /
        (∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))
      ≤ ((R / 2) * M * ((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2))) /
          (∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2)) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
          (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * R * M := by
        ring

end HelperEstimates

section MainConvergenceTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 2 in a real Hilbert space**:
For any fixed `a ∈ [0, 1]` and `k ≥ -1` (with `0 < R` and `g 1 ≠ 0` when `k < 0`, so `1 / η_s^k`
is well-defined), PSG with step-size family `\eqref{size3}` and weights `\eqref{weight}` satisfies
`f(weightedErgodicAvg w x t) - f(x^*) ≤
  ((t^{(k+1)/2} + ∑_{s=1}^t s^{(k-1)/2}) / (2 ∑_{s=1}^t s^{k/2})) R max_{s=1..t} ‖g_s‖`. -/
theorem weak_ergodic_convergence_hilbert {f : H → ℝ} {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f)
    {xStar : H} (hxStar : xStar ∈ 𝒳) {R a k : ℝ} (hR : 0 ≤ R)
    (hball : InClosedBallOn 𝒳 xStar R) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hk : -1 ≤ k)
    {g x : ℕ → H} {t : ℕ} (ht : 1 ≤ t) (hk_neg : k < 0 → 0 < R ∧ g 1 ≠ 0)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (weightedErgodicAvg (weakErgodicWeight R a g k) x t) - f xStar ≤
      (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
        (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * R * maxSubgradNorm g t := by
  classical
  set η := lipschitzFreeStepSize R a g
  set w := weakErgodicWeight R a g k
  have htraj_step := ((isPSGTrajectory_def f 𝒳 η g x t).mp htraj).2
  have hball_mem := inClosedBallOn_iff.mp hball
  have hx_mem : ∀ s ∈ Icc 1 t, x s ∈ 𝒳 := fun s hs ↦
    htraj.mem_feasible h𝒳_ne h𝒳_closed h𝒳_conv
      (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans (Nat.le_succ t)⟩)
  by_cases hM0 : maxSubgradNorm g t = 0
  · have hk0 : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      obtain ⟨_, hg1⟩ := hk_neg hlt
      have h1 : ‖g 1‖ ≤ maxSubgradNorm g t := norm_le_maxSubgradNorm g (left_mem_Icc.mpr ht)
      rw [hM0] at h1
      exact hg1 (norm_le_zero_iff.mp h1)
    have hg_zero : ∀ s ∈ Icc 1 t, g s = 0 := by
      intro s hs
      have h1 : ‖g s‖ ≤ maxSubgradNorm g t := norm_le_maxSubgradNorm g hs
      rw [hM0] at h1
      exact norm_le_zero_iff.mp h1
    have hfx_le : ∀ s ∈ Icc 1 t, f (x s) - f xStar ≤ 0 := by
      intro s hs
      have hgs := (htraj_step s hs).1
      rw [hg_zero s hs] at hgs
      have hsub := (mem_convexSubdiff_iff.mp hgs) xStar
      simp at hsub
      linarith
    have hw_pos : ∀ s ∈ Icc 1 t, 0 < w s := by
      intro s hs
      dsimp [w]
      rw [weakErgodicWeight_def]
      split_ifs with hkle
      · have : k = 0 := le_antisymm hkle hk0
        simp [this]
      · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)) _
    have hW_pos : 0 < ∑ s ∈ Icc 1 t, w s := sum_pos hw_pos (nonempty_Icc.mpr ht)
    have hjensen := sum_weights_mul_sub_le hf_conv hx_mem (fun s hs ↦ (hw_pos s hs).le) hW_pos xStar
    have hsum_nonpos : ∑ s ∈ Icc 1 t, w s * (f (x s) - f xStar) ≤ 0 :=
      sum_nonpos fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (hw_pos s hs).le (hfx_le s hs)
    have hdiff_nonpos : f (weightedErgodicAvg w x t) - f xStar ≤ 0 :=
      nonpos_of_mul_nonpos_right (hjensen.trans hsum_nonpos) hW_pos
    rw [hM0, mul_zero]
    exact hdiff_nonpos
  · have hM_pos : 0 < maxSubgradNorm g t := lt_of_le_of_ne (maxSubgradNorm_nonneg g t) (Ne.symm hM0)
    by_cases hR0 : R = 0
    · have hk0 : 0 ≤ k := by
        by_contra hlt
        push Not at hlt
        obtain ⟨hR_pos, _⟩ := hk_neg hlt
        linarith
      have hxs_eq : ∀ s ∈ Icc 1 t, x s = xStar := by
        intro s hs
        have hb := hball_mem (x s) (hx_mem s hs)
        rw [hR0] at hb
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
      have hw_pos : ∀ s ∈ Icc 1 t, 0 < w s := by
        intro s hs
        dsimp [w]
        rw [weakErgodicWeight_def]
        split_ifs with hkle
        · have : k = 0 := le_antisymm hkle hk0
          simp [this]
        · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)) _
      have hW_pos : 0 < ∑ s ∈ Icc 1 t, w s := sum_pos hw_pos (nonempty_Icc.mpr ht)
      have hjensen :=
        sum_weights_mul_sub_le hf_conv hx_mem (fun s hs ↦ (hw_pos s hs).le) hW_pos xStar
      have hsum_zero : ∑ s ∈ Icc 1 t, w s * (f (x s) - f xStar) = 0 :=
        sum_eq_zero fun s hs ↦ by simp [hxs_eq s hs]
      have hdiff_nonpos : f (weightedErgodicAvg w x t) - f xStar ≤ 0 :=
        nonpos_of_mul_nonpos_right (hjensen.trans hsum_zero.le) hW_pos
      rw [hR0, mul_zero, zero_mul]
      exact hdiff_nonpos
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      have hex_ne : ∃ s, s ∈ Icc 1 t ∧ g s ≠ 0 := by
        by_contra hall
        push Not at hall
        have : maxSubgradNorm g t ≤ 0 := by
          rw [maxSubgradNorm_def]
          simp only [ht, ↓reduceDIte, sup'_le_iff]
          intro s hs
          simp [hall s hs]
        linarith
      set r := Nat.find hex_ne
      have hr_spec : r ∈ Icc 1 t ∧ g r ≠ 0 := Nat.find_spec hex_ne
      have hr_mem : r ∈ Icc 1 t := hr_spec.1
      have hgr : g r ≠ 0 := hr_spec.2
      have hr1 : 1 ≤ r := (mem_Icc.mp hr_mem).1
      have hrt : r ≤ t := (mem_Icc.mp hr_mem).2
      have hg_zero_before : ∀ s ∈ Icc 1 (r - 1), g s = 0 := by
        intro s hs
        by_contra hgs
        have hs_lt : s < r := by have := (mem_Icc.mp hs).2; omega
        exact Nat.find_min hex_ne hs_lt ⟨mem_Icc.mpr ⟨(mem_Icc.mp hs).1, by omega⟩, hgs⟩
      have hG_pos : ∀ s ∈ Icc r t, 0 < cumGradScale a g s := fun s hs ↦
        cumGradScale_pos_of_exists_ne_zero a g ⟨r, mem_Icc.mpr ⟨hr1, (mem_Icc.mp hs).1⟩, hgr⟩
      have hη_pos : ∀ s ∈ Icc r t, 0 < η s := fun s hs ↦
        lipschitzFreeStepSize_pos hR_pos a g (by have := (mem_Icc.mp hs).1; omega) (hG_pos s hs)
      have hw_pos_rt : ∀ s ∈ Icc r t, 0 < w s := fun s hs ↦
        weakErgodicWeight_pos hR_pos a g k (by have := (mem_Icc.mp hs).1; omega) (hG_pos s hs)
      have hW_pos : 0 < ∑ s ∈ Icc 1 t, w s := by
        have hsub : Icc r t ⊆ Icc 1 t := fun s hs ↦
          mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega, (mem_Icc.mp hs).2⟩
        calc 0 < ∑ s ∈ Icc r t, w s := sum_pos hw_pos_rt (nonempty_Icc.mpr hrt)
          _ ≤ ∑ s ∈ Icc 1 t, w s :=
              sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ weakErgodicWeight_nonneg hR a g k s
      have hjensen :=
        sum_weights_mul_sub_le hf_conv hx_mem (fun s _ ↦ weakErgodicWeight_nonneg hR a g k s)
          hW_pos xStar
      have hbefore_nonpos : ∑ s ∈ Icc 1 (r - 1), w s * (f (x s) - f xStar) ≤ 0 := by
        refine sum_nonpos fun s hs ↦ ?_
        have hs_mem : s ∈ Icc 1 t :=
          mem_Icc.mpr ⟨(mem_Icc.mp hs).1, by have := (mem_Icc.mp hs).2; omega⟩
        have hgs := (htraj_step s hs_mem).1
        rw [hg_zero_before s hs] at hgs
        have hsub := (mem_convexSubdiff_iff.mp hgs) xStar
        simp at hsub
        exact mul_nonpos_of_nonneg_of_nonpos (weakErgodicWeight_nonneg hR a g k s) (by linarith)
      have hsplit_sum :
          ∑ s ∈ Icc 1 t, w s * (f (x s) - f xStar) =
            (∑ s ∈ Icc 1 (r - 1), w s * (f (x s) - f xStar)) +
              ∑ s ∈ Icc r t, w s * (f (x s) - f xStar) := by
        have hdisj : Disjoint (Icc 1 (r - 1)) (Icc r t) := by
          rw [disjoint_left]
          intro s hs1 hs2
          have := (mem_Icc.mp hs1).2
          have := (mem_Icc.mp hs2).1
          omega
        have hunion : Icc 1 (r - 1) ∪ Icc r t = Icc 1 t := by
          ext s
          simp only [mem_union, mem_Icc]
          omega
        rw [← sum_union hdisj, hunion]
      have htele := weighted_telescoping_bound h𝒳_ne h𝒳_closed h𝒳_conv hxStar hR hrt
        hη_pos (fun s hs ↦ (hw_pos_rt s hs).le)
        (fun s hs ↦ weakErgodicWeight_div_stepSize_mono hR_pos ha0 hk g
          (by have := (mem_Icc.mp hs).1; omega)
          (hG_pos (s - 1) (mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega,
            by have := (mem_Icc.mp hs).2; omega⟩)))
        (fun s hs ↦ hball_mem (x s) (hx_mem s (mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega,
          (mem_Icc.mp hs).2⟩)))
        (fun s hs ↦ htraj_step s (mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega,
          (mem_Icc.mp hs).2⟩))
      have hsub_tail : Icc r t ⊆ Icc 1 t := fun s hs ↦
        mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega, (mem_Icc.mp hs).2⟩
      have htail_le :
          ∑ s ∈ Icc r t, (w s * η s / 2) * ‖g s‖ ^ 2 ≤
            ∑ s ∈ Icc 1 t, (w s * η s / 2) * ‖g s‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub_tail fun s _ _ ↦ by
          have := weakErgodicWeight_nonneg hR a g k s
          have := lipschitzFreeStepSize_nonneg hR a g s
          positivity
      have htotal_le :
          ∑ s ∈ Icc 1 t, w s * (f (x s) - f xStar) ≤
            (R ^ 2 * w t) / (2 * η t) + ∑ s ∈ Icc 1 t, (w s * η s / 2) * ‖g s‖ ^ 2 := by
        linarith
      have hdiv_le :
          f (weightedErgodicAvg w x t) - f xStar ≤
            ((R ^ 2 * w t) / (2 * η t) + ∑ s ∈ Icc 1 t, (w s * η s / 2) * ‖g s‖ ^ 2) /
              (∑ s ∈ Icc 1 t, w s) := by
        rw [le_div_iff₀ hW_pos, mul_comm]
        exact hjensen.trans htotal_le
      by_cases hk_le0 : k ≤ 0
      · by_cases hk_eq0 : k = 0
        · subst hk_eq0
          have hw_one : ∀ s ∈ Icc 1 t, w s = 1 := fun s _ ↦ weakErgodicWeight_zero R a g s
          have hden_eq : ∑ s ∈ Icc 1 t, w s = ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((0 : ℝ) / 2) := by
            rw [sum_congr rfl hw_one]
            simp [Nat.card_Icc]
          have hden_pos : 0 < ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((0 : ℝ) / 2) := by
            simp only [zero_div, Real.rpow_zero, sum_const, Nat.card_Icc, add_tsub_cancel_right,
              nsmul_eq_mul, mul_one]
            exact Nat.cast_pos.mpr (by omega)
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
          have hterm1 :
              (R ^ 2 * w t) / (2 * η t) ≤
                (R / 2) * maxSubgradNorm g t * (t : ℝ) ^ (((0 : ℝ) + 1) / 2) := by
            rw [hw_one t (right_mem_Icc.mpr ht)]
            dsimp [η]
            rw [lipschitzFreeStepSize_def]
            have hGt_le := cumGradScale_le_maxSubgradNorm_mul ha1 g (right_mem_Icc.mpr ht)
            have hDt_le :
                cumGradScale a g t * (t : ℝ) ^ (a / 2) ≤
                  maxSubgradNorm g t * (t : ℝ) ^ (((0 : ℝ) + 1) / 2) := by
              calc cumGradScale a g t * (t : ℝ) ^ (a / 2)
                  ≤ (maxSubgradNorm g t * (t : ℝ) ^ ((1 - a) / 2)) * (t : ℝ) ^ (a / 2) :=
                    mul_le_mul_of_nonneg_right hGt_le (Real.rpow_nonneg ht_pos.le _)
                _ = maxSubgradNorm g t * ((t : ℝ) ^ ((1 - a) / 2) * (t : ℝ) ^ (a / 2)) := by ring
                _ = maxSubgradNorm g t * (t : ℝ) ^ (((0 : ℝ) + 1) / 2) := by
                    rw [← Real.rpow_add ht_pos]
                    congr 2
                    ring
            have hEq :
                (R ^ 2 * 1) / (2 * (R / (cumGradScale a g t * (t : ℝ) ^ (a / 2)))) =
                  (R / 2) * (cumGradScale a g t * (t : ℝ) ^ (a / 2)) := by
              field_simp [hR_pos.ne']
            rw [hEq]
            calc (R / 2) * (cumGradScale a g t * (t : ℝ) ^ (a / 2))
                ≤ (R / 2) * (maxSubgradNorm g t * (t : ℝ) ^ (((0 : ℝ) + 1) / 2)) :=
                  mul_le_mul_of_nonneg_left hDt_le (by positivity)
              _ = (R / 2) * maxSubgradNorm g t * (t : ℝ) ^ (((0 : ℝ) + 1) / 2) := by ring
          have hterm2 :
              ∑ s ∈ Icc 1 t, (w s * η s / 2) * ‖g s‖ ^ 2 ≤
                (R / 2) * maxSubgradNorm g t * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2) := by
            rw [mul_sum]
            refine sum_le_sum fun s hs ↦ ?_
            have hs_pos : (0 : ℝ) < (s : ℝ) :=
              Nat.cast_pos.mpr (by have := (mem_Icc.mp hs).1; omega)
            rw [hw_one s hs, one_mul]
            dsimp [η]
            rw [lipschitzFreeStepSize_def]
            rcases eq_or_lt_of_le (norm_nonneg (g s)) with hgs0 | hgs_pos
            · rw [← hgs0]
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
              exact mul_nonneg (mul_nonneg (by positivity) (maxSubgradNorm_nonneg g t))
                (Real.rpow_nonneg hs_pos.le _)
            · have hGs_ge : ‖g s‖ * (s : ℝ) ^ ((1 - a) / 2) ≤ cumGradScale a g s :=
                mul_rpow_le_cumGradScale a g (right_mem_Icc.mpr (mem_Icc.mp hs).1)
              have hden_ge :
                  ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ) ≤ cumGradScale a g s * (s : ℝ) ^ (a / 2) := by
                calc ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)
                    = (‖g s‖ * (s : ℝ) ^ ((1 - a) / 2)) * (s : ℝ) ^ (a / 2) := by
                      rw [mul_assoc, ← Real.rpow_add hs_pos]
                      congr 2
                      ring
                  _ ≤ cumGradScale a g s * (s : ℝ) ^ (a / 2) :=
                      mul_le_mul_of_nonneg_right hGs_ge (Real.rpow_nonneg hs_pos.le _)
              have hgs_den_pos : 0 < ‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ) :=
                mul_pos hgs_pos (Real.rpow_pos_of_pos hs_pos _)
              have hstep_le :
                  (R / (cumGradScale a g s * (s : ℝ) ^ (a / 2)) / 2) * ‖g s‖ ^ 2 ≤
                    (R / (‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)) / 2) * ‖g s‖ ^ 2 := by
                have hdiv := div_le_div_of_nonneg_left hR_pos.le hgs_den_pos hden_ge
                nlinarith [sq_nonneg ‖g s‖]
              have hstep_eq :
                  (R / (‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)) / 2) * ‖g s‖ ^ 2 =
                    (R / 2) * ‖g s‖ * (s : ℝ) ^ (((0 : ℝ) - 1) / 2) := by
                have hinv_rpow : ((s : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (s : ℝ) ^ (((0 : ℝ) - 1) / 2) := by
                  rw [← Real.rpow_neg hs_pos.le]
                  congr 1
                  norm_num
                calc (R / (‖g s‖ * (s : ℝ) ^ (1 / 2 : ℝ)) / 2) * ‖g s‖ ^ 2
                    = (R / 2) * (‖g s‖ ^ 2 / ‖g s‖) * ((s : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by ring
                  _ = (R / 2) * ‖g s‖ * (s : ℝ) ^ (((0 : ℝ) - 1) / 2) := by
                      rw [sq, mul_div_cancel_right₀ _ hgs_pos.ne', hinv_rpow]
              rw [hstep_eq] at hstep_le
              calc (R / (cumGradScale a g s * (s : ℝ) ^ (a / 2)) / 2) * ‖g s‖ ^ 2
                  ≤ (R / 2) * ‖g s‖ * (s : ℝ) ^ (((0 : ℝ) - 1) / 2) := hstep_le
                _ ≤ (R / 2) * maxSubgradNorm g t * (s : ℝ) ^ (((0 : ℝ) - 1) / 2) := by
                    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs_pos.le _)
                    exact mul_le_mul_of_nonneg_left (norm_le_maxSubgradNorm g hs) (by positivity)
          rw [hden_eq] at hdiv_le
          have hnum_total :
              (R ^ 2 * w t) / (2 * η t) + ∑ s ∈ Icc 1 t, (w s * η s / 2) * ‖g s‖ ^ 2 ≤
                (R / 2) * maxSubgradNorm g t *
                  ((t : ℝ) ^ (((0 : ℝ) + 1) / 2) +
                    ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2)) := by
            linarith [show (R / 2) * maxSubgradNorm g t * (t : ℝ) ^ (((0 : ℝ) + 1) / 2) +
                (R / 2) * maxSubgradNorm g t *
                  ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2) =
              (R / 2) * maxSubgradNorm g t *
                ((t : ℝ) ^ (((0 : ℝ) + 1) / 2) +
                  ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2)) by ring]
          calc f (weightedErgodicAvg w x t) - f xStar
              ≤ ((R ^ 2 * w t) / (2 * η t) + ∑ s ∈ Icc 1 t, (w s * η s / 2) * ‖g s‖ ^ 2) /
                  (∑ s ∈ Icc 1 t, (s : ℝ) ^ ((0 : ℝ) / 2)) := hdiv_le
            _ ≤ ((R / 2) * maxSubgradNorm g t *
                  ((t : ℝ) ^ (((0 : ℝ) + 1) / 2) +
                    ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2))) /
                  (∑ s ∈ Icc 1 t, (s : ℝ) ^ ((0 : ℝ) / 2)) :=
                div_le_div_of_nonneg_right hnum_total hden_pos.le
            _ = (((t : ℝ) ^ (((0 : ℝ) + 1) / 2) +
                    ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2)) /
                  (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((0 : ℝ) / 2))) * R * maxSubgradNorm g t := by
                ring
        · have hk_lt0 : k < 0 := lt_of_le_of_ne hk_le0 hk_eq0
          obtain ⟨_, hg1⟩ := hk_neg hk_lt0
          exact hdiv_le.trans (nonpos_k_ratio_bound hR_pos ha1 hk hk_le0 hg1 ht)
      · push Not at hk_le0
        exact hdiv_le.trans (pos_k_ratio_bound hR_pos ha1 hk_le0 ht hM_pos)

/-- **Theorem 2 on Euclidean space `ℝ^n` (`EuclideanSpace ℝ (Fin n)`)**:
for any compact convex set `𝒳 ⊂ ℝ^n` enclosed in `B(x^*, R)`, convex `f`, `a ∈ [0, 1]`, and
`k ≥ -1`, PSG with step-size family `\eqref{size3}` and weights `\eqref{weight}` satisfies
`\eqref{WeakConvergence}`. -/
theorem weak_ergodic_convergence {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_compact : IsCompact 𝒳)
    (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ 𝒳) {R a k : ℝ} (hR : 0 ≤ R) (hball : InClosedBallOn 𝒳 xStar R)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hk : -1 ≤ k) {g x : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (ht : 1 ≤ t) (hk_neg : k < 0 → 0 < R ∧ g 1 ≠ 0)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (weightedErgodicAvg (weakErgodicWeight R a g k) x t) - f xStar ≤
      (((t : ℝ) ^ ((k + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((k - 1) / 2)) /
        (2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ (k / 2))) * R * maxSubgradNorm g t :=
  weak_ergodic_convergence_hilbert h𝒳_ne h𝒳_compact.isClosed h𝒳_conv hf_conv hxStar hR hball
    ha0 ha1 hk ht hk_neg htraj

/-- **Theorem 1 in a real Hilbert space** (obtained as the `k = 0`
specialization of Theorem 2):
For any fixed `a ∈ [0, 1]` and `t ≥ 1`, PSG with step-size family `\eqref{size3}` satisfies
`f((1/t) ∑_{s=1}^t x_s) - f(x^*) ≤ (3R / (2√t)) * max_{s=1..t} ‖g_s‖` (`\eqref{conver}`). -/
theorem ergodic_convergence_hilbert {f : H → ℝ} {𝒳 : Set H} (h𝒳_ne : 𝒳.Nonempty)
    (h𝒳_closed : IsClosed 𝒳) (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f)
    {xStar : H} (hxStar : xStar ∈ 𝒳) {R a : ℝ} (hR : 0 ≤ R) (hball : InClosedBallOn 𝒳 xStar R)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {g x : ℕ → H} {t : ℕ} (ht : 1 ≤ t)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (ergodicAvg x t) - f xStar ≤
      ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t := by
  have hthm2 := weak_ergodic_convergence_hilbert h𝒳_ne h𝒳_closed h𝒳_conv hf_conv hxStar hR hball
    ha0 ha1 (by norm_num : (-1 : ℝ) ≤ 0) ht (fun h ↦ absurd h (lt_irrefl 0)) htraj
  have havg_eq :
      weightedErgodicAvg (weakErgodicWeight R a g 0) x t = ergodicAvg x t := by
    have hw0 : weakErgodicWeight R a g 0 = fun _ ↦ (1 : ℝ) := funext (weakErgodicWeight_zero R a g)
    rw [hw0, weightedErgodicAvg_one_eq_ergodicAvg]
  rw [havg_eq] at hthm2
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hsum_bound := sum_rpow_neg_half_le t
  have hnum_le :
      (t : ℝ) ^ (((0 : ℝ) + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2) ≤
        3 * Real.sqrt (t : ℝ) := by
    have ht_half : (t : ℝ) ^ (((0 : ℝ) + 1) / 2) = Real.sqrt (t : ℝ) := by
      rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hsum_rw :
        ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2) = ∑ s ∈ Icc 1 t, (s : ℝ) ^ (-1 / 2 : ℝ) := by
      refine sum_congr rfl fun s _ ↦ ?_
      congr 1
      norm_num
    linarith
  have hden_eq : 2 * ∑ s ∈ Icc 1 t, (s : ℝ) ^ ((0 : ℝ) / 2) = 2 * (t : ℝ) := by
    simp [Nat.card_Icc]
  rw [hden_eq] at hthm2
  have hpref_le :
      (((t : ℝ) ^ (((0 : ℝ) + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2)) /
        (2 * (t : ℝ))) * R * maxSubgradNorm g t ≤
      ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t := by
    have h1 :
        ((t : ℝ) ^ (((0 : ℝ) + 1) / 2) + ∑ s ∈ Icc 1 t, (s : ℝ) ^ (((0 : ℝ) - 1) / 2)) /
            (2 * (t : ℝ)) ≤
          (3 * Real.sqrt (t : ℝ)) / (2 * (t : ℝ)) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have h2 : (3 * Real.sqrt (t : ℝ)) / (2 * (t : ℝ)) = 3 / (2 * Real.sqrt (t : ℝ)) := by
      have hsq : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
      calc (3 * Real.sqrt (t : ℝ)) / (2 * (t : ℝ))
          = (3 * Real.sqrt (t : ℝ)) / (2 * (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ))) := by
            rw [← sq, hsq]
        _ = 3 / (2 * Real.sqrt (t : ℝ)) := by field_simp [hsqrt_pos.ne']
    have hM := maxSubgradNorm_nonneg g t
    have h3 : (3 / (2 * Real.sqrt (t : ℝ))) * R * maxSubgradNorm g t =
        ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t := by ring
    nlinarith [mul_nonneg hR hM]
  exact hthm2.trans hpref_le

/-- **Theorem 1 on Euclidean space `ℝ^n` (`EuclideanSpace ℝ (Fin n)`)**:
for any compact convex set `𝒳 ⊂ ℝ^n` enclosed in `B(x^*, R)`, convex `f`, and fixed `a ∈ [0, 1]`,
PSG with step-size family `\eqref{size3}` satisfies
`f((1/t) ∑_{s=1}^t x_s) - f(x^*) ≤ (3R / (2√t)) * max_{s=1..t} ‖g_s‖` (`\eqref{conver}`). -/
theorem ergodic_convergence {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_compact : IsCompact 𝒳)
    (h𝒳_conv : Convex ℝ 𝒳) (hf_conv : ConvexOn ℝ 𝒳 f) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ 𝒳) {R a : ℝ} (hR : 0 ≤ R) (hball : InClosedBallOn 𝒳 xStar R)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {g x : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ} (ht : 1 ≤ t)
    (htraj : IsPSGTrajectory f 𝒳 (lipschitzFreeStepSize R a g) g x t) :
    f (ergodicAvg x t) - f xStar ≤
      ((3 * R) / (2 * Real.sqrt (t : ℝ))) * maxSubgradNorm g t :=
  ergodic_convergence_hilbert h𝒳_ne h𝒳_compact.isClosed h𝒳_conv hf_conv hxStar hR hball
    ha0 ha1 ht htraj

end MainConvergenceTheorems

end Papers.arxiv_2410_22336

end
