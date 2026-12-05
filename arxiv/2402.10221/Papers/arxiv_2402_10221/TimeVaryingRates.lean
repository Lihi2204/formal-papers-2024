/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia,
   "Convergence Rate of Projected Subgradient Method with Time-varying Step-sizes",
   arXiv:2402.10221, https://arxiv.org/abs/2402.10221, DOI:
   https://doi.org/10.1007/s11590-024-02142-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10221.GeneralConvergence

import PaperLib.Optimization.FirstOrder.UniversalWeights

/-!
# Optimal and Weak Ergodic Convergence Rates Under Time-Varying Step Sizes

This module establishes the optimal uniform ergodic convergence rate, step-weighted logarithmic
convergence rate, log-free weak ergodic convergence rates, weight monotonicity laws, general
Lyapunov telescoping bounds, joint two-dimensional nonsmooth witness, and antitonicity sharpness
counterexample for the projected subgradient method with time-varying step sizes on compact convex
subsets of Euclidean space, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_10221.psg_euclid_timeVarying_optimal_ergodic_sub_le`: optimal uniform
  ergodic bound `f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ≤ 3 * R * L / (2 * √t)`
  under `psgTimeVaryingStepsize R L` on compact convex `X ⊆ Metric.closedBall x_star R` in
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2402_10221.psg_euclid_timeVarying_optimal_ergodic_gap_bounds`: two-sided
  ergodic optimality gap bounds `0 ≤ f x̄_t - f x_star ≤ 3 * R * L / (2 * √t)` when
  `IsMinOn f X x_star`.
- `Papers.arxiv_2402_10221.psg_euclid_stepWeighted_ergodic_sub_le`: step-weighted (`k = -1`)
  ergodic bound `(R ^ 2 + L ^ 2 * ∑ η_s ^ 2) / (2 * ∑ η_s)` for arbitrary positive step sizes on
  `ℝⁿ`.
- `Papers.arxiv_2402_10221.psgTimeVarying_stepWeighted_avg_eq_inv_sqrt_avg`: identity equating
  the `psgTimeVaryingStepsize R L`-weighted average and the `1 / √s`-weighted average when `0 < R`
  and `0 < L`.
- `Papers.arxiv_2402_10221.psg_euclid_timeVarying_inv_sqrt_ergodic_sub_le`: inverse-square-root
  weighted ergodic bound `(2 * R * L + R * L * log t) / (4 * (√(t + 1) - 1))` under
  `psgTimeVaryingStepsize R L`.
- `Papers.arxiv_2402_10221.psg_euclid_timeVarying_weak_ergodic_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_timeVarying_weak_ergodic_isBigO`: explicit finite-horizon
  and asymptotic `=O[Filter.atTop] (1 / √t)` weak ergodic convergence rates for every exponent
  `k > -1`.
- `Papers.arxiv_2402_10221.psg_timeVarying_weight_lt_of_pos`,
  `Papers.arxiv_2402_10221.psg_timeVarying_weight_gt_of_neg`: strict monotonicity of the
  normalized weights `(1 / η_s ^ k) / ∑_{j=1}^t (1 / η_j ^ k)` favoring recent iterates for `k > 0`
  and initial iterates for `k < 0`.
- `Papers.arxiv_2402_10221.lyapunov_weighted_ergodic_sub_le`: general Lyapunov /
  Bregman-divergence weighted ergodic convergence bound extending the Abel-summation proof
  technique beyond squared Euclidean distances.
- `Papers.arxiv_2402_10221.euclidNormBallIter`,
  `Papers.arxiv_2402_10221.euclid_norm_ball_joint_rates_witness`,
  `Papers.arxiv_2402_10221.exists_not_uniform_ergodic_sub_le_without_antitone`: joint
  non-degenerate 2D nonsmooth witness on the closed unit disk and hypothesis-sharpness
  counterexample on `ℝ`.

## Source correspondence

Read against Zhihan Zhu, Yanhao Zhang, and Yong Xia, *Convergence Rate of Projected Subgradient
Method with Time-varying Step-sizes* (`main.tex`,
`arXiv:2402.10221`):

- Section 1, Eq. `\eqref{size2}` & Theorem 1 (`\label{main}`, lines 149–161) and Section 2,
  Remark 2 (`\label{r3}`, lines 260–262): `Papers.arxiv_2402_10221.psgTimeVaryingStepsize`,
  `Papers.arxiv_2402_10221.psg_euclid_timeVarying_optimal_ergodic_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_timeVarying_optimal_ergodic_gap_bounds`.
- Section 2, Remark 1 (`\label{r1}` & Eq. `\eqref{bound2}`, lines 236–246):
  `Papers.arxiv_2402_10221.psg_euclid_stepWeighted_ergodic_sub_le`,
  `Papers.arxiv_2402_10221.psgTimeVarying_stepWeighted_avg_eq_inv_sqrt_avg`,
  `Papers.arxiv_2402_10221.psg_euclid_timeVarying_inv_sqrt_ergodic_sub_le`.
- Section 2, Remark 3 (unlabeled remark, lines 273–276):
  `Papers.arxiv_2402_10221.psg_euclid_timeVarying_weak_ergodic_sub_le`,
  `Papers.arxiv_2402_10221.psg_euclid_timeVarying_weak_ergodic_isBigO`,
  `Papers.arxiv_2402_10221.psg_timeVarying_weight_lt_of_pos`,
  `Papers.arxiv_2402_10221.psg_timeVarying_weight_gt_of_neg`.
- Section 2, Remark 4 (`\label{r4}`, lines 278–281):
  `Papers.arxiv_2402_10221.lyapunov_weighted_ergodic_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10221

open Optimization Set BigOperators
open scoped InnerProductSpace

/-! ### Private convex combination and Jensen helpers -/

private lemma centerMass_eq_inv_sum_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : Finset ℕ) (w : ℕ → ℝ) (x : ℕ → E) :
    (∑ s ∈ I, w s)⁻¹ • ∑ s ∈ I, w s • x s = I.centerMass w x := rfl

private lemma weighted_avg_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hX_conv : Convex ℝ X) {I : Finset ℕ} {w : ℕ → ℝ} {x : ℕ → E}
    (hw : ∀ s ∈ I, 0 ≤ w s) (hW : 0 < ∑ s ∈ I, w s) (hx : ∀ s ∈ I, x s ∈ X) :
    (∑ s ∈ I, w s)⁻¹ • ∑ s ∈ I, w s • x s ∈ X := by
  rw [centerMass_eq_inv_sum_smul]
  exact hX_conv.centerMass_mem hw hW hx

private lemma jensen_weighted_sub_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {f : E → ℝ} (hf_conv : ConvexOn ℝ X f) {I : Finset ℕ} {w : ℕ → ℝ} {x : ℕ → E}
    (x_star : E) (hw : ∀ s ∈ I, 0 ≤ w s) (hW : 0 < ∑ s ∈ I, w s) (hx : ∀ s ∈ I, x s ∈ X) :
    f ((∑ s ∈ I, w s)⁻¹ • ∑ s ∈ I, w s • x s) - f x_star ≤
      (∑ s ∈ I, w s)⁻¹ * ∑ s ∈ I, w s * (f (x s) - f x_star) := by
  have hjensen : f (I.centerMass w x) ≤ I.centerMass w (f ∘ x) :=
    hf_conv.map_centerMass_le hw hW hx
  simp only [Finset.centerMass, Function.comp_apply, smul_eq_mul] at hjensen
  have hconst : (∑ s ∈ I, w s)⁻¹ * ∑ s ∈ I, w s * f x_star = f x_star := by
    rw [← Finset.sum_mul, inv_mul_cancel_left₀ hW.ne']
  have hsplit : (∑ s ∈ I, w s)⁻¹ * ∑ s ∈ I, w s * (f (x s) - f x_star) =
      (∑ s ∈ I, w s)⁻¹ * (∑ s ∈ I, w s * f (x s)) - f x_star := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hconst]
  linarith

/-! ### 1. Optimal uniform ergodic convergence under time-varying step sizes -/

section OptimalErgodicRate

/-- On a compact convex set `X ⊆ Metric.closedBall x_star R` in `EuclideanSpace ℝ (Fin n)`, any
projected subgradient trajectory `(x, g)` for a convex objective `f` with subgradients bounded in
norm by `L` on `X` under `psgTimeVaryingStepsize R L` satisfies the uniform ergodic bound
`f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ≤ 3 * R * L / (2 * Real.sqrt t)` for all
`t ≥ 1`. -/
theorem psg_euclid_timeVarying_optimal_ergodic_sub_le
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R L : ℝ} (hXR : X ⊆ Metric.closedBall x_star R)
    {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgTimeVaryingStepsize R L) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ≤
      3 * R * L / (2 * Real.sqrt t) := by
  set I := Finset.Icc 1 t
  have hcard : (I.card : ℝ) = t := by simp only [I, Nat.card_Icc, show t + 1 - 1 = t by omega]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hR_nn : 0 ≤ R := by simpa [dist_self] using Metric.mem_closedBall.mp (hXR hx_star)
  have hL_nn : 0 ≤ L :=
    le_trans (norm_nonneg (g 1)) (hf_lip (x 1) hPSG.mem_one (g 1) (hPSG.subgrad_mem le_rfl))
  rcases hR_nn.eq_or_lt with rfl | hR_pos
  · have hmem : (t : ℝ)⁻¹ • ∑ s ∈ I, x s ∈ X := by
      have hm := weighted_avg_mem hX_conv (I := I) (w := fun _ ↦ (1 : ℝ)) (x := x)
        (fun _ _ ↦ zero_le_one) (by simp [hcard, ht_pos])
        (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_smul, hcard] using hm
    rw [dist_le_zero.mp (Metric.mem_closedBall.mp (hXR hmem)), sub_self]; simp
  · rcases hL_nn.eq_or_lt with rfl | hL_pos
    · have hj := jensen_weighted_sub_le hf_conv x_star (I := I) (w := fun _ ↦ (1 : ℝ)) (x := x)
        (fun _ _ ↦ zero_le_one) (by simp [hcard, ht_pos])
        (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_smul, one_mul, hcard] at hj
      have hnp : ∀ s ∈ I, f (x s) - f x_star ≤ 0 := fun s hs ↦ by
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hgs : g s ∈ hilbertSubdiff f (x s) := hPSG.subgrad_mem hs1
        have hg0 : g s = 0 :=
          norm_le_zero_iff.mp (hf_lip (x s) (hPSG.mem hX_comp.isClosed hX_conv hs1) (g s) hgs)
        have hsub := mem_hilbertSubdiff_iff.mp hgs x_star
        rw [hg0, inner_zero_left, add_zero] at hsub; linarith
      rw [mul_zero, zero_div]
      exact le_trans hj (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le)
        (Finset.sum_nonpos hnp))
    · have hgen := psg_euclid_weighted_ergodic_sub_le hX_comp hX_conv hf_conv hx_star hXR hPSG
        hf_lip (by norm_num : (-1 : ℝ) ≤ 0) ht
        (fun s hs ↦ psgTimeVaryingStepsize_pos hR_pos hL_pos (Finset.mem_Icc.mp hs).1)
        ((antitoneOn_psgTimeVaryingStepsize hR_pos.le hL_pos.le).mono fun _ hs ↦ hs.1)
      have hw0 : ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ (0 : ℝ) = (t : ℝ) := by
        simp [Real.rpow_zero, hcard]
      have hsmul0 : ∑ s ∈ I, (1 / (psgTimeVaryingStepsize R L s) ^ (0 : ℝ)) • x s =
          ∑ s ∈ I, x s := by simp [Real.rpow_zero]
      have hwm1 : ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ ((0 : ℝ) - 1) =
          ∑ s ∈ I, psgTimeVaryingStepsize R L s :=
        Finset.sum_congr rfl fun s _ ↦ by rw [zero_sub, Real.rpow_neg_one, one_div, inv_inv]
      rw [hw0, hsmul0, hwm1, zero_add, Real.rpow_one] at hgen
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hsum_η : ∑ s ∈ I, psgTimeVaryingStepsize R L s ≤ (R / L) * (2 * Real.sqrt t) := by
        have heq : ∑ s ∈ I, psgTimeVaryingStepsize R L s = (R / L) * ∑ s ∈ I, 1 / Real.sqrt s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [psgTimeVaryingStepsize_apply]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (sum_Icc_one_inv_sqrt_le t) (div_nonneg hR_pos.le hL_pos.le)
      have h1 : R ^ 2 / psgTimeVaryingStepsize R L t = R * L * Real.sqrt t := by
        rw [psgTimeVaryingStepsize_apply]; field_simp [hR_pos.ne', hL_pos.ne', hsq_pos.ne']
      have h2 : L ^ 2 * ((R / L) * (2 * Real.sqrt t)) = 2 * R * L * Real.sqrt t := by
        field_simp [hL_pos.ne']
      have hnum : R ^ 2 / psgTimeVaryingStepsize R L t +
          L ^ 2 * ∑ s ∈ I, psgTimeVaryingStepsize R L s ≤ 3 * R * L * Real.sqrt t := by
        linarith [mul_le_mul_of_nonneg_left hsum_η (sq_nonneg L)]
      refine le_trans hgen (le_trans (div_le_div_of_nonneg_right hnum (by positivity))
        (le_of_eq ?_))
      field_simp [ht_pos.ne', hsq_pos.ne']
      rw [Real.sq_sqrt ht_pos.le]

/-- Two-sided uniform ergodic optimality-gap bounds on `EuclideanSpace ℝ (Fin n)`: when `x_star`
minimizes `f` over the compact convex set `X ⊆ Metric.closedBall x_star R`, the uniform ergodic
iterate `(t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s` under `psgTimeVaryingStepsize R L` has nonnegative
optimality gap bounded above by `3 * R * L / (2 * Real.sqrt t)` for all `t ≥ 1`. -/
theorem psg_euclid_timeVarying_optimal_ergodic_gap_bounds
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X) (hx_min : IsMinOn f X x_star)
    {R L : ℝ} (hXR : X ⊆ Metric.closedBall x_star R)
    {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgTimeVaryingStepsize R L) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    0 ≤ f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ∧
      f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ≤
        3 * R * L / (2 * Real.sqrt t) := by
  refine ⟨?_, psg_euclid_timeVarying_optimal_ergodic_sub_le
    hX_comp hX_conv hf_conv hx_star hXR ht hPSG hf_lip⟩
  set I := Finset.Icc 1 t
  have hcard : (I.card : ℝ) = t := by simp only [I, Nat.card_Icc, show t + 1 - 1 = t by omega]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hmem := weighted_avg_mem hX_conv (I := I) (w := fun _ ↦ (1 : ℝ)) (x := x)
    (fun _ _ ↦ zero_le_one) (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, ht_pos])
    (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_smul, hcard] at hmem
  exact sub_nonneg.mpr (hx_min hmem)

end OptimalErgodicRate

/-! ### 2. Step-weighted logarithmic ergodic bound (`k = -1`) -/

section StepWeightedRate

/-- On a compact convex set `X ⊆ Metric.closedBall x_star R` in `EuclideanSpace ℝ (Fin n)`, any
projected subgradient trajectory `(x, g)` with positive step sizes `η s > 0` on `Finset.Icc 1 t`
satisfies the step-weighted ergodic bound
`f ((∑ η_s)⁻¹ • ∑ η_s • x_s) - f x_star ≤ (R ^ 2 + L ^ 2 * ∑ η_s ^ 2) / (2 * ∑ η_s)`. -/
theorem psg_euclid_stepWeighted_ergodic_sub_le
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R : ℝ} (hXR : X ⊆ Metric.closedBall x_star R) {L : ℝ}
    {η : ℕ → ℝ} {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f η x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L)
    {t : ℕ} (ht : 1 ≤ t) (hη_pos : ∀ s ∈ Finset.Icc 1 t, 0 < η s) :
    f ((∑ s ∈ Finset.Icc 1 t, η s)⁻¹ • ∑ s ∈ Finset.Icc 1 t, η s • x s) - f x_star ≤
      (R ^ 2 + L ^ 2 * ∑ s ∈ Finset.Icc 1 t, η s ^ 2) / (2 * ∑ s ∈ Finset.Icc 1 t, η s) := by
  set I := Finset.Icc 1 t
  have hW_pos : 0 < ∑ s ∈ I, η s :=
    Finset.sum_pos hη_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  have hj := jensen_weighted_sub_le hf_conv x_star (fun s hs ↦ (hη_pos s hs).le) hW_pos
    (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
  have hterm : ∀ s ∈ I, η s * (f (x s) - f x_star) ≤
      (1 / 2) * (‖x s - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) + (L ^ 2 / 2) * η s ^ 2 := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hηs : 0 < η s := hη_pos s hs
    have hstep := (psg_euclid_one_step_sub_le hx_star hPSG hs1
      (hf_lip (x s) (hPSG.mem hX_comp.isClosed hX_conv hs1) (g s) (hPSG.subgrad_mem hs1)) hηs).2
    have hmul := mul_le_mul_of_nonneg_left hstep hηs.le
    have hfirst : η s * ((‖x s - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) / (2 * η s)) =
        (1 / 2) * (‖x s - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) := by
      field_simp [hηs.ne']
    linarith
  have htel : ∑ s ∈ I, (‖x s - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) ≤ R ^ 2 := by
    have h1 := sum_Icc_mul_sub_le_of_bdd (w := fun _ ↦ (1 : ℝ))
      (d := fun m ↦ ‖x (m + 1) - x_star‖ ^ 2) zero_le_one (fun _ _ _ ↦ le_rfl) (sq_nonneg _)
      (fun i hit ↦ by
        have hdist : ‖x (i + 1) - x_star‖ ≤ R := by
          simpa only [dist_eq_norm] using Metric.mem_closedBall.mp
            (hXR (hPSG.mem hX_comp.isClosed hX_conv (by omega : 1 ≤ i + 1)))
        exact pow_le_pow_left₀ (norm_nonneg _) hdist 2) ht
    have heq_sum : ∑ s ∈ I, (1 : ℝ) * (‖x (s - 1 + 1) - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) =
        ∑ s ∈ I, (‖x s - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hs).1, one_mul]
    rw [heq_sum] at h1
    simpa using h1
  have hsum_le : ∑ s ∈ I, η s * (f (x s) - f x_star) ≤
      (R ^ 2 + L ^ 2 * ∑ s ∈ I, η s ^ 2) / 2 := by
    calc ∑ s ∈ I, η s * (f (x s) - f x_star)
        ≤ (1 / 2) * ∑ s ∈ I, (‖x s - x_star‖ ^ 2 - ‖x (s + 1) - x_star‖ ^ 2) +
            (L ^ 2 / 2) * ∑ s ∈ I, η s ^ 2 := by
          refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 2) * R ^ 2 + (L ^ 2 / 2) * ∑ s ∈ I, η s ^ 2 := by linarith
      _ = (R ^ 2 + L ^ 2 * ∑ s ∈ I, η s ^ 2) / 2 := by ring
  refine le_trans hj ?_
  calc (∑ s ∈ I, η s)⁻¹ * ∑ s ∈ I, η s * (f (x s) - f x_star)
      ≤ (∑ s ∈ I, η s)⁻¹ * ((R ^ 2 + L ^ 2 * ∑ s ∈ I, η s ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hW_pos.le)
    _ = (R ^ 2 + L ^ 2 * ∑ s ∈ I, η s ^ 2) / (2 * ∑ s ∈ I, η s) := by
        field_simp [hW_pos.ne']

/-- For `0 < R` and `0 < L`, the `psgTimeVaryingStepsize R L`-weighted ergodic average over
`Finset.Icc 1 t` coincides with the `1 / Real.sqrt s`-weighted ergodic average, canceling the
constant factor `R / L`. -/
theorem psgTimeVarying_stepWeighted_avg_eq_inv_sqrt_avg
    {n : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (t : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    (∑ s ∈ Finset.Icc 1 t, psgTimeVaryingStepsize R L s)⁻¹ •
        ∑ s ∈ Finset.Icc 1 t, psgTimeVaryingStepsize R L s • x s =
      (∑ s ∈ Finset.Icc 1 t, 1 / Real.sqrt s)⁻¹ •
        ∑ s ∈ Finset.Icc 1 t, (1 / Real.sqrt s) • x s := by
  cases t with
  | zero => simp
  | succ m =>
    set I := Finset.Icc 1 (m + 1)
    have hc_ne : R / L ≠ 0 := (div_pos hR hL).ne'
    have hsum_w : ∑ s ∈ I, psgTimeVaryingStepsize R L s =
        (R / L) * ∑ s ∈ I, 1 / Real.sqrt s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [psgTimeVaryingStepsize_apply]
      ring
    have hsum_v : ∑ s ∈ I, psgTimeVaryingStepsize R L s • x s =
        (R / L) • ∑ s ∈ I, (1 / Real.sqrt s) • x s := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [psgTimeVaryingStepsize_apply, ← mul_smul]
      congr 1
      ring
    rw [hsum_w, hsum_v, mul_inv_rev, mul_smul, inv_smul_smul₀ hc_ne]

/-- On a compact convex set `X ⊆ Metric.closedBall x_star R` in `EuclideanSpace ℝ (Fin n)`, any
projected subgradient trajectory `(x, g)` for a convex objective `f` with subgradients bounded in
norm by `L` on `X` under `psgTimeVaryingStepsize R L` satisfies the inverse-square-root weighted
ergodic bound
`f ((∑ 1 / √s)⁻¹ • ∑ (1 / √s) • x_s) - f x_star ≤`
`(2 * R * L + R * L * log t) / (4 * (√(t + 1) - 1))`
for all `t ≥ 1`. -/
theorem psg_euclid_timeVarying_inv_sqrt_ergodic_sub_le
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R L : ℝ} (hXR : X ⊆ Metric.closedBall x_star R)
    {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgTimeVaryingStepsize R L) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    f ((∑ s ∈ Finset.Icc 1 t, 1 / Real.sqrt s)⁻¹ •
        ∑ s ∈ Finset.Icc 1 t, (1 / Real.sqrt s) • x s) - f x_star ≤
      (2 * R * L + R * L * Real.log t) / (4 * (Real.sqrt (t + 1) - 1)) := by
  set I := Finset.Icc 1 t
  set w : ℕ → ℝ := fun s ↦ 1 / Real.sqrt s
  have hw_pos : ∀ s ∈ I, 0 < w s := fun s hs ↦
    div_pos one_pos (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hs).1)))
  have hW_pos : 0 < ∑ s ∈ I, w s :=
    Finset.sum_pos hw_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  have hR_nn : 0 ≤ R := by simpa [dist_self] using Metric.mem_closedBall.mp (hXR hx_star)
  have hL_nn : 0 ≤ L :=
    le_trans (norm_nonneg (g 1)) (hf_lip (x 1) hPSG.mem_one (g 1) (hPSG.subgrad_mem le_rfl))
  rcases hR_nn.eq_or_lt with rfl | hR_pos
  · have hmem : (∑ s ∈ I, w s)⁻¹ • ∑ s ∈ I, w s • x s ∈ X :=
      weighted_avg_mem hX_conv (fun s hs ↦ (hw_pos s hs).le) hW_pos
        (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
    have heq : (∑ s ∈ I, w s)⁻¹ • ∑ s ∈ I, w s • x s = x_star :=
      dist_le_zero.mp (Metric.mem_closedBall.mp (hXR hmem))
    rw [heq, sub_self]
    simp
  · rcases hL_nn.eq_or_lt with rfl | hL_pos
    · have hj := jensen_weighted_sub_le hf_conv x_star (fun s hs ↦ (hw_pos s hs).le) hW_pos
        (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
      have hnp : ∀ s ∈ I, w s * (f (x s) - f x_star) ≤ 0 := fun s hs ↦ by
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hgs : g s ∈ hilbertSubdiff f (x s) := hPSG.subgrad_mem hs1
        have hg0 : g s = 0 :=
          norm_le_zero_iff.mp (hf_lip (x s) (hPSG.mem hX_comp.isClosed hX_conv hs1) (g s) hgs)
        have hsub := mem_hilbertSubdiff_iff.mp hgs x_star
        rw [hg0, inner_zero_left, add_zero] at hsub
        exact mul_nonpos_of_nonneg_of_nonpos (hw_pos s hs).le (by linarith)
      have hrhs : (2 * R * 0 + R * 0 * Real.log t) / (4 * (Real.sqrt (t + 1) - 1)) = 0 := by ring
      rw [hrhs]
      exact le_trans hj (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hW_pos.le)
        (Finset.sum_nonpos hnp))
    · rw [← psgTimeVarying_stepWeighted_avg_eq_inv_sqrt_avg hR_pos hL_pos t x]
      have hstep := psg_euclid_stepWeighted_ergodic_sub_le hX_comp hX_conv hf_conv hx_star
        hXR hPSG hf_lip ht (fun s hs ↦ psgTimeVaryingStepsize_pos hR_pos hL_pos
          (Finset.mem_Icc.mp hs).1)
      have hnum : R ^ 2 + L ^ 2 * ∑ s ∈ I, (psgTimeVaryingStepsize R L s) ^ 2 ≤
          R ^ 2 * (2 + Real.log t) := by
        have hsum_sq : L ^ 2 * ∑ s ∈ I, (psgTimeVaryingStepsize R L s) ^ 2 =
            R ^ 2 * ∑ s ∈ I, (1 / (s : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hs_pos : (0 : ℝ) < s :=
            Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hs).1)
          have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
          rw [psgTimeVaryingStepsize_apply]; field_simp [hL_pos.ne', hs_pos.ne', hsq_pos.ne']
          rw [Real.sq_sqrt hs_pos.le]
        rw [hsum_sq]
        linarith [mul_le_mul_of_nonneg_left (sum_Icc_one_inv_le_one_add_log ht) (sq_nonneg R)]
      have hsub_pos : 0 < Real.sqrt (t + 1) - 1 := sub_pos.mpr <|
        Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one
          (by linarith [(Nat.one_le_cast (α := ℝ)).mpr ht]))
      have hden_ge : 4 * (R / L) * (Real.sqrt (t + 1) - 1) ≤
          2 * ∑ s ∈ I, psgTimeVaryingStepsize R L s := by
        have hsum_eq : ∑ s ∈ I, psgTimeVaryingStepsize R L s =
            (R / L) * ∑ s ∈ I, 1 / Real.sqrt s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [psgTimeVaryingStepsize_apply]; ring
        rw [hsum_eq]
        linarith [mul_le_mul_of_nonneg_left (two_mul_sqrt_add_one_sub_one_le_sum_Icc_one_inv_sqrt t)
          (mul_nonneg zero_le_two (div_nonneg hR_pos.le hL_pos.le))]
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (Nat.one_le_cast.mpr ht)
      have hden_low_pos : 0 < 4 * (R / L) * (Real.sqrt (t + 1) - 1) := by positivity
      refine le_trans hstep ?_
      calc (R ^ 2 + L ^ 2 * ∑ s ∈ I, (psgTimeVaryingStepsize R L s) ^ 2) /
            (2 * ∑ s ∈ I, psgTimeVaryingStepsize R L s)
          ≤ (R ^ 2 * (2 + Real.log t)) / (2 * ∑ s ∈ I, psgTimeVaryingStepsize R L s) :=
            div_le_div_of_nonneg_right hnum (le_trans hden_low_pos.le hden_ge)
        _ ≤ (R ^ 2 * (2 + Real.log t)) / (4 * (R / L) * (Real.sqrt (t + 1) - 1)) :=
            div_le_div_of_nonneg_left (by positivity) hden_low_pos hden_ge
        _ = (2 * R * L + R * L * Real.log t) / (4 * (Real.sqrt (t + 1) - 1)) := by
            field_simp [hR_pos.ne', hL_pos.ne', hsub_pos.ne']

end StepWeightedRate

/-! ### 3. Weak ergodic `O(1 / √t)` rates (`k > -1`) and weight monotonicity -/

section WeakErgodicRatesAndWeights

/-- Explicit finite-horizon log-free `O(R * L / √t)` weighted ergodic bound on
`EuclideanSpace ℝ (Fin n)` for every exponent `k > -1` under `psgTimeVaryingStepsize R L`
(`0 < R`, `0 < L`, `1 ≤ t`). -/
theorem psg_euclid_timeVarying_weak_ergodic_sub_le
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (hXR : X ⊆ Metric.closedBall x_star R)
    {k : ℝ} (hk : -1 < k) {t : ℕ} (ht : 1 ≤ t)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgTimeVaryingStepsize R L) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    f ((∑ s ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize R L s) ^ k)⁻¹ •
        ∑ s ∈ Finset.Icc 1 t, (1 / (psgTimeVaryingStepsize R L s) ^ k) • x s) - f x_star ≤
      ((1 + if k ≤ 1 then 2 / (k + 1) else 1 + 2 / (k + 1)) /
        (2 * if k ≤ 0 then 1 else 2 / (k + 2))) * (R * L / Real.sqrt t) := by
  set I := Finset.Icc 1 t
  set c₁ : ℝ := if k ≤ 1 then 2 / (k + 1) else 1 + 2 / (k + 1)
  set c₂ : ℝ := if k ≤ 0 then 1 else 2 / (k + 2)
  have hgen := psg_euclid_weighted_ergodic_sub_le hX_comp hX_conv hf_conv hx_star hXR hPSG
    hf_lip hk.le ht (fun s hs ↦ psgTimeVaryingStepsize_pos hR hL (Finset.mem_Icc.mp hs).1)
    ((antitoneOn_psgTimeVaryingStepsize hR.le hL.le).mono fun _ hs ↦ hs.1)
  set ρ : ℝ := L / R; have hρ_pos : 0 < ρ := div_pos hL hR
  have hinv_rpow : ∀ (r : ℝ) (s : ℕ), 1 ≤ s →
      1 / (psgTimeVaryingStepsize R L s) ^ r = ρ ^ r * (s : ℝ) ^ (r / 2) := fun r s hs ↦ by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
    rw [psgTimeVaryingStepsize_apply, one_div, ← Real.inv_rpow (by positivity), inv_div,
      show L * Real.sqrt s / R = ρ * Real.sqrt s by dsimp [ρ]; ring,
      Real.mul_rpow hρ_pos.le (Real.sqrt_nonneg s), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hs_pos.le, show (1 / 2 : ℝ) * r = r / 2 by ring]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hterm1 : R ^ 2 / (psgTimeVaryingStepsize R L t) ^ (k + 1) =
      R * L * ρ ^ k * (t : ℝ) ^ ((k + 1) / 2) := by
    rw [div_eq_mul_one_div, hinv_rpow (k + 1) t ht, Real.rpow_add_one hρ_pos.ne' k]
    have hRL : R ^ 2 * (ρ ^ k * ρ) = R * L * ρ ^ k := by dsimp [ρ]; field_simp [hR.ne']
    rw [← mul_assoc, hRL]
  have hterm2 : L ^ 2 * ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ (k - 1) ≤
      c₁ * (R * L * ρ ^ k * (t : ℝ) ^ ((k + 1) / 2)) := by
    have hsum_eq : ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ (k - 1) =
        ρ ^ (k - 1) * ∑ s ∈ I, (s : ℝ) ^ ((k - 1) / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs ↦ hinv_rpow (k - 1) s (Finset.mem_Icc.mp hs).1
    rw [hsum_eq, Real.rpow_sub_one hρ_pos.ne' k]
    have hcoeff : L ^ 2 * (ρ ^ k / ρ) = R * L * ρ ^ k := by
      dsimp [ρ]; field_simp [hR.ne', hL.ne']
    calc L ^ 2 * (ρ ^ k / ρ * ∑ s ∈ I, (s : ℝ) ^ ((k - 1) / 2))
        = (R * L * ρ ^ k) * ∑ s ∈ I, (s : ℝ) ^ ((k - 1) / 2) := by rw [← mul_assoc, hcoeff]
      _ ≤ (R * L * ρ ^ k) * (c₁ * (t : ℝ) ^ ((k + 1) / 2)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_rpow_half_sub_le hk ht) (by positivity)
      _ = c₁ * (R * L * ρ ^ k * (t : ℝ) ^ ((k + 1) / 2)) := by ring
  have hc₂_pos : 0 < c₂ := by
    dsimp [c₂]; split_ifs <;> [exact one_pos; exact div_pos two_pos (by linarith)]
  have hden_ge : 2 * c₂ * ρ ^ k * (t : ℝ) ^ ((k + 2) / 2) ≤
      2 * ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ k := by
    have hsum_eq : ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ k =
        ρ ^ k * ∑ s ∈ I, (s : ℝ) ^ (k / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs ↦ hinv_rpow k s (Finset.mem_Icc.mp hs).1
    rw [hsum_eq]
    linarith [mul_le_mul_of_nonneg_left (rpow_half_add_le_sum_Icc_one_rpow_half hk ht)
      (mul_nonneg zero_le_two (Real.rpow_nonneg hρ_pos.le k))]
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]; split_ifs
    · exact div_pos two_pos (by linarith)
    · exact add_pos one_pos (div_pos two_pos (by linarith))
  have hden_low_pos : 0 < 2 * c₂ * ρ ^ k * (t : ℝ) ^ ((k + 2) / 2) := by positivity
  refine le_trans hgen ?_
  calc (R ^ 2 / (psgTimeVaryingStepsize R L t) ^ (k + 1) +
          L ^ 2 * ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ (k - 1)) /
        (2 * ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ k)
      ≤ ((1 + c₁) * (R * L * ρ ^ k * (t : ℝ) ^ ((k + 1) / 2))) /
          (2 * ∑ s ∈ I, 1 / (psgTimeVaryingStepsize R L s) ^ k) := by
        refine div_le_div_of_nonneg_right ?_ (le_trans hden_low_pos.le hden_ge)
        rw [hterm1]
        linarith [show R * L * ρ ^ k * (t : ℝ) ^ ((k + 1) / 2) +
          c₁ * (R * L * ρ ^ k * (t : ℝ) ^ ((k + 1) / 2)) =
          (1 + c₁) * (R * L * ρ ^ k * (t : ℝ) ^ ((k + 1) / 2)) by ring]
    _ ≤ ((1 + c₁) * (R * L * ρ ^ k * (t : ℝ) ^ ((k + 1) / 2))) /
          (2 * c₂ * ρ ^ k * (t : ℝ) ^ ((k + 2) / 2)) :=
        div_le_div_of_nonneg_left (by positivity) hden_low_pos hden_ge
    _ = ((1 + c₁) / (2 * c₂)) * (R * L / Real.sqrt t) := by
        have ht_split : (t : ℝ) ^ ((k + 2) / 2) = (t : ℝ) ^ ((k + 1) / 2) * Real.sqrt t := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]; congr 1; ring
        have hρk_ne : ρ ^ k ≠ 0 := (Real.rpow_pos_of_pos hρ_pos k).ne'
        have htk_ne : (t : ℝ) ^ ((k + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
        have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        rw [ht_split]; field_simp [hc₂_pos.ne', hρk_ne, htk_ne, hsq_ne]

/-- Asymptotic `O(1 / √t)` weak ergodic convergence rate on `EuclideanSpace ℝ (Fin n)`: when
`x_star` minimizes the convex objective `f` on the compact convex set
`X ⊆ Metric.closedBall x_star R` (`0 < R`, `0 < L`), for every `k > -1` the `η_s ^ (-k)`-weighted
ergodic optimality gap satisfies `=O[Filter.atTop] (fun t ↦ 1 / Real.sqrt t)` without any
logarithmic factor. -/
theorem psg_euclid_timeVarying_weak_ergodic_isBigO
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : x_star ∈ X) (hx_min : IsMinOn f X x_star)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (hXR : X ⊆ Metric.closedBall x_star R)
    {k : ℝ} (hk : -1 < k)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)}
    (hPSG : IsProjSubgradTraj X f (psgTimeVaryingStepsize R L) x g)
    (hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦
        f ((∑ s ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize R L s) ^ k)⁻¹ •
            ∑ s ∈ Finset.Icc 1 t, (1 / (psgTimeVaryingStepsize R L s) ^ k) • x s) - f x_star)
      (fun t : ℕ ↦ 1 / Real.sqrt t) := by
  set C : ℝ := ((1 + if k ≤ 1 then 2 / (k + 1) else 1 + 2 / (k + 1)) /
      (2 * if k ≤ 0 then 1 else 2 / (k + 2))) * (R * L)
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  set I := Finset.Icc 1 t
  set w : ℕ → ℝ := fun s ↦ 1 / (psgTimeVaryingStepsize R L s) ^ k
  have hw_pos : ∀ s ∈ I, 0 < w s := fun s hs ↦
    div_pos one_pos (Real.rpow_pos_of_pos
      (psgTimeVaryingStepsize_pos hR hL (Finset.mem_Icc.mp hs).1) k)
  have hW_pos : 0 < ∑ s ∈ I, w s :=
    Finset.sum_pos hw_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  have hmem : (∑ s ∈ I, w s)⁻¹ • ∑ s ∈ I, w s • x s ∈ X :=
    weighted_avg_mem hX_conv (fun s hs ↦ (hw_pos s hs).le) hW_pos
      (fun s hs ↦ hPSG.mem hX_comp.isClosed hX_conv (Finset.mem_Icc.mp hs).1)
  have hgap_nn : 0 ≤ f ((∑ s ∈ I, w s)⁻¹ • ∑ s ∈ I, w s • x s) - f x_star :=
    sub_nonneg.mpr (hx_min hmem)
  have hbound := psg_euclid_timeVarying_weak_ergodic_sub_le
    hX_comp hX_conv hf_conv hx_star hR hL hXR hk ht hPSG hf_lip
  have hinv_nn : 0 ≤ 1 / Real.sqrt t := div_nonneg zero_le_one (Real.sqrt_nonneg t)
  rw [Real.norm_of_nonneg hgap_nn, Real.norm_of_nonneg hinv_nn]
  refine le_trans hbound (le_of_eq ?_)
  dsimp [C]
  ring

/-- When `k > 0`, `0 < R`, and `0 < L`, the normalized ergodic weights under
`psgTimeVaryingStepsize R L` are strictly increasing with the iteration index (`1 ≤ s₁ < s₂ ≤ t`),
assigning strictly smaller weights to initial iterates and strictly larger weights to more recent
iterates. -/
theorem psg_timeVarying_weight_lt_of_pos
    {R L k : ℝ} (hR : 0 < R) (hL : 0 < L) (hk : 0 < k)
    {s₁ s₂ t : ℕ} (hs₁ : 1 ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ t) :
    (1 / (psgTimeVaryingStepsize R L s₁) ^ k) /
        (∑ j ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize R L j) ^ k) <
      (1 / (psgTimeVaryingStepsize R L s₂) ^ k) /
        (∑ j ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize R L j) ^ k) := by
  have hs₂_ge : 1 ≤ s₂ := hs₁.trans hlt.le
  have hη₂_pos : 0 < psgTimeVaryingStepsize R L s₂ := psgTimeVaryingStepsize_pos hR hL hs₂_ge
  have hη_lt : psgTimeVaryingStepsize R L s₂ < psgTimeVaryingStepsize R L s₁ :=
    strictAntiOn_psgTimeVaryingStepsize hR hL hs₁ hs₂_ge hlt
  have hnum_lt : 1 / (psgTimeVaryingStepsize R L s₁) ^ k <
      1 / (psgTimeVaryingStepsize R L s₂) ^ k :=
    div_lt_div_of_pos_left one_pos (Real.rpow_pos_of_pos hη₂_pos k)
      (Real.rpow_lt_rpow hη₂_pos.le hη_lt hk)
  have hW_pos : 0 < ∑ j ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize R L j) ^ k :=
    Finset.sum_pos
      (fun j hj ↦ div_pos one_pos (Real.rpow_pos_of_pos
        (psgTimeVaryingStepsize_pos hR hL (Finset.mem_Icc.mp hj).1) k))
      ⟨s₂, Finset.mem_Icc.mpr ⟨hs₂_ge, hs₂⟩⟩
  exact div_lt_div_of_pos_right hnum_lt hW_pos

/-- When `k < 0`, `0 < R`, and `0 < L`, the normalized ergodic weights under
`psgTimeVaryingStepsize R L` are strictly decreasing with the iteration index (`1 ≤ s₁ < s₂ ≤ t`),
assigning strictly larger weights to initial iterates and strictly smaller weights to more recent
iterates. -/
theorem psg_timeVarying_weight_gt_of_neg
    {R L k : ℝ} (hR : 0 < R) (hL : 0 < L) (hk : k < 0)
    {s₁ s₂ t : ℕ} (hs₁ : 1 ≤ s₁) (hlt : s₁ < s₂) (hs₂ : s₂ ≤ t) :
    (1 / (psgTimeVaryingStepsize R L s₁) ^ k) /
        (∑ j ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize R L j) ^ k) >
      (1 / (psgTimeVaryingStepsize R L s₂) ^ k) /
        (∑ j ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize R L j) ^ k) := by
  have hs₂_ge : 1 ≤ s₂ := hs₁.trans hlt.le
  have hη₁_pos : 0 < psgTimeVaryingStepsize R L s₁ := psgTimeVaryingStepsize_pos hR hL hs₁
  have hη₂_pos : 0 < psgTimeVaryingStepsize R L s₂ := psgTimeVaryingStepsize_pos hR hL hs₂_ge
  have hη_lt : psgTimeVaryingStepsize R L s₂ < psgTimeVaryingStepsize R L s₁ :=
    strictAntiOn_psgTimeVaryingStepsize hR hL hs₁ hs₂_ge hlt
  have hnum_lt : 1 / (psgTimeVaryingStepsize R L s₂) ^ k <
      1 / (psgTimeVaryingStepsize R L s₁) ^ k :=
    div_lt_div_of_pos_left one_pos (Real.rpow_pos_of_pos hη₁_pos k)
      (Real.rpow_lt_rpow_of_neg hη₂_pos hη_lt hk)
  have hW_pos : 0 < ∑ j ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize R L j) ^ k :=
    Finset.sum_pos
      (fun j hj ↦ div_pos one_pos (Real.rpow_pos_of_pos
        (psgTimeVaryingStepsize_pos hR hL (Finset.mem_Icc.mp hj).1) k))
      ⟨s₂, Finset.mem_Icc.mpr ⟨hs₂_ge, hs₂⟩⟩
  exact div_lt_div_of_pos_right hnum_lt hW_pos

end WeakErgodicRatesAndWeights

/-! ### 4. General Lyapunov / Bregman-divergence weighted ergodic extension -/

section LyapunovExtension

/-- General Lyapunov / Bregman-divergence weighted ergodic convergence bound on
`EuclideanSpace ℝ (Fin n)`: for any sequence `x` in `X`, convex `f` on `X`, reference point
`x_star`, exponent `k ≥ -1`, positive nonincreasing step sizes `η` on `Set.Icc 1 t`, and potential
sequence `D : ℕ → ℝ` satisfying `0 ≤ D (t + 1)`, `D s ≤ B` on `Finset.Icc 1 t`, and the one-step
descent inequality `f (x s) - f x_star ≤ (D s - D (s + 1)) / (2 * η s) + η s / 2 * L ^ 2`, the
`1 / η_s ^ k`-weighted ergodic iterate satisfies
`f x̄_t - f x_star ≤ (B / η_t ^ (k + 1) + L ^ 2 * ∑ 1 / η_s ^ (k - 1)) / (2 * ∑ 1 / η_s ^ k)`. -/
theorem lyapunov_weighted_ergodic_sub_le
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ X f)
    (x_star : EuclideanSpace ℝ (Fin n))
    {B L k : ℝ} (hk : -1 ≤ k)
    {η D : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {t : ℕ} (ht : 1 ≤ t)
    (hx_mem : ∀ s ∈ Finset.Icc 1 t, x s ∈ X)
    (hη_pos : ∀ s ∈ Finset.Icc 1 t, 0 < η s)
    (hη_anti : AntitoneOn η (Set.Icc 1 t))
    (hD_end : 0 ≤ D (t + 1))
    (hD_bdd : ∀ s ∈ Finset.Icc 1 t, D s ≤ B)
    (hstep : ∀ s ∈ Finset.Icc 1 t,
      f (x s) - f x_star ≤ (D s - D (s + 1)) / (2 * η s) + η s / 2 * L ^ 2) :
    f ((∑ s ∈ Finset.Icc 1 t, 1 / η s ^ k)⁻¹ • ∑ s ∈ Finset.Icc 1 t, (1 / η s ^ k) • x s) -
        f x_star ≤
      (B / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ Finset.Icc 1 t, 1 / η s ^ (k - 1)) /
        (2 * ∑ s ∈ Finset.Icc 1 t, 1 / η s ^ k) := by
  set I := Finset.Icc 1 t
  set w : ℕ → ℝ := fun s ↦ 1 / η s ^ k
  set a : ℕ → ℝ := fun s ↦ 1 / η s ^ (k + 1)
  have h1_mem : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
  have hw_pos : ∀ s ∈ I, 0 < w s := fun s hs ↦
    div_pos one_pos (Real.rpow_pos_of_pos (hη_pos s hs) k)
  have hW_pos : 0 < ∑ s ∈ I, w s := Finset.sum_pos hw_pos ⟨1, h1_mem⟩
  have hjensen := jensen_weighted_sub_le hf_conv x_star
    (fun s hs ↦ (hw_pos s hs).le) hW_pos hx_mem
  have ha_mono : ∀ i, 1 ≤ i → i < t → a i ≤ a (i + 1) := fun i hi hit ↦ by
    have hηv : 0 < η (i + 1) := hη_pos (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hηv (k + 1))
      (Real.rpow_le_rpow hηv.le (hη_anti ⟨hi, hit.le⟩ ⟨by omega, by omega⟩ (Nat.le_succ i))
        (by linarith))
  have ha1_nn : 0 ≤ a 1 :=
    (div_pos one_pos (Real.rpow_pos_of_pos (hη_pos 1 h1_mem) (k + 1))).le
  have hterm : ∀ s ∈ I, w s * (f (x s) - f x_star) ≤
      (1 / 2) * (a s * (D s - D (s + 1))) + (L ^ 2 / 2) * (1 / η s ^ (k - 1)) := by
    intro s hs
    have hηs : 0 < η s := hη_pos s hs
    have hηk_ne : η s ^ k ≠ 0 := (Real.rpow_pos_of_pos hηs k).ne'
    have hmul := mul_le_mul_of_nonneg_left (hstep s hs) (hw_pos s hs).le
    have hfirst : w s * ((D s - D (s + 1)) / (2 * η s)) =
        (1 / 2) * (a s * (D s - D (s + 1))) := by
      dsimp [w, a]
      rw [Real.rpow_add_one hηs.ne' k]
      field_simp [hηs.ne', hηk_ne]
    have hsecond : w s * (η s / 2 * L ^ 2) = (L ^ 2 / 2) * (1 / η s ^ (k - 1)) := by
      dsimp [w]
      rw [Real.rpow_sub_one hηs.ne' k]
      field_simp [hηs.ne', hηk_ne]
    linarith
  have habel := sum_Icc_mul_sub_le_of_bdd (w := a) (d := fun m ↦ D (m + 1)) ha1_nn ha_mono
    hD_end (fun i hit ↦ hD_bdd (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ht
  have hsum_le : ∑ s ∈ I, w s * (f (x s) - f x_star) ≤
      (B / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ I, 1 / η s ^ (k - 1)) / 2 := by
    calc ∑ s ∈ I, w s * (f (x s) - f x_star)
        ≤ (1 / 2) * (∑ s ∈ I, a s * (D s - D (s + 1))) +
            (L ^ 2 / 2) * ∑ s ∈ I, 1 / η s ^ (k - 1) := by
          refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 2) * (a t * B) + (L ^ 2 / 2) * ∑ s ∈ I, 1 / η s ^ (k - 1) := by
          have heq_sum : ∑ s ∈ I, a s * (D (s - 1 + 1) - D (s + 1)) =
              ∑ s ∈ I, a s * (D s - D (s + 1)) :=
            Finset.sum_congr rfl fun s hs ↦ by
              rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hs).1]
          have habel' : ∑ s ∈ I, a s * (D s - D (s + 1)) ≤ a t * B := heq_sum ▸ habel
          linarith
      _ = (B / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ I, 1 / η s ^ (k - 1)) / 2 := by
          dsimp [a]
          ring
  refine le_trans hjensen ?_
  calc (∑ s ∈ I, w s)⁻¹ * ∑ s ∈ I, w s * (f (x s) - f x_star)
      ≤ (∑ s ∈ I, w s)⁻¹ * ((B / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ I, 1 / η s ^ (k - 1)) / 2) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hW_pos.le)
    _ = (B / η t ^ (k + 1) + L ^ 2 * ∑ s ∈ I, 1 / η s ^ (k - 1)) / (2 * ∑ s ∈ I, w s) := by
        field_simp [hW_pos.ne']

end LyapunovExtension

/-! ### 5. Joint non-degenerate 2D nonsmooth Euclidean witness and sharpness -/

section JointWitnessAndSharpness

/-- Concrete deterministic projected subgradient iterate sequence on `EuclideanSpace ℝ (Fin 2)` for
`f = norm` on `Metric.closedBall 0 1`, starting at `EuclideanSpace.single 0 1` under
`psgTimeVaryingStepsize 1 1` and `normSubgradOracle`. -/
@[expose] def euclidNormBallIter : ℕ → EuclideanSpace ℝ (Fin 2) :=
  projSubgradIter (Metric.closedBall 0 1) (psgTimeVaryingStepsize 1 1)
    normSubgradOracle (EuclideanSpace.single 0 1)

/-- Definitional unfolding of `Papers.arxiv_2402_10221.euclidNormBallIter`. -/
theorem euclidNormBallIter_def : euclidNormBallIter =
    projSubgradIter (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (psgTimeVaryingStepsize 1 1) normSubgradOracle (EuclideanSpace.single 0 1) := rfl

private lemma norm_euclidSingle_zero : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]

/-- `euclidNormBallIter` coupled with `normSubgradOracle` forms a valid `1`-indexed projected
subgradient trajectory for `norm` on the closed unit disk in `ℝ²`. -/
theorem euclidNormBallIter_isProjSubgradTraj :
    IsProjSubgradTraj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) norm
      (psgTimeVaryingStepsize 1 1) euclidNormBallIter
      (fun s ↦ normSubgradOracle (euclidNormBallIter s)) := by
  rw [euclidNormBallIter_def]
  refine isProjSubgradTraj_projSubgradIter Metric.isClosed_closedBall (convex_closedBall 0 1)
    (psgTimeVaryingStepsize 1 1) ?_ (fun z _ ↦ normSubgradOracle_mem_hilbertSubdiff_norm z)
  rw [Metric.mem_closedBall, dist_zero_right, norm_euclidSingle_zero]

/-- Explicit second iterate `euclidNormBallIter 2 = 0`, reaching the nonsmooth minimizer of `norm`
on `Metric.closedBall 0 1` in one step. -/
theorem euclidNormBallIter_two : euclidNormBallIter 2 = 0 := by
  rw [euclidNormBallIter_def, projSubgradIter_succ _ _ _ _ le_rfl, projSubgradIter_one,
    projSubgradStep_def]
  have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := norm_euclidSingle_zero; rw [h0, norm_zero] at h1; norm_num at h1
  rw [normSubgradOracle_of_ne_zero hne, norm_euclidSingle_zero, inv_one, one_smul,
    psgTimeVaryingStepsize_apply, Nat.cast_one, Real.sqrt_one, mul_one, div_one, one_smul, sub_self]
  exact metricProj_eq_self (Metric.mem_closedBall_self zero_le_one)

/-- Joint non-degenerate two-dimensional nonsmooth witness on `EuclideanSpace ℝ (Fin 2)` for
`X = Metric.closedBall 0 1`, `f = norm`, `x_star = 0`, `R = 1`, `L = 1`, and
`euclidNormBallIter`: certifies compactness and convexity of `X`, convexity and global optimality
of `norm` at `0`, pointwise nonempty `1`-bounded subdifferentials on `X`, non-degeneracy
`euclidNormBallIter 1 ≠ 0` with `euclidNormBallIter 2 = 0`, both the optimal `3 / (2 * √t)`
uniform ergodic bound and the `(2 + log t) / (4 * (√(t + 1) - 1))` inverse-square-root weighted
ergodic bound for all `t ≥ 1`, and the asymptotic `=O[Filter.atTop] (1 / √t)` weak ergodic bound
for every `k > -1`. -/
theorem euclid_norm_ball_joint_rates_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsCompact X ∧
      Convex ℝ X ∧
      ConvexOn ℝ X norm ∧
      IsMinOn norm X 0 ∧
      (∀ z ∈ X, (hilbertSubdiff norm z).Nonempty) ∧
      (∀ z ∈ X, ∀ v ∈ hilbertSubdiff norm z, ‖v‖ ≤ 1) ∧
      IsProjSubgradTraj X norm (psgTimeVaryingStepsize 1 1) euclidNormBallIter
        (fun s ↦ normSubgradOracle (euclidNormBallIter s)) ∧
      euclidNormBallIter 1 ≠ 0 ∧
      euclidNormBallIter 2 = 0 ∧
      (∀ t : ℕ, 1 ≤ t →
        ‖(t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, euclidNormBallIter s‖ ≤ 3 / (2 * Real.sqrt t) ∧
          ‖(∑ s ∈ Finset.Icc 1 t, 1 / Real.sqrt s)⁻¹ •
              ∑ s ∈ Finset.Icc 1 t, (1 / Real.sqrt s) • euclidNormBallIter s‖ ≤
            (2 + Real.log t) / (4 * (Real.sqrt (t + 1) - 1))) ∧
      (∀ k : ℝ, -1 < k →
        Asymptotics.IsBigO Filter.atTop
          (fun t : ℕ ↦
            ‖(∑ s ∈ Finset.Icc 1 t, 1 / (psgTimeVaryingStepsize 1 1 s) ^ k)⁻¹ •
                ∑ s ∈ Finset.Icc 1 t,
                  (1 / (psgTimeVaryingStepsize 1 1 s) ^ k) • euclidNormBallIter s‖)
          (fun t : ℕ ↦ 1 / Real.sqrt t)) := by
  dsimp only
  set X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hX_comp : IsCompact X := isCompact_closedBall 0 1
  have hX_conv : Convex ℝ X := convex_closedBall 0 1
  have hf_conv : ConvexOn ℝ X norm :=
    ⟨hX_conv, fun x _ y _ a b ha hb _ ↦ by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]⟩
  have hx_star : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := Metric.mem_closedBall_self zero_le_one
  have hx_min : IsMinOn norm X 0 := fun z _ ↦ by dsimp only; rw [norm_zero]; exact norm_nonneg z
  have hsub_ne : ∀ z ∈ X, (hilbertSubdiff norm z).Nonempty :=
    fun z _ ↦ ⟨normSubgradOracle z, normSubgradOracle_mem_hilbertSubdiff_norm z⟩
  have hf_lip : ∀ z ∈ X, ∀ v ∈ hilbertSubdiff norm z, ‖v‖ ≤ 1 := fun _ _ _ hv ↦ by
    simpa using norm_le_of_lipschitzWith_of_mem_hilbertSubdiff lipschitzWith_one_norm hv
  have htraj : IsProjSubgradTraj X norm (psgTimeVaryingStepsize 1 1) euclidNormBallIter
      (fun s ↦ normSubgradOracle (euclidNormBallIter s)) := euclidNormBallIter_isProjSubgradTraj
  have hx1_ne : euclidNormBallIter 1 ≠ 0 := by
    rw [euclidNormBallIter_def, projSubgradIter_one]
    intro h0
    have h1 := norm_euclidSingle_zero
    rw [h0, norm_zero] at h1
    norm_num at h1
  refine ⟨hX_comp, hX_conv, hf_conv, hx_min, hsub_ne, hf_lip, htraj, hx1_ne,
    euclidNormBallIter_two, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · have hopt := psg_euclid_timeVarying_optimal_ergodic_sub_le
        hX_comp hX_conv hf_conv hx_star Set.Subset.rfl ht htraj hf_lip
      simpa only [norm_zero, sub_zero, mul_one] using hopt
    · have hinv := psg_euclid_timeVarying_inv_sqrt_ergodic_sub_le
        hX_comp hX_conv hf_conv hx_star Set.Subset.rfl ht htraj hf_lip
      simpa only [norm_zero, sub_zero, mul_one, one_mul] using hinv
  · intro k hk
    have hbigO := psg_euclid_timeVarying_weak_ergodic_isBigO
      hX_comp hX_conv hf_conv hx_star hx_min one_pos one_pos Set.Subset.rfl hk htraj hf_lip
    simpa only [norm_zero, sub_zero] using hbigO

/-- **Sharpness of step-size antitonicity for `k = 0`**: on `ℝ` with `X = Set.Icc 0 10`,
`f z = z`, `x_star = 0`, `R = 10`, `L = 1`, `x 1 = 10`, and strictly increasing positive step sizes
`η 1 = 1 < 10 = η 2`, all other hypotheses of the `k = 0` weighted ergodic bound hold at `t = 2`,
yet `f ((x 1 + x 2) / 2) - f x_star = 19 / 2 > 21 / 4`. -/
theorem exists_not_uniform_ergodic_sub_le_without_antitone :
    ∃ (X : Set ℝ) (f : ℝ → ℝ) (x_star R L : ℝ) (η : ℕ → ℝ) (x g : ℕ → ℝ) (t : ℕ),
      IsClosed X ∧ Convex ℝ X ∧ ConvexOn ℝ X f ∧ x_star ∈ X ∧
      X ⊆ Metric.closedBall x_star R ∧ IsProjSubgradTraj X f η x g ∧
      (∀ z ∈ X, ∀ v ∈ hilbertSubdiff f z, ‖v‖ ≤ L) ∧
      1 ≤ t ∧ (∀ s ∈ Finset.Icc 1 t, 0 < η s) ∧
      ¬ (f ((t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, x s) - f x_star ≤
          (R ^ 2 / η t + L ^ 2 * ∑ s ∈ Finset.Icc 1 t, η s) / (2 * t)) := by
  let X : Set ℝ := Set.Icc 0 10
  let f : ℝ → ℝ := fun z ↦ z
  let η : ℕ → ℝ := fun s ↦ if s = 1 then 1 else 10
  let x : ℕ → ℝ := projSubgradIter X η (fun _ ↦ 1) 10
  have h1_sub : ∀ z : ℝ, (1 : ℝ) ∈ hilbertSubdiff f z := fun z ↦ by
    rw [mem_hilbertSubdiff_iff]; intro y; simp only [f, RCLike.inner_apply, conj_trivial]; linarith
  have hsub_eq : ∀ z v : ℝ, v ∈ hilbertSubdiff f z → v = 1 := fun z v hv ↦ by
    rw [mem_hilbertSubdiff_iff] at hv
    have h_up := hv (z + 1); have h_dn := hv (z - 1)
    simp only [f, RCLike.inner_apply, conj_trivial] at h_up h_dn; linarith
  refine ⟨X, f, 0, 10, 1, η, x, fun _ ↦ 1, 2, isClosed_Icc, convex_Icc 0 10,
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Icc 0 10), ⟨le_rfl, by norm_num⟩, ?_,
    isProjSubgradTraj_projSubgradIter isClosed_Icc (convex_Icc 0 10) η ⟨by norm_num, le_rfl⟩
      (fun z _ ↦ h1_sub z), ?_, by omega, ?_, ?_⟩
  · intro z hz; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hz.1]; exact hz.2
  · intro z _ v hv; rw [hsub_eq z v hv, norm_one]
  · intro s _; dsimp [η]; split_ifs <;> norm_num
  · have hx1 : x 1 = 10 := rfl
    have hx2 : x 2 = 9 := by
      change projSubgradStep X (η 1) 10 1 = 9
      rw [projSubgradStep_def, show (10 : ℝ) - η 1 • (1 : ℝ) = 9 by dsimp [η]; norm_num]
      exact metricProj_eq_self ⟨by norm_num, by norm_num⟩
    have hpair : Finset.Icc (1 : ℕ) 2 = {1, 2} := rfl
    rw [hpair, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hx1, hx2]
    dsimp [f, η]; norm_num

end JointWitnessAndSharpness

end Papers.arxiv_2402_10221

end
end
