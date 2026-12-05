module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.GreedyLinesearch

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Appendix B: Greedy Newton Segment Gradient Bounds and Remarks

Formalization of Appendix B on `EuclideanSpace ℝ (Fin d)`: the
comparison between Greedy Newton objective decrease and the `GRLS` ratio, the general
`IsLocalHolderSmoothQ` segment gradient bound, the `IsLocalHessianHolder`
endpoint-and-one maximum bound, the `ν = 0` linear segment bound, and counterexamples documenting
four sign/factor discrepancies in `UN.tex` (`arXiv:2405.18926v1`).

## Main declarations

- **Objective decrease vs `GRLS` ratio (`UN.tex`, lines 937–942)**:
  - `Papers.arxiv_2405_18926.greedy_decrease_ratio_ge`,
    `Papers.arxiv_2405_18926.exists_counterexample_appendix_b_sign_reversal`.
- **General `(q, M_q)` segment dual-norm bound (`UN.tex`, lines 962–985)**:
  - `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.localDualNorm_dampedNewton_le_two_mul`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.localDualNorm_newtonSegmentOn_le_two_mul`,
    `Papers.arxiv_2405_18926.aup_limit_inv_le_of_dualNorm_le`,
    `Papers.arxiv_2405_18926.exists_counterexample_appendix_b_aup_limit`.
- **Hessian Hölder segment maximum (`UN.tex`, lines 988–1007)**:
  - `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_newtonSegmentOn_le_max`,
    `Papers.arxiv_2405_18926.sSup_hessianSegmentBound_eq_max`,
    `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_newtonSegment_le_max`.
- **`ν = 0` Hessian Lipschitz segment bound (`UN.tex`, lines 1009–1018)**:
  - `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_dampedNewton_zero_le`,
    `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_newtonSegmentOn_zero_le`,
    `Papers.arxiv_2405_18926.exists_counterexample_appendix_b_remark_three_half`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Appendix B (`\label{sec:greedy_newton}`, lines 923–1019).

## Formalization notes

- **Sign reversal on negative objective differences (`UN.tex`, lines 939–940,
  `arXiv:2405.18926v1`)**: Since `f y - f x ≤ 0` and
  `‖∇f(y)‖_x^* ≤ c_bar * ‖∇f(x)‖_x^*`, dividing the negative difference `f y - f x` by a smaller
  squared dual norm reverses the direction of the inequality:
  `c_bar ^ 2 * ((f y - f x) / ‖∇f(y)‖_x^{*2}) ≤ (f y - f x) / ‖∇f(x)‖_x^{*2}`
  (equivalently, `(f x - f y) / ‖∇f(x)‖_x^{*2} ≤ c_bar ^ 2 * ((f x - f y) / ‖∇f(y)‖_x^{*2})` on
  nonnegative decreases `f x - f y ≥ 0`), as formalized in `greedy_decrease_ratio_ge` and witnessed
  by `exists_counterexample_appendix_b_sign_reversal`.
- **Monotonicity direction in `\label{eq:aup_limit}` (`UN.tex`, lines 979–980,
  `arXiv:2405.18926v1`)**: When `‖∇f(x^k)‖_{x^k}^* ≤ ‖∇f(x^0)‖_{x^0}^*`, `(9 * M_q) ^ (1/(q-1)) *
  ‖∇f(x^k)‖_{x^k}^{* (q-2)/(q-1)} ≤ (9 * M_q) ^ (1/(q-1)) * ‖∇f(x^0)‖_{x^0}^{* (q-2)/(q-1)}`, so
  taking reciprocals yields `(1 + ... x^0 ...)⁻¹ ≤ (1 + ... x^k ...)⁻¹` rather than the reversed
  inequality printed in line 980 (`aup_limit_inv_le_of_dualNorm_le` and
  `exists_counterexample_appendix_b_aup_limit`).
- **Endpoint condition `1 ∈ [α_low, α_up]` (`UN.tex`, line 998, `arXiv:2405.18926v1`)**:
  The upper bound `max {φ α_low, φ α_up, φ 1}` holds unconditionally when `0 ≤ α_low ≤ α_up`,
  whereas exact equality `sSup (φ '' [α_low, α_up]) = max {φ α_low, φ α_up, φ 1}` requires
  `α_low ≤ 1 ≤ α_up` (`sSup_hessianSegmentBound_eq_max`).
- **Missing factor `2` in Remark 3 (`UN.tex`, lines 1010–1015, `arXiv:2405.18926v1`)**:
  For `IsLocalHessianHolder f 0 L` with `1 ≤ L`, the derivative bound is `|1 - α| + L * α` rather
  than `|1 - α| + (L / 2) * α` (`IsLocalHessianHolder.localDualNorm_dampedNewton_zero_le` and
  `exists_counterexample_appendix_b_remark_three_half`).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

section GreedyAppendix

variable {d : ℕ}

/-- Sign-repaired Appendix B (`UN.tex`, lines 939–940) ratio comparison: if `f y ≤ f x`,
`∇f(y) ≠ 0`, `∇f(x) ≠ 0`, and `‖∇f(y)‖_x^* ≤ c_bar * ‖∇f(x)‖_x^*` (`0 ≤ c_bar`), then
`c_bar ^ 2 * ((f y - f x) / ‖∇f(y)‖_x^{*2}) ≤ (f y - f x) / ‖∇f(x)‖_x^{*2}` (and dually for
the nonnegative decrease `f x - f y`). -/
theorem greedy_decrease_ratio_ge {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x y : EuclideanSpace ℝ (Fin d)} {c_bar : ℝ} (_hc : 0 ≤ c_bar) (hfy : f y ≤ f x)
    (hy_ne : gradient f y ≠ 0) (hx_ne : gradient f x ≠ 0)
    (hgrad : localDualNorm f x (gradient f y) ≤ c_bar * localDualNorm f x (gradient f x)) :
    c_bar ^ 2 * ((f y - f x) / localDualNorm f x (gradient f y) ^ 2) ≤
        (f y - f x) / localDualNorm f x (gradient f x) ^ 2 ∧
      (f x - f y) / localDualNorm f x (gradient f x) ^ 2 ≤
        c_bar ^ 2 * ((f x - f y) / localDualNorm f x (gradient f y) ^ 2) := by
  have hy_pos : 0 < localDualNorm f x (gradient f y) ^ 2 :=
    sq_pos_of_pos ((hf.localDualNorm_pos_iff x).mpr hy_ne)
  have hx_pos : 0 < localDualNorm f x (gradient f x) ^ 2 :=
    sq_pos_of_pos ((hf.localDualNorm_pos_iff x).mpr hx_ne)
  have hsq : localDualNorm f x (gradient f y) ^ 2 ≤
      c_bar ^ 2 * localDualNorm f x (gradient f x) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (localDualNorm_nonneg _ _ _) hgrad 2
  have hpos : (f x - f y) / localDualNorm f x (gradient f x) ^ 2 ≤
      c_bar ^ 2 * ((f x - f y) / localDualNorm f x (gradient f y) ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ hx_pos hy_pos]
    have hdiff : 0 ≤ f x - f y := sub_nonneg.mpr hfy
    nlinarith only [hsq, hdiff]
  refine ⟨?_, hpos⟩
  have hneg : (f y - f x) / localDualNorm f x (gradient f x) ^ 2 =
      -((f x - f y) / localDualNorm f x (gradient f x) ^ 2) := by ring
  have hneg2 : c_bar ^ 2 * ((f y - f x) / localDualNorm f x (gradient f y) ^ 2) =
      -(c_bar ^ 2 * ((f x - f y) / localDualNorm f x (gradient f y) ^ 2)) := by ring
  linarith

/-- Sharpness counterexample for literal `UN.tex` lines 939–940 (`arXiv:2405.18926v1`): on
`f(t) = (1 / 2) * t ^ 2` at `x = 1`, `α_low = 1 / 2`, `α_up = 1 / 2`, and `c_bar = 1`, every
`y ∈ newtonSegmentOn f x α_low α_up` satisfies `‖∇f(y)‖_x^* ≤ c_bar * ‖∇f(x)‖_x^*`, yet
`c_bar ^ 2 * ((f y - f x) / ‖∇f(y)‖_x^{*2}) < (f y - f x) / ‖∇f(x)‖_x^{*2}` (`-3 / 2 < -3 / 8`). -/
theorem exists_counterexample_appendix_b_sign_reversal :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (α_low α_up c_bar : ℝ),
      HasPosDefHessian f ∧ α_low ≤ α_up ∧ 0 ≤ c_bar ∧
      (∀ y ∈ newtonSegmentOn f x α_low α_up,
        localDualNorm f x (gradient f y) ≤ c_bar * localDualNorm f x (gradient f x)) ∧
      ∃ y ∈ newtonSegmentOn f x α_low α_up,
        c_bar ^ 2 * ((f y - f x) / localDualNorm f x (gradient f y) ^ 2) <
          (f y - f x) / localDualNorm f x (gradient f x) ^ 2 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient f z = z := fun z ↦
    (gradHessian_half_norm_sq z).1
  have hh : ∀ z : EuclideanSpace ℝ (Fin 1),
      gradHessian f z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun z ↦
    (gradHessian_half_norm_sq z).2
  have hnorm_eq : ∀ u : EuclideanSpace ℝ (Fin 1), localDualNorm f x u = ‖u‖ := fun u ↦ by
    rw [localDualNorm_def, dualOpNormCLM_def, hh x, invCLM_id, ContinuousLinearMap.coe_id', id_eq,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]
  have hnewton : newtonDir f x = x := by
    rw [newtonDir_def, hh x, invCLM_id, ContinuousLinearMap.coe_id', id_eq, hgrad x]
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x]
  have hseg : ∀ y ∈ newtonSegmentOn f x (1 / 2) (1 / 2), y = (1 / 2 : ℝ) • x := by
    rintro y hy
    rcases mem_newtonSegmentOn_iff.mp hy with ⟨α, hα, rfl⟩
    have hα_eq : α = 1 / 2 := le_antisymm hα.2 hα.1
    rw [hα_eq, hnewton]
    module
  refine ⟨f, x, 1 / 2, 1 / 2, 1, hasPosDefHessian_half_norm_sq, le_rfl, zero_le_one, ?_, ?_⟩
  · intro y hy
    rw [hseg y hy, hgrad, hgrad, hnorm_eq, hnorm_eq, norm_smul,
      Real.norm_of_nonneg (by norm_num), hx_norm]
    norm_num
  · refine ⟨(1 / 2 : ℝ) • x, mem_newtonSegmentOn_iff.mpr
      ⟨1 / 2, ⟨le_rfl, le_rfl⟩, by rw [hnewton]; module⟩, ?_⟩
    have hfx : f x = 1 / 2 := by simp [f, hx_norm]
    have hfy : f ((1 / 2 : ℝ) • x) = 1 / 8 := by
      simp [f, norm_smul, hx_norm]
      norm_num
    rw [hfx, hfy, hgrad, hgrad, hnorm_eq, hnorm_eq, norm_smul,
      Real.norm_of_nonneg (by norm_num), hx_norm]
    norm_num

/-- General `(q, M_q)` damped Newton gradient bound (Appendix B Remark 1, `UN.tex`, line 969):
for any `IsLocalHolderSmoothQ f q M_q`, `0 ≤ M_q`, and `0 ≤ α ≤ rnStepsize f q M_q x`,
`‖∇f(x - α • newtonDir f x)‖_x^* ≤ 2 * (1 - α) * ‖∇f(x)‖_x^*`. -/
theorem IsLocalHolderSmoothQ.localDualNorm_dampedNewton_le_two_mul
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 ≤ M_q) (x : EuclideanSpace ℝ (Fin d)) {α : ℝ}
    (hα0 : 0 ≤ α) (hα_le : α ≤ rnStepsize f q M_q x) :
    localDualNorm f x (gradient f (x - α • newtonDir f x)) ≤
      2 * (1 - α) * localDualNorm f x (gradient f x) := by
  have hα1 : α ≤ 1 := hα_le.trans (rnStepsize_le_one f q hM x)
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · rw [zero_smul, sub_zero, sub_zero, mul_one]
    linarith [localDualNorm_nonneg f x (gradient f x)]
  · rcases eq_or_lt_of_le (localDualNorm_nonneg f x (gradient f x)) with hg0 | hg_pos
    · have hgx : gradient f x = 0 :=
        (hf.hasPosDefHessian.localDualNorm_eq_zero_iff x).mp hg0.symm
      rw [newtonDir_def, hgx, map_zero, smul_zero, sub_zero, hgx, localDualNorm_zero, mul_zero]
    · rcases eq_or_lt_of_le hM with rfl | hM_pos
      · obtain ⟨p, ν, hp, hpν, rfl⟩ := isLocalHolderSmoothQ_iff.mp hf
        have hrem : localDualNorm f x
            (gradient f (x - α • newtonDir f x) - (1 - α) • gradient f x) ≤ 0 := by
          rcases hp with rfl | rfl
          · have h2 := ((isLocalHolderSmooth_two f ν 0).mp hpν).localDualNorm_grad_sub_hessian_le
              x (x - α • newtonDir f x)
            rwa [hf.hasPosDefHessian.grad_dampedNewton_sub_hessian x α,
              zero_div, zero_mul] at h2
          · have hf3 := (isLocalHolderSmooth_three f ν 0).mp hpν
            have h1ν : (1 / (1 + ν) : ℝ) ≠ 0 :=
              div_ne_zero one_ne_zero (by linarith [hf3.nu_nonneg])
            have htd0 := hf3.localDualNorm_thirdDerivVec_sq_le x (x - α • newtonDir f x - x)
            rw [zero_div, Real.zero_rpow h1ν, mul_zero, zero_mul] at htd0
            have htd : thirdDerivVec f x (x - α • newtonDir f x - x)
                (x - α • newtonDir f x - x) = 0 :=
              (hf.hasPosDefHessian.localDualNorm_eq_zero_iff x).mp
                (le_antisymm htd0 (localDualNorm_nonneg _ _ _))
            have h3 := hf3.localDualNorm_grad_sub_taylor2_le x (x - α • newtonDir f x)
            rwa [htd, smul_zero, sub_zero,
              hf.hasPosDefHessian.grad_dampedNewton_sub_hessian x α,
              zero_div, zero_mul] at h3
        have hsub : gradient f (x - α • newtonDir f x) =
            (gradient f (x - α • newtonDir f x) - (1 - α) • gradient f x) +
              (1 - α) • gradient f x := by abel
        have h1 : localDualNorm f x (gradient f (x - α • newtonDir f x)) ≤
            localDualNorm f x (gradient f (x - α • newtonDir f x) - (1 - α) • gradient f x) +
              localDualNorm f x ((1 - α) • gradient f x) := by
          conv_lhs => rw [hsub]
          exact hf.hasPosDefHessian.localDualNorm_add_le x _ _
        rw [localDualNorm_smul, abs_of_nonneg (sub_nonneg.mpr hα1)] at h1
        nlinarith [hrem, h1, sub_nonneg.mpr hα1, localDualNorm_nonneg f x (gradient f x)]
      · have hθ_pos : 0 < rnTheta f q M_q x := by
          rw [rnTheta_def]
          exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hg_pos _)
        have hα_lt : α < 1 := by
          refine hα_le.trans_lt ?_
          rw [rnStepsize_def, div_lt_one (by linarith)]
          linarith
        let θ' : ℝ := (1 - α) / α
        have hθ'_pos : 0 < θ' := div_pos (sub_pos.mpr hα_lt) hα_pos
        have hα_eq : α = 1 / (1 + θ') := by
          dsimp [θ']; field_simp [hα_pos.ne']; ring
        have hθ_le : (9 * M_q) ^ (1 / (q - 1)) *
            localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1)) ≤ θ' := by
          rw [← rnTheta_def]
          have h1 : 1 / (1 + θ') ≤ 1 / (1 + rnTheta f q M_q x) := by
            rwa [← hα_eq, ← rnStepsize_def]
          have h2 := (one_div_le_one_div (by linarith) (by linarith)).mp h1
          linarith
        have hinner := hf.inner_newtonDir_ge x hθ'_pos hθ_le
        rw [← hα_eq] at hinner
        have h2αθ : 2 * α * θ' = 2 * (1 - α) := by
          dsimp [θ']; field_simp [hα_pos.ne']
        rw [h2αθ] at hinner
        have hcs : ⟪gradient f (x - α • newtonDir f x), newtonDir f x⟫_ℝ ≤
            localDualNorm f x (gradient f (x - α • newtonDir f x)) *
              localDualNorm f x (gradient f x) := by
          simpa only [hf.hasPosDefHessian.localNorm_newtonDir x] using
            hf.hasPosDefHessian.inner_le_localDualNorm_mul_localNorm x
              (gradient f (x - α • newtonDir f x)) (newtonDir f x)
        have hcomb : localDualNorm f x (gradient f (x - α • newtonDir f x)) ^ 2 / (2 * (1 - α)) ≤
            localDualNorm f x (gradient f (x - α • newtonDir f x)) *
              localDualNorm f x (gradient f x) := hinner.trans hcs
        by_cases hgn : localDualNorm f x (gradient f (x - α • newtonDir f x)) = 0
        · rw [hgn]
          exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hα1)) hg_pos.le
        · have hgn_pos : 0 < localDualNorm f x (gradient f (x - α • newtonDir f x)) :=
            lt_of_le_of_ne (localDualNorm_nonneg _ _ _) (Ne.symm hgn)
          have h1α : 0 < 2 * (1 - α) := by linarith
          rw [div_le_iff₀ h1α] at hcomb
          nlinarith

/-- Appendix B Remark 1 segment form (`UN.tex`, lines 977–982): if `0 ≤ α_low ≤ α_up` and
`α_up ≤ rnStepsize f q M_q x`, then every `y ∈ newtonSegmentOn f x α_low α_up` satisfies
`‖∇f(y)‖_x^* ≤ 2 * (1 - α_low) * ‖∇f(x)‖_x^*`. -/
theorem IsLocalHolderSmoothQ.localDualNorm_newtonSegmentOn_le_two_mul
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 ≤ M_q) (x : EuclideanSpace ℝ (Fin d)) {α_low α_up : ℝ}
    (hlow : 0 ≤ α_low) (hup : α_up ≤ rnStepsize f q M_q x)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ newtonSegmentOn f x α_low α_up) :
    localDualNorm f x (gradient f y) ≤ 2 * (1 - α_low) * localDualNorm f x (gradient f x) := by
  rcases mem_newtonSegmentOn_iff.mp hy with ⟨α, hα, rfl⟩
  have h1 := hf.localDualNorm_dampedNewton_le_two_mul hM x (hlow.trans hα.1) (hα.2.trans hup)
  have h2 : 2 * (1 - α) * localDualNorm f x (gradient f x) ≤
      2 * (1 - α_low) * localDualNorm f x (gradient f x) := by
    nlinarith [hα.1, localDualNorm_nonneg f x (gradient f x)]
  exact h1.trans h2

/-- Repaired `\label{eq:aup_limit}` comparison (`UN.tex`, lines 978–980): if
`‖∇f(x)‖_x^* ≤ ‖∇f(x₀)‖_{x₀}^*` and `0 ≤ M_q`, then
`(1 + rnTheta f q M_q x₀)⁻¹ ≤ (1 + rnTheta f q M_q x)⁻¹`. -/
theorem aup_limit_inv_le_of_dualNorm_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q : ℝ} (hq : 2 ≤ q) (hM : 0 ≤ M_q) {x x₀ : EuclideanSpace ℝ (Fin d)}
    (hle : localDualNorm f x (gradient f x) ≤ localDualNorm f x₀ (gradient f x₀)) :
    (1 + rnTheta f q M_q x₀)⁻¹ ≤ (1 + rnTheta f q M_q x)⁻¹ := by
  have hq1 : 0 < q - 1 := by linarith
  have hexp : 0 ≤ (q - 2) / (q - 1) := div_nonneg (by linarith) hq1.le
  have hθ : rnTheta f q M_q x ≤ rnTheta f q M_q x₀ := by
    rw [rnTheta_def, rnTheta_def]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (localDualNorm_nonneg _ _ _) hle hexp) (Real.rpow_nonneg (by positivity) _)
  exact inv_anti₀ (by linarith [rnTheta_nonneg f q hM x]) (by linarith)

/-- Sharpness counterexample for the reversed inequality printed in `\label{eq:aup_limit}`
(`UN.tex`, line 980, `arXiv:2405.18926v1`): on `f(t) = (1 / 2) * t ^ 2` with `q = 3, M_q = 1`,
`x₀ = 2`, and `x = 1`, we have `‖∇f(x)‖_x^* < ‖∇f(x₀)‖_{x₀}^*` while
`(1 + rnTheta f 3 1 x₀)⁻¹ < (1 + rnTheta f 3 1 x)⁻¹`. -/
theorem exists_counterexample_appendix_b_aup_limit :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x x₀ : EuclideanSpace ℝ (Fin 1)),
      IsLocalHolderSmoothQ f 3 1 ∧
      localDualNorm f x (gradient f x) < localDualNorm f x₀ (gradient f x₀) ∧
      (1 + rnTheta f 3 1 x₀)⁻¹ < (1 + rnTheta f 3 1 x)⁻¹ := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  have hf3 : IsLocalThirdDerivHolder f 0 1 := by
    rw [isLocalThirdDerivHolder_iff]
    have hcd : ContDiff ℝ 3 f := contDiff_const.mul (contDiff_norm_sq ℝ)
    refine ⟨hcd, hasPosDefHessian_half_norm_sq, ⟨le_rfl, zero_le_one⟩, zero_le_one,
      fun z y u v ↦ ?_⟩
    have hgh : gradHessian f = fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      funext fun w ↦ (gradHessian_half_norm_sq w).2
    have htd : ∀ w, thirdDerivVec f w u v = 0 := fun w ↦ by
      rw [thirdDerivVec_def, hgh]
      simp
    rw [htd z, htd y, sub_self, localDualNorm_zero, Real.rpow_zero, mul_one]
    exact mul_nonneg (mul_nonneg zero_le_one (localNorm_nonneg _ _ _)) (localNorm_nonneg _ _ _)
  have hfq : IsLocalHolderSmoothQ f 3 1 := by
    simpa using hf3.isLocalHolderSmoothQ
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient f z = z := fun z ↦
    (gradHessian_half_norm_sq z).1
  have hnorm_eq : ∀ z u : EuclideanSpace ℝ (Fin 1), localDualNorm f z u = ‖u‖ := fun z u ↦ by
    rw [localDualNorm_def, dualOpNormCLM_def, (gradHessian_half_norm_sq z).2, invCLM_id,
      ContinuousLinearMap.coe_id', id_eq, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg u)]
  have hx1 : localDualNorm f x (gradient f x) = 1 := by
    rw [hnorm_eq, hgrad, EuclideanSpace.norm_eq]; simp [x]
  have hx2 : localDualNorm f x₀ (gradient f x₀) = 2 := by
    rw [hnorm_eq, hgrad, EuclideanSpace.norm_eq]; simp [x₀]
  refine ⟨f, x, x₀, hfq, by linarith, ?_⟩
  rw [rnTheta_def, rnTheta_def, hx1, hx2,
    show ((3 : ℝ) - 1) = 2 by norm_num,
    show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num,
    Real.one_rpow, mul_one]
  have h2pos : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      _ < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow zero_le_one (by norm_num) (by norm_num)
  have h9pos : 0 < (9 * (1 : ℝ)) ^ (1 / 2 : ℝ) := by positivity
  refine inv_strictAnti₀ (by positivity) ?_
  nlinarith

/-- Endpoint bound for Appendix B Remark 2 (`UN.tex`, lines 996–998): for any `0 ≤ C`, `0 ≤ ν`,
`0 ≤ α_low ≤ α ≤ α_up`,
`|1 - α| + C * α ^ (1 + ν) ≤ max (max (φ α_low) (φ α_up)) (φ 1)`. -/
private lemma hessianSegmentBound_le_max {C ν α_low α_up α : ℝ}
    (hC : 0 ≤ C) (hν : 0 ≤ ν) (hlow : 0 ≤ α_low)
    (hα_low : α_low ≤ α) (hα_up : α ≤ α_up) :
    let φ : ℝ → ℝ := fun t ↦ |1 - t| + C * t ^ (1 + ν)
    φ α ≤ max (max (φ α_low) (φ α_up)) (φ 1) := by
  intro φ
  have h1ν : 1 ≤ 1 + ν := by linarith
  have hpow_mono : MonotoneOn (fun t : ℝ ↦ t ^ (1 + ν)) (Ici 0) :=
    fun a ha b _ hab ↦ Real.rpow_le_rpow ha hab (by linarith)
  rcases le_or_gt α 1 with hα1 | h1α
  · have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ 1 - t + C * t ^ (1 + ν)) := by
      have hpow : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (1 + ν)) :=
        convexOn_rpow h1ν
      exact (convexOn_const 1 (convex_Ici 0) |>.sub (concaveOn_id (convex_Ici 0))).add
        (hpow.smul hC)
    let b : ℝ := min 1 α_up
    have hb_ge : α ≤ b := le_min hα1 hα_up
    have hb_ge_low : α_low ≤ b := hα_low.trans hb_ge
    have hφ_α : φ α = 1 - α + C * α ^ (1 + ν) := by
      dsimp [φ]; rw [abs_of_nonneg (sub_nonneg.mpr hα1)]
    have hφ_low : φ α_low = 1 - α_low + C * α_low ^ (1 + ν) := by
      dsimp [φ]; rw [abs_of_nonneg (sub_nonneg.mpr (hα_low.trans hα1))]
    have hφ_b : φ b = 1 - b + C * b ^ (1 + ν) := by
      dsimp [φ]; rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left 1 α_up))]
    have hmax_conv : 1 - α + C * α ^ (1 + ν) ≤
        max (1 - α_low + C * α_low ^ (1 + ν)) (1 - b + C * b ^ (1 + ν)) := by
      rcases eq_or_lt_of_le hb_ge_low with heq | hlt
      · have hα_eq : α = α_low := le_antisymm (hb_ge.trans_eq heq.symm) hα_low
        rw [hα_eq]; exact le_max_left _ _
      · let θ : ℝ := (b - α) / (b - α_low)
        have hba : 0 < b - α_low := sub_pos.mpr hlt
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hb_ge) hba.le
        have hθ1 : 0 ≤ 1 - θ := by
          rw [sub_nonneg, div_le_one hba]; linarith
        have hpt : θ * α_low + (1 - θ) * b = α := by
          dsimp [θ]; field_simp [hba.ne']; ring
        have hle := hconv.2 hlow (hlow.trans hb_ge_low) hθ0 hθ1 (by ring)
        simp only [smul_eq_mul] at hle
        rw [hpt] at hle
        have h1 : θ * (1 - α_low + C * α_low ^ (1 + ν)) +
            (1 - θ) * (1 - b + C * b ^ (1 + ν)) ≤
            max (1 - α_low + C * α_low ^ (1 + ν)) (1 - b + C * b ^ (1 + ν)) := by
          nlinarith [le_max_left (1 - α_low + C * α_low ^ (1 + ν)) (1 - b + C * b ^ (1 + ν)),
            le_max_right (1 - α_low + C * α_low ^ (1 + ν)) (1 - b + C * b ^ (1 + ν))]
        exact hle.trans h1
    rw [← hφ_α, ← hφ_low, ← hφ_b] at hmax_conv
    refine hmax_conv.trans (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
    rcases le_or_gt α_up 1 with hup1 | h1up
    · have : b = α_up := min_eq_right hup1
      rw [this]; exact (le_max_right _ _).trans (le_max_left _ _)
    · have : b = 1 := min_eq_left h1up.le
      rw [this]; exact le_max_right _ _
  · have hφ_α : φ α = α - 1 + C * α ^ (1 + ν) := by
      dsimp [φ]; rw [abs_of_neg (sub_neg.mpr h1α), neg_sub]
    have hφ_up : φ α_up = α_up - 1 + C * α_up ^ (1 + ν) := by
      dsimp [φ]; rw [abs_of_neg (sub_neg.mpr (h1α.trans_le hα_up)), neg_sub]
    have hpow := hpow_mono (hlow.trans hα_low) (hlow.trans (hα_low.trans hα_up)) hα_up
    have hle : φ α ≤ φ α_up := by
      rw [hφ_α, hφ_up]
      have := mul_le_mul_of_nonneg_left hpow hC
      linarith
    exact hle.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Exact supremum equality for Appendix B Remark 2 (`UN.tex`, line 998)
when `0 ≤ α_low ≤ 1 ≤ α_up`. -/
theorem sSup_hessianSegmentBound_eq_max {C ν α_low α_up : ℝ}
    (hC : 0 ≤ C) (hν : 0 ≤ ν) (hlow : 0 ≤ α_low) (h1_low : α_low ≤ 1) (h1_up : 1 ≤ α_up) :
    let φ : ℝ → ℝ := fun t ↦ |1 - t| + C * t ^ (1 + ν)
    sSup (φ '' Icc α_low α_up) = max (max (φ α_low) (φ α_up)) (φ 1) := by
  intro φ
  have hne : (φ '' Icc α_low α_up).Nonempty := ⟨φ 1, 1, ⟨h1_low, h1_up⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hessianSegmentBound_le_max hC hν hlow hα.1 hα.2
  · have hbdd : BddAbove (φ '' Icc α_low α_up) := by
      refine ⟨max (max (φ α_low) (φ α_up)) (φ 1), ?_⟩
      rintro _ ⟨α, hα, rfl⟩
      exact hessianSegmentBound_le_max hC hν hlow hα.1 hα.2
    refine max_le (max_le ?_ ?_) ?_
    · exact le_csSup hbdd ⟨α_low, ⟨le_rfl, h1_low.trans h1_up⟩, rfl⟩
    · exact le_csSup hbdd ⟨α_up, ⟨h1_low.trans h1_up, le_rfl⟩, rfl⟩
    · exact le_csSup hbdd ⟨1, ⟨h1_low, h1_up⟩, rfl⟩

/-- Appendix B Remark 2 (`UN.tex`, lines 991–998): for `IsLocalHessianHolder f ν L` and
`0 ≤ α_low ≤ α_up`, any `y ∈ newtonSegmentOn f x α_low α_up` satisfies
`‖∇f(y)‖_x^* ≤ max (max (φ α_low) (φ α_up)) (φ 1) * ‖∇f(x)‖_x^*`, where
`φ t = |1 - t| + (L / (1 + ν)) * t ^ (1 + ν) * ‖∇f(x)‖_x^{*ν}`. -/
theorem IsLocalHessianHolder.localDualNorm_newtonSegmentOn_le_max
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {α_low α_up : ℝ} (hlow : 0 ≤ α_low) (_hup : α_low ≤ α_up)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ newtonSegmentOn f x α_low α_up) :
    let g := localDualNorm f x (gradient f x)
    let φ : ℝ → ℝ := fun t ↦ |1 - t| + (L / (1 + ν)) * t ^ (1 + ν) * g ^ ν
    localDualNorm f x (gradient f y) ≤ max (max (φ α_low) (φ α_up)) (φ 1) * g := by
  intro g φ
  rcases mem_newtonSegmentOn_iff.mp hy with ⟨α, hα, rfl⟩
  have h1 := hf.localDualNorm_dampedNewton_le x (hlow.trans hα.1)
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have hC : 0 ≤ (L / (1 + ν)) * g ^ ν :=
    mul_nonneg (div_nonneg hf.nonneg h1ν.le) (Real.rpow_nonneg (localDualNorm_nonneg _ _ _) _)
  have hφ_eq : ∀ t : ℝ, φ t = |1 - t| + ((L / (1 + ν)) * g ^ ν) * t ^ (1 + ν) :=
    fun t ↦ by dsimp [φ]; ring
  have hbound : φ α ≤ max (max (φ α_low) (φ α_up)) (φ 1) := by
    simp only [hφ_eq]
    exact hessianSegmentBound_le_max hC hf.nu_nonneg hlow hα.1 hα.2
  have hmul := mul_le_mul_of_nonneg_right hbound (localDualNorm_nonneg f x (gradient f x))
  refine h1.trans (le_trans (le_of_eq (by dsimp [φ, g])) hmul)

/-- Specialization of Appendix B Remark 2 (`UN.tex`, lines 1001–1006) to the unit Newton segment
`newtonSegment f x` (`[0, 1]`):
`‖∇f(y)‖_x^* ≤ max 1 ((L / (1 + ν)) * ‖∇f(x)‖_x^{*ν}) * ‖∇f(x)‖_x^*`. -/
theorem IsLocalHessianHolder.localDualNorm_newtonSegment_le_max
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ newtonSegment f x) :
    localDualNorm f x (gradient f y) ≤
      max 1 ((L / (1 + ν)) * localDualNorm f x (gradient f x) ^ ν) *
        localDualNorm f x (gradient f x) := by
  have hy' : y ∈ newtonSegmentOn f x 0 1 := by rwa [← newtonSegment_def]
  have h := hf.localDualNorm_newtonSegmentOn_le_max x le_rfl zero_le_one hy'
  dsimp only at h
  have h1ν : (1 + ν : ℝ) ≠ 0 := by linarith [hf.nu_nonneg]
  have h0 : |1 - (0 : ℝ)| + (L / (1 + ν)) * (0 : ℝ) ^ (1 + ν) *
      localDualNorm f x (gradient f x) ^ ν = 1 := by
    rw [sub_zero, abs_one, Real.zero_rpow h1ν, mul_zero, zero_mul, add_zero]
  have h1 : |1 - (1 : ℝ)| + (L / (1 + ν)) * (1 : ℝ) ^ (1 + ν) *
      localDualNorm f x (gradient f x) ^ ν =
      (L / (1 + ν)) * localDualNorm f x (gradient f x) ^ ν := by
    rw [sub_self, abs_zero, zero_add, Real.one_rpow, mul_one]
  rwa [h0, h1, max_assoc, max_self] at h

/-- Appendix B Remark 3 (`UN.tex`, lines 1009–1018, repaired factor `L` instead of `L / 2`):
for `IsLocalHessianHolder f 0 L` and `0 ≤ α`,
`‖∇f(x - α • newtonDir f x)‖_x^* ≤ (|1 - α| + L * α) * ‖∇f(x)‖_x^*`. -/
theorem IsLocalHessianHolder.localDualNorm_dampedNewton_zero_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : IsLocalHessianHolder f 0 L)
    (x : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 ≤ α) :
    localDualNorm f x (gradient f (x - α • newtonDir f x)) ≤
      (|1 - α| + L * α) * localDualNorm f x (gradient f x) := by
  have h := hf.localDualNorm_dampedNewton_le x hα
  simpa using h

/-- Segment form of Appendix B Remark 3 (`UN.tex`, lines 1010–1015) with the repaired factor
`L` (`1 ≤ L`): for `0 ≤ α_low ≤ α_up` and `y ∈ newtonSegmentOn f x α_low α_up`,
`‖∇f(y)‖_x^* ≤ (α_up * L + |1 - α_up|) * ‖∇f(x)‖_x^*`. -/
theorem IsLocalHessianHolder.localDualNorm_newtonSegmentOn_zero_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : IsLocalHessianHolder f 0 L)
    (hL : 1 ≤ L) (x : EuclideanSpace ℝ (Fin d)) {α_low α_up : ℝ}
    (hlow : 0 ≤ α_low) (_hup : α_low ≤ α_up)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ newtonSegmentOn f x α_low α_up) :
    localDualNorm f x (gradient f y) ≤
      (α_up * L + |1 - α_up|) * localDualNorm f x (gradient f x) := by
  rcases mem_newtonSegmentOn_iff.mp hy with ⟨α, hα, rfl⟩
  have h1 := hf.localDualNorm_dampedNewton_zero_le x (hlow.trans hα.1)
  have hmon : |1 - α| + L * α ≤ α_up * L + |1 - α_up| := by
    rcases le_or_gt α 1 with hα1 | h1α
    · rcases le_or_gt α_up 1 with hup1 | h1up
      · rw [abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg (sub_nonneg.mpr hup1)]
        nlinarith [hα.2]
      · rw [abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_neg (sub_neg.mpr h1up), neg_sub]
        have hstep1 : 1 - α + L * α ≤ L := by nlinarith [hα1]
        have hstep2 : L ≤ α_up * L + (α_up - 1) := by nlinarith [h1up]
        exact hstep1.trans hstep2
    · rw [abs_of_neg (sub_neg.mpr h1α), abs_of_neg (sub_neg.mpr (h1α.trans_le hα.2)),
        neg_sub, neg_sub]
      nlinarith [hα.2]
  exact h1.trans (mul_le_mul_of_nonneg_right hmon (localDualNorm_nonneg _ _ _))

/-- Sharpness counterexample for the factor `L / 2` in Appendix B Remark 3 (`UN.tex`,
lines 1010–1015, `arXiv:2405.18926v1`): `f(t) = (1 / 2) * t ^ 2 - (1 / 50) * log (1 + exp (-10 t))
- (3 / 5) * t` on `EuclideanSpace ℝ (Fin 1)` satisfies `IsLocalHessianHolder f 0 1`, yet at `x = 0`
and `[α_low, α_up] = [0, 1]`, the Newton step `y = x - 1 • newtonDir f x` strictly exceeds the
`L / 2` bound `(α_up * (L / 2) + |1 - α_up|) * ‖∇f(x)‖_x^*`. -/
theorem exists_counterexample_appendix_b_remark_three_half :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) (L α_low α_up : ℝ),
      IsLocalHessianHolder f 0 L ∧ 1 ≤ L ∧ 0 ≤ α_low ∧ α_low ≤ α_up ∧
      ∃ y ∈ newtonSegmentOn f x α_low α_up,
        (α_up * (L / 2) + |1 - α_up|) * localDualNorm f x (gradient f x) <
          localDualNorm f x (gradient f y) := by
  let g1d : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * t ^ 2 - (1 / 50 : ℝ) * Real.log (1 + Real.exp (-10 * t)) - (3 / 5 : ℝ) * t
  let σ : ℝ → ℝ := fun u ↦ (1 + Real.exp u)⁻¹
  let g1d' : ℝ → ℝ := fun t ↦ t + (1 / 5 : ℝ) * σ (10 * t) - 3 / 5
  let g1d'' : ℝ → ℝ := fun t ↦ 1 - 2 * (σ (10 * t) * (1 - σ (10 * t)))
  have hσ_pos : ∀ u : ℝ, 0 < σ u := fun u ↦ inv_pos.mpr (by positivity)
  have hσ_lt : ∀ u : ℝ, σ u < 1 := fun u ↦ by
    dsimp [σ]; rw [inv_lt_one_iff₀]; right; linarith [Real.exp_pos u]
  have hσ_deriv : ∀ u : ℝ, HasDerivAt σ (-(σ u * (1 - σ u))) u := fun u ↦ by
    have hden : (1 + Real.exp u) ≠ 0 := by positivity
    have hd := ((hasDerivAt_const u 1).add (Real.hasDerivAt_exp u)).inv hden
    refine hd.congr_deriv ?_
    dsimp [σ]; field_simp [hden]; ring
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g1d (g1d' t) t := fun t ↦ by
    have hlog : HasDerivAt (fun s ↦ Real.log (1 + Real.exp (-10 * s)))
        ((-10 * Real.exp (-10 * t)) / (1 + Real.exp (-10 * t))) t := by
      have hexp : HasDerivAt (fun s ↦ 1 + Real.exp (-10 * s)) (-10 * Real.exp (-10 * t)) t := by
        have hm : HasDerivAt (fun s : ℝ ↦ -10 * s) (-10) t := by
          simpa using (hasDerivAt_id t).const_mul (-10 : ℝ)
        exact ((hm.exp).const_add 1).congr_deriv (by ring)
      exact (hexp.log (by positivity)).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
    have ht1 : HasDerivAt (fun s : ℝ ↦ (3 / 5 : ℝ) * s) (3 / 5 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / 5 : ℝ)
    have hcomb := (ht2.sub (hlog.const_mul (1 / 50 : ℝ))).sub ht1
    refine hcomb.congr_deriv ?_
    dsimp [g1d', σ]
    have hexp_inv : Real.exp (-10 * t) = (Real.exp (10 * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_inv]
    have he : Real.exp (10 * t) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : 1 + Real.exp (10 * t) ≠ 0 := by positivity
    have h2 : 1 + (Real.exp (10 * t))⁻¹ ≠ 0 := by positivity
    field_simp [he, h1, h2]; ring
  have hg''_deriv : ∀ t : ℝ, HasDerivAt g1d' (g1d'' t) t := fun t ↦ by
    have hσ10 : HasDerivAt (fun s ↦ σ (10 * s)) (-(σ (10 * t) * (1 - σ (10 * t))) * 10) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ 10 * s) 10 t := by
        simpa using (hasDerivAt_id t).const_mul (10 : ℝ)
      exact (hσ_deriv (10 * t)).comp t hm
    have hcomb : HasDerivAt g1d'
        (1 + (1 / 5 : ℝ) * (-(σ (10 * t) * (1 - σ (10 * t))) * 10) - 0) t :=
      ((hasDerivAt_id t).add (hσ10.const_mul (1 / 5 : ℝ))).sub (hasDerivAt_const t (3 / 5 : ℝ))
    refine hcomb.congr_deriv ?_
    dsimp [g1d'']; ring
  have hg''_bounds : ∀ t : ℝ, 1 / 2 ≤ g1d'' t ∧ g1d'' t < 1 := fun t ↦ by
    have hp := hσ_pos (10 * t)
    have h1 := hσ_lt (10 * t)
    have hq : σ (10 * t) * (1 - σ (10 * t)) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (σ (10 * t) - 1 / 2)]
    have hpos : 0 < σ (10 * t) * (1 - σ (10 * t)) := mul_pos hp (sub_pos.mpr h1)
    dsimp [g1d'']; exact ⟨by linarith, by linarith⟩
  have hcd_g1d : ContDiff ℝ 3 g1d := by
    refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
    have h1 : ContDiffAt ℝ 3 (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t :=
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
    have h2 : ContDiffAt ℝ 3 (fun s : ℝ ↦ (1 / 50 : ℝ) * Real.log (1 + Real.exp (-10 * s))) t := by
      have hexp : ContDiff ℝ 3 (fun s : ℝ ↦ 1 + Real.exp (-10 * s)) :=
        contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      exact contDiffAt_const.mul ((hexp.contDiffAt.log (by positivity)))
    have h3 : ContDiffAt ℝ 3 (fun s : ℝ ↦ (3 / 5 : ℝ) * s) t :=
      (contDiff_const.mul contDiff_id).contDiffAt
    exact (h1.sub h2).sub h3
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := g1d ∘ proj
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient f z = g1d' (z 0) • e₀ := fun z ↦ by
    have hfd : HasFDerivAt f (g1d' (z 0) • proj) z :=
      (hg'_deriv (proj z)).comp_hasFDerivAt z proj.hasFDerivAt
    have hgrad_at : HasGradientAt f (g1d' (z 0) • e₀) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, e₀, proj]
    exact hgrad_at.gradient
  have hhess_apply : ∀ z v : EuclideanSpace ℝ (Fin 1),
      gradHessian f z v = (g1d'' (z 0) * v 0) • e₀ := fun z v ↦ by
    have hgrad_fun : gradient f = fun w ↦ (g1d' ∘ proj) w • e₀ := funext hgrad
    have hgrad_fd : HasFDerivAt (gradient f) ((g1d'' (z 0) • proj).smulRight e₀) z := by
      have h1 : HasFDerivAt (g1d' ∘ proj) (g1d'' (proj z) • proj) z :=
        (hg''_deriv (proj z)).comp_hasFDerivAt z proj.hasFDerivAt
      rw [hgrad_fun]
      exact h1.smul_const e₀
    have hgh : gradHessian f z = ((g1d'' (z 0) • proj).smulRight e₀) :=
      gradHessian_eq_of_hasFDerivAt hgrad_fd
    rw [hgh]
    simp [proj, mul_smul]
  have hf_pd : HasPosDefHessian f := by
    have hcd : ContDiff ℝ 2 f := (hcd_g1d.comp proj.contDiff).of_le (by norm_num)
    have hH : ∀ z : EuclideanSpace ℝ (Fin 1), IsPosDefCLM (gradHessian f z) := fun z ↦ by
      refine isPosDefCLM_iff.mpr
        ⟨isSymmetric_gradHessian hcd.contDiffAt le_rfl, fun v hv ↦ ?_⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv <| by
        ext i; fin_cases i; exact h0
      rw [hhess_apply, inner_smul_left]
      simp only [e₀, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      have hg2 := (hg''_bounds (z 0)).1
      have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
      nlinarith
    have hd2_pos : ∀ t : ℝ, 0 < (deriv^[2] g1d) t := fun t ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_one,
        show deriv g1d = g1d' from funext fun s ↦ (hg'_deriv s).deriv, (hg''_deriv t).deriv]
      linarith [(hg''_bounds t).1]
    have hconv_g1d : ConvexOn ℝ Set.univ g1d :=
      (strictConvexOn_univ_of_deriv2_pos hcd_g1d.continuous hd2_pos).convexOn
    have hconv : ConvexOn ℝ Set.univ f :=
      ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
        simpa [f, proj, map_add, map_smul] using
          hconv_g1d.2 (mem_univ (proj u)) (mem_univ (proj v)) ha hb hab⟩
    exact hasPosDefHessian_iff.mpr ⟨hcd, hconv, hH⟩
  have hnorm_sq : ∀ z v : EuclideanSpace ℝ (Fin 1), localNorm f z v ^ 2 = g1d'' (z 0) * (v 0) ^ 2 :=
    fun z v ↦ by
      rw [hf_pd.localNorm_sq, hhess_apply, inner_smul_left, EuclideanSpace.inner_single_left]
      simp only [conj_trivial, one_mul]; ring
  have he00 : e₀.ofLp 0 = 1 := by simp [e₀]
  have hdual_sq : ∀ z c : ℝ,
      localDualNorm f (WithLp.toLp 2 (fun _ ↦ z)) (c • e₀) ^ 2 = c ^ 2 / g1d'' z := fun z c ↦ by
    let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ z)
    have hp0 : p.ofLp 0 = z := rfl
    have hHp : gradHessian f p ((c / g1d'' z) • e₀) = c • e₀ := by
      have hg2_ne : g1d'' z ≠ 0 := by linarith [(hg''_bounds z).1]
      rw [hhess_apply, hp0]
      simp [he00, mul_div_cancel₀ _ hg2_ne]
    have hinv : invCLM (gradHessian f p) (c • e₀) = (c / g1d'' z) • e₀ := by
      calc invCLM (gradHessian f p) (c • e₀)
          = invCLM (gradHessian f p) (gradHessian f p ((c / g1d'' z) • e₀)) := by rw [hHp]
        _ = (c / g1d'' z) • e₀ := (hf_pd.isPosDefCLM p).invCLM_apply _
    rw [hf_pd.localDualNorm_sq, hinv, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left]
    simp only [conj_trivial, e₀, one_mul]
    rw [show (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 from he00, mul_one]
    have hg2_ne : g1d'' z ≠ 0 := by linarith [(hg''_bounds z).1]
    field_simp [hg2_ne]
  have hdual_e0 : ∀ z : EuclideanSpace ℝ (Fin 1), ∀ c : ℝ,
      localDualNorm f z (c • e₀) = |c| / Real.sqrt (g1d'' (z 0)) := fun z c ↦ by
    have hz_eq : z = WithLp.toLp 2 (fun _ ↦ z 0) := by
      ext i; fin_cases i; rfl
    have hsq := hdual_sq (z 0) c
    rw [← hz_eq] at hsq
    rw [← Real.sqrt_sq (localDualNorm_nonneg _ _ _), hsq, Real.sqrt_div (sq_nonneg c),
      Real.sqrt_sq_eq_abs]
  have hf_lip : IsLocalHessianHolder f 0 1 := by
    rw [isLocalHessianHolder_iff]
    refine ⟨hf_pd, ⟨le_rfl, zero_le_one⟩, zero_le_one, fun z y h ↦ ?_⟩
    have hh : gradHessian f z h - gradHessian f y h =
        ((g1d'' (z 0) - g1d'' (y 0)) * h 0) • e₀ := by
      rw [hhess_apply, hhess_apply, ← sub_smul]; ring_nf
    rw [hh, hdual_e0, Real.rpow_zero, mul_one, one_mul]
    have hn : localNorm f z h = Real.sqrt (g1d'' (z 0)) * |h 0| := by
      rw [← Real.sqrt_sq (localNorm_nonneg _ _ _), hnorm_sq,
        Real.sqrt_mul (by linarith [(hg''_bounds (z 0)).1]), Real.sqrt_sq_eq_abs]
    rw [hn, abs_mul]
    have hz0 : 0 < g1d'' (z 0) := by linarith [(hg''_bounds (z 0)).1]
    have hdiff_le : |g1d'' (z 0) - g1d'' (y 0)| ≤ g1d'' (z 0) := by
      have hz := hg''_bounds (z 0)
      have hy := hg''_bounds (y 0)
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hz0)]
    calc |g1d'' (z 0) - g1d'' (y 0)| * |h 0|
        ≤ g1d'' (z 0) * |h 0| := mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
      _ = Real.sqrt (g1d'' (z 0)) * |h 0| * Real.sqrt (g1d'' (z 0)) := by
          rw [mul_right_comm, Real.mul_self_sqrt hz0.le]
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let y : EuclideanSpace ℝ (Fin 1) := x - (1 : ℝ) • newtonDir f x
  have hσ0 : σ 0 = 1 / 2 := by dsimp [σ]; norm_num
  have hg0' : g1d' 0 = -(1 / 2 : ℝ) := by dsimp [g1d']; rw [mul_zero, hσ0]; norm_num
  have hg0'' : g1d'' 0 = 1 / 2 := by dsimp [g1d'']; rw [mul_zero, hσ0]; norm_num
  have hnd : newtonDir f x = -e₀ := by
    have hHp : gradHessian f x (-e₀) = gradient f x := by
      rw [hgrad, hhess_apply]
      have hx0 : x 0 = 0 := rfl
      rw [hx0, hg0', hg0'']
      simp [e₀, neg_smul]
    calc newtonDir f x = invCLM (gradHessian f x) (gradient f x) := newtonDir_def f x
      _ = invCLM (gradHessian f x) (gradHessian f x (-e₀)) := by rw [hHp]
      _ = -e₀ := (hf_pd.isPosDefCLM x).invCLM_apply _
  have hy_eq : y = e₀ := by
    dsimp [y]; rw [hnd, one_smul, sub_neg_eq_add, zero_add]
  have hy0 : y 0 = 1 := by rw [hy_eq]; simp [e₀]
  have hg1' : 2 / 5 < g1d' 1 := by
    have hsp : 0 < (1 / 5 : ℝ) * σ (10 * (1 : ℝ)) := mul_pos (by norm_num) (hσ_pos _)
    calc (2 / 5 : ℝ) < 2 / 5 + (1 / 5 : ℝ) * σ (10 * (1 : ℝ)) := lt_add_of_pos_right _ hsp
      _ = g1d' 1 := by dsimp [g1d']; ring
  refine ⟨f, x, 1, 0, 1, hf_lip, le_rfl, le_rfl, zero_le_one, y,
    mem_newtonSegmentOn_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
  rw [show (1 : ℝ) * ((1 : ℝ) / 2) + |1 - (1 : ℝ)| = 1 / 2 by norm_num]
  have hgx_norm : localDualNorm f x (gradient f x) = (1 / 2 : ℝ) / Real.sqrt (1 / 2) := by
    rw [hgrad, hdual_e0]
    have hx0 : x 0 = 0 := rfl
    rw [hx0, hg0', hg0'']
    norm_num
  have hgy_norm : localDualNorm f x (gradient f y) = |g1d' 1| / Real.sqrt (1 / 2) := by
    rw [hgrad, hy0, hdual_e0]
    have hx0 : x 0 = 0 := rfl
    rw [hx0, hg0'']
  rw [hgx_norm, hgy_norm]
  have hsq_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have habs_g1' : |g1d' 1| = g1d' 1 := abs_of_pos (by linarith)
  rw [habs_g1']
  calc (1 / 2 : ℝ) * ((1 / 2 : ℝ) / Real.sqrt (1 / 2))
      = (1 / 4 : ℝ) / Real.sqrt (1 / 2) := by ring
    _ < (2 / 5 : ℝ) / Real.sqrt (1 / 2) := div_lt_div_of_pos_right (by norm_num) hsq_pos
    _ < g1d' 1 / Real.sqrt (1 / 2) := div_lt_div_of_pos_right hg1' hsq_pos

end GreedyAppendix

end Papers.arxiv_2405_18926
