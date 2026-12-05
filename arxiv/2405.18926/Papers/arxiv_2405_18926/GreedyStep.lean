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

public import Papers.arxiv_2405_18926.Linesearch

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Greedy Newton Line Search Step, Optimality Conditions, and Residual Bounds

Exact line-search steps along the unit Newton segment, existence
and uniqueness under positive-definite Hessians, complementary slackness / Pythagoras residual
orthogonality, suboptimality-diameter gradient bounds, and third-order residual/decrease helpers on
`EuclideanSpace ℝ (Fin d)` (`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- **Greedy Newton step and sequence definitions**:
  - `Papers.arxiv_2405_18926.IsGreedyNewtonStep`,
    `Papers.arxiv_2405_18926.isGreedyNewtonStep_def`,
    `Papers.arxiv_2405_18926.isGreedyNewtonStep_iff`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.existsUnique_isGreedyNewtonStep`,
    `Papers.arxiv_2405_18926.greedyStep`, `Papers.arxiv_2405_18926.greedySeq`,
    `Papers.arxiv_2405_18926.IsGreedyNewtonSeq`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.isGreedyNewtonSeq_greedySeq`.
- **Line-search optimality, orthogonality, and suboptimality bounds**:
  - `Papers.arxiv_2405_18926.hasDerivAt_neg_newtonDir_line`,
    `Papers.arxiv_2405_18926.IsGreedyNewtonStep.one_sub_mul_inner_newtonDir_eq_zero`,
    `Papers.arxiv_2405_18926.IsGreedyNewtonStep.nonneg_alpha_mul_inner_newtonDir`,
    `Papers.arxiv_2405_18926.IsGreedyNewtonStep.localDualNorm_le_residual`,
    `Papers.arxiv_2405_18926.IsGreedyNewtonStep.suboptimality_le_dualNorm_mul_diam`.
- **Third-order local-norm bounds for damped and Greedy Newton steps**:
  - `Papers.arxiv_2405_18926.p3_c3_c4_bounds`,
    `Papers.arxiv_2405_18926.p3_damped_decrease_ge`,
    `Papers.arxiv_2405_18926.p3_greedy_residual_le`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Section 5 (`\label{eq:greedy_linesearch}`, lines 576–582).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Greedy Newton -/

section GreedyStep

variable {d : ℕ}

/-- Optimality predicate for Greedy Newton line search:
`x_next` lies in `newtonSegment f x` and minimizes `f` over `newtonSegment f x`. -/
def IsGreedyNewtonStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_next : EuclideanSpace ℝ (Fin d)) : Prop :=
  x_next ∈ newtonSegment f x ∧ IsMinOn f (newtonSegment f x) x_next

lemma isGreedyNewtonStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x_next : EuclideanSpace ℝ (Fin d)) :
    IsGreedyNewtonStep f x x_next =
      (x_next ∈ newtonSegment f x ∧ IsMinOn f (newtonSegment f x) x_next) := by
  unfold IsGreedyNewtonStep; rfl

@[grind =]
lemma isGreedyNewtonStep_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x_next : EuclideanSpace ℝ (Fin d)} :
    IsGreedyNewtonStep f x x_next ↔
      x_next ∈ newtonSegment f x ∧ IsMinOn f (newtonSegment f x) x_next := by
  rw [isGreedyNewtonStep_def]

/-- Existence and uniqueness of the Greedy Newton step under
`HasPosDefHessian f`. -/
theorem HasPosDefHessian.existsUnique_isGreedyNewtonStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d)) :
    ∃! x_next, IsGreedyNewtonStep f x x_next := by
  obtain ⟨x_next, hmem, hmin⟩ := (isCompact_newtonSegment f x).exists_isMinOn
    ⟨x, self_mem_newtonSegment f x⟩ hf.contDiff.continuous.continuousOn
  refine ⟨x_next, isGreedyNewtonStep_iff.mpr ⟨hmem, hmin⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy_mem, hy_min⟩ := isGreedyNewtonStep_iff.mp hy
  by_contra hne
  have hhalf_mem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x_next ∈ newtonSegment f x :=
    (convex_newtonSegment f x) hy_mem hmem (by norm_num) (by norm_num) (by norm_num)
  have hlt := hf.strictConvexOn.2 (mem_univ y) (mem_univ x_next) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 : f x_next ≤ f ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x_next) := hmin hhalf_mem
  have h2 : f y ≤ f x_next := hy_min hmem
  simp only [smul_eq_mul] at hlt
  linarith

/-- Canonical Greedy Newton step operator, defaulting to `x` if
no minimizer exists. -/
noncomputable def greedyStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ x_next, IsGreedyNewtonStep f x x_next then Classical.choose h else x

lemma greedyStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    greedyStep f x = by
      classical
      exact if h : ∃ x_next, IsGreedyNewtonStep f x x_next then Classical.choose h else x := by
  unfold greedyStep; rfl

/-- Under `HasPosDefHessian f`, `greedyStep f x` satisfies
`IsGreedyNewtonStep f x (greedyStep f x)`. -/
theorem HasPosDefHessian.isGreedyNewtonStep_greedyStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d)) :
    IsGreedyNewtonStep f x (greedyStep f x) := by
  classical
  have hex := (hf.existsUnique_isGreedyNewtonStep x).exists
  rw [greedyStep_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Iterate sequence generated by `greedyStep` starting from `x₀`. -/
noncomputable def greedySeq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => greedyStep f (greedySeq f x₀ k)

@[simp]
lemma greedySeq_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : greedySeq f x₀ 0 = x₀ := by
  unfold greedySeq; rfl

@[simp]
lemma greedySeq_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    greedySeq f x₀ (k + 1) = greedyStep f (greedySeq f x₀ k) := by
  conv_lhs => unfold greedySeq

/-- Predicate characterizing any iterate sequence `x : ℕ → EuclideanSpace ℝ (Fin d)` generated by
Greedy Newton. -/
def IsGreedyNewtonSeq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, IsGreedyNewtonStep f (x k) (x (k + 1))

lemma isGreedyNewtonSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsGreedyNewtonSeq f x = ∀ k : ℕ, IsGreedyNewtonStep f (x k) (x (k + 1)) := by
  unfold IsGreedyNewtonSeq; rfl

@[grind =]
lemma isGreedyNewtonSeq_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsGreedyNewtonSeq f x ↔ ∀ k : ℕ, IsGreedyNewtonStep f (x k) (x (k + 1)) := by
  rw [isGreedyNewtonSeq_def]

/-- Under `HasPosDefHessian f`, `greedySeq f x₀` satisfies
`IsGreedyNewtonSeq f (greedySeq f x₀)`. -/
theorem HasPosDefHessian.isGreedyNewtonSeq_greedySeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsGreedyNewtonSeq f (greedySeq f x₀) :=
  isGreedyNewtonSeq_iff.mpr fun k ↦ by
    rw [greedySeq_succ]
    exact hf.isGreedyNewtonStep_greedyStep _

/-- Line derivative along the damped Newton ray `α ↦ f (x - α • newtonDir f x)`. -/
theorem hasDerivAt_neg_newtonDir_line {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun α : ℝ ↦ f (x - α • newtonDir f x))
      (-⟪gradient f (x - t • newtonDir f x), newtonDir f x⟫_ℝ) t := by
  have hline : HasDerivAt (fun α : ℝ ↦ x - α • newtonDir f x) (-newtonDir f x) t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (newtonDir f x)).const_sub x
  have hfd := (hf.differentiable _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_neg_right] using hfd

private lemma isGreedyNewtonStep_opt_cases {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hx_eq : x - α • newtonDir f x = x_next) :
    (1 - α) * ⟪gradient f x_next, newtonDir f x⟫_ℝ = 0 ∧
      0 ≤ α * ⟪gradient f x_next, newtonDir f x⟫_ℝ := by
  obtain ⟨-, hmin⟩ := isGreedyNewtonStep_iff.mp hstep
  let φ : ℝ → ℝ := fun t ↦ f (x - t • newtonDir f x)
  have hφ_min : IsMinOn φ (Icc 0 1) α := fun t ht ↦ by
    change f (x - α • newtonDir f x) ≤ f (x - t • newtonDir f x)
    rw [hx_eq]
    exact hmin (mem_newtonSegment_iff.mpr ⟨t, ht, rfl⟩)
  have hd : HasDerivAt φ (-⟪gradient f x_next, newtonDir f x⟫_ℝ) α := by
    simpa only [hx_eq] using hasDerivAt_neg_newtonDir_line hf x α
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (0 + t) - φ 0))
        (nhdsWithin 0 (Ioi 0)) (nhds (-⟪gradient f x_next, newtonDir f x⟫_ℝ)) := by
      simpa only [smul_eq_mul] using hd.tendsto_slope_zero_right
    have hnonneg : 0 ≤ -⟪gradient f x_next, newtonDir f x⟫_ℝ :=
      ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht ↦ by
        rw [mem_Ioi] at ht
        rcases le_or_gt t 1 with ht1 | ht1
        · exact mul_nonneg (inv_nonneg.mpr ht.le)
            (sub_nonneg.mpr (hφ_min ⟨by linarith, by linarith⟩))
        · have hsec : 0 ≤ φ (0 + t) - φ 0 := by
            have hconv_f := (hf.convexOn.2 (mem_univ x) (mem_univ (x - (0 + t) • newtonDir f x))
              (show 0 ≤ 1 - t⁻¹ by rw [sub_nonneg, inv_le_one₀ ht]; exact ht1.le)
              (inv_nonneg.mpr ht.le) (by ring))
            have hpt : (1 - t⁻¹) • x + t⁻¹ • (x - (0 + t) • newtonDir f x) =
                x - (1 : ℝ) • newtonDir f x := by
              rw [zero_add, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', sub_smul, one_smul]
              abel
            rw [hpt] at hconv_f
            simp only [smul_eq_mul] at hconv_f
            have h1_le : φ 0 ≤ φ 1 := hφ_min ⟨zero_le_one, le_rfl⟩
            change f (x - 0 • newtonDir f x) ≤ f (x - 1 • newtonDir f x) at h1_le
            simp only [zero_smul, sub_zero] at h1_le
            have h0_lt : (0 : ℝ) < t⁻¹ := inv_pos.mpr ht
            have hφ0 : φ 0 = f x := by simp [φ]
            rw [hφ0]
            change 0 ≤ f (x - (0 + t) • newtonDir f x) - f x
            nlinarith
          exact mul_nonneg (inv_nonneg.mpr ht.le) hsec)
    have hge0 : ⟪gradient f x_next, newtonDir f x⟫_ℝ ≤ 0 := by linarith
    have hx0 : x_next = x := by rw [← hx_eq, zero_smul, sub_zero]
    rw [hx0, hf.inner_gradient_newtonDir] at hge0
    have hg0 : localDualNorm f x (gradient f x) = 0 := by
      nlinarith [sq_nonneg (localDualNorm f x (gradient f x))]
    have hgrad0 : gradient f x = 0 := (hf.localDualNorm_eq_zero_iff x).mp hg0
    rw [hx0, hgrad0, inner_zero_left, mul_zero, mul_zero]
    exact ⟨rfl, le_rfl⟩
  · rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
    · have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (1 + t) - φ 1))
          (nhdsWithin 0 (Iio 0)) (nhds (-⟪gradient f x_next, newtonDir f x⟫_ℝ)) := by
        simpa only [smul_eq_mul] using hd.tendsto_slope_zero_left
      have hle : -⟪gradient f x_next, newtonDir f x⟫_ℝ ≤ 0 :=
        le_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht ↦ by
          rw [mem_Iio] at ht
          rcases le_or_gt (-1) t with hneg1 | _
          · have hdiff : 0 ≤ φ (1 + t) - φ 1 :=
              sub_nonneg.mpr (hφ_min ⟨by linarith, by linarith⟩)
            exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.le) hdiff
          · have h0_le : φ 1 ≤ φ 0 := hφ_min ⟨le_rfl, zero_le_one⟩
            have hconv_f := hf.convexOn.2 (mem_univ (x - (1 : ℝ) • newtonDir f x))
              (mem_univ (x - (1 + t) • newtonDir f x))
              (show 0 ≤ 1 - (-t)⁻¹ by
                rw [sub_nonneg, inv_le_one₀ (by linarith)]; linarith)
              (inv_nonneg.mpr (by linarith : 0 ≤ -t)) (by ring)
            have hpt : (1 - (-t)⁻¹) • (x - (1 : ℝ) • newtonDir f x) +
                (-t)⁻¹ • (x - (1 + t) • newtonDir f x) = x - (0 : ℝ) • newtonDir f x := by
              rw [zero_smul, sub_zero, smul_sub, smul_sub, sub_smul, one_smul, smul_smul, smul_smul]
              have htn : t ≠ 0 := ht.ne
              field_simp [htn]
              simp only [neg_smul]
              abel_nf
            have hdiff : 0 ≤ φ (1 + t) - φ 1 := by
              have hinv_pos : 0 < (-t)⁻¹ := inv_pos.mpr (by linarith)
              have h0_eq : f (x - (0 : ℝ) • newtonDir f x) = φ 0 := rfl
              rw [hpt, h0_eq] at hconv_f
              simp only [smul_eq_mul] at hconv_f
              change φ 0 ≤ (1 - (-t)⁻¹) * φ 1 + (-t)⁻¹ * φ (1 + t) at hconv_f
              nlinarith [h0_le]
            exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.le) hdiff)
      have hge0 : 0 ≤ ⟪gradient f x_next, newtonDir f x⟫_ℝ := by linarith
      rw [sub_self, zero_mul, one_mul]
      exact ⟨rfl, hge0⟩
    · have hloc : IsLocalMin φ α := hφ_min.isLocalMin (Icc_mem_nhds hα_pos hα_lt)
      have hderiv0 : -⟪gradient f x_next, newtonDir f x⟫_ℝ = 0 := by
        rw [← hd.deriv, hloc.deriv_eq_zero]
      have h0 : ⟪gradient f x_next, newtonDir f x⟫_ℝ = 0 := by linarith
      rw [h0, mul_zero, mul_zero]
      exact ⟨rfl, le_rfl⟩

/-- Complementary slackness along a Greedy Newton step: if `x_next = x - α • newtonDir f x` with
`α ∈ [0, 1]` is an `IsGreedyNewtonStep f x x_next`, then
`(1 - α) * ⟪gradient f x_next, newtonDir f x⟫_ℝ = 0`. -/
theorem IsGreedyNewtonStep.one_sub_mul_inner_newtonDir_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hx_eq : x - α • newtonDir f x = x_next) :
    (1 - α) * ⟪gradient f x_next, newtonDir f x⟫_ℝ = 0 :=
  (isGreedyNewtonStep_opt_cases hf hstep hα hx_eq).1

/-- Sign optimality along a Greedy Newton step: if `x_next = x - α • newtonDir f x` with
`α ∈ [0, 1]` is an `IsGreedyNewtonStep f x x_next`, then
`0 ≤ α * ⟪gradient f x_next, newtonDir f x⟫_ℝ`. -/
theorem IsGreedyNewtonStep.nonneg_alpha_mul_inner_newtonDir {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hx_eq : x - α • newtonDir f x = x_next) :
    0 ≤ α * ⟪gradient f x_next, newtonDir f x⟫_ℝ :=
  (isGreedyNewtonStep_opt_cases hf hstep hα hx_eq).2

/-- Pythagoras residual inequality for Greedy Newton: for `x_next = x - α • newtonDir f x` with
`α ∈ [0, 1]` minimizing `f` on `newtonSegment f x`,
`‖∇f(x_next)‖_x^* ≤ ‖∇f(x_next) - (1 - α) • ∇f(x)‖_x^*`. -/
theorem IsGreedyNewtonStep.localDualNorm_le_residual {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hx_eq : x - α • newtonDir f x = x_next) :
    localDualNorm f x (gradient f x_next) ≤
      localDualNorm f x (gradient f x_next - (1 - α) • gradient f x) := by
  have horth := hstep.one_sub_mul_inner_newtonDir_eq_zero hf hα hx_eq
  have hsq : localDualNorm f x (gradient f x_next) ^ 2 ≤
      localDualNorm f x (gradient f x_next - (1 - α) • gradient f x) ^ 2 := by
    rw [hf.localDualNorm_sub_sq, localDualNorm_smul, map_smul, inner_smul_right,
      ← newtonDir_def, horth, mul_zero, sub_zero]
    nlinarith [sq_nonneg (|1 - α| * localDualNorm f x (gradient f x))]
  exact le_of_pow_le_pow_left₀ two_ne_zero (localDualNorm_nonneg _ _ _) hsq

/-- Greedy Newton suboptimality bound via the base-point local dual norm: for any
`IsGreedyNewtonStep f x x_next` with `x ∈ initialLevelSet f x₀` and `x_star` a global minimizer,
`f x_next - f x_star ≤ D * localDualNorm f x (gradient f x_next)`. -/
theorem IsGreedyNewtonStep.suboptimality_le_dualNorm_mul_diam {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ x_star x x_next : EuclideanSpace ℝ (Fin d)} {D : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f x₀ D)
    (hx : x ∈ initialLevelSet f x₀) (hstep : IsGreedyNewtonStep f x x_next) :
    f x_next - f x_star ≤ D * localDualNorm f x (gradient f x_next) := by
  obtain ⟨α, hα, hx_eq⟩ := mem_newtonSegment_iff.mp (isGreedyNewtonStep_iff.mp hstep).1
  have hnonneg := hstep.nonneg_alpha_mul_inner_newtonDir hf hα hx_eq
  have hconv := hf.sub_le_inner_gradient x_next x_star
  have hdiff : x_next - x_star = (x - x_star) - α • newtonDir f x := by
    rw [← hx_eq]; abel
  rw [hdiff, inner_sub_right, inner_smul_right] at hconv
  have hdiam : localNorm f x (x - x_star) ≤ D :=
    hD.localNorm_sub_le hx (isMinOn_mem_initialLevelSet hmin)
  calc f x_next - f x_star
      ≤ ⟪gradient f x_next, x - x_star⟫_ℝ - α * ⟪gradient f x_next, newtonDir f x⟫_ℝ := hconv
    _ ≤ ⟪gradient f x_next, x - x_star⟫_ℝ := by linarith
    _ ≤ |⟪gradient f x_next, x - x_star⟫_ℝ| := le_abs_self _
    _ ≤ localDualNorm f x (gradient f x_next) * localNorm f x (x - x_star) :=
        hf.abs_inner_le_localDualNorm_mul_localNorm x _ _
    _ ≤ localDualNorm f x (gradient f x_next) * D :=
        mul_le_mul_of_nonneg_left hdiam (localDualNorm_nonneg _ _ _)
    _ = D * localDualNorm f x (gradient f x_next) := mul_comm _ _

private lemma p3_four_pow_le_nine_mul {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    (21 / 5 : ℝ) ^ (1 + ν) ≤ 9 * (1 + ν) := by
  have hag := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr hν1) hν0 (by norm_num : (0 : ℝ) ≤ 21 / 5)
    (by norm_num : (0 : ℝ) ≤ (21 / 5) ^ 2) (by ring : (1 - ν) + ν = 1)
  rw [← Real.rpow_two] at hag
  have hpow2 : (21 / 5 : ℝ) ^ (1 + ν) = (21 / 5 : ℝ) ^ (1 - ν) * ((21 / 5 : ℝ) ^ (2 : ℝ)) ^ ν := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hrhs : (1 - ν) * (21 / 5 : ℝ) + ν * (21 / 5 : ℝ) ^ (2 : ℝ) ≤ 9 * (1 + ν) := by
    norm_num; nlinarith
  exact hpow2.symm ▸ hag.trans hrhs

/-- Bounds relating third-order damped Taylor coefficients `c₃, c₄` and
`θ = (9 * M_q) ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν))`. -/
theorem p3_c3_c4_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf3 : IsLocalThirdDerivHolder f ν M_q) (hM : 0 < M_q) {x : EuclideanSpace ℝ (Fin d)}
    (hg : 0 < localDualNorm f x (gradient f x)) :
    let g := localDualNorm f x (gradient f x)
    let θ := (9 * M_q) ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν))
    let c₃ := (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g
    let c₄ := (M_q / ((1 + ν) * (2 + ν))) * g ^ (1 + ν)
    0 ≤ c₃ ∧ 0 ≤ c₄ ∧
      c₃ = (θ ^ (2 + ν) / (9 * (1 + ν))) ^ (1 / (1 + ν)) ∧
      c₄ = θ ^ (2 + ν) / (9 * (1 + ν) * (2 + ν)) ∧
      c₃ ≤ (5 / 21 : ℝ) * θ ^ ((2 + ν) / (1 + ν)) ∧
      (θ ≤ 1 → c₃ ≤ (5 / 21 : ℝ) * θ ^ (3 / 2 : ℝ) ∧ c₄ ≤ (1 / 18 : ℝ) * θ ^ 2) ∧
      (1 ≤ θ → θ ≤ 21 / 10 → c₃ ≤ (5 / 21 : ℝ) * θ ^ 2 ∧ c₄ ≤ (1 / 18 : ℝ) * θ ^ 2) := by
  intro g θ c₃ c₄
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_pow : θ ^ (2 + ν) = 9 * M_q * g ^ (1 + ν) := by
    dsimp [θ]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hg.le, one_div_mul_cancel h2ν.ne', div_mul_cancel₀ _ h2ν.ne', Real.rpow_one]
  have hc₃_eq : c₃ = (θ ^ (2 + ν) / (9 * (1 + ν))) ^ (1 / (1 + ν)) := by
    dsimp [c₃]
    rw [hθ_pow, show 9 * M_q * g ^ (1 + ν) / (9 * (1 + ν)) =
      (M_q / (1 + ν)) * g ^ (1 + ν) by field_simp,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hg.le,
      mul_one_div_cancel h1ν.ne', Real.rpow_one]
  have hc₄_eq : c₄ = θ ^ (2 + ν) / (9 * (1 + ν) * (2 + ν)) := by
    dsimp [c₄]; rw [hθ_pow]; field_simp
  have hc₃_le : c₃ ≤ (5 / 21 : ℝ) * θ ^ ((2 + ν) / (1 + ν)) := by
    rw [hc₃_eq, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hθ_pos.le, mul_one_div,
      show (θ ^ ((2 + ν) / (1 + ν))) * ((9 * (1 + ν))⁻¹) ^ (1 / (1 + ν)) =
        ((9 * (1 + ν))⁻¹) ^ (1 / (1 + ν)) * θ ^ ((2 + ν) / (1 + ν)) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hθ_pos.le _)
    have h4 : (21 / 5 : ℝ) ≤ (9 * (1 + ν)) ^ (1 / (1 + ν)) := by
      have h := Real.rpow_le_rpow (by positivity)
        (p3_four_pow_le_nine_mul hf3.nu_nonneg hf3.nu_le_one)
        (by positivity : 0 ≤ 1 / (1 + ν))
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel h1ν.ne', Real.rpow_one] at h
    rw [Real.inv_rpow (by positivity)]
    exact (inv_anti₀ (by positivity) h4).trans_eq (by norm_num)
  refine ⟨by dsimp [c₃]; positivity, by dsimp [c₄]; positivity, hc₃_eq, hc₄_eq, hc₃_le, ?_, ?_⟩
  · intro hθ1
    have hexp1 : (3 / 2 : ℝ) ≤ (2 + ν) / (1 + ν) := by
      rw [le_div_iff₀ h1ν]; nlinarith [hf3.nu_le_one]
    have hc₃_01 : c₃ ≤ (5 / 21 : ℝ) * θ ^ (3 / 2 : ℝ) :=
      hc₃_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ1 hexp1) (by positivity))
    have hc₄_01 : c₄ ≤ (1 / 18 : ℝ) * θ ^ 2 := by
      rw [hc₄_eq]
      have hpow : θ ^ (2 + ν) ≤ θ ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ1 (by linarith [hf3.nu_nonneg])
      rw [Real.rpow_two] at hpow
      have hden : 18 ≤ 9 * (1 + ν) * (2 + ν) := by nlinarith [hf3.nu_nonneg]
      calc θ ^ (2 + ν) / (9 * (1 + ν) * (2 + ν))
          ≤ θ ^ 2 / (9 * (1 + ν) * (2 + ν)) := div_le_div_of_nonneg_right hpow (by positivity)
        _ ≤ θ ^ 2 / 18 := div_le_div_of_nonneg_left (sq_nonneg θ) (by norm_num) hden
        _ = (1 / 18 : ℝ) * θ ^ 2 := by ring
    exact ⟨hc₃_01, hc₄_01⟩
  · intro h1θ hθ21
    have hexp2 : (2 + ν) / (1 + ν) ≤ 2 := by
      rw [div_le_iff₀ h1ν]; nlinarith [hf3.nu_nonneg]
    have hc₃_12 : c₃ ≤ (5 / 21 : ℝ) * θ ^ 2 := by
      refine hc₃_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le h1θ hexp2
    have hc₄_12 : c₄ ≤ (1 / 18 : ℝ) * θ ^ 2 := by
      rw [hc₄_eq]
      have hθ_split : θ ^ (2 + ν) = θ ^ 2 * θ ^ ν := by
        rw [Real.rpow_add hθ_pos 2 ν, Real.rpow_two]
      have hθ_nu : θ ^ ν ≤ (21 / 10 : ℝ) ^ ν :=
        Real.rpow_le_rpow hθ_pos.le hθ21 hf3.nu_nonneg
      have h21_nu : (21 / 10 : ℝ) ^ ν ≤ 1 + (11 / 10 : ℝ) * ν := by
        have hlin : (21 / 10 : ℝ) ^ ν = (1 : ℝ) ^ (1 - ν) * (21 / 10 : ℝ) ^ ν := by
          rw [Real.one_rpow, one_mul]
        have hag := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hf3.nu_le_one)
          hf3.nu_nonneg zero_le_one (by norm_num : (0 : ℝ) ≤ 21 / 10)
          (by ring : (1 - ν) + ν = 1)
        rw [← hlin] at hag
        linarith
      have hden_le : 2 * θ ^ ν ≤ (1 + ν) * (2 + ν) := by
        have : 2 * (1 + (11 / 10 : ℝ) * ν) ≤ (1 + ν) * (2 + ν) := by
          nlinarith [hf3.nu_nonneg, hf3.nu_le_one]
        linarith
      rw [hθ_split]
      calc θ ^ 2 * θ ^ ν / (9 * (1 + ν) * (2 + ν))
          ≤ θ ^ 2 * ((1 + ν) * (2 + ν) / 2) / (9 * (1 + ν) * (2 + ν)) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ)) (by positivity)
        _ = (1 / 18 : ℝ) * θ ^ 2 := by
            have hn1 : (1 + ν) ≠ 0 := h1ν.ne'
            have hn2 : (2 + ν) ≠ 0 := h2ν.ne'
            field_simp [hn1, hn2]; ring
    exact ⟨hc₃_12, hc₄_12⟩

/-- Explicit one-step decrease lower bound for a damped Newton step `x - a • newtonDir f x`
(`0 ≤ a ≤ 1`) under `IsLocalThirdDerivHolder f ν M_q`. -/
theorem p3_damped_decrease_ge {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf3 : IsLocalThirdDerivHolder f ν M_q) (hM : 0 < M_q) {x : EuclideanSpace ℝ (Fin d)}
    (hg : 0 < localDualNorm f x (gradient f x)) {a : ℝ} (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) :
    let g := localDualNorm f x (gradient f x)
    let c₃ := (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g
    let c₄ := (M_q / ((1 + ν) * (2 + ν))) * g ^ (1 + ν)
    (a - a ^ 2 / 2 - (c₃ / 3) * a ^ 3 - (c₄ / 3) * a ^ (3 + ν)) * g ^ 2 ≤
      f x - f (x - a • newtonDir f x) := by
  intro g c₃ c₄
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  have h3ν : 0 < 3 + ν := by linarith [hf3.nu_nonneg]
  let n := newtonDir f x
  have hmin : ∀ t ∈ Icc (0 : ℝ) a,
      (1 - t) * g ^ 2 - c₃ * t ^ 2 * g ^ 2 - c₄ * t ^ (2 + ν) * g ^ 2 ≤
        ⟪gradient f (x - t • n), n⟫_ℝ := by
    intro t ht
    let y := x - t • n
    let w := (1 / 2 : ℝ) • thirdDerivVec f x (y - x) (y - x)
    have hdecomp : gradient f y =
        (1 - t) • gradient f x + w +
          (gradient f y - gradient f x - gradHessian f x (y - x) - w) := by
      rw [hf3.hasPosDefHessian.grad_dampedNewton_sub_hessian x t]
      abel
    rw [hdecomp, inner_add_left, inner_add_left, inner_smul_left,
      hf3.hasPosDefHessian.inner_gradient_newtonDir]
    simp only [starRingEnd_apply, star_trivial]
    have hnorm_n : localNorm f x n = g := hf3.hasPosDefHessian.localNorm_newtonDir x
    have htd : |⟪w, n⟫_ℝ| ≤ c₃ * t ^ 2 * g ^ 2 := by
      have hcs := hf3.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x w n
      have htd_d := hf3.localDualNorm_thirdDerivVec_damped_le x ht.1
      rw [hnorm_n] at hcs
      have hw_d : localDualNorm f x w ≤ c₃ * t ^ 2 * g := by
        dsimp [w, y, n, c₃]
        rw [localDualNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : localDualNorm f x
            (thirdDerivVec f x ((x - t • newtonDir f x) - x) ((x - t • newtonDir f x) - x)) ≤
            2 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (t * g) ^ 2 := htd_d
        linarith [show 2 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (t * g) ^ 2 =
          2 * ((M_q / (1 + ν)) ^ (1 / (1 + ν)) * g) * t ^ 2 * g by ring]
      calc |⟪w, n⟫_ℝ| ≤ localDualNorm f x w * g := hcs
        _ ≤ (c₃ * t ^ 2 * g) * g := mul_le_mul_of_nonneg_right hw_d hg.le
        _ = c₃ * t ^ 2 * g ^ 2 := by ring
    have hrem : |⟪gradient f y - gradient f x - gradHessian f x (y - x) - w, n⟫_ℝ| ≤
        c₄ * t ^ (2 + ν) * g ^ 2 := by
      have hcs := hf3.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x
        (gradient f y - gradient f x - gradHessian f x (y - x) - w) n
      have hrem_d := hf3.localDualNorm_grad_sub_taylor2_le x y
      rw [localNorm_dampedNewton_sub hf3.hasPosDefHessian x ht.1] at hrem_d
      rw [hnorm_n] at hcs
      have hrpow : (t * g) ^ (2 + ν) = t ^ (2 + ν) * g ^ (1 + ν) * g := by
        rw [Real.mul_rpow ht.1 hg.le, show (2 + ν : ℝ) = (1 + ν) + 1 by ring,
          Real.rpow_add hg (1 + ν) 1, Real.rpow_one]
        ring
      have hrem_le : localDualNorm f x
          (gradient f y - gradient f x - gradHessian f x (y - x) - w) ≤ c₄ * t ^ (2 + ν) * g := by
        refine hrem_d.trans_eq ?_
        rw [hrpow]; dsimp [c₄]; ring
      calc |⟪gradient f y - gradient f x - gradHessian f x (y - x) - w, n⟫_ℝ|
          ≤ localDualNorm f x
              (gradient f y - gradient f x - gradHessian f x (y - x) - w) * g := hcs
        _ ≤ (c₄ * t ^ (2 + ν) * g) * g := mul_le_mul_of_nonneg_right hrem_le hg.le
        _ = c₄ * t ^ (2 + ν) * g ^ 2 := by ring
    change (1 - t) * g ^ 2 - c₃ * t ^ 2 * g ^ 2 - c₄ * t ^ (2 + ν) * g ^ 2 ≤
      (1 - t) * g ^ 2 + ⟪w, n⟫_ℝ +
        ⟪gradient f y - gradient f x - gradHessian f x (y - x) - w, n⟫_ℝ
    linarith [(abs_le.mp htd).1, (abs_le.mp hrem).1]
  let ψ : ℝ → ℝ := fun t ↦ f x - f (x - t • n) -
      (t - t ^ 2 / 2 - (c₃ / 3) * t ^ 3 - (c₄ / (3 + ν)) * t ^ (3 + ν)) * g ^ 2
  have hcont_f : Continuous (fun t : ℝ ↦ f (x - t • n)) :=
    hf3.contDiff.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hcont_rpow : Continuous (fun t : ℝ ↦ t ^ (3 + ν)) :=
    Real.continuous_rpow_const (by positivity)
  have hcont_ψ : Continuous ψ := by
    change Continuous (fun t : ℝ ↦ f x - f (x - t • n) -
      (t - t ^ 2 / 2 - (c₃ / 3) * t ^ 3 - (c₄ / (3 + ν)) * t ^ (3 + ν)) * g ^ 2)
    have hpoly : Continuous (fun t : ℝ ↦
        (t - t ^ 2 / 2 - (c₃ / 3) * t ^ 3 - (c₄ / (3 + ν)) * t ^ (3 + ν)) * g ^ 2) :=
      ((((continuous_id.sub ((continuous_id.pow 2).div_const 2)).sub
        (continuous_const.mul (continuous_id.pow 3))).sub
        (continuous_const.mul hcont_rpow)).mul continuous_const)
    exact (continuous_const.sub hcont_f).sub hpoly
  have hderiv_ψ : ∀ t : ℝ, HasDerivAt ψ
      (⟪gradient f (x - t • n), n⟫_ℝ -
        ((1 - t) * g ^ 2 - c₃ * t ^ 2 * g ^ 2 - c₄ * t ^ (2 + ν) * g ^ 2)) t := by
    intro t
    have hf_d : HasDerivAt (fun s : ℝ ↦ f x - f (x - s • n))
        ⟪gradient f (x - t • n), n⟫_ℝ t := by
      simpa using (hasDerivAt_neg_newtonDir_line hf3.hasPosDefHessian x t).const_sub (f x)
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (3 + ν)) ((3 + ν) * t ^ (2 + ν)) t := by
      simpa only [show 3 + ν - 1 = 2 + ν by ring] using
        Real.hasDerivAt_rpow_const (x := t) (p := 3 + ν) (Or.inr (by linarith [hf3.nu_nonneg]))
    have hpoly_d : HasDerivAt (fun s : ℝ ↦
        (s - s ^ 2 / 2 - (c₃ / 3) * s ^ 3 - (c₄ / (3 + ν)) * s ^ (3 + ν)) * g ^ 2)
        ((1 - t - c₃ * t ^ 2 - c₄ * t ^ (2 + ν)) * g ^ 2) t := by
      have hp := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_pow 3 t).const_mul (c₃ / 3))).sub (hrpow.const_mul (c₄ / (3 + ν)))).mul_const
        (g ^ 2)
      refine hp.congr_deriv ?_
      have h3ν_ne : (3 + ν) ≠ 0 := h3ν.ne'
      field_simp [h3ν_ne]
      ring
    exact (hf_d.sub hpoly_d).congr_deriv (by ring)
  have hmono : MonotoneOn ψ (Icc 0 a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hcont_ψ.continuousOn
      (fun t _ ↦ (hderiv_ψ t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv_ψ t).deriv]
        exact sub_nonneg.mpr (hmin t (interior_subset ht)))
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, Real.zero_rpow h3ν.ne']
  have h0_le : (a - a ^ 2 / 2 - (c₃ / 3) * a ^ 3 - (c₄ / (3 + ν)) * a ^ (3 + ν)) * g ^ 2 ≤
      f x - f (x - a • n) := by
    have h := hmono (left_mem_Icc.mpr ha0) (right_mem_Icc.mpr ha0) ha0
    rw [hψ0] at h
    dsimp [ψ] at h
    linarith
  have hc4_nn : 0 ≤ c₄ := by dsimp [c₄]; positivity
  have hmono_div : c₄ / (3 + ν) * a ^ (3 + ν) ≤ c₄ / 3 * a ^ (3 + ν) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hc4_nn (by norm_num) (by linarith [hf3.nu_nonneg]))
      (Real.rpow_nonneg ha0 _)
  have hle_final : (a - a ^ 2 / 2 - (c₃ / 3) * a ^ 3 - (c₄ / 3) * a ^ (3 + ν)) * g ^ 2 ≤
      (a - a ^ 2 / 2 - (c₃ / 3) * a ^ 3 - (c₄ / (3 + ν)) * a ^ (3 + ν)) * g ^ 2 := by
    nlinarith [sq_nonneg g]
  exact hle_final.trans h0_le

/-- Third-order Greedy Newton residual bound in the base-point local dual norm. -/
theorem p3_greedy_residual_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf3 : IsLocalThirdDerivHolder f ν M_q) {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hx_eq : x - α • newtonDir f x = x_next) :
    let g := localDualNorm f x (gradient f x)
    let c₃ := (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g
    let c₄ := (M_q / ((1 + ν) * (2 + ν))) * g ^ (1 + ν)
    localDualNorm f x (gradient f x_next) ≤ (c₃ * α ^ 2 + c₄ * α ^ (2 + ν)) * g := by
  intro g c₃ c₄
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  have hg : 0 ≤ g := localDualNorm_nonneg f x (gradient f x)
  let x_t := x - α • newtonDir f x
  have hpyth_eq : gradient f x_next - (1 - α) • gradient f x =
      gradient f x_t - gradient f x - gradHessian f x (x_t - x) := by
    rw [← hx_eq, hf3.hasPosDefHessian.grad_dampedNewton_sub_hessian x α]
  have hpyth := hstep.localDualNorm_le_residual hf3.hasPosDefHessian hα hx_eq
  rw [hpyth_eq] at hpyth
  let w := (1 / 2 : ℝ) • thirdDerivVec f x (x_t - x) (x_t - x)
  have hsplit : gradient f x_t - gradient f x - gradHessian f x (x_t - x) =
      (gradient f x_t - gradient f x - gradHessian f x (x_t - x) - w) + w := by abel
  have htri := hf3.hasPosDefHessian.localDualNorm_add_le x
    (gradient f x_t - gradient f x - gradHessian f x (x_t - x) - w) w
  rw [← hsplit] at htri
  have hrem := hf3.localDualNorm_grad_sub_taylor2_le x x_t
  rw [localNorm_dampedNewton_sub hf3.hasPosDefHessian x hα.1] at hrem
  have htd := hf3.localDualNorm_thirdDerivVec_damped_le x hα.1
  have hw_le : localDualNorm f x w ≤ c₃ * α ^ 2 * g := by
    dsimp [w, x_t, c₃]
    rw [localDualNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [show 2 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) ^ 2 =
      2 * ((M_q / (1 + ν)) ^ (1 / (1 + ν)) * g * α ^ 2 * g) by ring]
  have hrpow : (α * g) ^ (2 + ν) = α ^ (2 + ν) * g ^ (1 + ν) * g := by
    rcases eq_or_lt_of_le hg with hg0 | hg_pos
    · rw [← hg0, mul_zero, Real.zero_rpow h2ν.ne', mul_zero]
    · rw [Real.mul_rpow hα.1 hg_pos.le, show (2 + ν : ℝ) = (1 + ν) + 1 by ring,
        Real.rpow_add hg_pos (1 + ν) 1, Real.rpow_one]
      ring
  have hrem_le : localDualNorm f x (gradient f x_t - gradient f x - gradHessian f x (x_t - x) - w) ≤
      c₄ * α ^ (2 + ν) * g := by
    refine hrem.trans_eq ?_
    rw [hrpow]; dsimp [c₄]; ring
  have hle : localDualNorm f x (gradient f x_next) ≤ c₄ * α ^ (2 + ν) * g + c₃ * α ^ 2 * g :=
    hpyth.trans (htri.trans (add_le_add hrem_le hw_le))
  linarith

end GreedyStep

end Papers.arxiv_2405_18926
