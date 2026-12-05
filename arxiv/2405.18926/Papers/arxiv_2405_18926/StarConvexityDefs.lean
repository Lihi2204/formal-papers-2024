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

public import Papers.arxiv_2405_18926.LocalNorms

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Star-Convexity in Local Norms

Definition 3 on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- `Papers.arxiv_2405_18926.IsUniformlyStarConvex`,
  `Papers.arxiv_2405_18926.IsStarConvexLocalNorm`,
  `Papers.arxiv_2405_18926.HasPosDefHessian.isUniformlyStarConvex_of_eigenvalue_bounds`.
-/

public section

namespace Papers.arxiv_2405_18926

open Optimization Set Filter
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### Definition 3: Uniform star-convexity in local norms -/

section StarConvexityDefs

variable {d : ℕ}

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` is `μ_s`-uniformly star-convex of degree `s`
in local norms w.r.t. `x_star` if `2 ≤ s`, `0 ≤ μ_s`, and
`f (η • x + (1 - η) • x_star) ≤ η * f x + (1 - η) * f x_star - (η * (1 - η) * μ_s / s) *
localNorm f x (x - x_star) ^ s` for all `x` and `η ∈ [0, 1]`. -/
def IsUniformlyStarConvex (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_star : EuclideanSpace ℝ (Fin d)) (s μ_s : ℝ) : Prop :=
  2 ≤ s ∧ 0 ≤ μ_s ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ), η ∈ Icc (0 : ℝ) 1 →
    f (η • x + (1 - η) • x_star) ≤
      η * f x + (1 - η) * f x_star - (η * (1 - η) * μ_s / s) * localNorm f x (x - x_star) ^ s

lemma isUniformlyStarConvex_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_star : EuclideanSpace ℝ (Fin d)) (s μ_s : ℝ) :
    IsUniformlyStarConvex f x_star s μ_s = (2 ≤ s ∧ 0 ≤ μ_s ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ), η ∈ Icc (0 : ℝ) 1 →
        f (η • x + (1 - η) • x_star) ≤ η * f x + (1 - η) * f x_star -
          (η * (1 - η) * μ_s / s) * localNorm f x (x - x_star) ^ s) := by
  unfold IsUniformlyStarConvex; rfl

@[grind =]
lemma isUniformlyStarConvex_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} {s μ_s : ℝ} :
    IsUniformlyStarConvex f x_star s μ_s ↔ 2 ≤ s ∧ 0 ≤ μ_s ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ), η ∈ Icc (0 : ℝ) 1 →
        f (η • x + (1 - η) • x_star) ≤ η * f x + (1 - η) * f x_star -
          (η * (1 - η) * μ_s / s) * localNorm f x (x - x_star) ^ s := by
  rw [isUniformlyStarConvex_def]

/-- Star-convexity in local norms (`μ_s = 0` case of `\label{def:star-convexity}`). -/
def IsStarConvexLocalNorm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_star : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ), η ∈ Icc (0 : ℝ) 1 →
    f (η • x + (1 - η) • x_star) ≤ η * f x + (1 - η) * f x_star

lemma isStarConvexLocalNorm_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_star : EuclideanSpace ℝ (Fin d)) :
    IsStarConvexLocalNorm f x_star = ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ),
      η ∈ Icc (0 : ℝ) 1 → f (η • x + (1 - η) • x_star) ≤ η * f x + (1 - η) * f x_star := by
  unfold IsStarConvexLocalNorm; rfl

@[grind =]
lemma isStarConvexLocalNorm_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} :
    IsStarConvexLocalNorm f x_star ↔ ∀ (x : EuclideanSpace ℝ (Fin d)) (η : ℝ),
      η ∈ Icc (0 : ℝ) 1 → f (η • x + (1 - η) • x_star) ≤ η * f x + (1 - η) * f x_star := by
  rw [isStarConvexLocalNorm_def]

/-- Equivalence between `IsUniformlyStarConvex f x_star s 0` (`2 ≤ s`) and
`IsStarConvexLocalNorm f x_star`. -/
theorem isUniformlyStarConvex_zero_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : 2 ≤ s) :
    IsUniformlyStarConvex f x_star s 0 ↔ IsStarConvexLocalNorm f x_star := by
  simp [isUniformlyStarConvex_iff, isStarConvexLocalNorm_iff, hs]

/-- Projection `2 ≤ s` from `IsUniformlyStarConvex`. -/
theorem IsUniformlyStarConvex.s_ge_two {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} {s μ_s : ℝ}
    (h : IsUniformlyStarConvex f x_star s μ_s) : 2 ≤ s := (isUniformlyStarConvex_iff.mp h).1

/-- Projection `0 ≤ μ_s` from `IsUniformlyStarConvex`. -/
theorem IsUniformlyStarConvex.mu_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} {s μ_s : ℝ}
    (h : IsUniformlyStarConvex f x_star s μ_s) : 0 ≤ μ_s := (isUniformlyStarConvex_iff.mp h).2.1

/-- Pointwise inequality projection from `IsUniformlyStarConvex`. -/
theorem IsUniformlyStarConvex.ineq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} {s μ_s : ℝ}
    (h : IsUniformlyStarConvex f x_star s μ_s) (x : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    f (η • x + (1 - η) • x_star) ≤ η * f x + (1 - η) * f x_star -
      (η * (1 - η) * μ_s / s) * localNorm f x (x - x_star) ^ s :=
  (isUniformlyStarConvex_iff.mp h).2.2 x η hη

/-- Every `μ_s`-uniformly star-convex function is star-convex in local norms (`μ_s = 0`). -/
theorem IsUniformlyStarConvex.isStarConvexLocalNorm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} {s μ_s : ℝ}
    (h : IsUniformlyStarConvex f x_star s μ_s) : IsStarConvexLocalNorm f x_star := by
  refine isStarConvexLocalNorm_iff.mpr fun x η hη ↦ ?_
  have h0 := h.ineq x hη
  have hs : 0 < s := by linarith [h.s_ge_two]
  have ht : 0 ≤ (η * (1 - η) * μ_s / s) * localNorm f x (x - x_star) ^ s :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hη.1 (sub_nonneg.mpr hη.2)) h.mu_nonneg) hs.le)
      (Real.rpow_nonneg (localNorm_nonneg f x (x - x_star)) s)
  linarith

/-- Setting `η = 1 / 2` in `IsUniformlyStarConvex` with a global minimizer `x_star` yields
`(μ_s / (2 * s)) * localNorm f x (x - x_star) ^ s ≤ f x - f x_star`. -/
theorem IsUniformlyStarConvex.localNorm_rpow_le_sub_min {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_star : EuclideanSpace ℝ (Fin d)} {s μ_s : ℝ}
    (hconv : IsUniformlyStarConvex f x_star s μ_s)
    (hmin : IsMinOn f Set.univ x_star) (x : EuclideanSpace ℝ (Fin d)) :
    (μ_s / (2 * s)) * localNorm f x (x - x_star) ^ s ≤ f x - f x_star := by
  have hineq := hconv.ineq x (η := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hle : f x_star ≤ f ((1 / 2 : ℝ) • x + (1 - (1 / 2 : ℝ)) • x_star) := hmin (mem_univ _)
  have hc : ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * μ_s / s) * localNorm f x (x - x_star) ^ s =
      (1 / 2 : ℝ) * ((μ_s / (2 * s)) * localNorm f x (x - x_star) ^ s) := by ring
  linarith

/-- Under `HasPosDefHessian f`, uniform Hessian eigenvalue bounds
`μ * ‖h‖ ^ 2 ≤ ⟪gradHessian f x h, h⟫_ℝ ≤ L * ‖h‖ ^ 2` (`0 ≤ μ`, `0 < L`) imply
`IsUniformlyStarConvex f x_star 2 (μ / L)` at any `x_star`. -/
theorem HasPosDefHessian.isUniformlyStarConvex_of_eigenvalue_bounds
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L)
    (heig : ∀ x h, μ * ‖h‖ ^ 2 ≤ ⟪gradHessian f x h, h⟫_ℝ ∧
      ⟪gradHessian f x h, h⟫_ℝ ≤ L * ‖h‖ ^ 2)
    (x_star : EuclideanSpace ℝ (Fin d)) : IsUniformlyStarConvex f x_star 2 (μ / L) := by
  refine isUniformlyStarConvex_iff.mpr ⟨le_rfl, div_nonneg hμ hL.le, fun x η hη ↦ ?_⟩
  let w := x - x_star
  let ψ : ℝ → ℝ := fun t ↦ f (x_star + t • w) - (μ / 2 * ‖w‖ ^ 2) * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ ⟪gradient f (x_star + t • w), w⟫_ℝ - μ * ‖w‖ ^ 2 * t
  have hdiff_grad : Differentiable ℝ (gradient f) := fun z ↦
    differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      ((hf.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
  have hline : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ x_star + τ • w) w t := fun t ↦ by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x_star
  have hd1 : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ f (x_star + τ • w))
        ⟪gradient f (x_star + t • w), w⟫_ℝ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hf.differentiable (x_star + t • w)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hline t)
    exact h1.sub (((hasDerivAt_pow 2 t).const_mul (μ / 2 * ‖w‖ ^ 2)).congr_deriv (by ring))
  have hd2 : ∀ t : ℝ, HasDerivAt ψ'
      (⟪gradHessian f (x_star + t • w) w, w⟫_ℝ - μ * ‖w‖ ^ 2) t := fun t ↦ by
    have hg : HasDerivAt (fun τ : ℝ ↦ gradient f (x_star + τ • w))
        (gradHessian f (x_star + t • w) w) t := by
      simpa only [Function.comp_def] using
        (hasFDerivAt_gradHessian (hdiff_grad (x_star + t • w))).comp_hasDerivAt t (hline t)
    exact (by simpa using hg.inner ℝ (hasDerivAt_const t w) :
      HasDerivAt (fun τ ↦ ⟪gradient f (x_star + τ • w), w⟫_ℝ)
        ⟪gradHessian f (x_star + t • w) w, w⟫_ℝ t).sub
      (by simpa using (hasDerivAt_id t).const_mul (μ * ‖w‖ ^ 2))
  have hψ'_mono : Monotone ψ' := monotone_of_deriv_nonneg
    (fun t ↦ (hd2 t).differentiableAt) fun t ↦ by
      rw [(hd2 t).deriv]; linarith [(heig (x_star + t • w) w).1]
  have hψ_conv : ConvexOn ℝ Set.univ ψ := MonotoneOn.convexOn_of_deriv convex_univ
    (Differentiable.continuous fun t ↦ (hd1 t).differentiableAt).continuousOn
    (fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt)
    (by rw [show deriv ψ = ψ' from funext fun t ↦ (hd1 t).deriv]; exact hψ'_mono.monotoneOn _)
  have hcv := hψ_conv.2 (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) hη.1 (sub_nonneg.mpr hη.2)
    (by ring)
  have hpt : η • (1 : ℝ) + (1 - η) • (0 : ℝ) = η := by simp [smul_eq_mul]
  have hv_pt : x_star + η • w = η • x + (1 - η) • x_star := by
    dsimp [w]; rw [smul_sub, sub_smul, one_smul]; abel
  rw [hpt] at hcv; dsimp only [ψ] at hcv
  rw [hv_pt, show x_star + (1 : ℝ) • w = x by simp [w], zero_smul, add_zero] at hcv
  simp only [smul_eq_mul, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero] at hcv
  have hnorm_bound : localNorm f x w ^ 2 ≤ L * ‖w‖ ^ 2 := by
    rw [hf.localNorm_sq x w]; exact (heig x w).2
  have hloc : (η * (1 - η) * (μ / L) / 2) * localNorm f x w ^ (2 : ℝ) ≤
      (η * (1 - η) * μ / 2) * ‖w‖ ^ 2 := by
    rw [Real.rpow_two, show (η * (1 - η) * (μ / L) / 2) * localNorm f x w ^ 2 =
      (η * (1 - η) * μ / 2) * (localNorm f x w ^ 2 / L) by ring]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hL).mpr hnorm_bound)
      (div_nonneg (mul_nonneg (mul_nonneg hη.1 (sub_nonneg.mpr hη.2)) hμ) zero_le_two)
  change f (η • x + (1 - η) • x_star) ≤
    η * f x + (1 - η) * f x_star - (η * (1 - η) * (μ / L) / 2) * localNorm f x w ^ (2 : ℝ)
  linarith [show (μ / 2 * ‖w‖ ^ 2) * η ^ 2 - η * (μ / 2 * ‖w‖ ^ 2) =
    -(η * (1 - η) * μ / 2) * ‖w‖ ^ 2 by ring]

end StarConvexityDefs


end Papers.arxiv_2405_18926
