module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.HolderBounds
public import Papers.arxiv_2405_18926.RegularizedStepsize
public import Papers.arxiv_2405_18926.RateLemma

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-Step Decrease Under Local-Norm Hölder Continuity and the Root Newton Schedule

Damped-Newton inner-product lower bounds under second- and third-order local-norm Hölder
continuity, the unified one-step decrease theorem for `q = p + ν ∈ [2, 4]`, the Root Newton (`RN`)
stepsize schedule, and local gradient decrease under Hessian Hölder continuity
(`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- **Damped-Newton dual-norm helpers and one-step decrease (`p = 2` and `p = 3`)**:
  - `Papers.arxiv_2405_18926.HasPosDefHessian.grad_dampedNewton_sub_hessian`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.localDualNorm_sq_le_two_mul_inner_of_le`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.dampedNewton_decrease_ge_div_two_theta`.
  - `Papers.arxiv_2405_18926.IsLocalHessianHolder.inner_newtonDir_ge`,
    `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.inner_newtonDir_ge_four`,
    `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.inner_newtonDir_ge_two_of_sum_le`.
- **Corollary 3 (`p = 2, 3` stepsize specializations and sharpness witness)**:
  - `Papers.arxiv_2405_18926.IsLocalHessianHolder.dampedNewton_decrease_ge_doikov`,
    `Papers.arxiv_2405_18926.exists_counterexample_corollary_three_missing_half`,
    `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.dampedNewton_decrease_ge_tight`,
    `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.dampedNewton_decrease_ge_doikov`.
- **Unified one-step decrease and Root Newton (`RN`, Algorithm 1)**:
  - `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.inner_newtonDir_ge`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.dampedNewton_decrease_ge`.
  - `Papers.arxiv_2405_18926.rnTheta`, `Papers.arxiv_2405_18926.rnStepsize`,
    `Papers.arxiv_2405_18926.rnStep`, `Papers.arxiv_2405_18926.rnSeq`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.rnStep_decrease_ge`,
    `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.hasOneStepDecrease_rnSeq`.
- **Appendix D local gradient decrease (`Lemma 8`)**:
  - `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_dampedNewton_le`,
    `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_dampedNewton_theta_le`,
    `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_dampedNewton_cases`,
    `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_next_le_superlinear`,
    `Papers.arxiv_2405_18926.exists_counterexample_lemma_ten_theta_lower_bound`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`):
  - Section 3.2 (`\label{eq:preholder}`, lines 387–429, proofs lines 1543–1643):
    `HasPosDefHessian.dampedNewton_decrease_ge_div_two_theta`,
    `IsLocalHessianHolder.inner_newtonDir_ge`,
    `IsLocalThirdDerivHolder.inner_newtonDir_ge_four`.
  - Section 3.3 & Appendix (`\label{col:holder_three}`,
    lines 439–475 and 1645–1750):
    `IsLocalHessianHolder.dampedNewton_decrease_ge_doikov`,
    `exists_counterexample_corollary_three_missing_half`,
    `IsLocalThirdDerivHolder.dampedNewton_decrease_ge_tight`,
    `IsLocalThirdDerivHolder.dampedNewton_decrease_ge_doikov`,
    `IsLocalHolderSmoothQ.inner_newtonDir_ge`,
    `IsLocalHolderSmoothQ.dampedNewton_decrease_ge`,
    `rnTheta`, `rnStepsize`, `rnStep`, `rnSeq`,
    `IsLocalHolderSmoothQ.hasOneStepDecrease_rnSeq`.
  - Appendix D Lemma 8 (`\label{le:local_decrease}`, lines 1098–1119, proof lines 1520–1541):
    `IsLocalHessianHolder.localDualNorm_dampedNewton_le`,
    `IsLocalHessianHolder.localDualNorm_dampedNewton_theta_le`,
    `IsLocalHessianHolder.localDualNorm_dampedNewton_cases`,
    `IsLocalHessianHolder.localDualNorm_next_le_superlinear`,
    `exists_counterexample_lemma_ten_theta_lower_bound`.

## Formalization notes

- **Omitted factor `1 / 2` in the first display of `\label{col:holder_three}` (`UN.tex`, line 1652,
  `arXiv:2405.18926v2`)**: Substituting `c₁ = 1` from `\label{le:holder_bound_two}` into
  `\label{eq:preholder}` (`1 / (2 c₁ θ_k)`) yields `1 / (2 θ_k)` rather than `1 / θ_k` in line 1652
  (and likewise in lines 1681–1682). `exists_counterexample_corollary_three_missing_half` exhibits a
  smooth objective `f(t) = (3 / 4) t^2 + 6 π t - (1 / 2) cos t` on `EuclideanSpace ℝ (Fin 1)`
  satisfying `IsLocalHessianHolder f 0 1` on which the unhalved bound fails strictly at `x_k = 0`,
  while `IsLocalHessianHolder.dampedNewton_decrease_ge_doikov` proves the sharp `1 / (2 θ_k)` bound.
- **Direction of the regularization bound in the concluding sentence of `\label{le:local_decrease}`
  (`UN.tex`, line 1114, `arXiv:2405.18926v2`)**: Line 1114 states that `ν > 0` and a lower bound
  `θ_k ≥ ‖∇f(x^k)‖_{x^k}^{*ε}` (`ε > 0`) together with bounded Hessian change imply superlinear
  local gradient convergence from line 1102. Because `(θ_k + C α_k^ν g_k^ν) α_k ≥ θ_k / (1 + θ_k)`,
  a constant choice such as `θ_k = 1` satisfies `θ_k ≥ g_k^ε` once `g_k ≤ 1` yet produces only
  linear convergence `g_{k+1} = (1 / 2) g_k` on `(1 / 2) ‖x‖^2`
  (`exists_counterexample_lemma_ten_theta_lower_bound`). An upper bound `θ_k ≤ C g_k^ε` (`ε > 0`)
  yields the intended superlinear contraction (`localDualNorm_next_le_superlinear`).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Damped-Newton algebraic helpers and Lemmas 3 & 4 -/

section HolderOneStep

variable {d : ℕ}

/-- Along a damped Newton step `x_next = x - α • newtonDir f x`, the first-order gradient Taylor
residual equals `gradient f x_next - (1 - α) • gradient f x`. -/
theorem HasPosDefHessian.grad_dampedNewton_sub_hessian
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    gradient f (x - α • newtonDir f x) - gradient f x -
        gradHessian f x ((x - α • newtonDir f x) - x) =
      gradient f (x - α • newtonDir f x) - (1 - α) • gradient f x := by
  rw [sub_sub_cancel_left, map_neg, map_smul, hf.gradHessian_newtonDir x, sub_neg_eq_add, sub_smul,
    one_smul]
  abel

/-- Polarization bound along `x_next = x - α • newtonDir f x`: if `0 < 1 - α` and
`‖gradient f x_next - (1 - α) • gradient f x‖_x^* ≤ (1 - α) * ‖gradient f x‖_x^*`, then
`‖gradient f x_next‖_x^{*2} / (2 * (1 - α)) ≤ ⟪gradient f x_next, newtonDir f x⟫_ℝ`. -/
theorem HasPosDefHessian.localDualNorm_sq_le_two_mul_inner_of_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    (x u : EuclideanSpace ℝ (Fin d)) {α : ℝ} (h1α : 0 < 1 - α)
    (hle : localDualNorm f x (u - (1 - α) • gradient f x) ≤
      (1 - α) * localDualNorm f x (gradient f x)) :
    localDualNorm f x u ^ 2 / (2 * (1 - α)) ≤ ⟪u, newtonDir f x⟫_ℝ := by
  have hsq : localDualNorm f x (u - (1 - α) • gradient f x) ^ 2 ≤
      ((1 - α) * localDualNorm f x (gradient f x)) ^ 2 :=
    pow_le_pow_left₀ (localDualNorm_nonneg f x _) hle 2
  rw [hf.localDualNorm_sub_sq, localDualNorm_smul, abs_of_pos h1α, map_smul,
    inner_smul_right, ← newtonDir_def] at hsq
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Objective decrease conversion: for `0 < θ`, `0 < c₁`, and
`α = 1 / (1 + θ)`, the inner-product lower bound
`‖∇f(x_next)‖_x^{*2} / (2 * c₁ * (1 - α)) ≤ ⟪∇f(x_next), newtonDir f x⟫_ℝ` implies
`‖∇f(x_next)‖_x^{*2} / (2 * c₁ * θ) ≤ f x - f x_next`. -/
theorem HasPosDefHessian.dampedNewton_decrease_ge_div_two_theta
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) {θ c₁ : ℝ} (hθ : 0 < θ) (hc₁ : 0 < c₁)
    (hinner :
      localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 /
        (2 * c₁ * (1 - 1 / (1 + θ))) ≤
        ⟪gradient f (x - (1 / (1 + θ)) • newtonDir f x), newtonDir f x⟫_ℝ) :
    localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 / (2 * c₁ * θ) ≤
      f x - f (x - (1 / (1 + θ)) • newtonDir f x) := by
  let α : ℝ := 1 / (1 + θ)
  have h1θ : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos one_pos h1θ
  have h1α_eq : 1 - α = α * θ := by
    dsimp [α]
    field_simp [h1θ.ne']
    ring
  have hdec := hf.dampedNewton_decrease_ge_inner x α
  have hmul := mul_le_mul_of_nonneg_left hinner hα_pos.le
  have hlhs :
      α * (localDualNorm f x (gradient f (x - α • newtonDir f x)) ^ 2 / (2 * c₁ * (1 - α))) =
        localDualNorm f x (gradient f (x - α • newtonDir f x)) ^ 2 / (2 * c₁ * θ) := by
    rw [h1α_eq]
    field_simp [hα_pos.ne', hc₁.ne', hθ.ne']
  exact (hlhs ▸ hmul).trans hdec

/-- Lemma 3: under `IsLocalHessianHolder f ν L`, for `0 < θ`,
`α = 1 / (1 + θ)`, and `x_next = x - α • newtonDir f x`, if
`(L / (1 + ν)) * α ^ ν * ‖∇f(x)‖_x^{*ν} ≤ θ`, then
`‖∇f(x_next)‖_x^{*2} / (2 * (1 - α)) ≤ ⟪∇f(x_next), newtonDir f x⟫_ℝ`. -/
theorem IsLocalHessianHolder.inner_newtonDir_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ : (L / (1 + ν)) * (1 / (1 + θ)) ^ ν * localDualNorm f x (gradient f x) ^ ν ≤ θ) :
    localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 /
        (2 * (1 - 1 / (1 + θ))) ≤
      ⟪gradient f (x - (1 / (1 + θ)) • newtonDir f x), newtonDir f x⟫_ℝ := by
  let α : ℝ := 1 / (1 + θ)
  let g : ℝ := localDualNorm f x (gradient f x)
  have h1θ : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos one_pos h1θ
  have hg_nonneg : 0 ≤ g := localDualNorm_nonneg f x (gradient f x)
  have h1α_eq : 1 - α = α * θ := by dsimp [α]; field_simp [h1θ.ne']; ring
  have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; positivity
  refine hf.hasPosDefHessian.localDualNorm_sq_le_two_mul_inner_of_le x _ h1α_pos ?_
  rw [← hf.hasPosDefHessian.grad_dampedNewton_sub_hessian x α]
  have hrem := hf.localDualNorm_grad_sub_hessian_le x (x - α • newtonDir f x)
  rw [localNorm_dampedNewton_sub hf.hasPosDefHessian x hα_pos.le] at hrem
  have hrpow : (α * g) ^ (1 + ν) = α ^ ν * g ^ ν * (α * g) := by
    rcases eq_or_lt_of_le hg_nonneg with hg0 | hg_pos
    · have h1ν : (1 + ν : ℝ) ≠ 0 := by linarith [hf.nu_nonneg]
      rw [← hg0, mul_zero, Real.zero_rpow h1ν, mul_zero]
    · have hαg : 0 < α * g := mul_pos hα_pos hg_pos
      rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hαg ν 1, Real.rpow_one,
        Real.mul_rpow hα_pos.le hg_pos.le]
  calc localDualNorm f x (gradient f (x - α • newtonDir f x) - gradient f x -
          gradHessian f x ((x - α • newtonDir f x) - x))
      ≤ (L / (1 + ν)) * (α * g) ^ (1 + ν) := hrem
    _ = ((L / (1 + ν)) * α ^ ν * g ^ ν) * (α * g) := by rw [hrpow]; ring
    _ ≤ θ * (α * g) := mul_le_mul_of_nonneg_right hθ (mul_nonneg hα_pos.le hg_nonneg)
    _ = (1 - α) * g := by rw [h1α_eq]; ring

/-- Sharper triangle-inequality helper for third-order Hölder continuity: if the sum of the
third-derivative term and the second-order Taylor remainder is at most `(1 - α) * ‖∇f(x)‖_x^*`,
then `‖∇f(x_next)‖_x^{*2} / (2 * (1 - α)) ≤ ⟪∇f(x_next), newtonDir f x⟫_ℝ`. -/
theorem IsLocalThirdDerivHolder.inner_newtonDir_ge_two_of_sum_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα_nonneg : 0 ≤ α) (h1α_pos : 0 < 1 - α)
    (hsum :
      (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * localDualNorm f x (gradient f x)) ^ 2 +
        (L / ((1 + ν) * (2 + ν))) * (α * localDualNorm f x (gradient f x)) ^ (2 + ν) ≤
        (1 - α) * localDualNorm f x (gradient f x)) :
    localDualNorm f x (gradient f (x - α • newtonDir f x)) ^ 2 / (2 * (1 - α)) ≤
      ⟪gradient f (x - α • newtonDir f x), newtonDir f x⟫_ℝ := by
  let x_next := x - α • newtonDir f x
  let w := (1 / 2 : ℝ) • thirdDerivVec f x (x_next - x) (x_next - x)
  refine hf.hasPosDefHessian.localDualNorm_sq_le_two_mul_inner_of_le x (gradient f x_next)
    h1α_pos ?_
  rw [← hf.hasPosDefHessian.grad_dampedNewton_sub_hessian x α]
  have hsplit : gradient f x_next - gradient f x - gradHessian f x (x_next - x) =
      (gradient f x_next - gradient f x - gradHessian f x (x_next - x) - w) + w := by abel
  rw [hsplit]
  have htri := hf.hasPosDefHessian.localDualNorm_add_le x
    (gradient f x_next - gradient f x - gradHessian f x (x_next - x) - w) w
  have hrem := hf.localDualNorm_grad_sub_taylor2_le x x_next
  rw [localNorm_dampedNewton_sub hf.hasPosDefHessian x hα_nonneg] at hrem
  have htd := hf.localDualNorm_thirdDerivVec_damped_le x hα_nonneg
  have hw_le : localDualNorm f x w ≤
      (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * localDualNorm f x (gradient f x)) ^ 2 := by
    dsimp [w, x_next]
    rw [localDualNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  linarith

/-- Lemma 4: under `IsLocalThirdDerivHolder f ν L`, for `0 < θ`
and `α = 1 / (1 + θ)`, if `θ` satisfies `\label{eq:alunkminthree}`, then
`‖∇f(x_next)‖_x^{*2} / (4 * (1 - α)) ≤ ⟪∇f(x_next), newtonDir f x⟫_ℝ` (and in fact with `2` in
place of `4` via `inner_newtonDir_ge_two_of_sum_le`). -/
theorem IsLocalThirdDerivHolder.inner_newtonDir_ge_four
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ :
      (1 / (1 + θ)) * localDualNorm f x (gradient f x) *
        max (6 * (L / (1 + ν)) ^ (1 / (1 + ν)))
          ((Real.sqrt 3 * L / ((1 + ν) * (2 + ν))) *
            ((1 / (1 + θ)) * localDualNorm f x (gradient f x)) ^ ν) ≤ θ) :
    localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 /
        (4 * (1 - 1 / (1 + θ))) ≤
      ⟪gradient f (x - (1 / (1 + θ)) • newtonDir f x), newtonDir f x⟫_ℝ := by
  let α : ℝ := 1 / (1 + θ)
  let g : ℝ := localDualNorm f x (gradient f x)
  have h1θ : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos one_pos h1θ
  have hg_nonneg : 0 ≤ g := localDualNorm_nonneg f x (gradient f x)
  have h1α_eq : 1 - α = α * θ := by dsimp [α]; field_simp [h1θ.ne']; ring
  have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; positivity
  have hαg_nonneg : 0 ≤ α * g := mul_nonneg hα_pos.le hg_nonneg
  have hb1 : (α * g) * (6 * (L / (1 + ν)) ^ (1 / (1 + ν))) ≤ θ :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hαg_nonneg).trans hθ
  have hb2 : (α * g) * ((Real.sqrt 3 * L / ((1 + ν) * (2 + ν))) * (α * g) ^ ν) ≤ θ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hαg_nonneg).trans hθ
  have hc_le : (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) ^ 2 ≤ (1 / 6 : ℝ) * ((1 - α) * g) := by
    have hmul := mul_le_mul_of_nonneg_right hb1 hαg_nonneg
    rw [h1α_eq]
    linarith
  have hrpow2 : (α * g) ^ (2 + ν) = (α * g) * (α * g) ^ ν * (α * g) := by
    rcases eq_or_lt_of_le hαg_nonneg with h0 | hpos
    · have h2ν : (2 + ν : ℝ) ≠ 0 := by linarith [hf.nu_nonneg]
      rw [← h0, Real.zero_rpow h2ν, zero_mul, zero_mul]
    · rw [show (2 + ν : ℝ) = (1 + ν) + 1 by ring, Real.rpow_add hpos (1 + ν) 1,
        Real.rpow_add hpos 1 ν, Real.rpow_one]
  have hsqrt3_gt : (6 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr_le :
      (L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν) ≤ (5 / 6 : ℝ) * ((1 - α) * g) := by
    have hmul := mul_le_mul_of_nonneg_right hb2 hαg_nonneg
    have h1 : Real.sqrt 3 * ((L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν)) ≤ (1 - α) * g := by
      calc Real.sqrt 3 * ((L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν))
          = (α * g) * ((Real.sqrt 3 * L / ((1 + ν) * (2 + ν))) * (α * g) ^ ν) * (α * g) := by
            rw [hrpow2]; ring
        _ ≤ θ * (α * g) := hmul
        _ = (1 - α) * g := by rw [h1α_eq]; ring
    have h2 : (6 / 5 : ℝ) * ((L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν)) ≤ (1 - α) * g := by
      have hnn : 0 ≤ (L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν) :=
        mul_nonneg (div_nonneg hf.nonneg
          (mul_nonneg (by linarith [hf.nu_nonneg]) (by linarith [hf.nu_nonneg])))
          (Real.rpow_nonneg hαg_nonneg _)
      exact (mul_le_mul_of_nonneg_right hsqrt3_gt hnn).trans h1
    linarith
  have hsum_le :
      (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * localDualNorm f x (gradient f x)) ^ 2 +
        (L / ((1 + ν) * (2 + ν))) * (α * localDualNorm f x (gradient f x)) ^ (2 + ν) ≤
        (1 - α) * localDualNorm f x (gradient f x) := by
    dsimp only [g] at hc_le hr_le
    linarith
  have htwo := hf.inner_newtonDir_ge_two_of_sum_le x hα_pos.le h1α_pos hsum_le
  refine le_trans ?_ htwo
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

end HolderOneStep

/-! ### Corollary 3 (`p = 2, 3` stepsize specializations and sharpness witness) -/

section CorollaryThree

variable {d : ℕ}

/-- Repaired first display of Corollary 3 (`\label{col:holder_three}`, line 1652): under
`IsLocalHessianHolder f ν L` with `0 < L` and `0 < ‖∇f(x)‖_x^*`, setting
`θ = (L / (1 + ν)) ^ (1 / (1 + ν)) * ‖∇f(x)‖_x^{*(ν / (1 + ν))}` yields one-step decrease with the
factor `1 / 2`. -/
theorem IsLocalHessianHolder.dampedNewton_decrease_ge_doikov
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (hL : 0 < L) {x : EuclideanSpace ℝ (Fin d)} (hg : 0 < localDualNorm f x (gradient f x)) :
    let θ := (L / (1 + ν)) ^ (1 / (1 + ν)) * localDualNorm f x (gradient f x) ^ (ν / (1 + ν))
    let x_next := x - (1 / (1 + θ)) • newtonDir f x
    (1 / 2 : ℝ) * ((1 + ν) / L) ^ (1 / (1 + ν)) *
        (localDualNorm f x (gradient f x_next) ^ 2 /
          localDualNorm f x (gradient f x) ^ (ν / (1 + ν))) ≤
      localDualNorm f x (gradient f x_next) ^ 2 / (2 * θ) ∧
      localDualNorm f x (gradient f x_next) ^ 2 / (2 * θ) ≤ f x - f x_next := by
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have hA : 0 < L / (1 + ν) := div_pos hL h1ν
  let θ := (L / (1 + ν)) ^ (1 / (1 + ν)) * localDualNorm f x (gradient f x) ^ (ν / (1 + ν))
  have hθ_pos : 0 < θ :=
    mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hg _)
  have hθ_cond :
      (L / (1 + ν)) * (1 / (1 + θ)) ^ ν * localDualNorm f x (gradient f x) ^ ν ≤ θ := by
    rcases eq_or_lt_of_le hf.nu_nonneg with hν0 | hν_pos
    · subst hν0
      simp [θ]
    · have h := localDualNorm_theta_ge_mul_stepsize_rpow (f := f) (x := x) hA hν_pos
        (le_rfl : θ ≤ θ)
      rwa [Real.mul_rpow (by positivity) hg.le, ← mul_assoc] at h
  have hinner := hf.inner_newtonDir_ge x hθ_pos hθ_cond
  have hdec := hf.hasPosDefHessian.dampedNewton_decrease_ge_div_two_theta x hθ_pos one_pos
    (by simpa only [mul_one] using hinner)
  dsimp only
  refine ⟨?_, by simpa only [mul_one] using hdec⟩
  refine le_of_eq ?_
  have hinv : ((1 + ν) / L) ^ (1 / (1 + ν)) = ((L / (1 + ν)) ^ (1 / (1 + ν)))⁻¹ := by
    rw [← inv_div, Real.inv_rpow hA.le]
  rw [hinv]
  field_simp [(Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hg _).ne']

/-- Genuine-carrier counterexample to the omitted factor `1 / 2` in the first display of
`\label{col:holder_three}` (`UN.tex`, line 1652, `arXiv:2405.18926v2`): on
`EuclideanSpace ℝ (Fin 1)`, `f(t) = (3 / 4) t^2 + 6 π t - (1 / 2) cos t` satisfies
`IsLocalHessianHolder f 0 1`, and at `x = 0` (`θ = 1`, `α = 1 / 2`, `x_next = -(3 π / 2) e₀`),
`f x - f x_next < (1 / θ) * ‖∇f(x_next)‖_x^{*2}`. -/
theorem exists_counterexample_corollary_three_missing_half :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      IsLocalHessianHolder f 0 1 ∧
      0 < localDualNorm f x (gradient f x) ∧
      let θ := (1 / (1 + (0 : ℝ))) ^ (1 / (1 + (0 : ℝ))) *
        localDualNorm f x (gradient f x) ^ ((0 : ℝ) / (1 + 0))
      let x_next := x - (1 / (1 + θ)) • newtonDir f x
      f x - f x_next < (1 / θ) * localDualNorm f x (gradient f x_next) ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ∀ z : EuclideanSpace ℝ (Fin 1), z = ⟪e₀, z⟫_ℝ • e₀ := by
    intro z
    ext i
    fin_cases i
    simp [e₀, EuclideanSpace.inner_single_left]
  let φ : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * t ^ 2 + (6 * Real.pi) * t - (1 / 2 : ℝ) * Real.cos t
  let φ' : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * t + 6 * Real.pi + (1 / 2 : ℝ) * Real.sin t
  let φ'' : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos t
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (proj z)
  have hφ_d1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (3 / 4 : ℝ) * s ^ 2) ((3 / 2 : ℝ) * t) t := by
      refine ((hasDerivAt_pow 2 t).const_mul (3 / 4 : ℝ)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (6 * Real.pi) * s) (6 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (6 * Real.pi)
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos s) (-(1 / 2 : ℝ) * Real.sin t) t := by
      refine ((Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    exact ((h1.add h2).sub h3).congr_deriv (by dsimp [φ']; ring)
  have hφ_d2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s + 6 * Real.pi) (3 / 2 : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).add_const (6 * Real.pi)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin s) ((1 / 2 : ℝ) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)
    exact h1.add h2
  have hφ''_ge : ∀ t : ℝ, 1 ≤ φ'' t := fun t ↦ by
    dsimp [φ'']; linarith [Real.neg_one_le_cos t]
  have hφ''_le : ∀ t : ℝ, φ'' t ≤ 2 := fun t ↦ by
    dsimp [φ'']; linarith [Real.cos_le_one t]
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient f z = φ' (proj z) • e₀ := by
    intro z
    have hfd : HasFDerivAt f ((φ' (proj z)) • proj) z :=
      (hφ_d1 (proj z)).comp_hasFDerivAt z proj.hasFDerivAt
    have hga : HasGradientAt f (φ' (proj z) • e₀) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      ext v
      simp [proj]
    exact hga.gradient
  have hf_hess : ∀ z h : EuclideanSpace ℝ (Fin 1),
      gradHessian f z h = (φ'' (proj z) * proj h) • e₀ := by
    intro z h
    have hgd : HasFDerivAt (gradient f) (((φ'' (proj z)) • proj).smulRight e₀) z := by
      have h1 : HasFDerivAt (fun w ↦ φ' (proj w)) ((φ'' (proj z)) • proj) z :=
        (hφ_d2 (proj z)).comp_hasFDerivAt z proj.hasFDerivAt
      have hge : gradient f = fun w ↦ φ' (proj w) • e₀ := funext hf_grad
      rw [hge]
      exact h1.smul_const e₀
    have hd_grad : DifferentiableAt ℝ (gradient f) z := hgd.differentiableAt
    have huniq := (hasFDerivAt_gradHessian hd_grad).unique hgd
    simpa using congr_arg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] _ ↦ L h) huniq
  have hcd : ContDiff ℝ 2 f := by
    have hφ_cd : ContDiff ℝ 2 φ :=
      ((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).sub
        (contDiff_const.mul Real.contDiff_cos)
    exact hφ_cd.comp proj.contDiff
  have hpos : ∀ z : EuclideanSpace ℝ (Fin 1), IsPosDefCLM (gradHessian f z) := by
    intro z
    refine isPosDefCLM_iff.mpr ⟨isSymmetric_gradHessian hcd.contDiffAt le_rfl, fun v hv ↦ ?_⟩
    rw [hf_hess z v, inner_smul_left, conj_trivial, mul_assoc]
    have hproj_ne : proj v ≠ 0 := by
      intro h0
      apply hv
      change ⟪e₀, v⟫_ℝ = 0 at h0
      rw [he₀_inner v, h0, zero_smul]
    have hsq : 0 < proj v * ⟪e₀, v⟫_ℝ := by
      change 0 < ⟪e₀, v⟫_ℝ * ⟪e₀, v⟫_ℝ
      exact mul_self_pos.mpr hproj_ne
    exact mul_pos (lt_of_lt_of_le one_pos (hφ''_ge (proj z))) hsq
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have hφ_strict : StrictConvexOn ℝ Set.univ φ := by
      refine strictConvexOn_univ_of_deriv2_pos
        (Differentiable.continuous fun t ↦ (hφ_d1 t).differentiableAt) fun t ↦ ?_
      have hd1 : deriv φ = φ' := funext fun s ↦ (hφ_d1 s).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, hd1, (hφ_d2 t).deriv]
      linarith [hφ''_ge t]
    exact hφ_strict.convexOn.comp_linearMap proj.toLinearMap
  have hf_pd : HasPosDefHessian f := hasPosDefHessian_iff.mpr ⟨hcd, hf_conv, hpos⟩
  have hnorm_eq : ∀ z v : EuclideanSpace ℝ (Fin 1),
      localNorm f z v = Real.sqrt (φ'' (proj z)) * |proj v| := by
    intro z v
    have hsq : localNorm f z v ^ 2 = (Real.sqrt (φ'' (proj z)) * |proj v|) ^ 2 := by
      rw [hf_pd.localNorm_sq z v, hf_hess z v, inner_smul_left, conj_trivial, mul_pow,
        Real.sq_sqrt (by linarith [hφ''_ge (proj z)]), sq_abs]
      change φ'' (proj z) * proj v * proj v = φ'' (proj z) * proj v ^ 2
      ring
    rw [← Real.sqrt_sq (localNorm_nonneg f z v),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), hsq]
  have hinv_e₀ : ∀ z : EuclideanSpace ℝ (Fin 1),
      invCLM (gradHessian f z) e₀ = (φ'' (proj z))⁻¹ • e₀ := by
    intro z
    have h1 : gradHessian f z ((φ'' (proj z))⁻¹ • e₀) = e₀ := by
      rw [hf_hess, map_smul, smul_eq_mul]
      have hpe : proj e₀ = 1 := by simp [proj, he₀_norm]
      rw [hpe, mul_one, mul_inv_cancel₀ (by linarith [hφ''_ge (proj z)]), one_smul]
    exact (hpos z).injective (by rw [(hpos z).apply_invCLM, h1])
  have hdual_smul_e₀ : ∀ (z : EuclideanSpace ℝ (Fin 1)) (c : ℝ),
      localDualNorm f z (c • e₀) = |c| / Real.sqrt (φ'' (proj z)) := by
    intro z c
    have hpos_z : 0 < φ'' (proj z) := lt_of_lt_of_le one_pos (hφ''_ge (proj z))
    have hsq : localDualNorm f z (c • e₀) ^ 2 = (|c| / Real.sqrt (φ'' (proj z))) ^ 2 := by
      rw [hf_pd.localDualNorm_sq, map_smul, hinv_e₀, smul_smul, inner_smul_left,
        inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one,
        div_pow, sq_abs, Real.sq_sqrt hpos_z.le]
      ring
    rw [← Real.sqrt_sq (localDualNorm_nonneg _ _ _),
      ← Real.sqrt_sq (div_nonneg (abs_nonneg c) (Real.sqrt_nonneg _)), hsq]
  have hholder : IsLocalHessianHolder f 0 1 := by
    refine isLocalHessianHolder_iff.mpr
      ⟨hf_pd, ⟨le_rfl, zero_le_one⟩, zero_le_one, fun x y h ↦ ?_⟩
    rw [Real.rpow_zero, one_mul, one_mul, hf_hess x h, hf_hess y h, ← sub_smul,
      hdual_smul_e₀, hnorm_eq]
    have habs : |φ'' (proj x) * proj h - φ'' (proj y) * proj h| ≤ 1 * |proj h| := by
      rw [← sub_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [hφ''_ge (proj x), hφ''_le (proj y)],
        by linarith [hφ''_le (proj x), hφ''_ge (proj y)]⟩
    have hsqrt_ge : 1 ≤ Real.sqrt (φ'' (proj x)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hφ''_ge (proj x))
    calc |φ'' (proj x) * proj h - φ'' (proj y) * proj h| / Real.sqrt (φ'' (proj x))
        ≤ |φ'' (proj x) * proj h - φ'' (proj y) * proj h| :=
          div_le_self (abs_nonneg _) hsqrt_ge
      _ ≤ 1 * |proj h| := habs
      _ ≤ Real.sqrt (φ'' (proj x)) * |proj h| :=
          mul_le_mul_of_nonneg_right hsqrt_ge (abs_nonneg _)
  refine ⟨f, 0, hholder, ?_, ?_⟩
  · rw [hf_grad 0, hdual_smul_e₀, map_zero]
    have hφ'0 : φ' 0 = 6 * Real.pi := by simp [φ']
    have hφ''0 : φ'' 0 = 2 := by norm_num [φ'']
    rw [hφ'0, hφ''0, abs_of_pos (by positivity)]
    positivity
  · dsimp only
    have hθ_eq : (1 / (1 + (0 : ℝ))) ^ (1 / (1 + (0 : ℝ))) *
        localDualNorm f 0 (gradient f 0) ^ ((0 : ℝ) / (1 + 0)) = 1 := by norm_num
    rw [hθ_eq]
    have hφ'0 : φ' 0 = 6 * Real.pi := by simp [φ']
    have hφ''0 : φ'' 0 = 2 := by norm_num [φ'']
    have hnd0 : newtonDir f 0 = (3 * Real.pi) • e₀ := by
      rw [newtonDir_def, hf_grad 0, map_zero, hφ'0, map_smul, hinv_e₀, map_zero, hφ''0, smul_smul]
      congr 1; ring
    have hx_next : (0 : EuclideanSpace ℝ (Fin 1)) - (1 / (1 + (1 : ℝ))) • newtonDir f 0 =
        (-(3 * Real.pi / 2)) • e₀ := by
      rw [hnd0, zero_sub, smul_smul, ← neg_smul]
      congr 1; ring
    rw [hx_next]
    have hproj_next : proj ((-(3 * Real.pi / 2)) • e₀) = -(3 * Real.pi / 2) := by
      simp [proj, inner_smul_right, he₀_norm]
    have hcos : Real.cos (-(3 * Real.pi / 2)) = 0 := by
      rw [Real.cos_neg, show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
    have hsin : Real.sin (-(3 * Real.pi / 2)) = 1 := by
      rw [Real.sin_neg, show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.cos_pi, neg_neg]
    have hf0 : f 0 = -(1 / 2 : ℝ) := by simp [f, φ]
    have hf_next : f ((-(3 * Real.pi / 2)) • e₀) = -(117 / 16 : ℝ) * Real.pi ^ 2 := by
      dsimp [f, φ]
      rw [hproj_next, hcos]
      ring
    have hg_next : localDualNorm f 0 (gradient f ((-(3 * Real.pi / 2)) • e₀)) ^ 2 =
        ((15 / 4 : ℝ) * Real.pi + 1 / 2) ^ 2 / 2 := by
      rw [hf_grad, hproj_next, hdual_smul_e₀, map_zero, hφ''0, div_pow, sq_abs,
        Real.sq_sqrt (by norm_num)]
      congr 2
      dsimp [φ']
      rw [hsin]
      ring
    rw [hf0, hf_next, hg_next, div_one, one_mul]
    nlinarith [Real.pi_pos, Real.pi_lt_d2]

/-- Second display of Corollary 3 (`\label{col:holder_three}`,
lines 1658–1666): under `IsLocalThirdDerivHolder f ν L` with `0 < L` and `0 < ‖∇f(x)‖_x^*`, any
`θ` satisfying `\label{eq:alunkthreetight}` guarantees one-step decrease with `1 / (2 * θ)`. -/
theorem IsLocalThirdDerivHolder.dampedNewton_decrease_ge_tight
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (hL : 0 < L) {x : EuclideanSpace ℝ (Fin d)} (hg : 0 < localDualNorm f x (gradient f x))
    {θ : ℝ}
    (hθ :
      localDualNorm f x (gradient f x) ^ (1 / 2 : ℝ) *
        max ((6 ^ (1 + ν) * L / (1 + ν)) ^ (1 / (2 * (1 + ν))))
          ((Real.sqrt 3 * L / ((1 + ν) * (2 + ν))) ^ (1 / (2 + ν)) *
            localDualNorm f x (gradient f x) ^ (ν / (2 * (2 + ν)))) ≤ θ) :
    let x_next := x - (1 / (1 + θ)) • newtonDir f x
    localDualNorm f x (gradient f x_next) ^ 2 / (2 * θ) ≤ f x - f x_next := by
  let g := localDualNorm f x (gradient f x)
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf.nu_nonneg]
  have hA1 : 0 < 6 * (L / (1 + ν)) ^ (1 / (1 + ν)) := by positivity
  have hA2 : 0 < Real.sqrt 3 * L / ((1 + ν) * (2 + ν)) := by positivity
  have hθ_b1 : (6 * (L / (1 + ν)) ^ (1 / (1 + ν))) ^ (1 / (1 + (1 : ℝ))) *
      g ^ ((1 : ℝ) / (1 + 1)) ≤ θ := by
    have heq : (6 * (L / (1 + ν)) ^ (1 / (1 + ν))) ^ (1 / (1 + (1 : ℝ))) =
        (6 ^ (1 + ν) * L / (1 + ν)) ^ (1 / (2 * (1 + ν))) := by
      have h6 : (6 : ℝ) = (6 ^ (1 + ν)) ^ (1 / (1 + ν)) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel h1ν.ne', Real.rpow_one]
      conv_lhs => rw [h6, ← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul
        (by positivity)]
      congr 1
      · ring
      · field_simp [h1ν.ne']; ring
    rw [heq, show ((1 : ℝ) / (1 + 1)) = 1 / 2 by norm_num, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hθ
  have hθ_pos : 0 < θ :=
    (mul_pos (Real.rpow_pos_of_pos hA1 _) (Real.rpow_pos_of_pos hg _)).trans_le hθ_b1
  have hθ_b2 : (Real.sqrt 3 * L / ((1 + ν) * (2 + ν))) ^ (1 / (1 + (1 + ν))) *
      g ^ ((1 + ν) / (1 + (1 + ν))) ≤ θ := by
    have hg_exp : g ^ ((1 + ν) / (1 + (1 + ν))) =
        g ^ (1 / 2 : ℝ) * g ^ (ν / (2 * (2 + ν))) := by
      rw [← Real.rpow_add hg]
      congr 1
      field_simp [h2ν.ne']; ring
    rw [hg_exp, show (1 : ℝ) + (1 + ν) = 2 + ν by ring]
    have hcomm : (Real.sqrt 3 * L / ((1 + ν) * (2 + ν))) ^ (1 / (2 + ν)) *
        (g ^ (1 / 2 : ℝ) * g ^ (ν / (2 * (2 + ν)))) =
        g ^ (1 / 2 : ℝ) * ((Real.sqrt 3 * L / ((1 + ν) * (2 + ν))) ^ (1 / (2 + ν)) *
          g ^ (ν / (2 * (2 + ν)))) := by ring
    rw [hcomm]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hθ
  have hs1 := localDualNorm_theta_ge_mul_stepsize_rpow (f := f) (x := x) hA1 one_pos hθ_b1
  rw [Real.rpow_one] at hs1
  have hs2 := localDualNorm_theta_ge_mul_stepsize_rpow (f := f) (x := x) hA2 h1ν hθ_b2
  let α : ℝ := 1 / (1 + θ)
  have h1θ : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos one_pos h1θ
  have h1α_eq : 1 - α = α * θ := by dsimp [α]; field_simp [h1θ.ne']; ring
  have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; positivity
  have hc_le : (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) ^ 2 ≤ (1 / 6 : ℝ) * ((1 - α) * g) := by
    have hmul := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hα_pos.le hg.le)
    rw [h1α_eq]
    linarith
  have hrpow2 : (α * g) ^ (2 + ν) = (α * g) ^ (1 + ν) * (α * g) := by
    rw [show (2 + ν : ℝ) = (1 + ν) + 1 by ring, Real.rpow_add (mul_pos hα_pos hg) (1 + ν) 1,
      Real.rpow_one]
  have hsqrt3_gt : (6 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr_le :
      (L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν) ≤ (5 / 6 : ℝ) * ((1 - α) * g) := by
    have hmul := mul_le_mul_of_nonneg_right hs2 (mul_nonneg hα_pos.le hg.le)
    have h1 : Real.sqrt 3 * ((L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν)) ≤ (1 - α) * g := by
      rw [hrpow2, h1α_eq]
      dsimp only [α, g] at hmul ⊢
      have hassoc :
          Real.sqrt 3 *
              (L / ((1 + ν) * (2 + ν)) *
                ((1 / (1 + θ) * localDualNorm f x (gradient f x)) ^ (1 + ν) *
                  (1 / (1 + θ) * localDualNorm f x (gradient f x)))) =
            Real.sqrt 3 * L / ((1 + ν) * (2 + ν)) *
              (1 / (1 + θ) * localDualNorm f x (gradient f x)) ^ (1 + ν) *
              (1 / (1 + θ) * localDualNorm f x (gradient f x)) := by ring
      rw [hassoc]
      linarith
    have hnn : 0 ≤ (L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν) := by positivity
    have h2 := (mul_le_mul_of_nonneg_right hsqrt3_gt hnn).trans h1
    linarith
  have hinner := hf.inner_newtonDir_ge_two_of_sum_le x hα_pos.le h1α_pos (by linarith)
  simpa only [mul_one] using
    hf.hasPosDefHessian.dampedNewton_decrease_ge_div_two_theta x hθ_pos one_pos
      (by simpa only [mul_one] using hinner)

/-- Third display of Corollary 3 (`\label{col:holder_three}`,
lines 1668–1673): under `IsLocalThirdDerivHolder f ν L` with `0 < L` and `0 < ‖∇f(x)‖_x^*`,
setting `θ = (6 ^ (1 + ν) * L / (1 + ν)) ^ (1 / (2 + ν)) * ‖∇f(x)‖_x^{*((1 + ν) / (2 + ν))}`
yields `\label{eq:pthreedoikov}` verbatim. -/
theorem IsLocalThirdDerivHolder.dampedNewton_decrease_ge_doikov
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (hL : 0 < L) {x : EuclideanSpace ℝ (Fin d)} (hg : 0 < localDualNorm f x (gradient f x)) :
    let θ := (6 ^ (1 + ν) * L / (1 + ν)) ^ (1 / (2 + ν)) *
      localDualNorm f x (gradient f x) ^ ((1 + ν) / (2 + ν))
    let x_next := x - (1 / (1 + θ)) • newtonDir f x
    (1 / 2 : ℝ) * ((1 + ν) / (6 ^ (1 + ν) * L)) ^ (1 / (2 + ν)) *
        (localDualNorm f x (gradient f x_next) ^ 2 /
          localDualNorm f x (gradient f x) ^ ((1 + ν) / (2 + ν))) ≤
      localDualNorm f x (gradient f x_next) ^ 2 / (2 * θ) ∧
      localDualNorm f x (gradient f x_next) ^ 2 / (2 * θ) ≤ f x - f x_next := by
  let g := localDualNorm f x (gradient f x)
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf.nu_nonneg]
  let A := 6 ^ (1 + ν) * L / (1 + ν)
  have hA : 0 < A := by dsimp [A]; positivity
  let θ := A ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  let α : ℝ := 1 / (1 + θ)
  have h1θ : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos one_pos h1θ
  have h1α_eq : 1 - α = α * θ := by dsimp [α]; field_simp [h1θ.ne']; ring
  have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; positivity
  have hθ_rpow_le : θ ^ (1 / (1 + ν)) ≤ 1 + θ := by
    have hw1 : 0 ≤ 1 / (1 + ν) := by positivity
    have hw2 : 0 ≤ ν / (1 + ν) := div_nonneg hf.nu_nonneg h1ν.le
    have hw_sum : 1 / (1 + ν) + ν / (1 + ν) = 1 := by field_simp [h1ν.ne']
    have hag := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hθ_pos.le zero_le_one hw_sum
    rw [Real.one_rpow, mul_one] at hag
    have hle1 : 1 / (1 + ν) * θ ≤ θ :=
      mul_le_of_le_one_left hθ_pos.le ((div_le_one h1ν).mpr (by linarith [hf.nu_nonneg]))
    have hle2 : ν / (1 + ν) * 1 ≤ 1 := by
      rw [mul_one]; exact (div_le_one h1ν).mpr (by linarith)
    linarith
  have hα_le_rpow : α ≤ θ ^ (-(1 / (1 + ν))) := by
    rw [Real.rpow_neg hθ_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hθ_pos _) hθ_rpow_le
  have hθ_pow : A * g ^ (1 + ν) = θ ^ (2 + ν) := by
    dsimp [θ]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le,
      ← Real.rpow_mul hg.le, one_div_mul_cancel h2ν.ne', div_mul_cancel₀ _ h2ν.ne', Real.rpow_one]
  have hc_le : (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) ^ 2 ≤ (1 / 6 : ℝ) * ((1 - α) * g) := by
    have h6 : 6 * (L / (1 + ν)) ^ (1 / (1 + ν)) * g = θ ^ ((2 + ν) / (1 + ν)) := by
      have h6_eq : (6 : ℝ) = (6 ^ (1 + ν)) ^ (1 / (1 + ν)) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel h1ν.ne', Real.rpow_one]
      have hg_eq : g = (g ^ (1 + ν)) ^ (1 / (1 + ν)) := by
        rw [← Real.rpow_mul hg.le, mul_one_div_cancel h1ν.ne', Real.rpow_one]
      calc 6 * (L / (1 + ν)) ^ (1 / (1 + ν)) * g
          = ((6 ^ (1 + ν)) ^ (1 / (1 + ν)) * (L / (1 + ν)) ^ (1 / (1 + ν))) *
              (g ^ (1 + ν)) ^ (1 / (1 + ν)) := by rw [← h6_eq, ← hg_eq]
        _ = (A * g ^ (1 + ν)) ^ (1 / (1 + ν)) := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; dsimp [A]; ring
        _ = θ ^ ((2 + ν) / (1 + ν)) := by
            rw [hθ_pow, ← Real.rpow_mul hθ_pos.le, mul_one_div]
    have hprod : 6 * (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) ≤ θ := by
      calc 6 * (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * g)
          = (6 * (L / (1 + ν)) ^ (1 / (1 + ν)) * g) * α := by ring
        _ ≤ θ ^ ((2 + ν) / (1 + ν)) * θ ^ (-(1 / (1 + ν))) := by
            rw [h6]; exact mul_le_mul_of_nonneg_left hα_le_rpow (by positivity)
        _ = θ ^ ((2 + ν) / (1 + ν) + -(1 / (1 + ν))) := (Real.rpow_add hθ_pos _ _).symm
        _ = θ := by
            have he : (2 + ν) / (1 + ν) + -(1 / (1 + ν)) = 1 := by field_simp [h1ν.ne']; ring
            rw [he, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_right hprod (mul_nonneg hα_pos.le hg.le)
    rw [h1α_eq]
    linarith
  have hs2 : A * (α * g) ^ (1 + ν) ≤ θ := by
    have hcond : A ^ (1 / (1 + (1 + ν))) * g ^ ((1 + ν) / (1 + (1 + ν))) ≤ θ := by
      rw [show (1 : ℝ) + (1 + ν) = 2 + ν by ring]
    exact localDualNorm_theta_ge_mul_stepsize_rpow (f := f) (x := x) hA h1ν hcond
  have hr_le :
      (L / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν) ≤ (1 / 12 : ℝ) * ((1 - α) * g) := by
    have h6_ge : (6 : ℝ) ≤ 6 ^ (1 + ν) := by
      calc (6 : ℝ) = 6 ^ (1 : ℝ) := (Real.rpow_one 6).symm
        _ ≤ 6 ^ (1 + ν) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hf.nu_nonneg])
    have h12 : 12 * (L / ((1 + ν) * (2 + ν))) ≤ A := by
      dsimp [A]
      have hden : 2 ≤ 2 + ν := by linarith [hf.nu_nonneg]
      have h1 : 12 * (L / ((1 + ν) * (2 + ν))) ≤ 6 * (L / (1 + ν)) := by
        rw [div_mul_eq_div_div]
        have hle := div_le_div_of_nonneg_left (div_nonneg hL.le h1ν.le) two_pos hden
        linarith
      have h2 : 6 * (L / (1 + ν)) ≤ 6 ^ (1 + ν) * L / (1 + ν) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h6_ge hL.le) h1ν.le
      exact h1.trans h2
    have hrpow2 : (α * g) ^ (2 + ν) = (α * g) ^ (1 + ν) * (α * g) := by
      rw [show (2 + ν : ℝ) = (1 + ν) + 1 by ring, Real.rpow_add (mul_pos hα_pos hg) (1 + ν) 1,
        Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h12 (by positivity)).trans hs2) (mul_nonneg hα_pos.le hg.le)
    rw [hrpow2, h1α_eq]
    linarith
  have hsum_le :
      (L / (1 + ν)) ^ (1 / (1 + ν)) * (α * localDualNorm f x (gradient f x)) ^ 2 +
        (L / ((1 + ν) * (2 + ν))) * (α * localDualNorm f x (gradient f x)) ^ (2 + ν) ≤
        (1 - α) * localDualNorm f x (gradient f x) := by
    dsimp only [g] at hc_le hr_le
    linarith [mul_pos h1α_pos hg]
  have hinner := hf.inner_newtonDir_ge_two_of_sum_le x hα_pos.le h1α_pos hsum_le
  have hdec := hf.hasPosDefHessian.dampedNewton_decrease_ge_div_two_theta x hθ_pos one_pos
    (by simpa only [mul_one] using hinner)
  dsimp only
  refine ⟨?_, by simpa only [mul_one] using hdec⟩
  refine le_of_eq ?_
  have hinv : ((1 + ν) / (6 ^ (1 + ν) * L)) ^ (1 / (2 + ν)) = (A ^ (1 / (2 + ν)))⁻¹ := by
    dsimp [A]
    rw [← inv_div, Real.inv_rpow (by positivity)]
  rw [hinv]
  dsimp only [A, g]
  field_simp [(Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hg _).ne']

end CorollaryThree

/-! ### Theorem 2 (`th:holder_un`) and Algorithm 1 (`alg:rn`) -/

section RootNewtonSchedule

variable {d : ℕ}

/-- Theorem 2: under `IsLocalHolderSmoothQ f q M_q`
(`q = p + ν ∈ [2, 4]`), for `0 < θ`, `α = 1 / (1 + θ)`, and `x_next = x - α • newtonDir f x`, if
`(9 * M_q) ^ (1 / (q - 1)) * ‖∇f(x)‖_x^{*((q - 2) / (q - 1))} ≤ θ`, then
`‖∇f(x_next)‖_x^{*2} / (2 * α * θ) ≤ ⟪∇f(x_next), newtonDir f x⟫_ℝ`. -/
theorem IsLocalHolderSmoothQ.inner_newtonDir_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (x : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ : (9 * M_q) ^ (1 / (q - 1)) *
      localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1)) ≤ θ) :
    localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 /
        (2 * (1 / (1 + θ)) * θ) ≤
      ⟪gradient f (x - (1 / (1 + θ)) • newtonDir f x), newtonDir f x⟫_ℝ := by
  let α : ℝ := 1 / (1 + θ)
  let g : ℝ := localDualNorm f x (gradient f x)
  have h1θ : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos one_pos h1θ
  have h1α_eq : 1 - α = α * θ := by dsimp [α]; field_simp [h1θ.ne']; ring
  have h2αθ : 2 * α * θ = 2 * (1 - α) := by rw [h1α_eq]; ring
  rw [h2αθ]
  obtain ⟨p, ν, hp, hpν, rfl⟩ := isLocalHolderSmoothQ_iff.mp hf
  rcases hp with rfl | rfl
  · have hf2 : IsLocalHessianHolder f ν M_q := (isLocalHolderSmooth_two f ν M_q).mp hpν
    have hq1 : ((2 : ℕ) : ℝ) + ν - 1 = 1 + ν := by push_cast; ring
    have hq2 : ((2 : ℕ) : ℝ) + ν - 2 = ν := by push_cast; ring
    rw [hq1, hq2] at hθ
    refine hf2.inner_newtonDir_ge x hθ_pos ?_
    have h1ν : 0 < 1 + ν := by linarith [hf2.nu_nonneg]
    rcases eq_or_lt_of_le hf2.nonneg with rfl | hM_pos
    · simp only [zero_div, zero_mul, hθ_pos.le]
    · rcases eq_or_lt_of_le hf2.nu_nonneg with hν0 | hν_pos
      · rw [← hν0] at hθ ⊢
        simp only [add_zero, div_one, Real.rpow_one, div_self one_ne_zero,
          Real.rpow_zero, mul_one] at hθ ⊢
        linarith
      · have hc_le : M_q / (1 + ν) ≤ 9 * M_q := by
          calc M_q / (1 + ν) ≤ M_q := div_le_self hM_pos.le (by linarith [hf2.nu_nonneg])
            _ ≤ 9 * M_q := by linarith
        have hθ' : (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g ^ (ν / (1 + ν)) ≤ θ :=
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hc_le (by positivity))
            (Real.rpow_nonneg (localDualNorm_nonneg _ _ _) _)).trans hθ
        have hs := localDualNorm_theta_ge_mul_stepsize_rpow (f := f) (x := x)
          (div_pos hM_pos h1ν) hν_pos hθ'
        rwa [Real.mul_rpow hα_pos.le (localDualNorm_nonneg _ _ _), ← mul_assoc] at hs
  · have hf3 : IsLocalThirdDerivHolder f ν M_q := (isLocalHolderSmooth_three f ν M_q).mp hpν
    have hq1 : ((3 : ℕ) : ℝ) + ν - 1 = 2 + ν := by push_cast; ring
    have hq2 : ((3 : ℕ) : ℝ) + ν - 2 = 1 + ν := by push_cast; ring
    rw [hq1, hq2] at hθ
    have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
    have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
    have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; positivity
    refine hf3.inner_newtonDir_ge_two_of_sum_le x hα_pos.le h1α_pos ?_
    rcases eq_or_lt_of_le hf3.nonneg with rfl | hM_pos
    · rw [zero_div, Real.zero_rpow (one_div_ne_zero h1ν.ne'), zero_mul, zero_div, zero_mul,
        add_zero]
      exact mul_nonneg h1α_pos.le (localDualNorm_nonneg _ _ _)
    · rcases eq_or_lt_of_le (localDualNorm_nonneg f x (gradient f x)) with hg0 | hg_pos
      · rw [← hg0, mul_zero, sq, zero_mul, mul_zero,
          Real.zero_rpow h2ν.ne', mul_zero, add_zero, mul_zero]
      · have hθ_rpow_le : θ ^ (1 / (1 + ν)) ≤ 1 + θ := by
          have hw1 : 0 ≤ 1 / (1 + ν) := by positivity
          have hw2 : 0 ≤ ν / (1 + ν) := div_nonneg hf3.nu_nonneg h1ν.le
          have hw_sum : 1 / (1 + ν) + ν / (1 + ν) = 1 := by field_simp [h1ν.ne']
          have hag := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hθ_pos.le zero_le_one hw_sum
          rw [Real.one_rpow, mul_one] at hag
          have hle1 : 1 / (1 + ν) * θ ≤ θ :=
            mul_le_of_le_one_left hθ_pos.le ((div_le_one h1ν).mpr (by linarith [hf3.nu_nonneg]))
          have hle2 : ν / (1 + ν) * 1 ≤ 1 := by
            rw [mul_one]; exact (div_le_one h1ν).mpr (by linarith)
          linarith
        have hα_le_rpow : α ≤ θ ^ (-(1 / (1 + ν))) := by
          rw [Real.rpow_neg hθ_pos.le, ← one_div]
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hθ_pos _) hθ_rpow_le
        have h3_le : 3 ^ (1 + ν) * (M_q / (1 + ν)) ≤ 9 * M_q := by
          have h3p : 3 ^ (1 + ν) ≤ (9 : ℝ) := by
            calc 3 ^ (1 + ν) ≤ (3 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hf3.nu_le_one])
              _ = 9 := by norm_num
          have hdiv : M_q / (1 + ν) ≤ M_q := div_le_self hM_pos.le (by linarith [hf3.nu_nonneg])
          have h := mul_le_mul h3p hdiv (div_nonneg hM_pos.le h1ν.le) (by norm_num)
          linarith
        have hpow_θ : 9 * M_q * g ^ (1 + ν) ≤ θ ^ (2 + ν) := by
          have hp := Real.rpow_le_rpow (by positivity) hθ h2ν.le
          rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul hg_pos.le, one_div_mul_cancel h2ν.ne', div_mul_cancel₀ _ h2ν.ne',
            Real.rpow_one] at hp
        have hc_le : (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) ^ 2 ≤
            (1 / 3 : ℝ) * ((1 - α) * g) := by
          have hbase : 3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g ≤ θ ^ ((2 + ν) / (1 + ν)) := by
            have h3_eq : (3 : ℝ) = (3 ^ (1 + ν)) ^ (1 / (1 + ν)) := by
              rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel h1ν.ne', Real.rpow_one]
            have hg_eq : g = (g ^ (1 + ν)) ^ (1 / (1 + ν)) := by
              rw [← Real.rpow_mul hg_pos.le, mul_one_div_cancel h1ν.ne', Real.rpow_one]
            have hlhs : 3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g =
                (3 ^ (1 + ν) * (M_q / (1 + ν)) * g ^ (1 + ν)) ^ (1 / (1 + ν)) := by
              conv_lhs => rw [h3_eq, hg_eq]
              rw [← Real.mul_rpow (by positivity) (by positivity),
                ← Real.mul_rpow (by positivity) (by positivity)]
            rw [hlhs, show (2 + ν) / (1 + ν) = (2 + ν) * (1 / (1 + ν)) by ring,
              Real.rpow_mul hθ_pos.le]
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            exact (mul_le_mul_of_nonneg_right h3_le (by positivity)).trans hpow_θ
          have hprod : 3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) ≤ θ := by
            calc 3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (α * g)
                = (3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g) * α := by ring
              _ ≤ θ ^ ((2 + ν) / (1 + ν)) * θ ^ (-(1 / (1 + ν))) :=
                  mul_le_mul hbase hα_le_rpow hα_pos.le (by positivity)
              _ = θ ^ ((2 + ν) / (1 + ν) + -(1 / (1 + ν))) := (Real.rpow_add hθ_pos _ _).symm
              _ = θ := by
                  have he : (2 + ν) / (1 + ν) + -(1 / (1 + ν)) = 1 := by
                    field_simp [h1ν.ne']; ring
                  rw [he, Real.rpow_one]
          have hmul := mul_le_mul_of_nonneg_right hprod (mul_nonneg hα_pos.le hg_pos.le)
          rw [h1α_eq]
          linarith
        have hs2 : 9 * M_q * (α * g) ^ (1 + ν) ≤ θ := by
          have hcond : (9 * M_q) ^ (1 / (1 + (1 + ν))) * g ^ ((1 + ν) / (1 + (1 + ν))) ≤ θ := by
            rwa [show (1 : ℝ) + (1 + ν) = 2 + ν by ring]
          exact localDualNorm_theta_ge_mul_stepsize_rpow (f := f) (x := x) (by positivity) h1ν
            hcond
        have hr_le : (M_q / ((1 + ν) * (2 + ν))) * (α * g) ^ (2 + ν) ≤
            (1 / 18 : ℝ) * ((1 - α) * g) := by
          have h18 : 18 * (M_q / ((1 + ν) * (2 + ν))) ≤ 9 * M_q := by
            have hden : 2 ≤ (1 + ν) * (2 + ν) := by nlinarith [hf3.nu_nonneg]
            have hle := div_le_div_of_nonneg_left hM_pos.le two_pos hden
            linarith
          have hrpow2 : (α * g) ^ (2 + ν) = (α * g) ^ (1 + ν) * (α * g) := by
            rw [show (2 + ν : ℝ) = (1 + ν) + 1 by ring,
              Real.rpow_add (mul_pos hα_pos hg_pos) (1 + ν) 1, Real.rpow_one]
          have hmul := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right h18 (by positivity)).trans hs2)
            (mul_nonneg hα_pos.le hg_pos.le)
          rw [hrpow2, h1α_eq]
          linarith
        have hY : 0 ≤ (1 - α) * g := mul_nonneg h1α_pos.le hg_pos.le
        dsimp only [α, g] at hc_le hr_le hY ⊢
        linarith

/-- Theorem 2: for `0 < M_q` and
`0 < ‖∇f(x)‖_x^*`, setting `θ = (9 * M_q) ^ (1 / (q - 1)) * ‖∇f(x)‖_x^{*((q - 2) / (q - 1))}`
guarantees `\label{eq:one_step_gen}`. -/
theorem IsLocalHolderSmoothQ.dampedNewton_decrease_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q) {x : EuclideanSpace ℝ (Fin d)} (hg : 0 < localDualNorm f x (gradient f x)) :
    let θ := (9 * M_q) ^ (1 / (q - 1)) * localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))
    let x_next := x - (1 / (1 + θ)) • newtonDir f x
    (1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1)) *
        (localDualNorm f x (gradient f x_next) ^ 2 /
          localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))) ≤
      f x - f x_next := by
  have hq1 : 0 < q - 1 := by linarith [hf.q_ge_two]
  let θ := (9 * M_q) ^ (1 / (q - 1)) * localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hinner := hf.inner_newtonDir_ge x hθ_pos (le_rfl : θ ≤ θ)
  have h1θ : 0 < 1 + θ := by linarith
  have h1α : 2 * (1 / (1 + θ)) * θ = 2 * (1 : ℝ) * (1 - 1 / (1 + θ)) := by
    field_simp [h1θ.ne']; ring
  rw [h1α] at hinner
  have hdec := hf.hasPosDefHessian.dampedNewton_decrease_ge_div_two_theta x hθ_pos one_pos hinner
  dsimp only
  refine le_trans (le_of_eq ?_) hdec
  have hinv : (1 / (9 * M_q)) ^ (1 / (q - 1)) = ((9 * M_q) ^ (1 / (q - 1)))⁻¹ := by
    rw [one_div, Real.inv_rpow (by positivity)]
  rw [hinv]
  dsimp only [θ]
  field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 9 * M_q) (1 / (q - 1))).ne',
    (Real.rpow_pos_of_pos hg _).ne']

/-- Regularization parameter `θ_k = (9 * M_q) ^ (1 / (q - 1)) * ‖∇f(x)‖_x^{*((q - 2) / (q - 1))}`
of Root Newton. -/
noncomputable def rnTheta (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (9 * M_q) ^ (1 / (q - 1)) * localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))

lemma rnTheta_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rnTheta f q M_q x =
      (9 * M_q) ^ (1 / (q - 1)) * localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1)) := by
  unfold rnTheta; rfl

/-- Nonnegativity of `rnTheta` when `0 ≤ M_q`. -/
theorem rnTheta_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) {M_q : ℝ} (hM : 0 ≤ M_q)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rnTheta f q M_q x := by
  rw [rnTheta_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (localDualNorm_nonneg _ _ _) _)

/-- Stepsize `α_k = 1 / (1 + rnTheta f q M_q x)` of Root Newton. -/
noncomputable def rnStepsize (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / (1 + rnTheta f q M_q x)

lemma rnStepsize_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rnStepsize f q M_q x = 1 / (1 + rnTheta f q M_q x) := by
  unfold rnStepsize; rfl

/-- Positivity `0 < rnStepsize f q M_q x` when `0 ≤ M_q`. -/
theorem rnStepsize_pos (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) {M_q : ℝ} (hM : 0 ≤ M_q)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < rnStepsize f q M_q x := by
  rw [rnStepsize_def]
  exact div_pos one_pos (by linarith [rnTheta_nonneg f q hM x])

/-- Upper bound `rnStepsize f q M_q x ≤ 1` when `0 ≤ M_q`. -/
theorem rnStepsize_le_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ) {M_q : ℝ} (hM : 0 ≤ M_q)
    (x : EuclideanSpace ℝ (Fin d)) : rnStepsize f q M_q x ≤ 1 := by
  rw [rnStepsize_def]
  exact (div_le_one (by linarith [rnTheta_nonneg f q hM x])).mpr
    (by linarith [rnTheta_nonneg f q hM x])

/-- Single step `x - rnStepsize f q M_q x • newtonDir f x` of Root Newton. -/
noncomputable def rnStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - rnStepsize f q M_q x • newtonDir f x

lemma rnStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rnStep f q M_q x = x - rnStepsize f q M_q x • newtonDir f x := by
  unfold rnStep; rfl

/-- Iterate sequence generated by Root Newton starting from `x₀`. -/
noncomputable def rnSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => rnStep f q M_q (rnSeq f q M_q x₀ k)

@[simp]
lemma rnSeq_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : rnSeq f q M_q x₀ 0 = x₀ := by
  unfold rnSeq; rfl

@[simp]
lemma rnSeq_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (q M_q : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    rnSeq f q M_q x₀ (k + 1) = rnStep f q M_q (rnSeq f q M_q x₀ k) := by
  conv_lhs => unfold rnSeq

/-- One-step objective decrease for `rnStep` at every `x` (including stationary points
`∇f(x) = 0`) when `0 < M_q`. -/
theorem IsLocalHolderSmoothQ.rnStep_decrease_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1)) *
        (localDualNorm f x (gradient f (rnStep f q M_q x)) ^ 2 /
          localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))) ≤
      f x - f (rnStep f q M_q x) := by
  rcases eq_or_lt_of_le (localDualNorm_nonneg f x (gradient f x)) with hg0 | hg_pos
  · have hgrad0 : gradient f x = 0 :=
      (hf.hasPosDefHessian.localDualNorm_eq_zero_iff x).mp hg0.symm
    have hstep : rnStep f q M_q x = x := by
      rw [rnStep_def, newtonDir_def, hgrad0, map_zero, smul_zero, sub_zero]
    rw [hstep, ← hg0, sq, zero_mul, zero_div, mul_zero, sub_self]
  · simpa [rnStep_def, rnStepsize_def, rnTheta_def] using hf.dampedNewton_decrease_ge hM hg_pos

/-- Root Newton (`rnSeq`) satisfies `HasOneStepDecrease` with constant
`(1 / 2) * (1 / (9 * M_q)) ^ (1 / (q - 1))`. -/
theorem IsLocalHolderSmoothQ.hasOneStepDecrease_rnSeq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q) (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasOneStepDecrease f (rnSeq f q M_q x₀) q ((1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1))) := by
  rw [hasOneStepDecrease_iff]
  intro k
  rw [rnSeq_succ]
  exact hf.rnStep_decrease_ge hM (rnSeq f q M_q x₀ k)

end RootNewtonSchedule

/-! ### Appendix D Lemma 8 (`le:local_decrease`) -/

section LocalDecrease

variable {d : ℕ}

/-- General damped-Newton gradient upper bound (`\label{sec:greedy_newton}`, line 991, and
`\label{le:local_decrease}`): under `IsLocalHessianHolder f ν L` and `0 ≤ α`,
`‖∇f(x - α • newtonDir f x)‖_x^*` is at most
`(|1 - α| + (L / (1 + ν)) * α ^ (1 + ν) * ‖∇f(x)‖_x^{*ν}) * ‖∇f(x)‖_x^*`. -/
theorem IsLocalHessianHolder.localDualNorm_dampedNewton_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 ≤ α) :
    localDualNorm f x (gradient f (x - α • newtonDir f x)) ≤
      (|1 - α| + (L / (1 + ν)) * α ^ (1 + ν) * localDualNorm f x (gradient f x) ^ ν) *
        localDualNorm f x (gradient f x) := by
  let x_next := x - α • newtonDir f x
  let g := localDualNorm f x (gradient f x)
  have hg : 0 ≤ g := localDualNorm_nonneg f x (gradient f x)
  have hsplit : gradient f x_next =
      (gradient f x_next - (1 - α) • gradient f x) + (1 - α) • gradient f x := by abel
  rw [hsplit]
  have htri := hf.hasPosDefHessian.localDualNorm_add_le x
    (gradient f x_next - (1 - α) • gradient f x) ((1 - α) • gradient f x)
  rw [localDualNorm_smul] at htri
  have hrem := hf.localDualNorm_grad_sub_hessian_le x x_next
  rw [hf.hasPosDefHessian.grad_dampedNewton_sub_hessian x α,
    localNorm_dampedNewton_sub hf.hasPosDefHessian x hα] at hrem
  have hrpow : (α * g) ^ (1 + ν) = α ^ (1 + ν) * g ^ ν * g := by
    rw [Real.mul_rpow hα hg]
    rcases eq_or_lt_of_le hg with hg0 | hg_pos
    · have h1ν : (1 + ν : ℝ) ≠ 0 := by linarith [hf.nu_nonneg]
      rw [← hg0, Real.zero_rpow h1ν, mul_zero, mul_zero]
    · rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hg_pos ν 1, Real.rpow_one]
      ring
  rw [hrpow] at hrem
  dsimp only [x_next, g] at htri hrem ⊢
  linarith

/-- Lemma 8 (`\label{le:local_decrease}`, line 1101): under `IsLocalHessianHolder f ν L` with
`0 ≤ θ` and `α = 1 / (1 + θ)`, `‖∇f(x - α • newtonDir f x)‖_x^*` is bounded above by
`(θ + (L / (1 + ν)) * α ^ ν * ‖∇f(x)‖_x^{*ν}) * α * ‖∇f(x)‖_x^*`. -/
theorem IsLocalHessianHolder.localDualNorm_dampedNewton_theta_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 ≤ θ) :
    let α := 1 / (1 + θ)
    localDualNorm f x (gradient f (x - α • newtonDir f x)) ≤
      (θ + (L / (1 + ν)) * α ^ ν * localDualNorm f x (gradient f x) ^ ν) * α *
        localDualNorm f x (gradient f x) := by
  dsimp only
  let α : ℝ := 1 / (1 + θ)
  have h1θ : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos one_pos h1θ
  have hα_le : α ≤ 1 := (div_le_one h1θ).mpr (by linarith)
  have h1α : 1 - α = θ * α := by dsimp [α]; field_simp [h1θ.ne']; ring
  have hpow : α ^ (1 + ν) = α ^ ν * α := by
    rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hα_pos ν 1, Real.rpow_one]
  have h := hf.localDualNorm_dampedNewton_le x hα_pos.le
  rw [abs_of_nonneg (sub_nonneg.mpr hα_le), h1α, hpow] at h
  exact h.trans_eq (by ring)

/-- Two-branch corollary of Lemma 8 (`\label{le:local_decrease}`, lines 1535–1539). -/
theorem IsLocalHessianHolder.localDualNorm_dampedNewton_cases
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 ≤ θ) :
    let α := 1 / (1 + θ)
    let g := localDualNorm f x (gradient f x)
    (θ ≤ (L / (1 + ν)) * α ^ ν * g ^ ν →
      localDualNorm f x (gradient f (x - α • newtonDir f x)) ≤
        2 * (L / (1 + ν)) * α ^ (1 + ν) * g ^ (1 + ν)) ∧
    ((L / (1 + ν)) * α ^ ν * g ^ ν ≤ θ →
      localDualNorm f x (gradient f (x - α • newtonDir f x)) ≤ 2 * θ * α * g) := by
  dsimp only
  let α : ℝ := 1 / (1 + θ)
  let g := localDualNorm f x (gradient f x)
  have hbase := hf.localDualNorm_dampedNewton_theta_le x hθ
  dsimp only at hbase
  have hα_pos : 0 < α := div_pos one_pos (by linarith)
  have hg : 0 ≤ g := localDualNorm_nonneg f x (gradient f x)
  constructor
  · intro hle
    have hsum : θ + (L / (1 + ν)) * α ^ ν * g ^ ν ≤ 2 * ((L / (1 + ν)) * α ^ ν * g ^ ν) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hα_pos.le) hg
    have h1 : localDualNorm f x (gradient f (x - α • newtonDir f x)) ≤
        2 * (L / (1 + ν)) * (α ^ ν * α) * (g ^ ν * g) := by
      dsimp only [α, g] at hmul ⊢
      linarith
    have hαp : α ^ ν * α = α ^ (1 + ν) := by
      rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hα_pos ν 1, Real.rpow_one]
    have hgp : g ^ ν * g = g ^ (1 + ν) := by
      rcases eq_or_lt_of_le hg with hg0 | hg_pos
      · have h1ν : (1 + ν : ℝ) ≠ 0 := by linarith [hf.nu_nonneg]
        rw [← hg0, mul_zero, Real.zero_rpow h1ν]
      · rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hg_pos ν 1, Real.rpow_one]
    rwa [hαp, hgp] at h1
  · intro hge
    have hsum : θ + (L / (1 + ν)) * α ^ ν * g ^ ν ≤ 2 * θ := by linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hα_pos.le) hg
    dsimp only [α, g] at hmul ⊢
    linarith

/-- Repaired superlinear local gradient contraction from Lemma 8 (`\label{le:local_decrease}`,
line 1114): when `0 ≤ θ ≤ C * ‖∇f(x)‖_x^{*ε}` (`0 < ν`, `0 < ε`) and
`γ * ‖∇f(x_next)‖_{x_next}^{*2} ≤ ‖∇f(x_next)‖_x^{*2}` (`0 < γ`),
`‖∇f(x_next)‖_{x_next}^* ≤ γ^(-1/2) * (C * g ^ ε + (L / (1 + ν)) * g ^ ν) * g`. -/
theorem IsLocalHessianHolder.localDualNorm_next_le_superlinear
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalHessianHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {θ C ε γ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ_le : θ ≤ C * localDualNorm f x (gradient f x) ^ ε) (hγ : 0 < γ)
    (hchange :
      γ * localDualNorm f (x - (1 / (1 + θ)) • newtonDir f x)
          (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2 ≤
        localDualNorm f x (gradient f (x - (1 / (1 + θ)) • newtonDir f x)) ^ 2) :
    let x_next := x - (1 / (1 + θ)) • newtonDir f x
    let g := localDualNorm f x (gradient f x)
    localDualNorm f x_next (gradient f x_next) ≤
      (Real.sqrt γ)⁻¹ * (C * g ^ ε + (L / (1 + ν)) * g ^ ν) * g := by
  dsimp only
  let α : ℝ := 1 / (1 + θ)
  let x_next := x - α • newtonDir f x
  let g := localDualNorm f x (gradient f x)
  have hg : 0 ≤ g := localDualNorm_nonneg f x (gradient f x)
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  have h1θ : 0 < 1 + θ := by linarith
  have hα_pos : 0 < α := div_pos one_pos h1θ
  have hα_le : α ≤ 1 := (div_le_one h1θ).mpr (by linarith)
  have hα_nu_le : α ^ ν ≤ 1 := Real.rpow_le_one hα_pos.le hα_le hf.nu_nonneg
  have hbase := hf.localDualNorm_dampedNewton_theta_le x hθ0
  dsimp only at hbase
  have hstep1 : localDualNorm f x (gradient f x_next) ≤
      (C * g ^ ε + (L / (1 + ν)) * g ^ ν) * g := by
    have hterm2_nn : 0 ≤ (L / (1 + ν)) * α ^ ν * g ^ ν :=
      mul_nonneg (mul_nonneg (div_nonneg hf.nonneg h1ν.le) (Real.rpow_nonneg hα_pos.le ν))
        (Real.rpow_nonneg hg ν)
    have hsum : θ + (L / (1 + ν)) * α ^ ν * g ^ ν ≤ C * g ^ ε + (L / (1 + ν)) * g ^ ν := by
      have hterm2 : (L / (1 + ν)) * α ^ ν * g ^ ν ≤ (L / (1 + ν)) * g ^ ν := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hα_nu_le (div_nonneg hf.nonneg h1ν.le))
          (Real.rpow_nonneg hg ν)
        simpa only [mul_one] using h
      dsimp only [g] at hterm2 ⊢
      linarith
    have hnn : 0 ≤ C * g ^ ε + (L / (1 + ν)) * g ^ ν :=
      le_trans (add_nonneg hθ0 hterm2_nn) hsum
    calc localDualNorm f x (gradient f x_next)
        ≤ (θ + (L / (1 + ν)) * α ^ ν * g ^ ν) * α * g := hbase
      _ ≤ (C * g ^ ε + (L / (1 + ν)) * g ^ ν) * 1 * g := by
          refine mul_le_mul_of_nonneg_right ?_ hg
          exact mul_le_mul hsum hα_le hα_pos.le hnn
      _ = (C * g ^ ε + (L / (1 + ν)) * g ^ ν) * g := by ring
  have hsqrt := Real.sqrt_le_sqrt hchange
  rw [Real.sqrt_mul hγ.le, Real.sqrt_sq (localDualNorm_nonneg _ _ _),
    Real.sqrt_sq (localDualNorm_nonneg _ _ _)] at hsqrt
  have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  calc localDualNorm f x_next (gradient f x_next)
      ≤ (Real.sqrt γ)⁻¹ * localDualNorm f x (gradient f x_next) := by
        exact (le_inv_mul_iff₀ hsqrt_pos).mpr hsqrt
    _ ≤ (Real.sqrt γ)⁻¹ * ((C * g ^ ε + (L / (1 + ν)) * g ^ ν) * g) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = (Real.sqrt γ)⁻¹ * (C * g ^ ε + (L / (1 + ν)) * g ^ ν) * g := by ring

/-- Counterexample to the lower-bound direction `θ_k ≥ ‖∇f(x^k)‖_{x^k}^{*ε}` in line 1114 of
`\label{le:local_decrease}` (`UN.tex`, `arXiv:2405.18926v2`): on `f(x) = (1 / 2) ‖x‖^2` on
`EuclideanSpace ℝ (Fin 1)` (`ν = 1`, `L = 1`, `γ = 1`), constant damping `θ_k = 1` satisfies
`θ_k ≥ g_k ^ 1` for all `k` starting from `x₀ = e₀`, yet `g_{k + 1} / g_k = 1 / 2` for every `k`
(strictly linear, not superlinear). -/
theorem exists_counterexample_lemma_ten_theta_lower_bound :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1)) (θ : ℕ → ℝ),
      IsLocalHessianHolder f 1 1 ∧
      HasBoundedHessianChange f x 1 ∧
      (∀ k, 0 < localDualNorm f (x k) (gradient f (x k))) ∧
      (∀ k, localDualNorm f (x k) (gradient f (x k)) ^ (1 : ℝ) ≤ θ k) ∧
      (∀ k, x (k + 1) = x k - (1 / (1 + θ k)) • newtonDir f (x k)) ∧
      (∀ k, localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) /
        localDualNorm f (x k) (gradient f (x k)) = 1 / 2) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
  let θ : ℕ → ℝ := fun _ ↦ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hf_pd : HasPosDefHessian f := hasPosDefHessian_half_norm_sq
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1), gradient f z = z := fun z ↦
    (gradHessian_half_norm_sq z).1
  have hhess : ∀ z : EuclideanSpace ℝ (Fin 1), gradHessian f z = ContinuousLinearMap.id ℝ _ :=
    fun z ↦ (gradHessian_half_norm_sq z).2
  have hdual : ∀ z v : EuclideanSpace ℝ (Fin 1), localDualNorm f z v = ‖v‖ := by
    intro z v
    have hsq : localDualNorm f z v ^ 2 = ‖v‖ ^ 2 := by
      rw [hf_pd.localDualNorm_sq, hhess, invCLM_id, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq]
    rw [← Real.sqrt_sq (localDualNorm_nonneg _ _ _), ← Real.sqrt_sq (norm_nonneg _), hsq]
  have hnd : ∀ z : EuclideanSpace ℝ (Fin 1), newtonDir f z = z := by
    intro z; rw [newtonDir_def, hgrad, hhess, invCLM_id, ContinuousLinearMap.id_apply]
  have hgk : ∀ k : ℕ, localDualNorm f (x k) (gradient f (x k)) = (1 / 2 : ℝ) ^ k := by
    intro k
    rw [hdual, hgrad]
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  refine ⟨f, x, θ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isLocalHessianHolder_iff.mpr ⟨hf_pd, ⟨zero_le_one, le_rfl⟩, zero_le_one, fun u v h ↦ ?_⟩
    rw [hhess u, hhess v, sub_self, localDualNorm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (localNorm_nonneg _ _ _) _))
      (localNorm_nonneg _ _ _)
  · refine hasBoundedHessianChange_iff.mpr ⟨one_pos, fun k ↦ ?_⟩
    rw [one_mul, hdual, hdual]
  · intro k; rw [hgk]; positivity
  · intro k
    rw [hgk, Real.rpow_one]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro k
    dsimp [x, θ]
    rw [hnd, smul_smul, ← sub_smul]
    congr 1; ring
  · intro k
    rw [hgk (k + 1), hgk k, pow_succ]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k).ne']

end LocalDecrease

end Papers.arxiv_2405_18926
