/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Anthony Bloch,
   Leonardo Colombo, Efstratios Stratoglou, "Geometric stabilization of virtual linear
   nonholonomic constraints", arXiv:2411.01692, https://arxiv.org/abs/2411.01692. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2411_01692.VirtualConstraints
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Chaplygin Sleigh Examples on `SE(2)`

Formalizes Examples 1 and 2 in Section 4 of Simoes, Bloch, Colombo, and Stratoglou, *Geometric
stabilization of virtual linear nonholonomic constraints* (`arXiv:2411.01692`, Section 4):

* **Example 1**: Nonholonomic robot (Chaplygin sleigh) on `SE(2)` in
  coordinates `(x, y, θ) ∈ ℝ³` with `m > 0`, `I > 0`, and orthogonal control force
  `f = sin θ dx - cos θ dy`.
* **Example 2**: Nonholonomic robot on `SE(2)` with non-orthogonal control force
  `f = sin θ dx - cos θ dy + dθ`, span characterization `D = span {X₁, X₂}`, and non-orthogonality
  `g(Y, X₂) = 1 ≠ 0`.

## Main declarations

* Example 1 (`SE(2)` orthogonal): `Papers.arxiv_2411_01692.se2Metric`, `se2Lagrangian`,
  `se2OrthControlForm`, `se2OrthControlField`, `se2ConstraintForm`, `se2ConstraintFun`,
  `se2ConstraintDist`, `se2InvariantControl`, `se2StabilizingControl`,
  `se2ConstraintAlong_orth_exp_decay`, `se2RobotBenchmark_eval`,
  `exists_se2OrthClosedLoopTrajectory`.
* Example 2 (`SE(2)` non-orthogonal): `Papers.arxiv_2411_01692.se2NonorthControlForm`,
  `se2NonorthControlField`, `se2ConstraintDist_eq_span`, `se2NonorthControlField_pairing`,
  `se2ConstraintAlong_nonorth_exp_decay`, `exists_se2NonorthClosedLoopTrajectory`.

## Source correspondence

* `main.tex`, Section 4, Example 1 (`\label{nh:robot}`,
  lines 435–472) and Example 2 (lines 474–493).

## Formalization Notes

None.
-/

public section

open scoped Real

noncomputable section

namespace Papers.arxiv_2411_01692

section Helpers

private def linForm3 (a b c : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := a * v.1 + b * v.2.1 + c * v.2.2
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r v := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

private lemma const_of_hasDerivAt_zero {h : ℝ → ℝ} (hd : ∀ t : ℝ, HasDerivAt h 0 t) (t t₀ : ℝ) :
    h t = h t₀ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t t₀

private lemma exp_decay_of_hasDerivAt_neg {h : ℝ → ℝ} (hd : ∀ t : ℝ, HasDerivAt h (-h t) t)
    (t t₀ : ℝ) : h t = h t₀ * Real.exp (-(t - t₀)) := by
  have hprod : ∀ s : ℝ, HasDerivAt (fun r ↦ h r * Real.exp r) 0 s := fun s ↦
    ((hd s).mul (Real.hasDerivAt_exp s)).congr_deriv (by ring)
  have hconst := const_of_hasDerivAt_zero hprod t t₀
  calc
    h t = h t * Real.exp t * Real.exp (-t) := by
      rw [Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero t), mul_one]
    _ = h t₀ * Real.exp t₀ * Real.exp (-t) := by rw [hconst]
    _ = h t₀ * Real.exp (-(t - t₀)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma hasDerivAt_se2Constraint_formula {x y θ : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) (hθ : ContDiff ℝ 2 θ) (t : ℝ) :
    HasDerivAt (fun s ↦ deriv x s * Real.sin (θ s) - deriv y s * Real.cos (θ s))
      (deriv (deriv x) t * Real.sin (θ t) + deriv x t * deriv θ t * Real.cos (θ t) -
        deriv (deriv y) t * Real.cos (θ t) + deriv y t * deriv θ t * Real.sin (θ t)) t := by
  have hx1 := (hx.differentiable_deriv_two t).hasDerivAt
  have hy1 := (hy.differentiable_deriv_two t).hasDerivAt
  have hθ0 := (hθ.differentiable (by decide) t).hasDerivAt
  exact ((hx1.mul hθ0.sin).sub (hy1.mul hθ0.cos)).congr_deriv (by ring)

end Helpers

section Example1SE2Orthogonal

/-- Diagonal mass-inertia metric `g(v, w) = m (v_x w_x + v_y w_y) + I v_θ w_θ` on `SE(2)`. -/
def se2Metric (m I : ℝ) (v w : ℝ × ℝ × ℝ) : ℝ :=
  m * (v.1 * w.1 + v.2.1 * w.2.1) + I * (v.2.2 * w.2.2)

/-- Positive definiteness of `se2Metric` for `m > 0` and `I > 0`. -/
theorem se2Metric_pos {m I : ℝ} (hm : 0 < m) (hI : 0 < I) {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    0 < se2Metric m I v v := by
  unfold se2Metric
  have h1 : 0 ≤ m * (v.1 * v.1 + v.2.1 * v.2.1) :=
    mul_nonneg hm.le (add_nonneg (mul_self_nonneg v.1) (mul_self_nonneg v.2.1))
  have h2 : 0 ≤ I * (v.2.2 * v.2.2) := mul_nonneg hI.le (mul_self_nonneg v.2.2)
  rcases eq_or_ne v.1 0 with hx | hx
  · rcases eq_or_ne v.2.1 0 with hy | hy
    · have hθ : v.2.2 ≠ 0 := fun h0 ↦ hv (Prod.ext hx (Prod.ext hy h0))
      exact add_pos_of_nonneg_of_pos h1 (mul_pos hI (mul_self_pos.mpr hθ))
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hm (add_pos_of_nonneg_of_pos (mul_self_nonneg v.1) (mul_self_pos.mpr hy))) h2
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hm (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg v.2.1))) h2

/-- Mechanical Lagrangian `L(x, y, θ, ẋ, ẏ, θ̇) = (m / 2)(ẋ² + ẏ²) + (I / 2)θ̇²` in `SE(2)`. -/
def se2Lagrangian (m I : ℝ) (_q v : ℝ × ℝ × ℝ) : ℝ :=
  (m / 2) * (v.1 ^ 2 + v.2.1 ^ 2) + (I / 2) * v.2.2 ^ 2

/-- `se2Lagrangian` equals `(1 / 2) * se2Metric m I v v`. -/
theorem se2Lagrangian_eq_half_metric (m I : ℝ) (q v : ℝ × ℝ × ℝ) :
    se2Lagrangian m I q v = (1 / 2) * se2Metric m I v v := by
  unfold se2Lagrangian se2Metric; ring

/-- Orthogonal control 1-form `f(x, y, θ) = sin θ dx - cos θ dy` in Example 1. -/
def se2OrthControlForm (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  linForm3 (Real.sin q.2.2) (-Real.cos q.2.2) 0

@[simp] theorem se2OrthControlForm_apply (q v : ℝ × ℝ × ℝ) :
    se2OrthControlForm q v = Real.sin q.2.2 * v.1 - Real.cos q.2.2 * v.2.1 := by
  unfold se2OrthControlForm linForm3; dsimp; ring

/-- Input vector field `Y(x, y, θ) = (sin θ / m, -cos θ / m, 0)` in Example 1. -/
def se2OrthControlField (m : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin q.2.2 / m, -Real.cos q.2.2 / m, 0)

/-- Musical sharp identity `g(Y, v) = f(v)` for `se2OrthControlField`. -/
theorem se2Metric_se2OrthControlField {m : ℝ} (hm : m ≠ 0) (I : ℝ) (q v : ℝ × ℝ × ℝ) :
    se2Metric m I (se2OrthControlField m q) v = se2OrthControlForm q v := by
  unfold se2Metric se2OrthControlField; simp only [se2OrthControlForm_apply]; field_simp [hm]; ring

/-- Nonholonomic constraint 1-form `μ(x, y, θ) = sin θ dx - cos θ dy` in `SE(2)`. -/
def se2ConstraintForm (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  linForm3 (Real.sin q.2.2) (-Real.cos q.2.2) 0

@[simp] theorem se2ConstraintForm_apply (q v : ℝ × ℝ × ℝ) :
    se2ConstraintForm q v = Real.sin q.2.2 * v.1 - Real.cos q.2.2 * v.2.1 := by
  unfold se2ConstraintForm linForm3; dsimp; ring

/-- Fiberwise linear constraint function `μ̂(x, y, θ, ẋ, ẏ, θ̇) = ẋ sin θ - ẏ cos θ`. -/
def se2ConstraintFun (q v : ℝ × ℝ × ℝ) : ℝ := v.1 * Real.sin q.2.2 - v.2.1 * Real.cos q.2.2

/-- Nonholonomic constraint distribution `D_q = ker μ_q ⊆ ℝ³` for the Chaplygin sleigh. -/
def se2ConstraintDist (q : ℝ × ℝ × ℝ) : Submodule ℝ (ℝ × ℝ × ℝ) :=
  LinearMap.ker (se2ConstraintForm q)

@[simp] theorem mem_se2ConstraintDist_iff (q v : ℝ × ℝ × ℝ) :
    v ∈ se2ConstraintDist q ↔ v.1 * Real.sin q.2.2 - v.2.1 * Real.cos q.2.2 = 0 := by
  unfold se2ConstraintDist; rw [LinearMap.mem_ker, se2ConstraintForm_apply]
  constructor <;> intro h <;> linarith

/-- Transversality pairing `C = μ(Y) = 1 / m`, non-vanishing for `0 < m`, with inverse `m`. -/
theorem se2ConstraintForm_se2OrthControlField {m : ℝ} (hm : 0 < m) (q : ℝ × ℝ × ℝ) :
    se2ConstraintForm q (se2OrthControlField m q) = 1 / m ∧
      se2ConstraintForm q (se2OrthControlField m q) ≠ 0 ∧
      (se2ConstraintForm q (se2OrthControlField m q))⁻¹ = m := by
  have hval : se2ConstraintForm q (se2OrthControlField m q) = 1 / m := by
    unfold se2OrthControlField; simp only [se2ConstraintForm_apply]
    have hsc := Real.sin_sq_add_cos_sq q.2.2
    field_simp [hm.ne']; linear_combination hsc
  exact ⟨hval, by rw [hval]; exact one_div_ne_zero hm.ne', by rw [hval, one_div, inv_inv]⟩

/-- Invariant control law `û(x, y, θ, ẋ, ẏ, θ̇) = -m θ̇ (cos θ ẋ + sin θ ẏ)` on `SE(2)`. -/
def se2InvariantControl (m : ℝ) (q v : ℝ × ℝ × ℝ) : ℝ :=
  -m * v.2.2 * (Real.cos q.2.2 * v.1 + Real.sin q.2.2 * v.2.1)

/-- Stabilizing control law
`u^*(x, y, θ, ẋ, ẏ, θ̇) = -m θ̇ (cos θ ẋ + sin θ ẏ) - m (ẋ sin θ - ẏ cos θ)` on `SE(2)`. -/
def se2StabilizingControl (m : ℝ) (q v : ℝ × ℝ × ℝ) : ℝ :=
  -m * v.2.2 * (Real.cos q.2.2 * v.1 + Real.sin q.2.2 * v.2.1) -
    m * (v.1 * Real.sin q.2.2 - v.2.1 * Real.cos q.2.2)

/-- Coincidence `u^*(q, v) = û(q, v)` for velocities `v ∈ D_q`. -/
theorem se2StabilizingControl_eq_invariant_of_mem (m : ℝ) {q v : ℝ × ℝ × ℝ}
    (hv : v ∈ se2ConstraintDist q) :
    se2StabilizingControl m q v = se2InvariantControl m q v := by
  rw [mem_se2ConstraintDist_iff] at hv
  unfold se2StabilizingControl se2InvariantControl
  rw [hv]
  ring

/-- Controlled Lagrangian trajectory condition for Example 1:
`m ẍ = u sin θ`, `m ÿ = -u cos θ`, `I θ̈ = 0`. -/
structure IsSE2OrthControlledTrajectory (m I : ℝ) (u : ℝ → ℝ) (x y θ : ℝ → ℝ) : Prop where
  /-- Second-order smoothness of `x`. -/ contDiff_x : ContDiff ℝ 2 x
  /-- Second-order smoothness of `y`. -/ contDiff_y : ContDiff ℝ 2 y
  /-- Second-order smoothness of `θ`. -/ contDiff_θ : ContDiff ℝ 2 θ
  /-- Horizontal `x`-acceleration `m ẍ = u sin θ`. -/
  accel_x : ∀ t : ℝ, m * deriv (deriv x) t = u t * Real.sin (θ t)
  /-- Horizontal `y`-acceleration `m ÿ = -u cos θ`. -/
  accel_y : ∀ t : ℝ, m * deriv (deriv y) t = -u t * Real.cos (θ t)
  /-- Angular acceleration `I θ̈ = 0`. -/ accel_θ : ∀ t : ℝ, I * deriv (deriv θ) t = 0

/-- Evaluation of the constraint function `μ̂` along a curve `(x(t), y(t), θ(t))`. -/
def se2ConstraintAlong (x y θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  se2ConstraintFun (x t, y t, θ t) (deriv x t, deriv y t, deriv θ t)

private lemma hasDerivAt_se2ConstraintAlong_orth {m I : ℝ} (hm : 0 < m) {u x y θ : ℝ → ℝ}
    (htraj : IsSE2OrthControlledTrajectory m I u x y θ) (t : ℝ) :
    HasDerivAt (se2ConstraintAlong x y θ)
      (u t / m + deriv x t * deriv θ t * Real.cos (θ t) +
        deriv y t * deriv θ t * Real.sin (θ t)) t := by
  have hd := hasDerivAt_se2Constraint_formula htraj.contDiff_x htraj.contDiff_y htraj.contDiff_θ t
  have hx2 : deriv (deriv x) t = u t * Real.sin (θ t) / m :=
    (eq_div_iff hm.ne').2 (by linarith [htraj.accel_x t])
  have hy2 : deriv (deriv y) t = -u t * Real.cos (θ t) / m :=
    (eq_div_iff hm.ne').2 (by linarith [htraj.accel_y t])
  have hsc := Real.sin_sq_add_cos_sq (θ t)
  unfold se2ConstraintAlong se2ConstraintFun
  refine hd.congr_deriv ?_
  rw [hx2, hy2]; field_simp [hm.ne']; linear_combination u t * hsc

/-- Derivative formula `deriv μ̂_traj t = u t / m + ẋ θ̇ cos θ + ẏ θ̇ sin θ` in Example 1. -/
theorem deriv_se2ConstraintAlong_orth {m I : ℝ} (hm : 0 < m) {u x y θ : ℝ → ℝ}
    (htraj : IsSE2OrthControlledTrajectory m I u x y θ) (t : ℝ) :
    deriv (se2ConstraintAlong x y θ) t =
      u t / m + deriv x t * deriv θ t * Real.cos (θ t) +
        deriv y t * deriv θ t * Real.sin (θ t) :=
  (hasDerivAt_se2ConstraintAlong_orth hm htraj t).deriv

private lemma hasDerivAt_se2ConstraintAlong_orth_stabilizing {m I : ℝ} (hm : 0 < m)
    {u x y θ : ℝ → ℝ} (htraj : IsSE2OrthControlledTrajectory m I u x y θ)
    (hu : ∀ t : ℝ, u t = se2StabilizingControl m (x t, y t, θ t)
      (deriv x t, deriv y t, deriv θ t)) (t : ℝ) :
    HasDerivAt (se2ConstraintAlong x y θ) (-se2ConstraintAlong x y θ t) t := by
  refine (hasDerivAt_se2ConstraintAlong_orth hm htraj t).congr_deriv ?_
  rw [hu t]; unfold se2StabilizingControl se2ConstraintAlong se2ConstraintFun
  field_simp [hm.ne']; ring

/-- Closed-loop ODE `deriv μ̂_traj t = -μ̂_traj t` and exponential convergence
`μ̂_traj t = μ̂_traj t₀ * exp(-(t - t₀))` under `u = u^*` in Example 1. -/
theorem se2ConstraintAlong_orth_exp_decay {m I : ℝ} (hm : 0 < m)
    {u x y θ : ℝ → ℝ} (htraj : IsSE2OrthControlledTrajectory m I u x y θ)
    (hu : ∀ t : ℝ, u t = se2StabilizingControl m (x t, y t, θ t)
      (deriv x t, deriv y t, deriv θ t)) (t t₀ : ℝ) :
    deriv (se2ConstraintAlong x y θ) t = -se2ConstraintAlong x y θ t ∧
      se2ConstraintAlong x y θ t = se2ConstraintAlong x y θ t₀ * Real.exp (-(t - t₀)) :=
  ⟨(hasDerivAt_se2ConstraintAlong_orth_stabilizing hm htraj hu t).deriv,
   exp_decay_of_hasDerivAt_neg (hasDerivAt_se2ConstraintAlong_orth_stabilizing hm htraj hu) t t₀⟩

/-- Controlled invariance of `D` under `û` in Example 1. -/
theorem se2ConstraintDist_invariant_orth {m I : ℝ} (hm : 0 < m)
    {u x y θ : ℝ → ℝ} (htraj : IsSE2OrthControlledTrajectory m I u x y θ)
    (hu : ∀ t : ℝ, u t = se2InvariantControl m (x t, y t, θ t)
      (deriv x t, deriv y t, deriv θ t))
    {t₀ : ℝ} (h₀ : (deriv x t₀, deriv y t₀, deriv θ t₀) ∈ se2ConstraintDist (x t₀, y t₀, θ t₀))
    (t : ℝ) : (deriv x t, deriv y t, deriv θ t) ∈ se2ConstraintDist (x t, y t, θ t) := by
  have hd : ∀ s : ℝ, HasDerivAt (se2ConstraintAlong x y θ) 0 s := fun s ↦ by
    refine (hasDerivAt_se2ConstraintAlong_orth hm htraj s).congr_deriv ?_
    rw [hu s]; unfold se2InvariantControl; field_simp [hm.ne']; ring
  rw [mem_se2ConstraintDist_iff] at h₀ ⊢
  change se2ConstraintAlong x y θ t = 0
  rw [const_of_hasDerivAt_zero hd t t₀]; exact h₀

/-- Benchmark evaluation for Example 1 at `m = 2`, `I = 1.5`, `(1, 1, π, 0.5, 8, 0.1)`. -/
theorem se2RobotBenchmark_eval :
    se2ConstraintFun (1, 1, Real.pi) (0.5, 8, 0.1) = 8 ∧
    se2InvariantControl 2 (1, 1, Real.pi) (0.5, 8, 0.1) = 0.1 ∧
    se2StabilizingControl 2 (1, 1, Real.pi) (0.5, 8, 0.1) = -15.9 ∧
    se2Lagrangian 2 1.5 (1, 1, Real.pi) (0.5, 8, 0.1) = 64.2575 := by
  unfold se2ConstraintFun se2InvariantControl se2StabilizingControl se2Lagrangian
  simp only [Real.sin_pi, Real.cos_pi]; norm_num

/-- Non-vacuity witness for Example 1: explicit `C²` closed-loop trajectory for `m = 2`,
`I = 1.5`, initial state `(1, 1, π, 0.5, 8, 0.1)`, and `μ̂(t) = 8 exp(-t)`. -/
theorem exists_se2OrthClosedLoopTrajectory :
    ∃ (u x y θ : ℝ → ℝ),
      IsSE2OrthControlledTrajectory 2 1.5 u x y θ ∧
      (∀ t : ℝ, u t = se2StabilizingControl 2 (x t, y t, θ t)
        (deriv x t, deriv y t, deriv θ t)) ∧
      (x 0, y 0, θ 0) = (1, 1, Real.pi) ∧
      se2ConstraintAlong x y θ 0 = 8 := by
  let x : ℝ → ℝ := fun t ↦ 1 + 0.5 * t
  let y : ℝ → ℝ := fun t ↦ 1 + 8 * (1 - Real.exp (-t))
  let θ : ℝ → ℝ := fun _ ↦ Real.pi
  let u : ℝ → ℝ := fun t ↦ -16 * Real.exp (-t)
  have hdx : ∀ t : ℝ, deriv x t = 0.5 := fun t ↦
    (HasDerivAt.const_add (1 : ℝ) (HasDerivAt.const_mul (0.5 : ℝ) (hasDerivAt_id t))).congr_deriv
      (by ring) |>.deriv
  have hdy : ∀ t : ℝ, deriv y t = 8 * Real.exp (-t) := fun t ↦
    (HasDerivAt.const_add (1 : ℝ)
      (HasDerivAt.const_mul (8 : ℝ) ((hasDerivAt_neg t).exp.const_sub 1))).congr_deriv
      (by ring) |>.deriv
  have hdθ : ∀ t : ℝ, deriv θ t = 0 := fun _ ↦ deriv_const _ _
  have hddx : ∀ t : ℝ, deriv (deriv x) t = 0 := fun t ↦ by
    rw [show deriv x = fun _ ↦ (0.5 : ℝ) from funext hdx]; exact deriv_const t _
  have hddy : ∀ t : ℝ, deriv (deriv y) t = -8 * Real.exp (-t) := fun t ↦ by
    rw [show deriv y = fun s ↦ 8 * Real.exp (-s) from funext hdy]
    exact (HasDerivAt.const_mul (8 : ℝ) (hasDerivAt_neg t).exp).congr_deriv (by ring) |>.deriv
  have hddθ : ∀ t : ℝ, deriv (deriv θ) t = 0 := fun t ↦ by
    rw [show deriv θ = fun _ ↦ (0 : ℝ) from funext hdθ]; exact deriv_const t _
  refine ⟨u, x, y, θ, ?_, ?_, ?_, ?_⟩
  · refine ⟨contDiff_const.add (contDiff_const.mul contDiff_id),
      contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_neg.exp)),
      contDiff_const, ?_, ?_, ?_⟩
    · intro t; rw [hddx t]; simp [u, θ]
    · intro t; rw [hddy t]; simp [u, θ]; ring
    · intro t; rw [hddθ t]; ring
  · intro t; unfold se2StabilizingControl; rw [hdx t, hdy t, hdθ t]
    simp only [θ, Real.sin_pi, Real.cos_pi, u]; ring
  · simp [x, y, θ]
  · unfold se2ConstraintAlong se2ConstraintFun; rw [hdx 0, hdy 0]; simp [θ]

end Example1SE2Orthogonal

section Example2SE2NonOrthogonal

/-- Non-orthogonal control 1-form `f(x, y, θ) = sin θ dx - cos θ dy + dθ` in Example 2. -/
def se2NonorthControlForm (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  linForm3 (Real.sin q.2.2) (-Real.cos q.2.2) 1

@[simp] theorem se2NonorthControlForm_apply (q v : ℝ × ℝ × ℝ) :
    se2NonorthControlForm q v = Real.sin q.2.2 * v.1 - Real.cos q.2.2 * v.2.1 + v.2.2 := by
  unfold se2NonorthControlForm linForm3; dsimp; ring

/-- Input vector field `Y(x, y, θ) = (sin θ / m, -cos θ / m, 1 / I)` in Example 2. -/
def se2NonorthControlField (m I : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin q.2.2 / m, -Real.cos q.2.2 / m, 1 / I)

/-- Musical sharp identity `g(Y, v) = f(v)` for `se2NonorthControlField`. -/
theorem se2Metric_se2NonorthControlField {m I : ℝ} (hm : m ≠ 0) (hI : I ≠ 0) (q v : ℝ × ℝ × ℝ) :
    se2Metric m I (se2NonorthControlField m I q) v = se2NonorthControlForm q v := by
  unfold se2Metric se2NonorthControlField; simp only [se2NonorthControlForm_apply]
  field_simp [hm, hI]; ring

/-- First basis generator `X₁(x, y, θ) = (cos θ, sin θ, 0)` of `D` in `SE(2)`. -/
def se2DistVec1 (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (Real.cos q.2.2, Real.sin q.2.2, 0)

/-- Second basis generator `X₂ = (0, 0, 1)` of `D` in `SE(2)`. -/
def se2DistVec2 : ℝ × ℝ × ℝ := (0, 0, 1)

/-- Span characterization `D_q = span {X₁(q), X₂}` in Example 2. -/
theorem se2ConstraintDist_eq_span (q : ℝ × ℝ × ℝ) :
    se2ConstraintDist q = Submodule.span ℝ ({se2DistVec1 q, se2DistVec2} : Set (ℝ × ℝ × ℝ)) := by
  apply le_antisymm
  · intro v hv
    rw [mem_se2ConstraintDist_iff] at hv
    have hdecomp :
        v = (Real.cos q.2.2 * v.1 + Real.sin q.2.2 * v.2.1) • se2DistVec1 q +
          v.2.2 • se2DistVec2 := by
      have hsc := Real.sin_sq_add_cos_sq q.2.2
      unfold se2DistVec1 se2DistVec2
      ext
      · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        linear_combination -v.1 * hsc + Real.sin q.2.2 * hv
      · dsimp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul]
        linear_combination -v.2.1 * hsc - Real.cos q.2.2 * hv
      · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · rw [SetLike.mem_coe, mem_se2ConstraintDist_iff]; unfold se2DistVec1; ring
    · rw [SetLike.mem_coe, mem_se2ConstraintDist_iff]; unfold se2DistVec2; ring

/-- Non-orthogonality `g(Y, X₂) = 1 ≠ 0` and preserved transversality `μ(Y) = 1 / m` in
Example 2. -/
theorem se2NonorthControlField_pairing {m I : ℝ} (hm : m ≠ 0) (hI : I ≠ 0) (q : ℝ × ℝ × ℝ) :
    se2Metric m I (se2NonorthControlField m I q) se2DistVec2 = 1 ∧
      se2ConstraintForm q (se2NonorthControlField m I q) = 1 / m := by
  refine ⟨?_, ?_⟩
  · unfold se2Metric se2NonorthControlField se2DistVec2; field_simp [hI]; ring
  · unfold se2NonorthControlField; simp only [se2ConstraintForm_apply]
    have hsc := Real.sin_sq_add_cos_sq q.2.2
    field_simp [hm]; linear_combination hsc

/-- Controlled Lagrangian trajectory condition for Example 2:
`m ẍ = u sin θ`, `m ÿ = -u cos θ`, `I θ̈ = u`. -/
structure IsSE2NonorthControlledTrajectory (m I : ℝ) (u : ℝ → ℝ) (x y θ : ℝ → ℝ) : Prop where
  /-- Second-order smoothness of `x`. -/ contDiff_x : ContDiff ℝ 2 x
  /-- Second-order smoothness of `y`. -/ contDiff_y : ContDiff ℝ 2 y
  /-- Second-order smoothness of `θ`. -/ contDiff_θ : ContDiff ℝ 2 θ
  /-- Horizontal `x`-acceleration `m ẍ = u sin θ`. -/
  accel_x : ∀ t : ℝ, m * deriv (deriv x) t = u t * Real.sin (θ t)
  /-- Horizontal `y`-acceleration `m ÿ = -u cos θ`. -/
  accel_y : ∀ t : ℝ, m * deriv (deriv y) t = -u t * Real.cos (θ t)
  /-- Angular acceleration `I θ̈ = u`. -/ accel_θ : ∀ t : ℝ, I * deriv (deriv θ) t = u t

private lemma hasDerivAt_se2ConstraintAlong_nonorth {m I : ℝ} (hm : 0 < m) {u x y θ : ℝ → ℝ}
    (htraj : IsSE2NonorthControlledTrajectory m I u x y θ) (t : ℝ) :
    HasDerivAt (se2ConstraintAlong x y θ)
      (u t / m + deriv x t * deriv θ t * Real.cos (θ t) +
        deriv y t * deriv θ t * Real.sin (θ t)) t := by
  have hd := hasDerivAt_se2Constraint_formula htraj.contDiff_x htraj.contDiff_y htraj.contDiff_θ t
  have hx2 : deriv (deriv x) t = u t * Real.sin (θ t) / m :=
    (eq_div_iff hm.ne').2 (by linarith [htraj.accel_x t])
  have hy2 : deriv (deriv y) t = -u t * Real.cos (θ t) / m :=
    (eq_div_iff hm.ne').2 (by linarith [htraj.accel_y t])
  have hsc := Real.sin_sq_add_cos_sq (θ t)
  unfold se2ConstraintAlong se2ConstraintFun
  refine hd.congr_deriv ?_
  rw [hx2, hy2]; field_simp [hm.ne']; linear_combination u t * hsc

private lemma hasDerivAt_se2ConstraintAlong_nonorth_stabilizing {m I : ℝ} (hm : 0 < m)
    {u x y θ : ℝ → ℝ} (htraj : IsSE2NonorthControlledTrajectory m I u x y θ)
    (hu : ∀ t : ℝ, u t = se2StabilizingControl m (x t, y t, θ t)
      (deriv x t, deriv y t, deriv θ t)) (t : ℝ) :
    HasDerivAt (se2ConstraintAlong x y θ) (-se2ConstraintAlong x y θ t) t := by
  refine (hasDerivAt_se2ConstraintAlong_nonorth hm htraj t).congr_deriv ?_
  rw [hu t]; unfold se2StabilizingControl se2ConstraintAlong se2ConstraintFun
  field_simp [hm.ne']; ring

/-- Closed-loop ODE `deriv μ̂_traj t = -μ̂_traj t` and exponential convergence
`μ̂_traj t = μ̂_traj t₀ * exp(-(t - t₀))` under `u^*` in Example 2. -/
theorem se2ConstraintAlong_nonorth_exp_decay {m I : ℝ} (hm : 0 < m)
    {u x y θ : ℝ → ℝ} (htraj : IsSE2NonorthControlledTrajectory m I u x y θ)
    (hu : ∀ t : ℝ, u t = se2StabilizingControl m (x t, y t, θ t)
      (deriv x t, deriv y t, deriv θ t)) (t t₀ : ℝ) :
    deriv (se2ConstraintAlong x y θ) t = -se2ConstraintAlong x y θ t ∧
      se2ConstraintAlong x y θ t = se2ConstraintAlong x y θ t₀ * Real.exp (-(t - t₀)) :=
  ⟨(hasDerivAt_se2ConstraintAlong_nonorth_stabilizing hm htraj hu t).deriv,
   exp_decay_of_hasDerivAt_neg
     (hasDerivAt_se2ConstraintAlong_nonorth_stabilizing hm htraj hu) t t₀⟩

/-- Controlled invariance of `D` under `û` in Example 2. -/
theorem se2ConstraintDist_invariant_nonorth {m I : ℝ} (hm : 0 < m)
    {u x y θ : ℝ → ℝ} (htraj : IsSE2NonorthControlledTrajectory m I u x y θ)
    (hu : ∀ t : ℝ, u t = se2InvariantControl m (x t, y t, θ t)
      (deriv x t, deriv y t, deriv θ t))
    {t₀ : ℝ} (h₀ : (deriv x t₀, deriv y t₀, deriv θ t₀) ∈ se2ConstraintDist (x t₀, y t₀, θ t₀))
    (t : ℝ) : (deriv x t, deriv y t, deriv θ t) ∈ se2ConstraintDist (x t, y t, θ t) := by
  have hd : ∀ s : ℝ, HasDerivAt (se2ConstraintAlong x y θ) 0 s := fun s ↦ by
    refine (hasDerivAt_se2ConstraintAlong_nonorth hm htraj s).congr_deriv ?_
    rw [hu s]; unfold se2InvariantControl; field_simp [hm.ne']; ring
  rw [mem_se2ConstraintDist_iff] at h₀ ⊢
  change se2ConstraintAlong x y θ t = 0
  rw [const_of_hasDerivAt_zero hd t t₀]; exact h₀

/-- Non-vacuity witness for Example 2: pure rotation `θ(t) = t` with `m = 2`, `I = 1.5`. -/
theorem exists_se2NonorthClosedLoopTrajectory :
    ∃ (u x y θ : ℝ → ℝ),
      IsSE2NonorthControlledTrajectory 2 1.5 u x y θ ∧
      (∀ t : ℝ, u t = se2StabilizingControl 2 (x t, y t, θ t)
        (deriv x t, deriv y t, deriv θ t)) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun t ↦ t, ?_, ?_⟩
  · refine ⟨contDiff_const, contDiff_const, contDiff_id, ?_, ?_, ?_⟩ <;> intro t <;> simp
  · intro t; unfold se2StabilizingControl; simp

end Example2SE2NonOrthogonal

end Papers.arxiv_2411_01692
