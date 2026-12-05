/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Lin Xiao, "An Adaptive
   Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes", arXiv:2407.04358,
   https://arxiv.org/abs/2407.04358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Deterministic NGN Algorithm: Derivation, Stepsize Bounds, and Polyak Connection

Formalizes Section 2 of Antonio Orvieto and Lin Xiao, "An Adaptive Stochastic Gradient Method with
Non-negative Gauss-Newton Stepsizes" (`arXiv:2407.04358`):

* The non-negative Gauss-Newton (NGN) quadratic surrogate `ngnApprox` and gradient-descent
  surrogate `gdApprox`, together with their normal-equation / Sherman-Morrison derivation and
  unique global minimizers (`ngnStep` and `gdStep`).
* The deterministic NGN stepsize `ngnStepsize` and iterate sequence `ngnIter`.
* Non-negativity and conservatism of the NGN model relative to gradient descent.
* Exact range bounds for `ngnStepsize` under non-negativity and `L`-smoothness
  (`lemma:step_bounds`).
* Harmonic-mean connection with the `f^*`-agnostic Polyak stepsize (`agnosticPolyakStepsize`),
  limiting behavior as `σ → ∞` and `σ → 0⁺`, comparison with `apsMaxStepsize`, and
  boundedness vs divergence on the 1D quadratic model.

## Source correspondence

Read against `main.tex` (`arXiv:2407.04358`):

* `\label{eq:NGN-approx}`, `\label{eq:NGN_estimate}`: `ngnApprox`, `ngnApprox_nonneg`,
  `isMinOn_ngnApprox_iff`, `existsUnique_isMinOn_ngnApprox`, `shermanMorrison_rankOne_mulVec`,
  `rankOneNormalOp_solve_iff`.
* `\label{eq:GD_estimate}`: `gdApprox`, `isMinOn_gdApprox_iff`, `existsUnique_isMinOn_gdApprox`.
* `\label{eq:NGN-det-p}`, `\label{eq:NGN-det-gamma}`: `ngnStepsize`,
  `ngnStep`, `ngnIter`.
* `\label{lemma:step_bounds}`: `ngnStepsize_mem_Icc`, `ngnStepsize_ge_inv_add_inv`.
* `\label{eq:agnostic-PS}` and `\label{sec:polyak}`: `agnosticPolyakStepsize`,
  `apsMaxStepsize`, `ngnStepsize_eq_harmonic_mean`, `tendsto_ngnStepsize_atTop`,
  `tendsto_ngnStepsize_div_nhdsGT_zero`, `ngnIter_quad1d_bounded`,
  `gdIter_quad1d_unbounded`, `apsMaxIter_quad1d_unbounded`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04358

open Filter Matrix Set Topology
open scoped RealInnerProductSpace

section CoreDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Deterministic (or single-sample) NGN stepsize
`σ / (1 + (σ / (2 * f x)) * ‖g x‖ ^ 2)`. When `f x = 0`, totalized real division yields `σ`
(and if `f ≥ 0` is `L`-smooth, `f x = 0` forces `g x = 0`, so the step `γ • g x` is `0`). -/
@[expose] def ngnStepsize (σ : ℝ) (f : H → ℝ) (g : H → H) (x : H) : ℝ :=
  σ / (1 + (σ / (2 * f x)) * ‖g x‖ ^ 2)

/-- Defining formula for `ngnStepsize`. -/
theorem ngnStepsize_def (σ : ℝ) (f : H → ℝ) (g : H → H) (x : H) :
    ngnStepsize σ f g x = σ / (1 + (σ / (2 * f x)) * ‖g x‖ ^ 2) := rfl

/-- When `g x = 0`, `ngnStepsize σ f g x` simplifies to `σ`. -/
@[simp, grind =]
theorem ngnStepsize_of_grad_eq_zero (σ : ℝ) (f : H → ℝ) {g : H → H} {x : H} (hg : g x = 0) :
    ngnStepsize σ f g x = σ := by
  simp [ngnStepsize_def, hg]

/-- When `f x = 0`, `ngnStepsize σ f g x` evaluates to `σ` under totalized real division. -/
theorem ngnStepsize_of_obj_eq_zero (σ : ℝ) {f : H → ℝ} (g : H → H) {x : H} (hf : f x = 0) :
    ngnStepsize σ f g x = σ := by
  simp [ngnStepsize_def, hf]

/-- Non-negativity of `ngnStepsize` whenever `0 ≤ σ` and `0 ≤ f x`. -/
theorem ngnStepsize_nonneg {σ : ℝ} (hσ : 0 ≤ σ) {f : H → ℝ} {x : H} (hfx : 0 ≤ f x) (g : H → H) :
    0 ≤ ngnStepsize σ f g x := by
  rw [ngnStepsize_def]
  exact div_nonneg hσ (add_nonneg zero_le_one
    (mul_nonneg (div_nonneg hσ (mul_nonneg zero_le_two hfx)) (sq_nonneg _)))

/-- Upper bound `ngnStepsize σ f g x ≤ σ` whenever `0 ≤ σ` and `0 ≤ f x`. -/
theorem ngnStepsize_le {σ : ℝ} (hσ : 0 ≤ σ) {f : H → ℝ} {x : H} (hfx : 0 ≤ f x) (g : H → H) :
    ngnStepsize σ f g x ≤ σ := by
  rw [ngnStepsize_def]
  have hden : 1 ≤ 1 + (σ / (2 * f x)) * ‖g x‖ ^ 2 := by
    have : 0 ≤ (σ / (2 * f x)) * ‖g x‖ ^ 2 := by positivity
    linarith
  exact div_le_self hσ hden

/-- Positivity of `ngnStepsize` whenever `0 < σ` and `0 ≤ f x`. -/
theorem ngnStepsize_pos {σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {x : H} (hfx : 0 ≤ f x) (g : H → H) :
    0 < ngnStepsize σ f g x := by
  rw [ngnStepsize_def]
  have hden : 0 < 1 + (σ / (2 * f x)) * ‖g x‖ ^ 2 := by
    have : 0 ≤ (σ / (2 * f x)) * ‖g x‖ ^ 2 := by positivity
    linarith
  exact div_pos hσ hden

section NormedStepDefs

variable [NormedSpace ℝ H]

/-- Single NGN displacement `- ngnStepsize σ f g x • g x`. -/
@[expose] def ngnUpdateVec (σ : ℝ) (f : H → ℝ) (g : H → H) (x : H) : H :=
  -(ngnStepsize σ f g x) • g x

/-- Defining formula for `ngnUpdateVec`. -/
theorem ngnUpdateVec_def (σ : ℝ) (f : H → ℝ) (g : H → H) (x : H) :
    ngnUpdateVec σ f g x = -(ngnStepsize σ f g x) • g x := rfl

/-- Single deterministic NGN step `x - ngnStepsize σ f g x • g x`. -/
@[expose] def ngnStep (σ : ℝ) (f : H → ℝ) (g : H → H) (x : H) : H :=
  x - ngnStepsize σ f g x • g x

/-- Defining formula for `ngnStep`. -/
theorem ngnStep_def (σ : ℝ) (f : H → ℝ) (g : H → H) (x : H) :
    ngnStep σ f g x = x - ngnStepsize σ f g x • g x := rfl

/-- Link between `ngnStep` and `ngnUpdateVec`. -/
theorem ngnStep_eq_add_ngnUpdateVec (σ : ℝ) (f : H → ℝ) (g : H → H) (x : H) :
    ngnStep σ f g x = x + ngnUpdateVec σ f g x := by
  rw [ngnStep_def, ngnUpdateVec_def, neg_smul, sub_eq_add_neg]

/-- When `g x = 0`, `ngnStep σ f g x = x`. -/
@[simp, grind =]
theorem ngnStep_of_grad_eq_zero (σ : ℝ) (f : H → ℝ) {g : H → H} {x : H} (hg : g x = 0) :
    ngnStep σ f g x = x := by
  simp [ngnStep_def, hg]

/-- Deterministic NGN iterate sequence `x^{k+1} = ngnStep σ f g x^k`. -/
@[expose] def ngnIter (σ : ℝ) (f : H → ℝ) (g : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => ngnStep σ f g (ngnIter σ f g x₀ k)

/-- Initial iterate `ngnIter σ f g x₀ 0 = x₀`. -/
@[simp, grind =]
theorem ngnIter_zero (σ : ℝ) (f : H → ℝ) (g : H → H) (x₀ : H) :
    ngnIter σ f g x₀ 0 = x₀ := rfl

/-- Recursive step `ngnIter σ f g x₀ (k + 1)`. -/
@[simp, grind =]
theorem ngnIter_succ (σ : ℝ) (f : H → ℝ) (g : H → H) (x₀ : H) (k : ℕ) :
    ngnIter σ f g x₀ (k + 1) = ngnStep σ f g (ngnIter σ f g x₀ k) := rfl

end NormedStepDefs

/-- `f^*`-agnostic Polyak stepsize `f x / ‖g x‖^2`, implemented via `TauCeti.polyakStepsize`. -/
@[expose] def agnosticPolyakStepsize (f : H → ℝ) (g : H) (x : H) : ℝ :=
  TauCeti.polyakStepsize 1 0 f g x

/-- Defining formula for `agnosticPolyakStepsize`. -/
theorem agnosticPolyakStepsize_def (f : H → ℝ) (g : H) (x : H) :
    agnosticPolyakStepsize f g x = TauCeti.polyakStepsize 1 0 f g x := rfl

/-- Scalar evaluation of `agnosticPolyakStepsize`. -/
@[simp, grind =]
theorem agnosticPolyakStepsize_eq (f : H → ℝ) (g : H) (x : H) :
    agnosticPolyakStepsize f g x = f x / ‖g‖ ^ 2 := by
  rw [agnosticPolyakStepsize_def, TauCeti.polyakStepsize_def, sub_zero, one_mul]

/-- `f^*`-agnostic capped Polyak stepsize `APS_max` via `TauCeti.spsStepsize`. -/
@[expose] def apsMaxStepsize (c γ_b : ℝ) (f : H → ℝ) (g : H) (x : H) : ℝ :=
  TauCeti.spsStepsize c γ_b 0 f g x

/-- Defining formula for `apsMaxStepsize`. -/
theorem apsMaxStepsize_def (c γ_b : ℝ) (f : H → ℝ) (g : H) (x : H) :
    apsMaxStepsize c γ_b f g x = TauCeti.spsStepsize c γ_b 0 f g x := rfl

variable [InnerProductSpace ℝ H]

/-- Non-negative Gauss-Newton local quadratic model
`(√(f x) + ⟪g x / (2 * √(f x)), p⟫)^2 + (1 / (2 * σ)) * ‖p‖^2`. -/
@[expose] def ngnApprox (σ : ℝ) (f : H → ℝ) (g : H → H) (x p : H) : ℝ :=
  (Real.sqrt (f x) + ⟪g x, p⟫ / (2 * Real.sqrt (f x))) ^ 2 + (1 / (2 * σ)) * ‖p‖ ^ 2

/-- Defining formula for `ngnApprox`. -/
theorem ngnApprox_def (σ : ℝ) (f : H → ℝ) (g : H → H) (x p : H) :
    ngnApprox σ f g x p =
      (Real.sqrt (f x) + ⟪g x, p⟫ / (2 * Real.sqrt (f x))) ^ 2 + (1 / (2 * σ)) * ‖p‖ ^ 2 := rfl

/-- The NGN local surrogate `ngnApprox` is everywhere non-negative for `0 < σ`. -/
theorem ngnApprox_nonneg {σ : ℝ} (hσ : 0 < σ) (f : H → ℝ) (g : H → H) (x p : H) :
    0 ≤ ngnApprox σ f g x p := by
  rw [ngnApprox_def]
  positivity

/-- Standard first-order regularized gradient-descent surrogate
`f x + ⟪g x, p⟫ + (1 / (2 * γ)) * ‖p‖^2`. -/
@[expose] def gdApprox (γ : ℝ) (f : H → ℝ) (g : H → H) (x p : H) : ℝ :=
  f x + ⟪g x, p⟫ + (1 / (2 * γ)) * ‖p‖ ^ 2

/-- Defining formula for `gdApprox`. -/
theorem gdApprox_def (γ : ℝ) (f : H → ℝ) (g : H → H) (x p : H) :
    gdApprox γ f g x p = f x + ⟪g x, p⟫ + (1 / (2 * γ)) * ‖p‖ ^ 2 := rfl

end CoreDefs

section DerivationAndMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinate-free normal-equation solution for the rank-one damped system
`⟪u, p⟫ • u + (2 * σ)⁻¹ • p = -(r • u)` on any real inner product space (`0 < σ`). -/
theorem rankOneNormalOp_solve_iff {σ : ℝ} (hσ : 0 < σ) (r : ℝ) (u p : H) :
    ⟪u, p⟫ • u + (2 * σ)⁻¹ • p = -(r • u) ↔
      p = -((2 * σ * r) / (1 + 2 * σ * ‖u‖ ^ 2)) • u := by
  have hden : 0 < 1 + 2 * σ * ‖u‖ ^ 2 := by positivity
  have hden_ne : 1 + 2 * σ * ‖u‖ ^ 2 ≠ 0 := hden.ne'
  have h2σ : 2 * σ ≠ 0 := (mul_pos two_pos hσ).ne'
  constructor
  · intro hp
    have hin : ⟪u, ⟪u, p⟫ • u + (2 * σ)⁻¹ • p⟫ = ⟪u, -(r • u)⟫ := by rw [hp]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
    have hup : ⟪u, p⟫ = -((2 * σ * r * ‖u‖ ^ 2) / (1 + 2 * σ * ‖u‖ ^ 2)) := by
      have hfac : (‖u‖ ^ 2 + (2 * σ)⁻¹) * ⟪u, p⟫ = -(r * ‖u‖ ^ 2) := by linarith
      have hpos : 0 < ‖u‖ ^ 2 + (2 * σ)⁻¹ := by positivity
      apply mul_left_cancel₀ hpos.ne'
      rw [hfac]
      field_simp [h2σ, hden_ne]
      ring
    have hsmul : (2 * σ)⁻¹ • p = -(r • u) - ⟪u, p⟫ • u := eq_sub_of_add_eq' hp
    have hp_eq : p = (2 * σ) • (-(r • u) - ⟪u, p⟫ • u) := by
      rw [← hsmul, smul_smul, mul_inv_cancel₀ h2σ, one_smul]
    rw [hp_eq, hup, smul_sub, smul_neg, smul_smul, smul_smul, ← neg_smul, ← sub_smul]
    congr 1
    field_simp [h2σ, hden_ne]
    ring
  · intro hp
    rw [hp, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      smul_neg, smul_smul, neg_smul]
    have hc : (2 * σ * r / (1 + 2 * σ * ‖u‖ ^ 2) * ‖u‖ ^ 2) +
        (2 * σ)⁻¹ * (2 * σ * r / (1 + 2 * σ * ‖u‖ ^ 2)) = r := by
      field_simp [h2σ, hden_ne]
      ring
    calc -((2 * σ * r / (1 + 2 * σ * ‖u‖ ^ 2) * ‖u‖ ^ 2) • u) +
          -(((2 * σ)⁻¹ * (2 * σ * r / (1 + 2 * σ * ‖u‖ ^ 2))) • u)
        = -(((2 * σ * r / (1 + 2 * σ * ‖u‖ ^ 2) * ‖u‖ ^ 2) +
            (2 * σ)⁻¹ * (2 * σ * r / (1 + 2 * σ * ‖u‖ ^ 2))) • u) := by module
      _ = -(r • u) := by rw [hc]

/-- Matrix Sherman-Morrison derivation of the NGN normal-equation step on `Fin d → ℝ`,
established via `Matrix.sherman_morrison_inv` from `PaperLib.LinearAlgebra.Matrix.Woodbury`. -/
theorem shermanMorrison_rankOne_mulVec {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (r : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ((1 / (2 * σ)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        Matrix.vecMulVec u.ofLp u.ofLp)⁻¹ *ᵥ (-(r • u.ofLp)) =
      -((2 * σ * r) / (1 + 2 * σ * ‖u‖ ^ 2)) • u.ofLp := by
  let A₁ : Matrix (Fin d) (Fin d) ℝ := (1 / (2 * σ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have h2σ : 2 * σ ≠ 0 := (mul_pos two_pos hσ).ne'
  have hA₁ : IsUnit A₁ := by
    have hsm : A₁ = ((2 * σ)⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp [A₁, one_div]
    rw [hsm, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact IsUnit.pow _ (inv_ne_zero h2σ).isUnit
  have hA₁_inv : A₁⁻¹ = (2 * σ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [A₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, one_div]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, mul_one]; field_simp [hσ.ne']
    · simp [hij]
  have hnorm : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hden : 0 < 1 + 2 * σ * ‖u‖ ^ 2 := by positivity
  have hAu : A₁⁻¹ *ᵥ u.ofLp = (2 * σ) • u.ofLp := by
    rw [hA₁_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
  have huA : u.ofLp ᵥ* A₁⁻¹ = (2 * σ) • u.ofLp := by
    rw [hA₁_inv, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hd : 1 + u.ofLp ⬝ᵥ (A₁⁻¹ *ᵥ u.ofLp) ≠ 0 := by
    rw [hAu, dotProduct_smul, smul_eq_mul, hnorm]
    linarith
  have hsm : (A₁ + Matrix.vecMulVec u.ofLp u.ofLp)⁻¹ =
      A₁⁻¹ - (1 + 2 * σ * ‖u‖ ^ 2)⁻¹ •
        Matrix.vecMulVec ((2 * σ) • u.ofLp) ((2 * σ) • u.ofLp) := by
    rw [Matrix.sherman_morrison_inv hA₁ hd, hAu, huA, dotProduct_smul, smul_eq_mul, hnorm,
      mul_comm (2 * σ)]
  change (A₁ + Matrix.vecMulVec u.ofLp u.ofLp)⁻¹ *ᵥ (-(r • u.ofLp)) = _
  rw [hsm, Matrix.sub_mulVec, Matrix.smul_mulVec, hA₁_inv, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  ext i
  have hdot : ((2 * σ) • u.ofLp) ⬝ᵥ (-(r • u.ofLp)) = -(2 * σ * r * ‖u‖ ^ 2) := by
    rw [smul_dotProduct, dotProduct_neg, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnorm]
    ring
  have hvmv : (Matrix.vecMulVec ((2 * σ) • u.ofLp) ((2 * σ) • u.ofLp) *ᵥ (-(r • u.ofLp))) i =
      (2 * σ * u.ofLp i) * (((2 * σ) • u.ofLp) ⬝ᵥ (-(r • u.ofLp))) := by
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Pi.neg_apply, mul_assoc, ← Finset.mul_sum]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  rw [hvmv, hdot]
  field_simp [hden.ne']
  ring

/-- Exact quadratic excess of the NGN surrogate `ngnApprox σ f g x` around `ngnUpdateVec`
when `0 < σ` and `0 < f x` (or `f x = 0` with `g x = 0`). -/
theorem ngnApprox_sub_ngnUpdateVec {σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H} {x : H}
    (hf : 0 < f x ∨ (f x = 0 ∧ g x = 0)) (p : H) :
    ngnApprox σ f g x p - ngnApprox σ f g x (ngnUpdateVec σ f g x) =
      (⟪g x, p - ngnUpdateVec σ f g x⟫ / (2 * Real.sqrt (f x))) ^ 2 +
        (1 / (2 * σ)) * ‖p - ngnUpdateVec σ f g x‖ ^ 2 := by
  set pStar := ngnUpdateVec σ f g x
  rcases hf with hpos | ⟨hf0, hg0⟩
  · have hsr : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hpos.le
    set r : ℝ := Real.sqrt (f x)
    set u : H := (1 / (2 * r)) • g x
    have hngn_pStar : pStar = -((2 * σ * r) / (1 + 2 * σ * ‖u‖ ^ 2)) • u := by
      rw [show pStar = ngnUpdateVec σ f g x from rfl, ngnUpdateVec_def, ngnStepsize_def]
      have hu_norm : ‖u‖ ^ 2 = ‖g x‖ ^ 2 / (4 * f x) := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow,
          mul_pow, hsq]
        ring
      dsimp only [u]
      rw [hu_norm, smul_smul]
      congr 1
      field_simp [hpos.ne', hsr]
      ring
    have hnormEq : ⟪u, pStar⟫ • u + (2 * σ)⁻¹ • pStar = -(r • u) :=
      (rankOneNormalOp_solve_iff hσ r u pStar).2 hngn_pStar
    have horth : (r + ⟪u, pStar⟫) * ⟪u, p - pStar⟫ + (2 * σ)⁻¹ * ⟪pStar, p - pStar⟫ = 0 := by
      have hin := congrArg (fun v ↦ ⟪v, p - pStar⟫) hnormEq
      simp only [inner_add_left, real_inner_smul_left, inner_neg_left] at hin
      linarith
    have hu_in : ∀ w : H, ⟪u, w⟫ = ⟪g x, w⟫ / (2 * r) := fun w ↦ by
      dsimp only [u]
      rw [real_inner_smul_left, one_div, inv_mul_eq_div]
    have hexp_norm : ‖p‖ ^ 2 - ‖pStar‖ ^ 2 =
        2 * ⟪pStar, p - pStar⟫ + ‖p - pStar‖ ^ 2 := by
      have h := norm_add_sq_real pStar (p - pStar)
      rw [add_sub_cancel] at h
      linarith
    have hexp_lin : (r + ⟪u, p⟫) ^ 2 - (r + ⟪u, pStar⟫) ^ 2 =
        2 * (r + ⟪u, pStar⟫) * ⟪u, p - pStar⟫ + ⟪u, p - pStar⟫ ^ 2 := by
      have hlin : ⟪u, p⟫ = ⟪u, pStar⟫ + ⟪u, p - pStar⟫ := by
        rw [← inner_add_right, add_sub_cancel]
      rw [hlin]
      ring
    rw [ngnApprox_def, ngnApprox_def, ← hu_in p, ← hu_in pStar, ← hu_in (p - pStar)]
    calc (r + ⟪u, p⟫) ^ 2 + 1 / (2 * σ) * ‖p‖ ^ 2 -
          ((r + ⟪u, pStar⟫) ^ 2 + 1 / (2 * σ) * ‖pStar‖ ^ 2)
        = ((r + ⟪u, p⟫) ^ 2 - (r + ⟪u, pStar⟫) ^ 2) +
            (1 / (2 * σ)) * (‖p‖ ^ 2 - ‖pStar‖ ^ 2) := by ring
      _ = 2 * ((r + ⟪u, pStar⟫) * ⟪u, p - pStar⟫ + (2 * σ)⁻¹ * ⟪pStar, p - pStar⟫) +
            ⟪u, p - pStar⟫ ^ 2 + 1 / (2 * σ) * ‖p - pStar‖ ^ 2 := by
          rw [hexp_lin, hexp_norm]; ring
      _ = ⟪u, p - pStar⟫ ^ 2 + 1 / (2 * σ) * ‖p - pStar‖ ^ 2 := by
          rw [horth, mul_zero, zero_add]
  · have hpStar : pStar = 0 := by simp [pStar, ngnUpdateVec_def, hg0]
    rw [hpStar, sub_zero, ngnApprox_def, ngnApprox_def, hf0, hg0]
    simp

/-- Global optimality characterization: `ngnUpdateVec σ f g x` is the unique global minimizer
of `ngnApprox σ f g x` whenever `0 < σ` and either `0 < f x` or `f x = 0 ∧ g x = 0`. -/
theorem isMinOn_ngnApprox_iff {σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H} {x : H}
    (hf : 0 < f x ∨ (f x = 0 ∧ g x = 0)) (p : H) :
    IsMinOn (ngnApprox σ f g x) univ p ↔ p = ngnUpdateVec σ f g x := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle : ngnApprox σ f g x p ≤ ngnApprox σ f g x (ngnUpdateVec σ f g x) :=
      hmin (ngnUpdateVec σ f g x)
    have hex := ngnApprox_sub_ngnUpdateVec hσ hf p
    have hnorm : (1 / (2 * σ)) * ‖p - ngnUpdateVec σ f g x‖ ^ 2 ≤ 0 := by
      have hsq : 0 ≤ (⟪g x, p - ngnUpdateVec σ f g x⟫ / (2 * Real.sqrt (f x))) ^ 2 :=
        sq_nonneg _
      linarith
    have hzero : ‖p - ngnUpdateVec σ f g x‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hnorm (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (p - ngnUpdateVec σ f g x)]))
  · rintro rfl q
    have hex := ngnApprox_sub_ngnUpdateVec hσ hf q
    have hpos : 0 ≤ (⟪g x, q - ngnUpdateVec σ f g x⟫ / (2 * Real.sqrt (f x))) ^ 2 +
        (1 / (2 * σ)) * ‖q - ngnUpdateVec σ f g x‖ ^ 2 := by positivity
    linarith

/-- Existence and uniqueness of the global minimizer of `ngnApprox σ f g x`. -/
theorem existsUnique_isMinOn_ngnApprox {σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H} {x : H}
    (hf : 0 < f x ∨ (f x = 0 ∧ g x = 0)) :
    ∃! p : H, IsMinOn (ngnApprox σ f g x) univ p :=
  ⟨ngnUpdateVec σ f g x, (isMinOn_ngnApprox_iff hσ hf _).2 rfl,
    fun _ hp ↦ (isMinOn_ngnApprox_iff hσ hf _).1 hp⟩

/-- Global optimality characterization for the GD local quadratic model `gdApprox`. -/
theorem isMinOn_gdApprox_iff {γ : ℝ} (hγ : 0 < γ) (f : H → ℝ) (g : H → H) (x p : H) :
    IsMinOn (gdApprox γ f g x) univ p ↔ p = -γ • g x := by
  have hex : ∀ q : H, gdApprox γ f g x q - gdApprox γ f g x (-γ • g x) =
      (1 / (2 * γ)) * ‖q - (-γ • g x)‖ ^ 2 := fun q ↦ by
    have hq : ‖q‖ ^ 2 - ‖-γ • g x‖ ^ 2 =
        2 * ⟪(-γ) • g x, q - (-γ • g x)⟫ + ‖q - (-γ • g x)‖ ^ 2 := by
      have h := norm_add_sq_real (-γ • g x) (q - (-γ • g x))
      rw [add_sub_cancel] at h
      linarith
    have hin : ⟪g x, q⟫ - ⟪g x, -γ • g x⟫ = ⟪g x, q - (-γ • g x)⟫ := by
      rw [← inner_sub_right]
    have h2γ : 2 * γ ≠ 0 := (mul_pos two_pos hγ).ne'
    rw [gdApprox_def, gdApprox_def]
    calc f x + ⟪g x, q⟫ + 1 / (2 * γ) * ‖q‖ ^ 2 -
          (f x + ⟪g x, -γ • g x⟫ + 1 / (2 * γ) * ‖-γ • g x‖ ^ 2)
        = ⟪g x, q - (-γ • g x)⟫ + (1 / (2 * γ)) * (‖q‖ ^ 2 - ‖-γ • g x‖ ^ 2) := by linarith
      _ = ⟪g x, q - (-γ • g x)⟫ + (1 / (2 * γ)) *
            (2 * ⟪(-γ) • g x, q - (-γ • g x)⟫ + ‖q - (-γ • g x)‖ ^ 2) := by rw [hq]
      _ = (1 / (2 * γ)) * ‖q - (-γ • g x)‖ ^ 2 := by
            rw [real_inner_smul_left]
            field_simp [h2γ]
            ring
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := sub_nonpos.2 (hmin (-γ • g x))
    rw [hex] at hle
    have hzero : ‖p - (-γ • g x)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (p - (-γ • g x))]))
  · rintro rfl q
    have hnn := sub_nonneg.1 (by rw [hex q]; positivity)
    exact hnn

/-- Existence and uniqueness of the global minimizer of `gdApprox γ f g x`. -/
theorem existsUnique_isMinOn_gdApprox {γ : ℝ} (hγ : 0 < γ) (f : H → ℝ) (g : H → H) (x : H) :
    ∃! p : H, IsMinOn (gdApprox γ f g x) univ p :=
  ⟨-γ • g x, (isMinOn_gdApprox_iff hγ f g x _).2 rfl,
    fun _ hp ↦ (isMinOn_gdApprox_iff hγ f g x _).1 hp⟩

/-- Conservatism of NGN relative to constant-stepsize GD (`γ = σ`):
the NGN step norm never exceeds the GD step norm, whereas `gdApprox` can take negative values
when `‖g x‖ ^ 2 > 2 * f x / σ` while `ngnApprox` remains everywhere non-negative. -/
theorem norm_ngnUpdateVec_le_gd {σ : ℝ} (hσ : 0 ≤ σ) {f : H → ℝ} {x : H} (hfx : 0 ≤ f x)
    (g : H → H) : ‖ngnUpdateVec σ f g x‖ ≤ ‖-σ • g x‖ := by
  rw [ngnUpdateVec_def, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (ngnStepsize_nonneg hσ hfx g), Real.norm_eq_abs, abs_neg, abs_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_right (ngnStepsize_le hσ hfx g) (norm_nonneg _)

/-- At its minimizer `-γ • g x`, `gdApprox` is strictly negative
whenever `2 * f x < γ * ‖g x‖ ^ 2`. -/
theorem gdApprox_min_neg_iff {γ : ℝ} (hγ : 0 < γ) (f : H → ℝ) (g : H → H) (x : H) :
    gdApprox γ f g x (-γ • g x) < 0 ↔ 2 * f x < γ * ‖g x‖ ^ 2 := by
  rw [gdApprox_def, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have h2γ : 2 * γ ≠ 0 := (mul_pos two_pos hγ).ne'
  have heq : f x + -(γ * ‖g x‖ ^ 2) + 1 / (2 * γ) * (γ ^ 2 * ‖g x‖ ^ 2) =
      f x - (γ / 2) * ‖g x‖ ^ 2 := by
    field_simp [h2γ]
    ring
  rw [heq, sub_lt_zero]
  constructor <;> intro h <;> linarith

end DerivationAndMinimizer

section StepBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Self-bounding gradient inequality for nonnegative `L`-smooth functions (`0 ≤ L`),
covering both `0 < L` and `L = 0`. -/
theorem norm_grad_sq_le_two_mul_of_nonneg {L : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (x : H) :
    ‖g x‖ ^ 2 ≤ 2 * L * f x := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hgx : g x = 0 := by
      by_contra hne
      have hgn : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
      have hdesc : ∀ t : ℝ, f (x - t • g x) ≤ f x - t * ‖g x‖ ^ 2 := fun t ↦ by
        have h := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - t • g x)
        rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, ← hL0] at h
        linarith
      have ht := hdesc ((f x + 1) / ‖g x‖ ^ 2)
      have hmul : (f x + 1) / ‖g x‖ ^ 2 * ‖g x‖ ^ 2 = f x + 1 :=
        div_mul_cancel₀ _ hgn.ne'
      linarith [hf_nonneg (x - ((f x + 1) / ‖g x‖ ^ 2) • g x)]
    simp [hgx, ← hL0]
  · simpa only [sub_zero] using
      TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
        (hsmooth.apply_le_add_inner_add_div_norm_sq x) hf_nonneg

/-- For a nonnegative `L`-smooth function, `f x = 0` forces `g x = 0`. -/
theorem grad_eq_zero_of_obj_eq_zero {L : ℝ} {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y)
    {x : H} (hfx : f x = 0) : g x = 0 := by
  have h := norm_grad_sq_le_two_mul_of_nonneg hsmooth hf_nonneg x
  rw [hfx, mul_zero] at h
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg (g x)])

/-- **Lemma `step_bounds`:** Suppose `f : H → ℝ` is non-negative and `L`-smooth
(`TauCeti.HasLipschitzGrad L f g`). Then for every `σ > 0` and `x : H`,
`σ / (1 + σ * L) ≤ ngnStepsize σ f g x ≤ σ`. -/
theorem ngnStepsize_mem_Icc {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (x : H) :
    ngnStepsize σ f g x ∈ Icc (σ / (1 + σ * L)) σ := by
  refine ⟨?_, ngnStepsize_le hσ.le (hf_nonneg x) g⟩
  rw [ngnStepsize_def]
  have hL : 0 ≤ L := hsmooth.nonneg
  have hden_pos : 0 < 1 + (σ / (2 * f x)) * ‖g x‖ ^ 2 := by
    have : 0 ≤ (σ / (2 * f x)) * ‖g x‖ ^ 2 :=
      mul_nonneg (div_nonneg hσ.le (by linarith [hf_nonneg x])) (sq_nonneg _)
    linarith
  refine div_le_div_of_nonneg_left hσ.le hden_pos ?_
  rcases (hf_nonneg x).eq_or_lt with hfx0 | hfx_pos
  · have hgx0 : g x = 0 := grad_eq_zero_of_obj_eq_zero hsmooth hf_nonneg hfx0.symm
    simp only [hgx0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, le_add_iff_nonneg_right]
    exact mul_nonneg hσ.le hL
  · have hself := norm_grad_sq_le_two_mul_of_nonneg hsmooth hf_nonneg x
    have hdiv : ‖g x‖ ^ 2 / (2 * f x) ≤ L := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hmul : (σ / (2 * f x)) * ‖g x‖ ^ 2 ≤ σ * L := by
      calc (σ / (2 * f x)) * ‖g x‖ ^ 2 = σ * (‖g x‖ ^ 2 / (2 * f x)) := by ring
        _ ≤ σ * L := mul_le_mul_of_nonneg_left hdiv hσ.le
    linarith

/-- Lower-bound rewrite `σ / (1 + σ * L) = 1 / (L + σ⁻¹)` for `σ > 0` and `0 ≤ L`. -/
theorem div_one_add_mul_eq_inv_add_inv {L σ : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    σ / (1 + σ * L) = 1 / (L + σ⁻¹) := by
  have hden : 0 < L + σ⁻¹ := add_pos_of_nonneg_of_pos hL (inv_pos.2 hσ)
  field_simp [hσ.ne', hden.ne']
  ring

/-- Equivalent `1 / (L + σ⁻¹)` lower bound form of `lemma:step_bounds`. -/
theorem ngnStepsize_ge_inv_add_inv {L σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hf_nonneg : ∀ y : H, 0 ≤ f y) (x : H) :
    1 / (L + σ⁻¹) ≤ ngnStepsize σ f g x := by
  rw [← div_one_add_mul_eq_inv_add_inv hσ hsmooth.nonneg]
  exact (ngnStepsize_mem_Icc hσ hsmooth hf_nonneg x).1

end StepBounds

section PolyakConnection

variable {H : Type*} [NormedAddCommGroup H]

/-- **Harmonic-mean representation (`sec:polyak`):** for `σ > 0`, `f x > 0`, and `g x ≠ 0`,
`ngnStepsize σ f g x` is the harmonic mean of `σ / 2` and `agnosticPolyakStepsize f (g x) x`. -/
theorem ngnStepsize_eq_harmonic_mean {σ : ℝ} (hσ : 0 < σ) {f : H → ℝ} {g : H → H} {x : H}
    (hfx : 0 < f x) (hgx : g x ≠ 0) :
    ngnStepsize σ f g x = 2 / (1 / (σ / 2) + 1 / agnosticPolyakStepsize f (g x) x) := by
  have hgn : ‖g x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hgx)
  have haps : agnosticPolyakStepsize f (g x) x ≠ 0 := by
    rw [agnosticPolyakStepsize_eq]
    exact div_ne_zero hfx.ne' hgn
  rw [ngnStepsize_def, agnosticPolyakStepsize_eq]
  field_simp [hσ.ne', hfx.ne', hgn, haps]

/-- Limiting behavior as `σ → ∞`: `ngnStepsize σ f g x` converges to twice the
`f^*`-agnostic Polyak stepsize when `f x > 0` and `g x ≠ 0`. -/
theorem tendsto_ngnStepsize_atTop {f : H → ℝ} {g : H → H} {x : H}
    (hfx : 0 < f x) (hgx : g x ≠ 0) :
    Tendsto (fun σ ↦ ngnStepsize σ f g x) atTop (𝓝 (2 * agnosticPolyakStepsize f (g x) x)) := by
  have hgn : ‖g x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hgx)
  let a : ℝ := ‖g x‖ ^ 2 / (2 * f x)
  have ha : 0 < a := div_pos (sq_pos_of_pos (norm_pos_iff.2 hgx)) (by positivity)
  have hrew : ∀ᶠ σ in atTop, ngnStepsize σ f g x = (σ⁻¹ + a)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    rw [ngnStepsize_def]
    dsimp only [a]
    field_simp [hσ.ne', hfx.ne']
  have hlim : Tendsto (fun σ : ℝ ↦ (σ⁻¹ + a)⁻¹) atTop (𝓝 ((0 + a)⁻¹)) :=
    (tendsto_inv_atTop_zero.add_const a).inv₀ (by linarith)
  have htarget : (0 + a)⁻¹ = 2 * agnosticPolyakStepsize f (g x) x := by
    rw [zero_add, agnosticPolyakStepsize_eq]
    dsimp only [a]
    field_simp [hfx.ne', hgn]
  exact (tendsto_congr' hrew).2 (htarget ▸ hlim)

/-- Small-`σ` behavior as `σ → 0⁺`: `ngnStepsize σ f g x / σ → 1` and `ngnStepsize σ f g x → 0`. -/
theorem tendsto_ngnStepsize_div_nhdsGT_zero (f : H → ℝ) (g : H → H) (x : H) :
    Tendsto (fun σ ↦ ngnStepsize σ f g x / σ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun σ ↦ ngnStepsize σ f g x) (𝓝[>] 0) (𝓝 0) := by
  let b : ℝ := ‖g x‖ ^ 2 / (2 * f x)
  have hrew1 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ngnStepsize σ f g x / σ = (1 + σ * b)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : σ ≠ 0 := ne_of_gt hσ
    rw [ngnStepsize_def]
    dsimp only [b]
    field_simp [hσ']
  have hlim0 : Tendsto (fun σ : ℝ ↦ (1 + σ * b)⁻¹) (𝓝 0) (𝓝 ((1 + 0 * b)⁻¹)) :=
    ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).inv₀ (by norm_num)
  have hlim1 : Tendsto (fun σ : ℝ ↦ (1 + σ * b)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using hlim0.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun σ ↦ ngnStepsize σ f g x / σ) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_congr' hrew1).2 hlim1
  have hrew2 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ngnStepsize σ f g x = σ * (ngnStepsize σ f g x / σ) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    field_simp [ne_of_gt hσ]
  have h2 : Tendsto (fun σ ↦ ngnStepsize σ f g x) (𝓝[>] 0) (𝓝 (0 * 1)) :=
    (tendsto_congr' hrew2).2 ((tendsto_id.mono_left nhdsWithin_le_nhds).mul h1)
  exact ⟨h1, by simpa using h2⟩

/-- On the 1D quadratic `f(x) = (λ / 2) * (x - xStar)^2 + fStar` (`λ > 0`, `fStar ≥ 0`),
NGN iterates remain uniformly bounded for **every** `σ > 0`:
`|x^k - xStar| ≤ max |x₀ - xStar| (Real.sqrt (2 * fStar * σ))`. -/
theorem ngnIter_quad1d_bounded {lam σ fStar xStar x₀ : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) (hfStar : 0 ≤ fStar) (k : ℕ) :
    let f : ℝ → ℝ := fun x ↦ lam / 2 * (x - xStar) ^ 2 + fStar
    let g : ℝ → ℝ := fun x ↦ lam * (x - xStar)
    |ngnIter σ f g x₀ k - xStar| ≤ max |x₀ - xStar| (Real.sqrt (2 * fStar * σ)) := by
  intro f g
  have hf_nonneg : ∀ y : ℝ, 0 ≤ f y := fun y ↦
    add_nonneg (mul_nonneg (div_nonneg hlam.le zero_le_two) (sq_nonneg _)) hfStar
  have hone : ∀ x : ℝ, |ngnStep σ f g x - xStar| ≤ max |x - xStar| (Real.sqrt (2 * fStar * σ)) :=
    fun x ↦ by
      set γ := ngnStepsize σ f g x
      have hstep : ngnStep σ f g x - xStar = (1 - γ * lam) * (x - xStar) := by
        rw [ngnStep_def]
        dsimp only [g, γ]
        rw [smul_eq_mul]
        ring
      have hγ_nonneg : 0 ≤ γ := ngnStepsize_nonneg hσ.le (hf_nonneg x) g
      have hγ_le_σ : γ ≤ σ := ngnStepsize_le hσ.le (hf_nonneg x) g
      rcases eq_or_ne (x - xStar) 0 with hx | hx
      · have h0 : ngnStep σ f g x - xStar = 0 := by rw [hstep, hx, mul_zero]
        rw [h0, abs_zero]
        exact le_max_of_le_left (abs_nonneg _)
      · have hd_pos : 0 < |x - xStar| := abs_pos.2 hx
        have hsq_pos : 0 < (x - xStar) ^ 2 := sq_pos_iff.2 hx
        have hfx_pos : 0 < f x := by
          have : 0 < lam / 2 * (x - xStar) ^ 2 := mul_pos (by positivity) hsq_pos
          dsimp only [f]
          linarith
        have hupper : γ * (lam * (x - xStar)) ^ 2 ≤ 2 * f x := by
          have hsub : 0 < (σ / (2 * f x)) * (lam * (x - xStar)) ^ 2 := by
            have : lam * (x - xStar) ≠ 0 := mul_ne_zero hlam.ne' hx
            positivity
          have hle : (σ / (2 * f x)) * (lam * (x - xStar)) ^ 2 ≤
              1 + (σ / (2 * f x)) * (lam * (x - xStar)) ^ 2 := by linarith
          have hdef : γ = σ / (1 + (σ / (2 * f x)) * (lam * (x - xStar)) ^ 2) := by
            simp only [γ, ngnStepsize_def, g, Real.norm_eq_abs, sq_abs]
          rw [hdef]
          calc σ / (1 + (σ / (2 * f x)) * (lam * (x - xStar)) ^ 2) * (lam * (x - xStar)) ^ 2
              = σ * ((lam * (x - xStar)) ^ 2 /
                  (1 + (σ / (2 * f x)) * (lam * (x - xStar)) ^ 2)) := by ring
            _ ≤ σ * ((lam * (x - xStar)) ^ 2 /
                  ((σ / (2 * f x)) * (lam * (x - xStar)) ^ 2)) := by
                  exact mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left (sq_nonneg _) hsub hle) hσ.le
            _ = 2 * f x := by
                  have hne0 : (lam * (x - xStar)) ^ 2 ≠ 0 :=
                    pow_ne_zero 2 (mul_ne_zero hlam.ne' hx)
                  field_simp [hσ.ne', hfx_pos.ne', hne0]
        have hγlam_le : γ * lam ≤ 1 + 2 * fStar / (lam * (x - xStar) ^ 2) := by
          have hden_pos : 0 < lam * (x - xStar) ^ 2 := mul_pos hlam hsq_pos
          have h2fx : 2 * f x = lam * (x - xStar) ^ 2 + 2 * fStar := by
            dsimp only [f]; ring
          have h1 : γ * lam * (lam * (x - xStar) ^ 2) = γ * (lam * (x - xStar)) ^ 2 := by ring
          have h2 : γ * lam * (lam * (x - xStar) ^ 2) ≤ lam * (x - xStar) ^ 2 + 2 * fStar := by
            linarith
          have hdiv : γ * lam ≤ (lam * (x - xStar) ^ 2 + 2 * fStar) / (lam * (x - xStar) ^ 2) :=
            (le_div_iff₀ hden_pos).2 h2
          have hsplit : (lam * (x - xStar) ^ 2 + 2 * fStar) / (lam * (x - xStar) ^ 2) =
              1 + 2 * fStar / (lam * (x - xStar) ^ 2) := by
            field_simp [hden_pos.ne']
          linarith [hdiv, hsplit]
        by_cases h2 : γ * lam ≤ 2
        · have habs : |1 - γ * lam| ≤ 1 :=
            abs_le.2 ⟨by linarith, by linarith [mul_nonneg hγ_nonneg hlam.le]⟩
          rw [hstep, abs_mul]
          exact le_max_of_le_left (mul_le_of_le_one_left hd_pos.le habs)
        · push Not at h2
          have hpos_fac : 0 < γ * lam - 1 := by linarith
          have hrew : |ngnStep σ f g x - xStar| = (γ * lam - 1) * |x - xStar| := by
            rw [hstep, abs_mul, abs_of_neg (by linarith : 1 - γ * lam < 0), neg_sub]
          rw [hrew]
          have h1 : (γ * lam - 1) * |x - xStar| ≤ (σ * lam - 1) * |x - xStar| :=
            mul_le_mul_of_nonneg_right (by nlinarith) hd_pos.le
          have h2' : (γ * lam - 1) * |x - xStar| ≤ 2 * fStar / (lam * |x - xStar|) := by
            have hsub : γ * lam - 1 ≤ 2 * fStar / (lam * (x - xStar) ^ 2) := by linarith
            calc (γ * lam - 1) * |x - xStar|
                ≤ (2 * fStar / (lam * (x - xStar) ^ 2)) * |x - xStar| :=
                    mul_le_mul_of_nonneg_right hsub hd_pos.le
              _ = 2 * fStar / (lam * |x - xStar|) := by
                    rw [← sq_abs (x - xStar)]
                    field_simp [hlam.ne', hd_pos.ne']
          have hsq : ((γ * lam - 1) * |x - xStar|) ^ 2 ≤ 2 * fStar * σ := by
            have hmul := mul_le_mul h1 h2' (by positivity) (by nlinarith)
            have hsimp : (σ * lam - 1) * |x - xStar| * (2 * fStar / (lam * |x - xStar|)) =
                2 * fStar * ((σ * lam - 1) / lam) := by
              field_simp [hlam.ne', hd_pos.ne']
            have hle_σ : (σ * lam - 1) / lam ≤ σ := by
              rw [div_le_iff₀ hlam]
              linarith
            calc ((γ * lam - 1) * |x - xStar|) ^ 2
                ≤ 2 * fStar * ((σ * lam - 1) / lam) := by nlinarith
              _ ≤ 2 * fStar * σ := mul_le_mul_of_nonneg_left hle_σ (by positivity)
          exact le_max_of_le_right (Real.le_sqrt_of_sq_le hsq)
  induction k with
  | zero => simp only [ngnIter_zero]; exact le_max_left _ _
  | succ n ih =>
    rw [ngnIter_succ]
    refine (hone _).trans (max_le ih (le_max_right _ _))

/-- Contrast on the 1D quadratic `f(x) = (λ / 2) * (x - xStar)^2 + fStar` (`λ > 0`):
constant-stepsize GD `x^{k+1} = x^k - γ * λ * (x^k - xStar)` diverges exponentially whenever
`γ > 2 / λ` and `x₀ ≠ xStar`. -/
theorem gdIter_quad1d_unbounded {lam γ xStar x₀ : ℝ}
    (hlam : 0 < lam) (hγ : 2 / lam < γ) (hx₀ : x₀ ≠ xStar) :
    Tendsto (fun k : ℕ ↦
      |(fun x ↦ x - γ * (lam * (x - xStar)))^[k] x₀ - xStar|) atTop atTop := by
  have hr : 1 < |1 - γ * lam| := by
    have hmul : 2 < γ * lam := (div_lt_iff₀ hlam).1 hγ
    rw [abs_of_neg (by linarith)]
    linarith
  have heq : ∀ k : ℕ,
      (fun x ↦ x - γ * (lam * (x - xStar)))^[k] x₀ - xStar =
        (1 - γ * lam) ^ k * (x₀ - xStar) := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', show ∀ y : ℝ, y - γ * (lam * (y - xStar)) - xStar =
        (1 - γ * lam) * (y - xStar) by intro y; ring, ih]
      ring
  have hnorm : (fun k : ℕ ↦
      |(fun x ↦ x - γ * (lam * (x - xStar)))^[k] x₀ - xStar|) =
      fun k : ℕ ↦ |1 - γ * lam| ^ k * |x₀ - xStar| := by
    ext k
    rw [heq k, abs_mul, abs_pow]
  rw [hnorm]
  have hd : 0 < |x₀ - xStar| := abs_pos.2 (sub_ne_zero.2 hx₀)
  exact (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hd

/-- Contrast on the 1D quadratic with `fStar = 0`: `APS_max` diverges exponentially whenever
`0 < c < 1 / 4`, `1 / (2 * c * lam) ≤ γ_b`, and `x₀ ≠ xStar`. -/
theorem apsMaxIter_quad1d_unbounded {lam c γ_b xStar x₀ : ℝ}
    (hlam : 0 < lam) (hc₀ : 0 < c) (hc : c < 1 / 4) (hγb : 1 / (2 * c * lam) ≤ γ_b)
    (hx₀ : x₀ ≠ xStar) :
    let f : ℝ → ℝ := fun x ↦ lam / 2 * (x - xStar) ^ 2
    let g : ℝ → ℝ := fun x ↦ lam * (x - xStar)
    Tendsto (fun k : ℕ ↦
      |(fun x ↦ x - apsMaxStepsize c γ_b f (g x) x • g x)^[k] x₀ - xStar|) atTop atTop := by
  intro f g
  have hstep_eq : ∀ x : ℝ, x ≠ xStar →
      x - apsMaxStepsize c γ_b f (g x) x • g x - xStar = (1 - 1 / (2 * c)) * (x - xStar) := by
    intro x hx
    have hgx : g x ≠ 0 := mul_ne_zero hlam.ne' (sub_ne_zero.2 hx)
    have hstepsize : apsMaxStepsize c γ_b f (g x) x = 1 / (2 * c * lam) := by
      rw [apsMaxStepsize_def, TauCeti.spsStepsize_of_ne_zero c γ_b 0 f x hgx,
        TauCeti.spsUncappedStepsize_def]
      have hval : (f x - 0) / (c * ‖g x‖ ^ 2) = 1 / (2 * c * lam) := by
        dsimp only [f, g]
        rw [Real.norm_eq_abs, sq_abs, sub_zero]
        have hx0 : x - xStar ≠ 0 := sub_ne_zero.2 hx
        field_simp [hlam.ne', hc₀.ne', hx0]
      rw [hval, min_eq_left hγb]
    rw [hstepsize, smul_eq_mul]
    dsimp only [g]
    have hc_ne : c ≠ 0 := hc₀.ne'
    field_simp [hlam.ne', hc_ne]
    ring
  have heq : ∀ k : ℕ,
      (fun x ↦ x - apsMaxStepsize c γ_b f (g x) x • g x)^[k] x₀ - xStar =
        (1 - 1 / (2 * c)) ^ k * (x₀ - xStar) := fun k ↦ by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hx_ne : (fun x ↦ x - apsMaxStepsize c γ_b f (g x) x • g x)^[n] x₀ ≠ xStar := by
        intro h
        have h0 : (1 - 1 / (2 * c)) ^ n * (x₀ - xStar) = 0 := by rw [← ih, h, sub_self]
        have hfac : 1 - 1 / (2 * c) ≠ 0 := by
          have hlt : 1 < 1 / (2 * c) := (one_lt_div (by positivity)).2 (by linarith)
          linarith
        exact (sub_ne_zero.2 hx₀) ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero n hfac))
      rw [hstep_eq _ hx_ne, ih]
      ring
  have hr : 1 < |1 - 1 / (2 * c)| := by
    have hgt2 : 2 < 1 / (2 * c) := (lt_div_iff₀ (by positivity)).2 (by linarith)
    rw [abs_of_neg (by linarith)]
    linarith
  have hnorm : (fun k : ℕ ↦
      |(fun x ↦ x - apsMaxStepsize c γ_b f (g x) x • g x)^[k] x₀ - xStar|) =
      fun k : ℕ ↦ |1 - 1 / (2 * c)| ^ k * |x₀ - xStar| := by
    ext k
    rw [heq k, abs_mul, abs_pow]
  rw [hnorm]
  exact (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const (abs_pos.2 (sub_ne_zero.2 hx₀))

end PolyakConnection

end Papers.arxiv_2407_04358

end
