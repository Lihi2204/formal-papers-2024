module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "A computationally efficient
   arc-search interior-point algorithm for nonlinear constrained optimization", arXiv:2406.00436
   (v1), https://arxiv.org/abs/2406.00436. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2406_00436.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Arc-Search Geometry, Merit-Function Descent, and Complementarity Identities

This module formalizes the elliptic arc-search calculus and merit-function descent results of
Section 3 and Section 4 of Yaguang Yang's paper on arc-search interior-point algorithms for
nonlinear constrained optimization, under standard Lean axioms.

## Main results

- `ellipseVec`, `ellipse_arcFormula`, `ellipse_arcFormula_plus`, `hasDerivAt_arcEval_coord`,
  `hasDerivAt_arcEval_zero` (Theorem 3.1 / eq. `(arcFormula)`): parametrization of the elliptic
  arc from initial value and first/second derivatives at `α = 0`, together with its derivatives.
- `arcEval_w_eq_z` (Lemma 3.1 / `\label{eqwz}`): invariance of `w = z` along the elliptic arc.
- `hasDerivAt_merit_arcEval`, `merit_arcEval_deriv_eq`, `mul_dualMeasure_sq_le_zs_norm_sq`,
  `mul_dualMeasure_sq_le_merit`, `merit_arcEval_deriv_le`: exact derivative of `φ(v(α))` at `0`,
  its Cauchy–Schwarz upper bound `-2 (1 - σ) φ(v)`, and the corrected `p μ²` scaling.
- `merit_decrease_of_armijo` (Lemma 3.2 / `\label{decrease}`): merit decrease under the Armijo
  condition `(cond1)`.
- `merit_arcEval_deriv_neg_of_sigma_lt` (Remark 3.4 / `\label{newL}`, repaired): negative merit
  derivative whenever `σ p μ² < φ(v)`.
- `exists_pos_merit_decrease_of_sigma_zero` (Lemma 3.3 / `\label{decrease1}`) and
  `exists_pos_armijo_of_sigma_lt_one`: existence of small positive step sizes achieving merit
  descent and the Armijo condition.
- `arcEval_z_mul_s` (Lemma 4.12 / `\label{compWise}`): exact coordinatewise complementarity
  expansion `z_i(α) s_i(α)` along the elliptic arc.
- `merit_le_of_leastSquares_y`, `isStrictlyPositive_with_y_iff`, `minCompl_with_y`,
  `mem_omegaSet_of_leastSquares_y`: monotonicity of the merit function and preservation of
  positivity, minimum complementarity, and `Ω(ε)` under least-squares warm-start updates of `y`.
-/

public section

namespace Papers.arxiv_2406_00436

open scoped BigOperators Matrix Topology
open Matrix Filter

/-! ### 1. Elliptic Arc Parametrization and Derivatives -/

/-- General elliptic curve `a cos α + b sin α + c` in block primal-dual coordinates. -/
noncomputable def ellipseVec {n m p : ℕ} (a b c : BlockIdx n m p → ℝ) (α : ℝ) :
    BlockIdx n m p → ℝ :=
  fun idx ↦ a idx * Real.cos α + b idx * Real.sin α + c idx

theorem ellipseVec_def {n m p : ℕ} (a b c : BlockIdx n m p → ℝ) (α : ℝ) :
    ellipseVec a b c α = fun idx ↦ a idx * Real.cos α + b idx * Real.sin α + c idx := by rfl

@[simp] theorem ellipseVec_apply {n m p : ℕ} (a b c : BlockIdx n m p → ℝ) (α : ℝ)
    (idx : BlockIdx n m p) :
    ellipseVec a b c α idx = a idx * Real.cos α + b idx * Real.sin α + c idx := by rfl

private lemma hasDerivAt_ellipseVec_coord {n m p : ℕ} (a b c : BlockIdx n m p → ℝ)
    (idx : BlockIdx n m p) (α : ℝ) :
    HasDerivAt (fun t ↦ ellipseVec a b c t idx)
      (-(a idx) * Real.sin α + b idx * Real.cos α) α := by
  have h1 : HasDerivAt (fun t ↦ a idx * Real.cos t) (a idx * (-Real.sin α)) α :=
    (Real.hasDerivAt_cos α).const_mul (a idx)
  have h2 : HasDerivAt (fun t ↦ b idx * Real.sin t) (b idx * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul (b idx)
  have h3 : HasDerivAt (fun _ : ℝ ↦ c idx) 0 α := hasDerivAt_const α (c idx)
  have h := (h1.fun_add h2).fun_add h3
  have hfun : (fun t ↦ ellipseVec a b c t idx) =
      fun t ↦ a idx * Real.cos t + b idx * Real.sin t + c idx := by
    ext t; exact ellipseVec_apply a b c t idx
  rw [hfun]
  convert h using 1
  ring

private lemma deriv_ellipseVec_coord {n m p : ℕ} (a b c : BlockIdx n m p → ℝ)
    (idx : BlockIdx n m p) :
    deriv (fun t ↦ ellipseVec a b c t idx) =
      fun t ↦ -(a idx) * Real.sin t + b idx * Real.cos t := by
  ext t
  exact (hasDerivAt_ellipseVec_coord a b c idx t).deriv

private lemma hasDerivAt_deriv_ellipseVec_coord {n m p : ℕ} (a b c : BlockIdx n m p → ℝ)
    (idx : BlockIdx n m p) (α : ℝ) :
    HasDerivAt (deriv (fun t ↦ ellipseVec a b c t idx))
      (-(a idx) * Real.cos α - b idx * Real.sin α) α := by
  rw [deriv_ellipseVec_coord]
  have h1 : HasDerivAt (fun t ↦ -(a idx) * Real.sin t) (-(a idx) * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul (-(a idx))
  have h2 : HasDerivAt (fun t ↦ b idx * Real.cos t) (b idx * (-Real.sin α)) α :=
    (Real.hasDerivAt_cos α).const_mul (b idx)
  have h := h1.add h2
  convert h using 1
  ring

/-- Characterization of an ellipse passing through `v` at `α = 0` with first derivative `-v̇`
and second derivative `v̈` at `α = 0` as the elliptic arc `arcEval v vdot vddot α`. -/
theorem ellipse_arcFormula {n m p : ℕ} (a b c : BlockIdx n m p → ℝ)
    (v vdot vddot : State n m p)
    (h0 : ellipseVec a b c 0 = stateToVec v)
    (h1 : ∀ idx, deriv (fun α ↦ ellipseVec a b c α idx) 0 = -(stateToVec vdot idx))
    (h2 : ∀ idx, deriv (deriv (fun α ↦ ellipseVec a b c α idx)) 0 = stateToVec vddot idx)
    (α : ℝ) :
    vecToState (ellipseVec a b c α) = arcEval v vdot vddot α := by
  rw [arcEval_def]
  congr 1
  ext idx
  have h0i : a idx + c idx = stateToVec v idx := by
    have := congr_fun h0 idx
    simpa [ellipseVec_apply] using this
  have h1i : b idx = -(stateToVec vdot idx) := by
    have hd := (hasDerivAt_ellipseVec_coord a b c idx 0).deriv
    rw [h1 idx] at hd
    simpa using hd.symm
  have h2i : -(a idx) = stateToVec vddot idx := by
    have hd2 := (hasDerivAt_deriv_ellipseVec_coord a b c idx 0).deriv
    rw [h2 idx] at hd2
    simpa using hd2.symm
  simp only [ellipseVec_apply]
  linear_combination h0i + Real.sin α * h1i + (1 - Real.cos α) * h2i

/-- Characterization of an ellipse passing through `v` at `α = 0` with first derivative `+v̇`
and second derivative `v̈` at `α = 0`. -/
theorem ellipse_arcFormula_plus {n m p : ℕ} (a b c : BlockIdx n m p → ℝ)
    (v vdot vddot : State n m p)
    (h0 : ellipseVec a b c 0 = stateToVec v)
    (h1 : ∀ idx, deriv (fun α ↦ ellipseVec a b c α idx) 0 = stateToVec vdot idx)
    (h2 : ∀ idx, deriv (deriv (fun α ↦ ellipseVec a b c α idx)) 0 = stateToVec vddot idx)
    (α : ℝ) (idx : BlockIdx n m p) :
    ellipseVec a b c α idx =
      stateToVec v idx + stateToVec vdot idx * Real.sin α +
        stateToVec vddot idx * (1 - Real.cos α) := by
  have h0i : a idx + c idx = stateToVec v idx := by
    have := congr_fun h0 idx
    simpa [ellipseVec_apply] using this
  have h1i : b idx = stateToVec vdot idx := by
    have hd := (hasDerivAt_ellipseVec_coord a b c idx 0).deriv
    rw [h1 idx] at hd
    simpa using hd.symm
  have h2i : -(a idx) = stateToVec vddot idx := by
    have hd2 := (hasDerivAt_deriv_ellipseVec_coord a b c idx 0).deriv
    rw [h2 idx] at hd2
    simpa using hd2.symm
  simp only [ellipseVec_apply]
  linear_combination h0i + Real.sin α * h1i + (1 - Real.cos α) * h2i

/-- Coordinatewise derivative of the elliptic arc `α ↦ v(α)` at any angle `α`. -/
theorem hasDerivAt_arcEval_coord {n m p : ℕ} (v vdot vddot : State n m p)
    (idx : BlockIdx n m p) (α : ℝ) :
    HasDerivAt (fun t ↦ stateToVec (arcEval v vdot vddot t) idx)
      (-(stateToVec vdot idx) * Real.cos α + stateToVec vddot idx * Real.sin α) α := by
  have hfun : (fun t ↦ stateToVec (arcEval v vdot vddot t) idx) =
      fun t ↦ stateToVec v idx - stateToVec vdot idx * Real.sin t +
        stateToVec vddot idx * (1 - Real.cos t) := by
    ext t
    exact stateToVec_arcEval v vdot vddot t idx
  rw [hfun]
  have h0 : HasDerivAt (fun _ : ℝ ↦ stateToVec v idx) 0 α := hasDerivAt_const α _
  have h1 : HasDerivAt (fun t ↦ stateToVec vdot idx * Real.sin t)
      (stateToVec vdot idx * Real.cos α) α :=
    (Real.hasDerivAt_sin α).const_mul _
  have hcos : HasDerivAt (fun t ↦ 1 - Real.cos t) (0 - -Real.sin α) α :=
    (hasDerivAt_const α (1 : ℝ)).sub (Real.hasDerivAt_cos α)
  have h2 : HasDerivAt (fun t ↦ stateToVec vddot idx * (1 - Real.cos t))
      (stateToVec vddot idx * (0 - -Real.sin α)) α :=
    hcos.const_mul _
  have h := (h0.sub h1).add h2
  convert h using 1
  ring

/-- Vector derivative of the elliptic arc `α ↦ stateToVec (arcEval v vdot vddot α)` at `α = 0`. -/
theorem hasDerivAt_arcEval_zero {n m p : ℕ} (v vdot vddot : State n m p) :
    HasDerivAt (fun α ↦ stateToVec (arcEval v vdot vddot α))
      (fun idx ↦ -(stateToVec vdot idx)) 0 := by
  have hpi : HasFDerivAt (fun α ↦ stateToVec (arcEval v vdot vddot α))
      (ContinuousLinearMap.pi fun idx ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(stateToVec vdot idx))) 0 := by
    rw [hasFDerivAt_pi]
    intro idx
    have h0 := hasDerivAt_arcEval_coord v vdot vddot idx 0
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h0
    exact h0.hasFDerivAt
  have heq : ContinuousLinearMap.pi (fun idx ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(stateToVec vdot idx))) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun idx ↦ -(stateToVec vdot idx)) := by
    ext t
    simp
  rw [heq] at hpi
  exact hpi

/-! ### 2. Multiplier Equality Along the Elliptic Arc -/

/-- If `w = z` at the current iterate and `v̇, v̈` solve the first- and second-order systems,
then `w(α) = z(α)` for every `α : ℝ`. -/
theorem arcEval_w_eq_z {n m p : ℕ} {alg : AlgoVariant} {P : NLP n m p}
    {v vdot vddot : State n m p} {σ : ℝ}
    (hwz : v.w = v.z)
    (h1 : FirstOrderSystem P v σ vdot)
    (h2 : SecondOrderSystem alg P v vdot vddot)
    (α : ℝ) :
    (arcEval v vdot vddot α).w = (arcEval v vdot vddot α).z := by
  ext i
  simp only [arcEval_w, arcEval_z]
  have hwzi : v.w i = v.z i := congr_fun hwz i
  have h1i : vdot.w i = vdot.z i := by
    have := h1.row_w_sub_z i
    linarith
  have h2i : vddot.w i = vddot.z i := by
    have := h2.row_w_sub_z i
    linarith
  rw [hwzi, h1i, h2i]

/-! ### 3. Exact Merit Derivative, Cauchy–Schwarz Bound, and Armijo Descent -/

/-- Exact derivative of the merit function `α ↦ φ(v(α))` at `α = 0` for a `C²` nonlinear
program. -/
theorem hasDerivAt_merit_arcEval {n m p : ℕ} (P : NLP n m p) (v vdot vddot : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x) :
    HasDerivAt (fun α ↦ merit P (arcEval v vdot vddot α))
      (-2 * (kktMap P v ⬝ᵥ (kktJacobian P v *ᵥ stateToVec vdot))) 0 := by
  have hkkt : HasFDerivAt (kktMapVec P) (kktJacobianCLM P v)
      (stateToVec (arcEval v vdot vddot 0)) := by
    rw [arcEval_zero]
    exact hasFDerivAt_kktMapVec P v hf hEq hIneq
  have hcomp : HasDerivAt (fun α ↦ kktMapVec P (stateToVec (arcEval v vdot vddot α)))
      (kktJacobianCLM P v (fun idx ↦ -(stateToVec vdot idx))) 0 :=
    hkkt.comp_hasDerivAt 0 (hasDerivAt_arcEval_zero v vdot vddot)
  have hcoord : ∀ idx : BlockIdx n m p,
      HasDerivAt (fun α ↦ kktMap P (arcEval v vdot vddot α) idx)
        (-(kktJacobian P v *ᵥ stateToVec vdot) idx) 0 := by
    intro idx
    have hi : HasDerivAt (fun α ↦ kktMapVec P (stateToVec (arcEval v vdot vddot α)) idx)
        ((kktJacobianCLM P v (fun j ↦ -(stateToVec vdot j))) idx) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
        idx).hasFDerivAt.comp_hasDerivAt 0 hcomp
    have hfun : (fun α ↦ kktMapVec P (stateToVec (arcEval v vdot vddot α)) idx) =
        fun α ↦ kktMap P (arcEval v vdot vddot α) idx := by
      ext α
      simp [kktMapVec_stateToVec]
    rw [hfun] at hi
    convert hi using 1
    rw [kktJacobianCLM_apply]
    change -(kktJacobian P v *ᵥ stateToVec vdot) idx =
      (kktJacobian P v *ᵥ -(stateToVec vdot)) idx
    rw [Matrix.mulVec_neg, Pi.neg_apply]
  have hsq : ∀ idx : BlockIdx n m p,
      HasDerivAt (fun α ↦ (kktMap P (arcEval v vdot vddot α) idx) ^ 2)
        (2 * kktMap P v idx * (-(kktJacobian P v *ᵥ stateToVec vdot) idx)) 0 := by
    intro idx
    have hp := (hcoord idx).pow 2
    convert hp using 1
    rw [arcEval_zero]
    ring
  have hsum : HasDerivAt
      (fun α ↦ ∑ idx : BlockIdx n m p, (kktMap P (arcEval v vdot vddot α) idx) ^ 2)
      (∑ idx : BlockIdx n m p,
        2 * kktMap P v idx * (-(kktJacobian P v *ᵥ stateToVec vdot) idx)) 0 :=
    HasDerivAt.fun_sum fun idx _ ↦ hsq idx
  have hmerit : (fun α ↦ merit P (arcEval v vdot vddot α)) =
      fun α ↦ ∑ idx : BlockIdx n m p, (kktMap P (arcEval v vdot vddot α) idx) ^ 2 := by
    ext α
    exact merit_def P (arcEval v vdot vddot α)
  rw [hmerit]
  convert hsum using 1
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

private lemma kktMap_dot_centeringVec {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    ∑ idx : BlockIdx n m p, kktMap P v idx * centeringVec n m p idx = v.z ⬝ᵥ v.s := by
  simp only [Fintype.sum_sum_type, kktMap_x, kktMap_y, kktMap_w, kktMap_s, kktMap_z,
    centeringVec_x, centeringVec_y, centeringVec_w, centeringVec_s, centeringVec_z,
    mul_zero, mul_one, Finset.sum_const_zero, add_zero, zero_add, dotProduct]

/-- Exact evaluation of the merit directional derivative along the first-order system solution,
yielding `-2 φ(v) + 2 σ p μ²` for `p > 0`. -/
theorem merit_arcEval_deriv_eq {n m p : ℕ} {P : NLP n m p} {v vdot : State n m p} {σ : ℝ}
    (hp : 0 < p) (h1 : FirstOrderSystem P v σ vdot) :
    -2 * (kktMap P v ⬝ᵥ (kktJacobian P v *ᵥ stateToVec vdot)) =
      -2 * merit P v + 2 * σ * (p : ℝ) * (dualMeasure v) ^ 2 := by
  rw [firstOrderSystem_def] at h1
  rw [h1]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  have hzs : v.z ⬝ᵥ v.s = (p : ℝ) * dualMeasure v := by
    rw [dualMeasure_def]
    field_simp [hp0]
  have hdot : kktMap P v ⬝ᵥ firstOrderRHS P v σ =
      merit P v - σ * (p : ℝ) * (dualMeasure v) ^ 2 := by
    calc
      kktMap P v ⬝ᵥ firstOrderRHS P v σ
        = ∑ idx : BlockIdx n m p,
            kktMap P v idx * (kktMap P v idx - σ * dualMeasure v * centeringVec n m p idx) := by
          simp [dotProduct, firstOrderRHS_def]
      _ = (∑ idx : BlockIdx n m p, (kktMap P v idx) ^ 2) -
            σ * dualMeasure v *
              ∑ idx : BlockIdx n m p, kktMap P v idx * centeringVec n m p idx := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          ring
      _ = merit P v - σ * dualMeasure v * (v.z ⬝ᵥ v.s) := by
          rw [← merit_def, kktMap_dot_centeringVec]
      _ = merit P v - σ * (p : ℝ) * (dualMeasure v) ^ 2 := by
          rw [hzs]; ring
  rw [hdot]
  ring

/-- Cauchy–Schwarz inequality `p μ² ≤ ‖Z s‖₂²` for `p > 0`. -/
theorem mul_dualMeasure_sq_le_zs_norm_sq {n m p : ℕ} (hp : 0 < p) (v : State n m p) :
    (p : ℝ) * (dualMeasure v) ^ 2 ≤ ∑ i : Fin p, (v.z i * v.s i) ^ 2 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
  have hcs : (∑ i : Fin p, v.z i * v.s i) ^ 2 ≤
      (p : ℝ) * ∑ i : Fin p, (v.z i * v.s i) ^ 2 := by
    simpa [Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p)))
        (f := fun i : Fin p ↦ v.z i * v.s i))
  have hlhs : (p : ℝ) * (dualMeasure v) ^ 2 = (∑ i : Fin p, v.z i * v.s i) ^ 2 / (p : ℝ) := by
    rw [dualMeasure_def]
    simp only [dotProduct]
    field_simp [hpne]
  rw [hlhs, div_le_iff₀ hp0]
  linarith

/-- Upper bound `p μ² ≤ φ(v)` relating the duality measure to the merit function. -/
theorem mul_dualMeasure_sq_le_merit {n m p : ℕ} (hp : 0 < p) (P : NLP n m p) (v : State n m p) :
    (p : ℝ) * (dualMeasure v) ^ 2 ≤ merit P v := by
  have hzs := mul_dualMeasure_sq_le_zs_norm_sq hp v
  rw [merit_eq_sum_blocks]
  have h1 : 0 ≤ ∑ i : Fin n, (lagGradX P v i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin m, (P.eqCon j v.x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ i : Fin p, (P.ineqCon i v.x - v.s i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ i : Fin p, (v.w i - v.z i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Upper bound `φ'(v(α))|_{α=0} ≤ -2 (1 - σ) φ(v)` on the initial merit derivative. -/
theorem merit_arcEval_deriv_le {n m p : ℕ} {P : NLP n m p} {v vdot vddot : State n m p} {σ : ℝ}
    (hp : 0 < p) (hσ : 0 ≤ σ)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (h1 : FirstOrderSystem P v σ vdot) :
    deriv (fun α ↦ merit P (arcEval v vdot vddot α)) 0 ≤ -2 * (1 - σ) * merit P v := by
  rw [(hasDerivAt_merit_arcEval P v vdot vddot hf hEq hIneq).deriv,
    merit_arcEval_deriv_eq hp h1]
  have hle := mul_dualMeasure_sq_le_merit hp P v
  have hmul : 2 * σ * ((p : ℝ) * (dualMeasure v) ^ 2) ≤ 2 * σ * merit P v :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

/-- Merit-function reduction under the Armijo sufficient-decrease condition along the elliptic
arc: yields both the quantitative contraction factor `1 - 2 ρ (1 - σ) sin α` and strict decrease
when `φ(v) > 0`. -/
theorem merit_decrease_of_armijo {n m p : ℕ} {P : NLP n m p} {v vdot vddot : State n m p}
    {α ρ σ : ℝ}
    (hp : 0 < p)
    (hα : α ∈ Set.Ioc 0 (Real.pi / 2))
    (hρ : ρ ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hσ : σ ∈ Set.Ico 0 1)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (h1 : FirstOrderSystem P v σ vdot)
    (harmijo : merit P (arcEval v vdot vddot α) ≤
      merit P v + ρ * Real.sin α * deriv (fun t ↦ merit P (arcEval v vdot vddot t)) 0) :
    merit P (arcEval v vdot vddot α) ≤ merit P v * (1 - 2 * ρ * (1 - σ) * Real.sin α) ∧
      (0 < merit P v → merit P (arcEval v vdot vddot α) < merit P v) := by
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  have hρpos : 0 < ρ := hρ.1
  have hρsin : 0 < ρ * Real.sin α := mul_pos hρpos hsin
  have hderiv : deriv (fun t ↦ merit P (arcEval v vdot vddot t)) 0 ≤ -2 * (1 - σ) * merit P v :=
    merit_arcEval_deriv_le hp hσ.1 hf hEq hIneq h1
  have hbound : merit P (arcEval v vdot vddot α) ≤
      merit P v * (1 - 2 * ρ * (1 - σ) * Real.sin α) := by
    have hmul : ρ * Real.sin α * deriv (fun t ↦ merit P (arcEval v vdot vddot t)) 0 ≤
        ρ * Real.sin α * (-2 * (1 - σ) * merit P v) :=
      mul_le_mul_of_nonneg_left hderiv (le_of_lt hρsin)
    linarith
  refine ⟨hbound, fun hφpos ↦ ?_⟩
  have hpos : 0 < 2 * ρ * (1 - σ) * Real.sin α := by
    have h1σ : 0 < 1 - σ := by linarith [hσ.2]
    positivity
  have hlt : merit P v * (1 - 2 * ρ * (1 - σ) * Real.sin α) < merit P v := by
    nlinarith
  exact lt_of_le_of_lt hbound hlt

/-- Negative initial merit derivative whenever `σ p μ² < φ(v)`. -/
theorem merit_arcEval_deriv_neg_of_sigma_lt {n m p : ℕ} {P : NLP n m p}
    {v vdot vddot : State n m p} {σ : ℝ}
    (hp : 0 < p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (h1 : FirstOrderSystem P v σ vdot)
    (hσ : σ * (p : ℝ) * (dualMeasure v) ^ 2 < merit P v) :
    deriv (fun t ↦ merit P (arcEval v vdot vddot t)) 0 < 0 := by
  rw [(hasDerivAt_merit_arcEval P v vdot vddot hf hEq hIneq).deriv,
    merit_arcEval_deriv_eq hp h1]
  linarith

private lemma exists_pos_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g d 0) (hd : d < 0) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀, g α < g 0 := by
  have htend : Tendsto (fun t ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 d) := by
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using hg.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (g t - g 0) < 0 :=
    htend.eventually (Iio_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨α₀, hα₀, hball⟩
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have hdist : dist α (0 : ℝ) < α₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
    exact hα.2
  have hneg : α⁻¹ * (g α - g 0) < 0 := hball hdist hα.1
  have hsub : g α - g 0 < 0 := by
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ α⁻¹ * (g α - g 0) := mul_nonneg (inv_nonneg.mpr (le_of_lt hα.1)) hge
    linarith
  linarith

/-- When `σ = 0` and `φ(v) > 0`, searching along the elliptic arc strictly decreases the merit
function for all sufficiently small positive angles `α`. -/
theorem exists_pos_merit_decrease_of_sigma_zero {n m p : ℕ} {P : NLP n m p}
    {v vdot vddot : State n m p}
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (hφ : 0 < merit P v)
    (h1 : FirstOrderSystem P v 0 vdot) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀, merit P (arcEval v vdot vddot α) < merit P v := by
  have hd := hasDerivAt_merit_arcEval P v vdot vddot hf hEq hIneq
  have heq : -2 * (kktMap P v ⬝ᵥ (kktJacobian P v *ᵥ stateToVec vdot)) = -2 * merit P v := by
    rw [firstOrderSystem_def] at h1
    rw [h1]
    have hrhs : firstOrderRHS P v 0 = kktMap P v := by
      ext idx
      simp [firstOrderRHS_def]
    rw [hrhs, ← merit_eq_dotProduct]
  rw [heq] at hd
  rcases exists_pos_lt_of_hasDerivAt_neg hd (by linarith) with ⟨α₀, hα₀, hlt⟩
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  simpa [arcEval_zero] using hlt α hα

/-- For `p > 0`, `ρ ∈ (0, 1/2)`, `σ ∈ [0, 1)`, and `φ(v) > 0`, the Armijo condition holds along
the elliptic arc for all sufficiently small positive angles `α`. -/
theorem exists_pos_armijo_of_sigma_lt_one {n m p : ℕ} {P : NLP n m p}
    {v vdot vddot : State n m p} {ρ σ : ℝ}
    (hp : 0 < p)
    (hρ : ρ ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hσ : σ ∈ Set.Ico 0 1)
    (hφ : 0 < merit P v)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (h1 : FirstOrderSystem P v σ vdot) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀,
      merit P (arcEval v vdot vddot α) ≤
        merit P v + ρ * Real.sin α * deriv (fun t ↦ merit P (arcEval v vdot vddot t)) 0 := by
  let g : ℝ → ℝ := fun t ↦ merit P (arcEval v vdot vddot t)
  have hg_raw : HasDerivAt g (-2 * (kktMap P v ⬝ᵥ (kktJacobian P v *ᵥ stateToVec vdot))) 0 :=
    hasDerivAt_merit_arcEval P v vdot vddot hf hEq hIneq
  have hg : HasDerivAt g (deriv g 0) 0 := by
    rw [hg_raw.deriv]
    exact hg_raw
  have hd_le : deriv g 0 ≤ -2 * (1 - σ) * merit P v :=
    merit_arcEval_deriv_le hp hσ.1 hf hEq hIneq h1
  have hd_neg : deriv g 0 < 0 := by
    have h1σ : 0 < 1 - σ := by linarith [hσ.2]
    nlinarith
  let h : ℝ → ℝ := fun t ↦ g t - merit P v - ρ * Real.sin t * deriv g 0
  have hh : HasDerivAt h ((1 - ρ) * deriv g 0) 0 := by
    have hsin : HasDerivAt (fun t ↦ ρ * Real.sin t * deriv g 0) (ρ * Real.cos 0 * deriv g 0) 0 :=
      ((Real.hasDerivAt_sin 0).const_mul ρ).mul_const (deriv g 0)
    have hsub : HasDerivAt (fun t ↦ g t - merit P v) (deriv g 0 - 0) 0 :=
      hg.sub (hasDerivAt_const 0 (merit P v))
    convert hsub.sub hsin using 1
    simp only [Real.cos_zero, mul_one, sub_zero]
    ring
  have hhd_neg : (1 - ρ) * deriv g 0 < 0 := by
    have h1ρ : 0 < 1 - ρ := by linarith [hρ.2]
    nlinarith
  rcases exists_pos_lt_of_hasDerivAt_neg hh hhd_neg with ⟨α₀, hα₀, hlt⟩
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have h0 : h 0 = 0 := by simp [h, g, arcEval_zero]
  have hαlt : h α < 0 := by simpa [h0] using hlt α hα
  have hαle : g α - merit P v - ρ * Real.sin α * deriv g 0 ≤ 0 := le_of_lt hαlt
  linarith

/-! ### 4. Coordinatewise Complementarity Expansion Along the Elliptic Arc -/

/-- Exact coordinatewise complementarity product `z_i(α) s_i(α)` along the elliptic arc for any
first- and second-order system solution `(v̇, v̈)`. -/
theorem arcEval_z_mul_s {n m p : ℕ} {alg : AlgoVariant} {P : NLP n m p}
    {v vdot vddot : State n m p} {σ : ℝ}
    (h1 : FirstOrderSystem P v σ vdot)
    (h2 : SecondOrderSystem alg P v vdot vddot)
    (i : Fin p) (α : ℝ) :
    (arcEval v vdot vddot α).z i * (arcEval v vdot vddot α).s i =
      v.z i * v.s i * (1 - Real.sin α) + σ * dualMeasure v * Real.sin α -
        (vdot.z i * vddot.s i + vddot.z i * vdot.s i) * Real.sin α * (1 - Real.cos α) +
        (vddot.z i * vddot.s i - vdot.z i * vdot.s i) * (1 - Real.cos α) ^ 2 := by
  simp only [arcEval_z, arcEval_s]
  have hzs1 := h1.row_zs i
  have hzs2 := h2.row_zs i
  have htrig : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := Real.sin_sq α
  linear_combination
    -Real.sin α * hzs1 + (1 - Real.cos α) * hzs2 + (vdot.z i * vdot.s i) * htrig

/-! ### 5. Warm-Start Least-Squares Update Monotonicity -/

/-- Updating only the equality multiplier `y` to a vector `y'` with no larger primal Lagrangian
gradient norm cannot increase the merit function `φ`. -/
theorem merit_le_of_leastSquares_y {n m p : ℕ} (P : NLP n m p) (v : State n m p) (y' : Fin m → ℝ)
    (hgrad : ∑ i : Fin n, (lagGradX P { v with y := y' } i) ^ 2 ≤
      ∑ i : Fin n, (lagGradX P v i) ^ 2) :
    merit P { v with y := y' } ≤ merit P v := by
  rw [merit_eq_sum_blocks P { v with y := y' }, merit_eq_sum_blocks P v]
  dsimp only
  linarith

/-- Updating only the equality multiplier `y` preserves strict positivity `(w, s, z) > 0`. -/
theorem isStrictlyPositive_with_y_iff {n m p : ℕ} (v : State n m p) (y' : Fin m → ℝ) :
    IsStrictlyPositive { v with y := y' } ↔ IsStrictlyPositive v := by
  simp [isStrictlyPositive_iff]

/-- Updating only the equality multiplier `y` leaves the minimum complementarity product
`min_i (z_i s_i)` unchanged. -/
theorem minCompl_with_y {n m p : ℕ} [NeZero p] (v : State n m p) (y' : Fin m → ℝ) :
    minCompl { v with y := y' } = minCompl v := by
  rw [minCompl_def, minCompl_def]

/-- A least-squares warm-start update of `y` that keeps the merit function at least `ε` preserves
membership in the wide neighborhood `Ω(ε)`. -/
theorem mem_omegaSet_of_leastSquares_y {n m p : ℕ} [NeZero p] (P : NLP n m p)
    (v₀ v : State n m p) (y' : Fin m → ℝ) (ε : ℝ)
    (hv : v ∈ omegaSet P v₀ ε)
    (hgrad : ∑ i : Fin n, (lagGradX P { v with y := y' } i) ^ 2 ≤
      ∑ i : Fin n, (lagGradX P v i) ^ 2)
    (hε : ε ≤ merit P { v with y := y' }) :
    { v with y := y' } ∈ omegaSet P v₀ ε := by
  rw [mem_omegaSet_iff] at hv ⊢
  rcases hv with ⟨hpos, _, hle0, hmin⟩
  have hmerit : merit P { v with y := y' } ≤ merit P v :=
    merit_le_of_leastSquares_y P v y' hgrad
  refine ⟨(isStrictlyPositive_with_y_iff v y').mpr hpos, hε, le_trans hmerit hle0, ?_⟩
  rw [minCompl_with_y v y']
  by_cases h0 : 0 ≤ minCompl v₀
  · have hdiv : merit P { v with y := y' } / merit P v₀ ≤ merit P v / merit P v₀ :=
      div_le_div_of_nonneg_right hmerit (merit_nonneg P v₀)
    have hmul : (1 / 2 : ℝ) * minCompl v₀ * (merit P { v with y := y' } / merit P v₀) ≤
        (1 / 2 : ℝ) * minCompl v₀ * (merit P v / merit P v₀) :=
      mul_le_mul_of_nonneg_left hdiv (by linarith)
    exact le_trans hmul hmin
  · push Not at h0
    have hdiv_nn : 0 ≤ merit P { v with y := y' } / merit P v₀ :=
      div_nonneg (merit_nonneg P _) (merit_nonneg P v₀)
    have hlhs_le : (1 / 2 : ℝ) * minCompl v₀ * (merit P { v with y := y' } / merit P v₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hdiv_nn
    exact le_trans hlhs_le (le_of_lt (minCompl_pos hpos))

end Papers.arxiv_2406_00436
