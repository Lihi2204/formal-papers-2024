module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import PaperLib.Probability.StochasticApproximation.Storm
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration

/-!
# SVRG-STORM Algorithm Recursion, Regularity, and Variance Bounds

This module formalizes `Algorithm 4` (`alg:fs+`), its filtration and `L²` regularity, the Appendix D
STORM error-recursion inequality, `Lemma SVRG+++`, and the unweighted gradient-error and `L^{1-α}`
power-moment bounds from Appendix D.1 of Jiang, Yang, Wang, and Zhang, *Adaptive Variance Reduction
for Stochastic Optimization under Weaker Assumptions* (`arXiv:2406.01959v1`), on an arbitrary
real Hilbert space `H`.

## Main declarations

* `Papers.arxiv_2406_01959.svrgStormTrace`, `Papers.arxiv_2406_01959.svrgStormX`,
  `Papers.arxiv_2406_01959.svrgStormV`, `Papers.arxiv_2406_01959.svrgStormStepSize`,
  `Papers.arxiv_2406_01959.svrgStormZ`, `Papers.arxiv_2406_01959.svrgStormErr`:
  SVRG-STORM iterate trajectory, adaptive stepsize, anchor estimator, and gradient error.
* `Papers.arxiv_2406_01959.svrgFiltration`, `Papers.arxiv_2406_01959.svrgStorm_adapted`,
  `Papers.arxiv_2406_01959.svrgStorm_memLp`,
  `Papers.arxiv_2406_01959.svrgStorm_pow_mul_integrable`,
  `Papers.arxiv_2406_01959.svrgStorm_step_sq_integrable`,
  `Papers.arxiv_2406_01959.svrgStorm_B_rpow_le`:
  canonical filtration, adaptedness, `L²` regularity, integrability, and `L^{1-α}` moment bounds.
* `Papers.arxiv_2406_01959.svrgStorm_weighted_error_sum_le`,
  `Papers.arxiv_2406_01959.svrgStorm_epoch_weighted_error_sum_le_sharp`,
  `Papers.arxiv_2406_01959.svrgStorm_epoch_weighted_error_sum_le`,
  `Papers.arxiv_2406_01959.svrgStorm_unweighted_error_sum_le`:
  STORM error telescoping, `Lemma SVRG+++`, and unweighted error recursion (`q = n`, `β = n⁻¹`).

## Source correspondence

From `neurips_2024.tex` (`arXiv:2406.01959v1`, Section 5,
Appendix D, and Appendix D.1 `\label{SVRG}`):

* Algorithm `\label{alg:fs+}` and `\eqref{equ:svrg}`:
  `svrgStormX`, `svrgStormV`, `svrgStormStepSize`, `svrgStormZ`.
* Appendix D error-recursion lemma (for `\z_t`):
  `svrgStorm_weighted_error_sum_le`.
* Appendix D.1 `\label{SVRG+++}`:
  `svrgStorm_epoch_weighted_error_sum_le`, `svrgStorm_epoch_weighted_error_sum_le_sharp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

/-! ### 1. Algorithm 4 (SVRG-STORM) definitions and pathwise properties -/

section AlgorithmDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Auxiliary prefix trace `(x_k, v_k)` up to step `t` for 0-indexed periodic-snapshot
SVRG-STORM with snapshot period `q`, stepsize scale `M`, exponent `α`, momentum `β`, initial point
`x₀`, and sample sequence `idx : ℕ → Fin n`. At `t = 0`, `v_0 = ∇F(x_0)`. -/
def svrgStormTrace {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) : ℕ → (ℕ → H × H)
  | 0 => fun _ ↦ (x₀, TauCeti.finiteSumGrad gradf x₀)
  | t + 1 =>
    let prev := svrgStormTrace gradf q M α β x₀ idx t
    let η_t := Optimization.adaptivePowerStep M α (fun k ↦ ‖(prev k).2‖ ^ 2) t
    let x_next := (prev t).1 - η_t • (prev t).2
    let τ_next := Optimization.epochStart q (t + 1)
    let x_snap := if τ_next = t + 1 then x_next else (prev τ_next).1
    let j := idx t
    let v_next := (1 - β) • (prev t).2 + gradf j x_next - (1 - β) • gradf j (prev t).1 -
      β • (gradf j x_snap - TauCeti.finiteSumGrad gradf x_snap)
    fun k ↦ if k ≤ t then prev k else (x_next, v_next)

/-- Defining value of `svrgStormTrace` at step `0`. -/
@[simp, grind =]
theorem svrgStormTrace_zero {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (k : ℕ) :
    svrgStormTrace gradf q M α β x₀ idx 0 k = (x₀, TauCeti.finiteSumGrad gradf x₀) := rfl

/-- Step recurrence for `svrgStormTrace`. -/
theorem svrgStormTrace_succ {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t k : ℕ) :
    svrgStormTrace gradf q M α β x₀ idx (t + 1) k =
      let prev := svrgStormTrace gradf q M α β x₀ idx t
      let η_t := Optimization.adaptivePowerStep M α (fun i ↦ ‖(prev i).2‖ ^ 2) t
      let x_next := (prev t).1 - η_t • (prev t).2
      let τ_next := Optimization.epochStart q (t + 1)
      let x_snap := if τ_next = t + 1 then x_next else (prev τ_next).1
      let j := idx t
      let v_next := (1 - β) • (prev t).2 + gradf j x_next - (1 - β) • gradf j (prev t).1 -
        β • (gradf j x_snap - TauCeti.finiteSumGrad gradf x_snap)
      if k ≤ t then prev k else (x_next, v_next) := rfl

private lemma svrgStormTrace_eq_of_le {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ)
    (x₀ : H) (idx : ℕ → Fin n) : ∀ {t k : ℕ}, k ≤ t →
      svrgStormTrace gradf q M α β x₀ idx t k = svrgStormTrace gradf q M α β x₀ idx k k := by
  intro t; induction t with
  | zero => intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; rfl
  | succ m ih =>
    intro k hk; rcases hk.lt_or_eq with hlt | rfl
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [svrgStormTrace_succ]; simp only [hkm, ↓reduceIte]; exact ih hkm
    · rfl

/-- Iterate sequence `x_t` of 0-indexed SVRG-STORM. -/
def svrgStormX {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) : H := (svrgStormTrace gradf q M α β x₀ idx t t).1

/-- Defining equation for `svrgStormX`. -/
theorem svrgStormX_def {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormX gradf q M α β x₀ idx t = (svrgStormTrace gradf q M α β x₀ idx t t).1 := rfl

/-- Gradient estimator sequence `v_t` of 0-indexed SVRG-STORM. -/
def svrgStormV {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) : H := (svrgStormTrace gradf q M α β x₀ idx t t).2

/-- Defining equation for `svrgStormV`. -/
theorem svrgStormV_def {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormV gradf q M α β x₀ idx t = (svrgStormTrace gradf q M α β x₀ idx t t).2 := rfl

/-- Adaptive power stepsize `η_t = M^{-(1-α)} (∑_{k ≤ t} ‖v_k‖^2)^{-α}` of SVRG-STORM. -/
def svrgStormStepSize {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) : ℝ :=
  Optimization.adaptivePowerStep M α (fun k ↦ ‖svrgStormV gradf q M α β x₀ idx k‖ ^ 2) t

/-- Defining equation for `svrgStormStepSize`. -/
theorem svrgStormStepSize_def {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormStepSize gradf q M α β x₀ idx t =
      Optimization.adaptivePowerStep M α (fun k ↦ ‖svrgStormV gradf q M α β x₀ idx k‖ ^ 2) t := rfl

/-- SVRG snapshot-corrected gradient `z_t` (`z_{t+1} = ∇f_{i_t}(x_{t+1}) - ∇f_{i_t}(x_τ) +
∇F(x_τ)` with `τ = epochStart q (t + 1)`). -/
def svrgStormZ {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) : ℕ → H
  | 0 => TauCeti.finiteSumGrad gradf x₀
  | t + 1 =>
    let x := svrgStormX gradf q M α β x₀ idx
    let τ := Optimization.epochStart q (t + 1)
    gradf (idx t) (x (t + 1)) - gradf (idx t) (x τ) + TauCeti.finiteSumGrad gradf (x τ)

/-- Defining equation for `svrgStormZ` at `0`. -/
@[simp, grind =]
theorem svrgStormZ_zero {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) : svrgStormZ gradf q M α β x₀ idx 0 = TauCeti.finiteSumGrad gradf x₀ := rfl

/-- Defining equation for `svrgStormZ` at `t + 1`. -/
theorem svrgStormZ_succ {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormZ gradf q M α β x₀ idx (t + 1) =
      let x := svrgStormX gradf q M α β x₀ idx
      let τ := Optimization.epochStart q (t + 1)
      gradf (idx t) (x (t + 1)) - gradf (idx t) (x τ) + TauCeti.finiteSumGrad gradf (x τ) := rfl

/-- Gradient estimator error `e_t = ∇F(x_t) - v_t`. -/
def svrgStormErr {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) : H :=
  TauCeti.finiteSumGrad gradf (svrgStormX gradf q M α β x₀ idx t) -
    svrgStormV gradf q M α β x₀ idx t

/-- Defining equation for `svrgStormErr`. -/
theorem svrgStormErr_def {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormErr gradf q M α β x₀ idx t =
      TauCeti.finiteSumGrad gradf (svrgStormX gradf q M α β x₀ idx t) -
        svrgStormV gradf q M α β x₀ idx t := rfl

/-- Initial iterate `x_0 = x₀`. -/
@[simp, grind =]
theorem svrgStormX_zero {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) : svrgStormX gradf q M α β x₀ idx 0 = x₀ := rfl

/-- Initial gradient estimator `v_0 = ∇F(x_0)`. -/
@[simp, grind =]
theorem svrgStormV_zero {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) :
    svrgStormV gradf q M α β x₀ idx 0 = TauCeti.finiteSumGrad gradf x₀ := rfl

/-- Initial gradient estimator error vanishes: `e_0 = 0`. -/
@[simp, grind =]
theorem svrgStormErr_zero {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) : svrgStormErr gradf q M α β x₀ idx 0 = 0 := by simp [svrgStormErr_def]

private lemma svrgStormTrace_step_eq {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ)
    (x₀ : H) (idx : ℕ → Fin n) (t : ℕ) :
    Optimization.adaptivePowerStep M α
        (fun k ↦ ‖(svrgStormTrace gradf q M α β x₀ idx t k).2‖ ^ 2) t =
      svrgStormStepSize gradf q M α β x₀ idx t := by
  rw [svrgStormStepSize_def, Optimization.adaptivePowerStep_def, Optimization.adaptivePowerStep_def]
  congr 2; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [svrgStormTrace_eq_of_le gradf q M α β x₀ idx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      svrgStormV_def]

/-- Iterate update recurrence `x_{t+1} = x_t - η_t • v_t`. -/
theorem svrgStormX_succ {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormX gradf q M α β x₀ idx (t + 1) =
      svrgStormX gradf q M α β x₀ idx t -
        svrgStormStepSize gradf q M α β x₀ idx t • svrgStormV gradf q M α β x₀ idx t := by
  rw [svrgStormX_def, svrgStormTrace_succ]
  simp only [show ¬ t + 1 ≤ t by omega, ↓reduceIte, svrgStormTrace_step_eq]
  rw [svrgStormX_def, svrgStormV_def]

/-- Gradient-estimator update recurrence for `v_{t+1}`. -/
theorem svrgStormV_succ {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormV gradf q M α β x₀ idx (t + 1) =
      (1 - β) • svrgStormV gradf q M α β x₀ idx t +
        gradf (idx t) (svrgStormX gradf q M α β x₀ idx (t + 1)) -
        (1 - β) • gradf (idx t) (svrgStormX gradf q M α β x₀ idx t) -
        β • (gradf (idx t) (svrgStormX gradf q M α β x₀ idx (Optimization.epochStart q (t + 1))) -
          TauCeti.finiteSumGrad gradf
            (svrgStormX gradf q M α β x₀ idx (Optimization.epochStart q (t + 1)))) := by
  have hx_next := svrgStormX_succ gradf q M α β x₀ idx t
  rw [svrgStormV_def, svrgStormTrace_succ]
  simp only [show ¬ t + 1 ≤ t by omega, ↓reduceIte, svrgStormTrace_step_eq,
    ← svrgStormX_def, ← svrgStormV_def, ← hx_next]
  have hsnap : (if Optimization.epochStart q (t + 1) = t + 1 then
      svrgStormX gradf q M α β x₀ idx (t + 1)
      else (svrgStormTrace gradf q M α β x₀ idx t (Optimization.epochStart q (t + 1))).1) =
      svrgStormX gradf q M α β x₀ idx (Optimization.epochStart q (t + 1)) := by
    split_ifs with h
    · rw [h]
    · have := Optimization.epochStart_le q (t + 1)
      rw [svrgStormTrace_eq_of_le gradf q M α β x₀ idx (by omega), svrgStormX_def]
  rw [hsnap]

/-- Algebraic rewrite of `v_{t+1}` into STORM form using `z_{t+1}`. -/
theorem svrgStormV_succ_eq_storm {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormV gradf q M α β x₀ idx (t + 1) =
      (1 - β) • svrgStormV gradf q M α β x₀ idx t +
        β • svrgStormZ gradf q M α β x₀ idx (t + 1) +
        (1 - β) • (gradf (idx t) (svrgStormX gradf q M α β x₀ idx (t + 1)) -
          gradf (idx t) (svrgStormX gradf q M α β x₀ idx t)) := by
  rw [svrgStormV_succ, svrgStormZ_succ]; module

/-- STORM error decomposition for `e_{t+1} = ∇F(x_{t+1}) - v_{t+1}`. -/
theorem svrgStormErr_succ_eq {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M α β : ℝ) (x₀ : H)
    (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormErr gradf q M α β x₀ idx (t + 1) =
      (1 - β) • svrgStormErr gradf q M α β x₀ idx t +
        (1 - β) • ((TauCeti.finiteSumGrad gradf (svrgStormX gradf q M α β x₀ idx (t + 1)) -
            TauCeti.finiteSumGrad gradf (svrgStormX gradf q M α β x₀ idx t)) -
          (gradf (idx t) (svrgStormX gradf q M α β x₀ idx (t + 1)) -
            gradf (idx t) (svrgStormX gradf q M α β x₀ idx t))) +
        β • (TauCeti.finiteSumGrad gradf (svrgStormX gradf q M α β x₀ idx (t + 1)) -
          svrgStormZ gradf q M α β x₀ idx (t + 1)) := by
  rw [svrgStormErr_def, svrgStormErr_def, svrgStormV_succ_eq_storm]; module

/-- Nonnegativity of `svrgStormStepSize` for `M ≥ 0`. -/
theorem svrgStormStepSize_nonneg {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (α β : ℝ) (x₀ : H) (idx : ℕ → Fin n) (t : ℕ) :
    0 ≤ svrgStormStepSize gradf q M α β x₀ idx t :=
  Optimization.adaptivePowerStep_nonneg hM α (fun _ ↦ sq_nonneg _) t

/-- Trajectory collapse at a stationary start `∇F(x_0) = 0`: when `α > 0`, every estimator
`v_t = 0`, every stepsize `η_t = 0`, and every iterate `x_t = x_0`. -/
theorem svrgStorm_eq_of_grad_zero {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) (M : ℝ) {α : ℝ}
    (hα : 0 < α) (β : ℝ) (x₀ : H) (idx : ℕ → Fin n)
    (hzero : TauCeti.finiteSumGrad gradf x₀ = 0) :
    ∀ t : ℕ, svrgStormV gradf q M α β x₀ idx t = 0 ∧
      svrgStormStepSize gradf q M α β x₀ idx t = 0 ∧
      svrgStormX gradf q M α β x₀ idx t = x₀ := by
  have hstep0 : ∀ t : ℕ, (∀ k ≤ t, svrgStormV gradf q M α β x₀ idx k = 0) →
      svrgStormStepSize gradf q M α β x₀ idx t = 0 := fun t hv ↦ by
    rw [svrgStormStepSize_def, Optimization.adaptivePowerStep_def,
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hv i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), norm_zero, sq, mul_zero],
      Real.zero_rpow (neg_ne_zero.mpr hα.ne'), mul_zero]
  have hvx : ∀ t : ℕ, svrgStormV gradf q M α β x₀ idx t = 0 ∧
      svrgStormX gradf q M α β x₀ idx t = x₀ := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => simp [svrgStormV_zero, svrgStormX_zero, hzero]
      | succ m =>
        have hxm1 : svrgStormX gradf q M α β x₀ idx (m + 1) = x₀ := by
          rw [svrgStormX_succ, (ih m (Nat.lt_succ_self m)).2,
            hstep0 m fun k hk ↦ (ih k (Nat.lt_succ_of_le hk)).1, zero_smul, sub_zero]
        have hxsnap : svrgStormX gradf q M α β x₀ idx (Optimization.epochStart q (m + 1)) = x₀ := by
          rcases (Optimization.epochStart_le q (m + 1)).lt_or_eq with hlt | heq
          · exact (ih _ hlt).2
          · rw [heq, hxm1]
        refine ⟨?_, hxm1⟩
        rw [svrgStormV_succ, (ih m (Nat.lt_succ_self m)).1, hxm1,
          (ih m (Nat.lt_succ_self m)).2, hxsnap, hzero]
        simp only [smul_zero, zero_add, sub_zero]; module
  intro t; exact ⟨(hvx t).1, hstep0 t fun k _ ↦ (hvx k).1, (hvx t).2⟩

/-- Antitonicity of `svrgStormStepSize` in `t` for `M ≥ 0` and `α > 0` (including the degenerate
case `∇F(x_0) = 0`, where `η_t ≡ 0`). -/
theorem svrgStormStepSize_antitone {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (x₀ : H) (idx : ℕ → Fin n) :
    Antitone (svrgStormStepSize gradf q M α β x₀ idx) := by
  by_cases hzero : TauCeti.finiteSumGrad gradf x₀ = 0
  · intro t₁ t₂ _
    rw [(svrgStorm_eq_of_grad_zero gradf q M hα β x₀ idx hzero t₁).2.1,
      (svrgStorm_eq_of_grad_zero gradf q M hα β x₀ idx hzero t₂).2.1]
  · exact Optimization.adaptivePowerStep_antitone hM hα.le
      (by rw [svrgStormV_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hzero)) fun _ ↦ sq_nonneg _

/-- Deterministic uniform upper bound on `svrgStormStepSize`. -/
theorem svrgStormStepSize_le_bound {n : ℕ} (gradf : Fin n → H → H) (q : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (x₀ : H) (idx : ℕ → Fin n) (t : ℕ) :
    svrgStormStepSize gradf q M α β x₀ idx t ≤
      M ^ (-(1 - α)) * (‖TauCeti.finiteSumGrad gradf x₀‖ ^ 2) ^ (-α) := by
  refine (svrgStormStepSize_antitone gradf q hM hα β x₀ idx (Nat.zero_le t)).trans_eq ?_
  rw [svrgStormStepSize_def, Optimization.adaptivePowerStep_def, Finset.sum_range_one,
    svrgStormV_zero]

/-- Pathwise Cauchy–Schwarz bound on the intra-epoch iterate displacement
`‖x_{t+1} - x_{τ}‖^2` where `τ = epochStart q (t + 1)`. -/
theorem svrgStorm_norm_x_sub_epochStart_sq_le {n q : ℕ} (hq : 0 < q) (gradf : Fin n → H → H)
    (M α β : ℝ) (x₀ : H) (idx : ℕ → Fin n) (t : ℕ) :
    ‖svrgStormX gradf q M α β x₀ idx (t + 1) -
        svrgStormX gradf q M α β x₀ idx (Optimization.epochStart q (t + 1))‖ ^ 2 ≤
      (q : ℝ) * ∑ i ∈ Finset.Ico (Optimization.epochStart q (t + 1)) (t + 1),
        svrgStormStepSize gradf q M α β x₀ idx i ^ 2 *
          ‖svrgStormV gradf q M α β x₀ idx i‖ ^ 2 := by
  set x := svrgStormX gradf q M α β x₀ idx
  set v := svrgStormV gradf q M α β x₀ idx
  set η := svrgStormStepSize gradf q M α β x₀ idx
  set τ := Optimization.epochStart q (t + 1)
  have hτ_le := Optimization.epochStart_le q (t + 1)
  have hlt := Optimization.lt_epochStart_add hq (t + 1)
  have htele : x (t + 1) - x τ = ∑ i ∈ Finset.Ico τ (t + 1), (-(η i • v i)) := by
    have hsum : ∑ i ∈ Finset.Ico τ (t + 1), (x (i + 1) - x i) = x (t + 1) - x τ := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub := Finset.sum_range_sub (fun k ↦ x (τ + k)) (t + 1 - τ)
      dsimp only [τ] at hsub
      rw [add_zero, Nat.add_sub_cancel' hτ_le] at hsub
      convert hsub using 2 with k
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [x, v, η]; rw [svrgStormX_succ]; abel
  have htri : ‖x (t + 1) - x τ‖ ≤ ∑ i ∈ Finset.Ico τ (t + 1), ‖η i • v i‖ := by
    rw [htele]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_neg _)
  have hcs : (∑ i ∈ Finset.Ico τ (t + 1), ‖η i • v i‖) ^ 2 ≤
      ((Finset.Ico τ (t + 1)).card : ℝ) * ∑ i ∈ Finset.Ico τ (t + 1), ‖η i • v i‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico τ (t + 1)) (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖η i • v i‖)
  refine ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs).trans ?_
  calc ((Finset.Ico τ (t + 1)).card : ℝ) * ∑ i ∈ Finset.Ico τ (t + 1), ‖η i • v i‖ ^ 2
      ≤ (q : ℝ) * ∑ i ∈ Finset.Ico τ (t + 1), ‖η i • v i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : t + 1 - τ ≤ q))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (q : ℝ) * ∑ i ∈ Finset.Ico τ (t + 1), η i ^ 2 * ‖v i‖ ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end AlgorithmDefs

/-! ### 2. Canonical filtration, measurability, `L²` regularity, and conditional identities -/

section FiltrationAndRegularity

/-- Canonical index filtration generated by `idx 0, ..., idx (t - 1)`. -/
def svrgFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx_meas : ∀ t, Measurable (idx t)) : Filtration ℕ mΩ where
  seq t := ⨆ k ∈ Set.Iio t, (⊤ : MeasurableSpace (Fin n)).comap (idx k)
  mono' _i _j hij := iSup_le fun k ↦ iSup_le fun hk ↦
    le_iSup_of_le k (le_iSup_of_le (lt_of_lt_of_le hk hij) le_rfl)
  le' _t := iSup₂_le fun k _ ↦ (hidx_meas k).comap_le

private lemma measurable_idx_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (idx : ℕ → Ω → Fin n) (hidx_meas : ∀ t, Measurable (idx t)) {k t : ℕ} (hkt : k < t) :
    Measurable[svrgFiltration idx hidx_meas t] (idx k) :=
  Measurable.of_comap_le (le_biSup (fun j ↦ (⊤ : MeasurableSpace (Fin n)).comap (idx j))
    (Set.mem_Iio.mpr hkt))

private lemma svrgFiltration_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} (idx : ℕ → Ω → Fin n) (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) (t : ℕ) :
    Indep ((⊤ : MeasurableSpace (Fin n)).comap (idx t)) (svrgFiltration idx hidx_meas t) P := by
  simpa only [_root_.iSup_singleton, svrgFiltration] using ProbabilityTheory.indep_iSup_of_disjoint
    (m := fun k ↦ (⊤ : MeasurableSpace (Fin n)).comap (idx k))
    (fun k ↦ (hidx_meas k).comap_le) hidx_indep
    (S := {t}) (T := Set.Iio t) (Set.disjoint_singleton_left.mpr (lt_irrefl t))

private lemma stronglyMeasurable_comp_fin {Ω E : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] {n : ℕ} {Z : Ω → Fin n}
    (hZ : Measurable[m] Z) {φ : Fin n → Ω → E} (hφ : ∀ i, StronglyMeasurable[m] (φ i)) :
    StronglyMeasurable[m] (fun ω ↦ φ (Z ω) ω) := by
  rw [show (fun ω ↦ φ (Z ω) ω) = fun ω ↦ ∑ i : Fin n, ({ω | Z ω = i}).indicator (φ i) ω from by
    ext ω; rw [Finset.sum_eq_single (Z ω)]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro hi; exact absurd (Finset.mem_univ (Z ω)) hi]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hφ i).indicator (hZ (measurableSet_singleton i))

private lemma memLp_comp_fin {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] {n : ℕ} {Z : Ω → Fin n} (hZ : Measurable Z)
    {φ : Fin n → Ω → E} (hφ_meas : ∀ i, StronglyMeasurable (φ i))
    (hφ_L2 : ∀ i, MemLp (φ i) 2 P) : MemLp (fun ω ↦ φ (Z ω) ω) 2 P :=
  (memLp_finsetSum Finset.univ fun i _ ↦ (hφ_L2 i).norm).mono'
    (stronglyMeasurable_comp_fin (m := mΩ) hZ hφ_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ Finset.single_le_sum (fun i _ ↦ norm_nonneg (φ i ω))
      (Finset.mem_univ (Z ω)))

private lemma condExp_indicator_fin_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {n : ℕ} (hn : 0 < n) {Z : Ω → Fin n} (hZ : Measurable Z)
    (hind : Indep ((⊤ : MeasurableSpace (Fin n)).comap Z) m P)
    (hunif : ∀ i : Fin n, P {ω | Z ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) (i : Fin n) :
    P[({ω | Z ω = i}).indicator (1 : Ω → ℝ) | m] =ᵐ[P] fun _ ↦ (n : ℝ)⁻¹ := by
  let f : Fin n → ℝ := fun j ↦ if j = i then 1 else 0
  have hind_fun : (fun ω ↦ ({ω | Z ω = i}).indicator (1 : Ω → ℝ) ω) = fun ω ↦ f (Z ω) := by
    ext ω; by_cases hω : Z ω = i <;> simp [f, hω]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    ((integrable_const (1 : ℝ)).indicator (hZ (measurableSet_singleton i)))
    (fun s _ hs_lt ↦ integrableOn_const hs_lt.ne) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [setIntegral_const, smul_eq_mul]
  have hset := Indep.setIntegral_eq_mul hm hind.symm hZ.aemeasurable hs
    (Measurable.of_discrete.aestronglyMeasurable : AEStronglyMeasurable f (P.map Z))
  have hint_Z : ∫ ω, f (Z ω) ∂P = (n : ℝ)⁻¹ := by
    rw [show (fun ω ↦ f (Z ω)) = (Z ⁻¹' {i}).indicator (1 : Ω → ℝ) from by
        ext ω; by_cases hω : Z ω = i <;> simp [f, hω],
      integral_indicator_one (hZ (measurableSet_singleton i)), measureReal_def]
    change (P {ω | Z ω = i}).toReal = (n : ℝ)⁻¹
    rw [hunif i, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_pos.mpr hn).le)]
  have hhs : ∫ ω in s, f (Z ω) ∂P =
      ∫ ω in s, ({ω | Z ω = i}).indicator (1 : Ω → ℝ) ω ∂P :=
    setIntegral_congr_fun (hm s hs) fun ω _ ↦ (congrFun hind_fun ω).symm
  exact (congrArg (P.real s * ·) hint_Z.symm).trans (hset.symm.trans hhs)

private lemma svrg_condExp_comp_fin {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {n : ℕ} (hn : 0 < n) {Z : Ω → Fin n} (hZ : Measurable Z)
    (hind : Indep ((⊤ : MeasurableSpace (Fin n)).comap Z) m P)
    (hunif : ∀ i : Fin n, P {ω | Z ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {φ : Fin n → Ω → E} (hφ_meas : ∀ i, StronglyMeasurable[m] (φ i))
    (hφ_int : ∀ i, Integrable (φ i) P) :
    P[fun ω ↦ φ (Z ω) ω | m] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, φ i ω := by
  let ind : Fin n → Ω → ℝ := fun i ↦ ({ω | Z ω = i}).indicator (1 : Ω → ℝ)
  have hind_int : ∀ i : Fin n, Integrable (ind i) P := fun i ↦
    (integrable_const (1 : ℝ)).indicator (hZ (measurableSet_singleton i))
  have hterm_int : ∀ i : Fin n, Integrable (ind i • φ i) P := fun i ↦
    (hφ_int i).norm.mono'
      (((hind_int i).aestronglyMeasurable).smul ((hφ_meas i).mono hm).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        change ‖ind i ω • φ i ω‖ ≤ ‖φ i ω‖; rw [norm_smul, Real.norm_eq_abs]
        by_cases hω : Z ω = i <;> simp [ind, hω, norm_nonneg])
  rw [show (fun ω ↦ φ (Z ω) ω) = ∑ i : Fin n, ind i • φ i from by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (Z ω)]
    · simp [ind]
    · intro i _ hi; simp [ind, hi.symm]
    · intro hi; exact absurd (Finset.mem_univ (Z ω)) hi]
  have hsum := condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hterm_int i) m
  have hterm_ce : ∀ i : Fin n, P[ind i • φ i | m] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ • φ i ω := fun i ↦ by
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right (hind_int i) (hterm_int i)
      (hφ_meas i).aestronglyMeasurable, condExp_indicator_fin_eq hm hn hZ hind hunif i] with ω hp hc
    rw [hp]; change P[ind i | m] ω • φ i ω = _; rw [hc]
  filter_upwards [hsum, ae_all_iff.mpr hterm_ce] with ω hs hω
  rw [hs, Finset.sum_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hω i

private lemma svrg_condExp_norm_sq_comp_fin {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {n : ℕ} (hn : 0 < n) {Z : Ω → Fin n} (hZ : Measurable Z)
    (hind : Indep ((⊤ : MeasurableSpace (Fin n)).comap Z) m P)
    (hunif : ∀ i : Fin n, P {ω | Z ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {φ : Fin n → Ω → E} (hφ_meas : ∀ i, StronglyMeasurable[m] (φ i))
    (hφ_L2 : ∀ i, MemLp (φ i) 2 P) :
    P[fun ω ↦ ‖φ (Z ω) ω‖ ^ 2 | m] =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ i ω‖ ^ 2 := by
  simpa only [smul_eq_mul] using
    svrg_condExp_comp_fin hm hn hZ hind hunif (φ := fun i ω ↦ ‖φ i ω‖ ^ 2)
      (fun i ↦ (hφ_meas i).norm.pow 2) (fun i ↦ (hφ_L2 i).integrable_norm_pow (by norm_num))

private lemma sum_norm_sub_avg_sq_le_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : ℕ) (u : Fin n → H) :
    ∑ i : Fin n, ‖u i - (n : ℝ)⁻¹ • ∑ j : Fin n, u j‖ ^ 2 ≤ ∑ i : Fin n, ‖u i‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let μ : H := (n : ℝ)⁻¹ • ∑ j : Fin n, u j
    have hsum_u : ∑ i : Fin n, u i = (n : ℝ) • μ := by
      dsimp only [μ]; rw [smul_smul, mul_inv_cancel₀ hnR, one_smul]
    have hexp : ∑ i : Fin n, ‖u i - μ‖ ^ 2 = (∑ i : Fin n, ‖u i‖ ^ 2) - (n : ℝ) * ‖μ‖ ^ 2 := by
      calc ∑ i : Fin n, ‖u i - μ‖ ^ 2
          = ∑ i : Fin n, (‖u i‖ ^ 2 - 2 * ⟪u i, μ⟫ + ‖μ‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real _ _
        _ = (∑ i : Fin n, ‖u i‖ ^ 2) - 2 * ⟪∑ i : Fin n, u i, μ⟫ + (n : ℝ) * ‖μ‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = _ := by rw [hsum_u, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖μ‖)]

private lemma measurable_rpow_const_real (p : ℝ) : Measurable (fun x : ℝ ↦ x ^ p) :=
  measurable_id.pow_const p

/-- Adaptedness of `svrgStormX`, `svrgStormV`, `svrgStormStepSize`, and one-step lookahead
`x_{t+1}` with respect to `svrgFiltration`. -/
theorem svrgStorm_adapted {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n q : ℕ} {L M α β : ℝ}
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) (idx : ℕ → Ω → Fin n) (hidx_meas : ∀ t, Measurable (idx t)) :
    ∀ t : ℕ,
      StronglyMeasurable[svrgFiltration idx hidx_meas t]
        (fun ω ↦ svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t) ∧
      StronglyMeasurable[svrgFiltration idx hidx_meas t]
        (fun ω ↦ svrgStormV gradf q M α β x₀ (fun k ↦ idx k ω) t) ∧
      StronglyMeasurable[svrgFiltration idx hidx_meas t]
        (fun ω ↦ svrgStormStepSize gradf q M α β x₀ (fun k ↦ idx k ω) t) ∧
      StronglyMeasurable[svrgFiltration idx hidx_meas t]
        (fun ω ↦ svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) (t + 1)) := by
  let ℱ := svrgFiltration idx hidx_meas
  let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
  let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
  let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
  have hstep_sm : ∀ t : ℕ, (∀ k ≤ t, StronglyMeasurable[ℱ t] (v k)) →
      StronglyMeasurable[ℱ t] (η t) := fun t hv ↦ by
    have hs : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ i ∈ Finset.range (t + 1), ‖v i ω‖ ^ 2) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hv i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).norm.pow 2
    have hpow : @Measurable Ω ℝ (ℱ t) Real.measurableSpace
        (fun ω ↦ (∑ i ∈ Finset.range (t + 1), ‖v i ω‖ ^ 2) ^ (-α)) :=
      (measurable_rpow_const_real (-α)).comp hs.measurable
    simpa only [η, svrgStormStepSize_def, Optimization.adaptivePowerStep_def] using
      hpow.stronglyMeasurable.const_mul (M ^ (-(1 - α)))
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hx0 : StronglyMeasurable[ℱ 0] (x 0) := by
        simpa [x, svrgStormX_zero] using stronglyMeasurable_const
      have hv0 : StronglyMeasurable[ℱ 0] (v 0) := by
        simpa [v, svrgStormV_zero] using stronglyMeasurable_const
      have hη0 := hstep_sm 0 fun k hk ↦ by obtain rfl : k = 0 := Nat.le_zero.mp hk; exact hv0
      exact ⟨hx0, hv0, hη0, by
        rw [show (fun ω ↦ svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) (0 + 1)) =
            fun ω ↦ x 0 ω - η 0 ω • v 0 ω from
          funext fun ω ↦ svrgStormX_succ gradf q M α β x₀ (fun j ↦ idx j ω) 0]
        exact hx0.sub (hη0.smul hv0)⟩
    | succ m =>
      have hx_le : ∀ k ≤ m + 1, StronglyMeasurable[ℱ (m + 1)] (x k) := fun k hk ↦ by
        rcases hk.lt_or_eq with hlt | rfl
        · exact ((ih k hlt).1).mono (ℱ.mono hlt.le)
        · exact ((ih m (Nat.lt_succ_self m)).2.2.2).mono (ℱ.mono (Nat.le_succ m))
      have hv_le : ∀ k ≤ m, StronglyMeasurable[ℱ (m + 1)] (v k) := fun k hk ↦
        ((ih k (Nat.lt_succ_of_le hk)).2.1).mono (ℱ.mono (Nat.le_succ_of_le hk))
      have hg_sm : ∀ (y : Ω → H), StronglyMeasurable[ℱ (m + 1)] y →
          StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ gradf (idx m ω) (y ω)) := fun y hy ↦
        stronglyMeasurable_comp_fin (measurable_idx_filtration idx hidx_meas (Nat.lt_succ_self m))
          fun i ↦ (hsmooth i).continuous_grad.comp_stronglyMeasurable hy
      have hF_snap : StronglyMeasurable[ℱ (m + 1)]
          (fun ω ↦ TauCeti.finiteSumGrad gradf (x (Optimization.epochStart q (m + 1)) ω)) := by
        simp only [TauCeti.finiteSumGrad_def]
        exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (hsmooth i).continuous_grad.comp_stronglyMeasurable
            (hx_le _ (Optimization.epochStart_le q (m + 1)))).const_smul _
      have hv_m1 : StronglyMeasurable[ℱ (m + 1)] (v (m + 1)) := by
        simp_rw [v, svrgStormV_succ]
        exact ((((hv_le m le_rfl).const_smul (1 - β)).add (hg_sm _ (hx_le _ le_rfl))).sub
          ((hg_sm _ (hx_le _ (Nat.le_succ m))).const_smul (1 - β))).sub
          (((hg_sm _ (hx_le _ (Optimization.epochStart_le q (m + 1)))).sub hF_snap).const_smul β)
      have hη_m1 := hstep_sm (m + 1) fun k hk ↦ by
        rcases hk.lt_or_eq with hlt | rfl
        · exact hv_le k (Nat.lt_succ_iff.mp hlt)
        · exact hv_m1
      have hx_m2 : StronglyMeasurable[ℱ (m + 1)] (x (m + 2)) := by
        rw [show x (m + 2) = fun ω ↦ x (m + 1) ω - η (m + 1) ω • v (m + 1) ω from
          funext fun ω ↦ svrgStormX_succ gradf q M α β x₀ (fun j ↦ idx j ω) (m + 1)]
        exact (hx_le _ le_rfl).sub (hη_m1.smul hv_m1)
      exact ⟨hx_le _ le_rfl, hv_m1, hη_m1, hx_m2⟩

private lemma svrgStorm_norm_bounded {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n q : ℕ} (hn : 0 < n) {L M α β : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hM : 0 ≤ M) (hα : 0 < α) (x₀ : H) (idx : ℕ → Ω → Fin n) :
    ∀ t : ℕ,
      (∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ ω, ‖svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t‖ ≤ Cx) ∧
      (∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ ω, ‖svrgStormV gradf q M α β x₀ (fun k ↦ idx k ω) t‖ ≤ Cv) := by
  have hL : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  let Bη : ℝ := M ^ (-(1 - α)) * (‖TauCeti.finiteSumGrad gradf x₀‖ ^ 2) ^ (-α)
  have hBη_nn : 0 ≤ Bη := mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (sq_nonneg _) _)
  let Cg0 : ℝ := ∑ i : Fin n, ‖gradf i 0‖
  have hCg0_nn : 0 ≤ Cg0 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hgl : ∀ (i : Fin n) (u : H), ‖gradf i u‖ ≤ Cg0 + L * ‖u‖ := fun i u ↦ by
    have h1 := norm_le_insert' (gradf i u) (gradf i 0)
    have h2 := (hsmooth i).lipschitz u 0; rw [sub_zero] at h2
    have h3 : ‖gradf i 0‖ ≤ Cg0 :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (gradf j 0)) (Finset.mem_univ i)
    linarith
  have hFl : ∀ u : H, ‖TauCeti.finiteSumGrad gradf u‖ ≤ Cg0 + L * ‖u‖ := fun u ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [TauCeti.finiteSumGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hs : ‖∑ i : Fin n, gradf i u‖ ≤ (n : ℝ) * (Cg0 + L * ‖u‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ Cg0 + L * ‖u‖) fun i _ ↦
        hgl i u).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      exact ⟨⟨‖x₀‖, norm_nonneg _, fun _ ↦ by simp⟩,
        ⟨‖TauCeti.finiteSumGrad gradf x₀‖, norm_nonneg _, fun _ ↦ by simp⟩⟩
    | succ m =>
      obtain ⟨Cx, hCx_nn, hCx⟩ := (ih m (Nat.lt_succ_self m)).1
      obtain ⟨Cv, hCv_nn, hCv⟩ := (ih m (Nat.lt_succ_self m)).2
      let Cx1 := Cx + Bη * Cv
      have hCx1_nn : 0 ≤ Cx1 := add_nonneg hCx_nn (mul_nonneg hBη_nn hCv_nn)
      have hCx1 : ∀ ω, ‖svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) (m + 1)‖ ≤ Cx1 := fun ω ↦ by
        rw [svrgStormX_succ]
        have htri := norm_sub_le (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) m)
          (svrgStormStepSize gradf q M α β x₀ (fun k ↦ idx k ω) m •
            svrgStormV gradf q M α β x₀ (fun k ↦ idx k ω) m)
        rw [norm_smul, Real.norm_of_nonneg (svrgStormStepSize_nonneg _ _ hM _ _ _ _ _)] at htri
        exact htri.trans (add_le_add (hCx ω) (mul_le_mul
          (svrgStormStepSize_le_bound gradf q hM hα β x₀ _ m) (hCv ω) (norm_nonneg _) hBη_nn))
      let τ := Optimization.epochStart q (m + 1)
      obtain ⟨Cs, hCs_nn, hCs⟩ : ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ ω,
          ‖svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) τ‖ ≤ Cs := by
        rcases (Optimization.epochStart_le q (m + 1)).lt_or_eq with hlt | heq
        · exact (ih τ hlt).1
        · exact ⟨Cx1, hCx1_nn, fun ω ↦ by dsimp only [τ]; rw [heq]; exact hCx1 ω⟩
      refine ⟨⟨Cx1, hCx1_nn, hCx1⟩, ⟨|1 - β| * Cv + (Cg0 + L * Cx1) + |1 - β| * (Cg0 + L * Cx) +
          |β| * (2 * (Cg0 + L * Cs)), by positivity, fun ω ↦ ?_⟩⟩
      rw [svrgStormV_succ]; grw [norm_sub_le, norm_sub_le, norm_add_le]
      simp only [norm_smul, Real.norm_eq_abs]
      have ha := mul_le_mul_of_nonneg_left (hCv ω) (abs_nonneg (1 - β))
      have hb := (hgl (idx m ω) _).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCx1 ω) hL) Cg0)
      have hc := mul_le_mul_of_nonneg_left ((hgl (idx m ω) _).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCx ω) hL) Cg0)) (abs_nonneg (1 - β))
      have hd1 : ‖gradf (idx m ω) (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) τ) -
          TauCeti.finiteSumGrad gradf (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) τ)‖ ≤
          2 * (Cg0 + L * Cs) := by
        have hsub := norm_sub_le
          (gradf (idx m ω) (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) τ))
          (TauCeti.finiteSumGrad gradf (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) τ))
        have h1s := (hgl (idx m ω) _).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (hCs ω) hL) Cg0)
        have h2s := (hFl _).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hCs ω) hL) Cg0)
        linarith
      linarith [mul_le_mul_of_nonneg_left hd1 (abs_nonneg β)]

/-- `L²` regularity (`MemLp _ 2 P`) of `svrgStormX`, `svrgStormV`, and `svrgStormErr`. -/
theorem svrgStorm_memLp {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n q : ℕ} (hn : 0 < n) {L M α β : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hM : 0 ≤ M) (hα : 0 < α) (x₀ : H) (idx : ℕ → Ω → Fin n)
    (hidx_meas : ∀ t, Measurable (idx t)) (t : ℕ) :
    MemLp (fun ω ↦ svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t) 2 P ∧
      MemLp (fun ω ↦ svrgStormV gradf q M α β x₀ (fun k ↦ idx k ω) t) 2 P ∧
      MemLp (fun ω ↦ svrgStormErr gradf q M α β x₀ (fun k ↦ idx k ω) t) 2 P := by
  let ℱ := svrgFiltration idx hidx_meas
  have had := svrgStorm_adapted (M := M) (α := α) (β := β) (q := q) hsmooth x₀ idx hidx_meas
  have hbd := svrgStorm_norm_bounded (q := q) hn hsmooth hM hα (β := β) x₀ idx
  obtain ⟨Cx, _, hCx⟩ := (hbd t).1; obtain ⟨Cv, _, hCv⟩ := (hbd t).2
  have hx_sm := (had t).1.mono (ℱ.le t); have hv_sm := (had t).2.1.mono (ℱ.le t)
  have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hFx_L2 : MemLp (fun ω ↦ TauCeti.finiteSumGrad gradf
      (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t)) 2 P :=
    MemLp.of_bound (hFsmooth.continuous_grad.comp_stronglyMeasurable hx_sm).aestronglyMeasurable
      (‖TauCeti.finiteSumGrad gradf 0‖ + L * Cx) (Eventually.of_forall fun ω ↦ by
        have h1 := norm_le_insert' (TauCeti.finiteSumGrad gradf
          (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t)) (TauCeti.finiteSumGrad gradf 0)
        have h2 := hFsmooth.lipschitz (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t) 0
        rw [sub_zero] at h2; linarith [mul_le_mul_of_nonneg_left (hCx ω) hFsmooth.nonneg])
  exact ⟨MemLp.of_bound hx_sm.aestronglyMeasurable Cx (Eventually.of_forall hCx),
    MemLp.of_bound hv_sm.aestronglyMeasurable Cv (Eventually.of_forall hCv),
    hFx_L2.sub (MemLp.of_bound hv_sm.aestronglyMeasurable Cv (Eventually.of_forall hCv))⟩

/-- Integrability of any integrable function multiplied by a nonnegative power `η_t^p`. -/
theorem svrgStorm_pow_mul_integrable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n q : ℕ} {L M α β : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hM : 0 ≤ M) (hα : 0 < α) (x₀ : H) (idx : ℕ → Ω → Fin n)
    (hidx_meas : ∀ t, Measurable (idx t)) (t p : ℕ) {g : Ω → ℝ} (hg : Integrable g P) :
    Integrable (fun ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) t ^ p * g ω) P := by
  let ℱ := svrgFiltration idx hidx_meas
  let Bη := M ^ (-(1 - α)) * (‖TauCeti.finiteSumGrad gradf x₀‖ ^ 2) ^ (-α)
  have hη_sm := (svrgStorm_adapted (M := M) (α := α) (β := β) (q := q) hsmooth x₀ idx
    hidx_meas t).2.2.1
  refine (hg.norm.const_mul (Bη ^ p)).mono'
    (((hη_sm.mono (ℱ.le t)).pow p).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hη_nn := svrgStormStepSize_nonneg gradf q hM α β x₀ (fun j ↦ idx j ω) t
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hη_nn p)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hη_nn (svrgStormStepSize_le_bound gradf q hM hα β x₀ _ t) p) (norm_nonneg _)

/-- Integrability of `η_k^r ‖v_k‖^2` for any `k, r : ℕ`. -/
theorem svrgStorm_step_sq_integrable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n q : ℕ} (hn : 0 < n) {L M α β : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hM : 0 ≤ M) (hα : 0 < α) (x₀ : H) (idx : ℕ → Ω → Fin n)
    (hidx_meas : ∀ t, Measurable (idx t)) (k r : ℕ) :
    Integrable (fun ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k ^ r *
      ‖svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k‖ ^ 2) P :=
  svrgStorm_pow_mul_integrable hsmooth hM hα x₀ idx hidx_meas k r
    ((svrgStorm_memLp (q := q) hn hsmooth hM hα (β := β) x₀ idx hidx_meas k).2.1.integrable_norm_pow
      (by norm_num))

end FiltrationAndRegularity

/-! ### 3. STORM error recursion and SVRG epoch variance bounds (`Lemma SVRG+++`) -/

section StormAndEpochError

private lemma svrg_condExp_gradDiff {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {L : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    {Z : Ω → Fin n} (hZ : Measurable Z) (hind : Indep ((⊤ : MeasurableSpace (Fin n)).comap Z) m P)
    (hunif : ∀ i : Fin n, P {ω | Z ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {u w : Ω → H} (hu_sm : StronglyMeasurable[m] u) (hw_sm : StronglyMeasurable[m] w)
    {Cu Cw : ℝ} (hCu : ∀ ω, ‖u ω‖ ≤ Cu) (hCw : ∀ ω, ‖w ω‖ ≤ Cw) :
    let δ : Ω → H := fun ω ↦
      (TauCeti.finiteSumGrad gradf (u ω) - TauCeti.finiteSumGrad gradf (w ω)) -
        (gradf (Z ω) (u ω) - gradf (Z ω) (w ω))
    MemLp δ 2 P ∧ P[δ | m] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖δ ω‖ ^ 2 | m] ≤ᵐ[P] (fun ω ↦ L ^ 2 * ‖u ω - w ω‖ ^ 2) := by
  have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  let φ : Fin n → Ω → H := fun i ω ↦
    (TauCeti.finiteSumGrad gradf (u ω) - TauCeti.finiteSumGrad gradf (w ω)) -
      (gradf i (u ω) - gradf i (w ω))
  have hφ_sm : ∀ i, StronglyMeasurable[m] (φ i) := fun i ↦
    ((hFsmooth.continuous_grad.comp_stronglyMeasurable hu_sm).sub
      (hFsmooth.continuous_grad.comp_stronglyMeasurable hw_sm)).sub
      (((hsmooth i).continuous_grad.comp_stronglyMeasurable hu_sm).sub
        ((hsmooth i).continuous_grad.comp_stronglyMeasurable hw_sm))
  have hφ_L2 : ∀ i, MemLp (φ i) 2 P := fun i ↦
    MemLp.of_bound ((hφ_sm i).mono hm).aestronglyMeasurable (2 * (L * (Cu + Cw)))
      (Eventually.of_forall fun ω ↦ by
        have htri := norm_sub_le
          (TauCeti.finiteSumGrad gradf (u ω) - TauCeti.finiteSumGrad gradf (w ω))
          (gradf i (u ω) - gradf i (w ω))
        have hb : ‖u ω - w ω‖ ≤ Cu + Cw :=
          (norm_sub_le (u ω) (w ω)).trans (add_le_add (hCu ω) (hCw ω))
        have h1 := (hFsmooth.lipschitz (u ω) (w ω)).trans
          (mul_le_mul_of_nonneg_left hb hFsmooth.nonneg)
        have h2 := ((hsmooth i).lipschitz (u ω) (w ω)).trans
          (mul_le_mul_of_nonneg_left hb hFsmooth.nonneg)
        linarith)
  have hδ_ce : P[fun ω ↦ φ (Z ω) ω | m] =ᵐ[P] 0 := by
    refine (svrg_condExp_comp_fin hm hn hZ hind hunif hφ_sm
      (fun i ↦ (hφ_L2 i).integrable one_le_two)).trans (Eventually.of_forall fun ω ↦ ?_)
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [φ]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hsum_g : ∑ i : Fin n, gradf i (u ω) - ∑ i : Fin n, gradf i (w ω) =
        (n : ℝ) • (TauCeti.finiteSumGrad gradf (u ω) - TauCeti.finiteSumGrad gradf (w ω)) := by
      rw [TauCeti.finiteSumGrad_def, TauCeti.finiteSumGrad_def,
        ← smul_sub, smul_smul, mul_inv_cancel₀ hnR, one_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, hsum_g, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sub, sub_self,
      smul_zero, Pi.zero_apply]
  have hδ_sq_ce : P[fun ω ↦ ‖φ (Z ω) ω‖ ^ 2 | m] ≤ᵐ[P] (fun ω ↦ L ^ 2 * ‖u ω - w ω‖ ^ 2) := by
    refine (svrg_condExp_norm_sq_comp_fin hm hn hZ hind hunif hφ_sm hφ_L2).trans_le
      (Eventually.of_forall fun ω ↦ ?_)
    let g : Fin n → H := fun i ↦ gradf i (u ω) - gradf i (w ω)
    have hnorm_eq : ∀ i : Fin n, ‖φ i ω‖ ^ 2 = ‖g i - (n : ℝ)⁻¹ • ∑ j : Fin n, g j‖ ^ 2 :=
      fun i ↦ by
        dsimp only [φ]
        rw [show (n : ℝ)⁻¹ • ∑ j : Fin n, g j =
            TauCeti.finiteSumGrad gradf (u ω) - TauCeti.finiteSumGrad gradf (w ω) by
          simp only [g, Finset.sum_sub_distrib, smul_sub, TauCeti.finiteSumGrad_def],
          ← norm_neg, neg_sub]
    simp_rw [hnorm_eq]
    have hg_sq : ∑ i : Fin n, ‖g i‖ ^ 2 ≤ (n : ℝ) * (L ^ 2 * ‖u ω - w ω‖ ^ 2) :=
      (Finset.sum_le_sum (g := fun _ ↦ L ^ 2 * ‖u ω - w ω‖ ^ 2) fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) ((hsmooth i).lipschitz (u ω) (w ω)) 2).trans_eq
          (by ring)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i - (n : ℝ)⁻¹ • ∑ j : Fin n, g j‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_norm_sub_avg_sq_le_aux n g) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L ^ 2 * ‖u ω - w ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hg_sq (inv_nonneg.mpr hn_pos.le)
      _ = L ^ 2 * ‖u ω - w ω‖ ^ 2 := by field_simp [hn_pos.ne']
  exact ⟨memLp_comp_fin hZ (fun i ↦ (hφ_sm i).mono hm) hφ_L2, hδ_ce, hδ_sq_ce⟩

private lemma svrgStorm_one_step_weighted_err_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n q : ℕ} (hn : 0 < n) {L M α β : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {t : ℕ} (ht : t < T) {w : Ω → ℝ}
    (hw_meas : StronglyMeasurable[svrgFiltration idx hidx_meas t] w)
    (hw_nn : ∀ ω, 0 ≤ w ω) {Bw : ℝ} (hw_bd : ∀ ω, ‖w ω‖ ≤ Bw) :
    let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
    let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
    let z := fun k ω ↦ svrgStormZ gradf q M α β x₀ (fun j ↦ idx j ω) k
    let e := fun k ω ↦ svrgStormErr gradf q M α β x₀ (fun j ↦ idx j ω) k
    ∫ ω, w ω * ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, w ω * ‖e t ω‖ ^ 2 ∂P +
        2 * L ^ 2 * ∫ ω, w ω * (η t ω ^ 2 * ‖v t ω‖ ^ 2) ∂P +
        2 * β ^ 2 *
          ∫ ω, w ω * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P := by
  let ℱ := svrgFiltration idx hidx_meas
  let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
  let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
  let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
  let z := fun k ω ↦ svrgStormZ gradf q M α β x₀ (fun j ↦ idx j ω) k
  let e := fun k ω ↦ svrgStormErr gradf q M α β x₀ (fun j ↦ idx j ω) k
  have had := svrgStorm_adapted (M := M) (α := α) (β := β) (q := q) hsmooth x₀ idx hidx_meas
  have hbd := svrgStorm_norm_bounded (q := q) hn hsmooth hM hα (β := β) x₀ idx
  have hmem := fun k ↦ svrgStorm_memLp (P := P) (q := q) hn hsmooth hM hα (β := β) x₀ idx
    hidx_meas k
  have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hind := svrgFiltration_indep idx hidx_meas hidx_indep t
  obtain ⟨Cx_t, _, hCx_t⟩ := (hbd t).1; obtain ⟨Cx_t1, _, hCx_t1⟩ := (hbd (t + 1)).1
  obtain ⟨Cx_s, _, hCx_s⟩ := (hbd (Optimization.epochStart q (t + 1))).1
  have hx_snap_sm : StronglyMeasurable[ℱ t] (x (Optimization.epochStart q (t + 1))) := by
    rcases (Optimization.epochStart_le q (t + 1)).lt_or_eq with hlt | heq
    · exact ((had _).1).mono (ℱ.mono (Nat.lt_succ_iff.mp hlt))
    · rw [heq]; exact (had t).2.2.2
  have hgd1 := svrg_condExp_gradDiff (ℱ.le t) hn hsmooth (hidx_meas t) hind (hidx_unif t ht)
    (had t).2.2.2 (had t).1 hCx_t1 hCx_t
  have hgd2 := svrg_condExp_gradDiff (ℱ.le t) hn hsmooth (hidx_meas t) hind (hidx_unif t ht)
    (had t).2.2.2 hx_snap_sm hCx_t1 hCx_s
  let δ₀ : Ω → H := fun ω ↦
    (TauCeti.finiteSumGrad gradf (x (t + 1) ω) - TauCeti.finiteSumGrad gradf (x t ω)) -
      (gradf (idx t ω) (x (t + 1) ω) - gradf (idx t ω) (x t ω))
  let δ₁ : Ω → H := fun ω ↦ (1 - β) • δ₀ ω
  let δ₂ : Ω → H := fun ω ↦ TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω
  have hδ₂_eq : δ₂ = fun ω ↦
      (TauCeti.finiteSumGrad gradf (x (t + 1) ω) -
        TauCeti.finiteSumGrad gradf (x (Optimization.epochStart q (t + 1)) ω)) -
        (gradf (idx t ω) (x (t + 1) ω) -
          gradf (idx t ω) (x (Optimization.epochStart q (t + 1)) ω)) := by
    ext ω; dsimp only [δ₂, z, x]; rw [svrgStormZ_succ]; module
  have hδ₁_ce : P[δ₁ | ℱ t] =ᵐ[P] 0 :=
    (condExp_smul (1 - β) δ₀ (ℱ t)).trans (hgd1.2.1.mono fun ω hω ↦ by
      change (1 - β) • P[δ₀ | ℱ t] ω = (0 : H); rw [hω, Pi.zero_apply, smul_zero])
  have hδ₂_L2 : MemLp δ₂ 2 P := by rw [hδ₂_eq]; exact hgd2.1
  have hcond_err := ProbabilityTheory.condExp_storm_error_sq_le (ℱ.le t) hβ0.le hβ1
    ((hFsmooth.continuous_grad.comp_stronglyMeasurable (had t).1).sub (had t).2.1)
    (hmem t).2.2 (hgd1.1.const_smul (1 - β)) hδ₂_L2 hδ₁_ce (by rw [hδ₂_eq]; exact hgd2.2.1)
    (Eventually.of_forall fun ω ↦ svrgStormErr_succ_eq gradf q M α β x₀ (fun j ↦ idx j ω) t)
  have hδ₁_sq_ce : P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ≤ᵐ[P] (fun ω ↦ L ^ 2 * η t ω ^ 2 * ‖v t ω‖ ^ 2) := by
    rw [show (fun ω ↦ ‖δ₁ ω‖ ^ 2) = fun ω ↦ (1 - β) ^ 2 * ‖δ₀ ω‖ ^ 2 by
      ext ω; simp only [δ₁, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
    refine (condExp_smul ((1 - β) ^ 2) (fun ω ↦ ‖δ₀ ω‖ ^ 2) (ℱ t)).trans_le ?_
    have hce_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω ↦ ‖δ₀ ω‖ ^ 2 | ℱ t] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [hgd1.2.2, hce_nn] with ω hω hnn
    change (1 - β) ^ 2 * P[fun ω ↦ ‖δ₀ ω‖ ^ 2 | ℱ t] ω ≤ _
    have hstep_x : ‖x (t + 1) ω - x t ω‖ ^ 2 = η t ω ^ 2 * ‖v t ω‖ ^ 2 := by
      rw [show x (t + 1) ω - x t ω = -(η t ω • v t ω) by
          dsimp only [x, η, v]; rw [svrgStormX_succ]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul (by nlinarith) hω hnn zero_le_one).trans_eq (by rw [one_mul, hstep_x]; ring)
  have hv_sq_int : Integrable (fun ω ↦ η t ω ^ 2 * ‖v t ω‖ ^ 2) P :=
    svrgStorm_step_sq_integrable hn hsmooth hM hα x₀ idx hidx_meas t 2
  have hw_mul : ∀ (g : Ω → ℝ), Integrable g P → Integrable (fun ω ↦ w ω * g ω) P := fun g hg ↦
    (hg.norm.const_mul Bw).mono'
      (((hw_meas.mono (ℱ.le t)).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hw_nn ω)]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs, abs_of_nonneg (hw_nn ω)] using hw_bd ω) (norm_nonneg _))
  have he_t := (hmem t).2.2.integrable_norm_pow (by norm_num)
  have he_t1 := (hmem (t + 1)).2.2.integrable_norm_pow (by norm_num)
  have hδ₂_sq := hδ₂_L2.integrable_norm_pow (by norm_num)
  have hw_pull : ∀ (g : Ω → ℝ), Integrable g P → ∫ ω, w ω * g ω ∂P = ∫ ω, w ω * P[g | ℱ t] ω ∂P :=
    fun g hg ↦ (integral_condExp (ℱ.le t) (μ := P) (f := fun ω ↦ w ω * g ω)).symm.trans
      (integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hw_meas.aestronglyMeasurable
        (hw_mul g hg) hg))
  have hmono1 : ∫ ω, w ω * ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      ∫ ω, w ω * ((1 - β) * ‖e t ω‖ ^ 2 + 2 * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω +
        2 * β ^ 2 * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ω) ∂P := by
    rw [hw_pull _ he_t1]
    exact integral_mono_ae (hw_mul _ integrable_condExp) (hw_mul _ (((he_t.const_mul (1 - β)).add
      (integrable_condExp.const_mul 2)).add (integrable_condExp.const_mul (2 * β ^ 2))))
      (hcond_err.mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω (hw_nn ω))
  have ha : Integrable (fun ω ↦ (1 - β) * (w ω * ‖e t ω‖ ^ 2)) P :=
    (hw_mul _ he_t).const_mul (1 - β)
  have hb : Integrable (fun ω ↦ 2 * (w ω * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω)) P :=
    (hw_mul _ integrable_condExp).const_mul 2
  have hc : Integrable (fun ω ↦ 2 * β ^ 2 * (w ω * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ω)) P :=
    (hw_mul _ integrable_condExp).const_mul (2 * β ^ 2)
  have hexp_eq : ∫ ω, w ω * ((1 - β) * ‖e t ω‖ ^ 2 + 2 * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω +
        2 * β ^ 2 * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ω) ∂P =
      (1 - β) * ∫ ω, w ω * ‖e t ω‖ ^ 2 ∂P + 2 * ∫ ω, w ω * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω ∂P +
        2 * β ^ 2 * ∫ ω, w ω * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ω ∂P := by
    have hab : ∫ ω, ((1 - β) * (w ω * ‖e t ω‖ ^ 2) +
          2 * (w ω * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω)) ∂P =
        (1 - β) * ∫ ω, w ω * ‖e t ω‖ ^ 2 ∂P +
          2 * ∫ ω, w ω * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω ∂P :=
      (integral_add ha hb).trans (by rw [integral_const_mul, integral_const_mul])
    have habc : ∫ ω, (((1 - β) * (w ω * ‖e t ω‖ ^ 2) +
            2 * (w ω * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω)) +
          2 * β ^ 2 * (w ω * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ω)) ∂P =
        ∫ ω, ((1 - β) * (w ω * ‖e t ω‖ ^ 2) +
            2 * (w ω * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω)) ∂P +
          ∫ ω, 2 * β ^ 2 * (w ω * P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ω) ∂P :=
      integral_add (ha.add hb) hc
    rw [← hab, ← integral_const_mul (2 * β ^ 2), ← habc]; congr 1; ext ω; ring
  have hδ₁_bd : ∫ ω, w ω * P[fun ω ↦ ‖δ₁ ω‖ ^ 2 | ℱ t] ω ∂P ≤
      L ^ 2 * ∫ ω, w ω * (η t ω ^ 2 * ‖v t ω‖ ^ 2) ∂P :=
    (integral_mono_ae (hw_mul _ integrable_condExp) ((hw_mul _ hv_sq_int).const_mul (L ^ 2))
      (hδ₁_sq_ce.mono fun ω hω ↦ (mul_le_mul_of_nonneg_left hω (hw_nn ω)).trans_eq
        (by ring))).trans_eq (integral_const_mul _ _)
  rw [hexp_eq, ← hw_pull _ hδ₂_sq] at hmono1; linarith

private lemma svrgStorm_storm_pow_error_sum_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n q : ℕ} (hn : 0 < n) {L M α β : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    (p : ℕ) :
    let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
    let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
    let z := fun k ω ↦ svrgStormZ gradf q M α β x₀ (fun j ↦ idx j ω) k
    ∑ t ∈ Finset.range T, ∫ ω, η t ω ^ p * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P ≤
      2 * β * ∑ t ∈ Finset.range T,
        ∫ ω, η t ω ^ p * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P +
      2 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ (p + 2) / β) * ‖v t ω‖ ^ 2 ∂P := by
  let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
  let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
  let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
  let z := fun k ω ↦ svrgStormZ gradf q M α β x₀ (fun j ↦ idx j ω) k
  let e := fun k ω ↦ svrgStormErr gradf q M α β x₀ (fun j ↦ idx j ω) k
  have had := svrgStorm_adapted (M := M) (α := α) (β := β) (q := q) hsmooth x₀ idx hidx_meas
  have hmem := fun k ↦ svrgStorm_memLp (P := P) (q := q) hn hsmooth hM hα (β := β) x₀ idx
    hidx_meas k
  let Bη : ℝ := M ^ (-(1 - α)) * (‖TauCeti.finiteSumGrad gradf x₀‖ ^ 2) ^ (-α)
  have hη_nn : ∀ t ω, 0 ≤ η t ω := fun t ω ↦ svrgStormStepSize_nonneg _ _ hM _ _ _ _ _
  have hw_nn : ∀ t ω, 0 ≤ η t ω ^ p := fun t ω ↦ pow_nonneg (hη_nn t ω) p
  have hw_bd : ∀ t ω, ‖η t ω ^ p‖ ≤ Bη ^ p := fun t ω ↦ by
    rw [Real.norm_of_nonneg (hw_nn t ω)]
    exact pow_le_pow_left₀ (hη_nn t ω) (svrgStormStepSize_le_bound gradf q hM hα β x₀ _ t) p
  let A : ℕ → ℝ := fun t ↦ L ^ 2 * ∫ ω, η t ω ^ (p + 2) * ‖v t ω‖ ^ 2 ∂P
  let B : ℕ → ℝ := fun t ↦
    ∫ ω, η t ω ^ p * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P
  have hstep : ∀ t < T, ∫ ω, η t ω ^ p * ‖e (t + 1) ω‖ ^ 2 ∂P ≤
      (1 - β) * ∫ ω, η t ω ^ p * ‖e t ω‖ ^ 2 ∂P + 2 * A t + 2 * β ^ 2 * B t := fun t ht ↦ by
    refine (svrgStorm_one_step_weighted_err_le (q := q) hn hM hα hβ0 hβ1 hsmooth x₀ hidx_meas
      hidx_indep hidx_unif ht ((had t).2.2.1.pow p) (hw_nn t) (hw_bd t)).trans_eq ?_
    have hcon1 : ∫ ω, ((fun ω ↦ η t ω) ^ p) ω * ‖e t ω‖ ^ 2 ∂P =
        ∫ ω, η t ω ^ p * ‖e t ω‖ ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [Pi.pow_apply])
    have hcon2 : ∫ ω, ((fun ω ↦ η t ω) ^ p) ω * (η t ω ^ 2 * ‖v t ω‖ ^ 2) ∂P =
        ∫ ω, η t ω ^ (p + 2) * ‖v t ω‖ ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        simp only [Pi.pow_apply, ← mul_assoc, ← pow_add])
    have hcon3 : ∫ ω, ((fun ω ↦ η t ω) ^ p) ω *
          ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P = B t :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [Pi.pow_apply])
    dsimp only [A]
    change (1 - β) * ∫ ω, ((fun ω ↦ η t ω) ^ p) ω * ‖e t ω‖ ^ 2 ∂P +
        2 * L ^ 2 * ∫ ω, ((fun ω ↦ η t ω) ^ p) ω * (η t ω ^ 2 * ‖v t ω‖ ^ 2) ∂P +
      2 * β ^ 2 * ∫ ω, ((fun ω ↦ η t ω) ^ p) ω *
        ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P = _
    rw [mul_assoc (2 : ℝ) (L ^ 2), hcon1, hcon2, hcon3]
  have hηe : ∀ t s : ℕ, Integrable (fun ω ↦ η t ω ^ p * ‖e s ω‖ ^ 2) P := fun t s ↦
    svrgStorm_pow_mul_integrable hsmooth hM hα x₀ idx hidx_meas t p
      ((hmem s).2.2.integrable_norm_pow (by norm_num))
  have htel := ProbabilityTheory.integral_storm_weighted_error_sum_le hβ0
    (Eventually.of_forall fun ω ↦ hw_nn 0 ω) (fun t _ ↦ Eventually.of_forall fun ω ↦ hw_nn t ω)
    (fun t _ ↦ Eventually.of_forall fun ω ↦ pow_le_pow_left₀ (hη_nn (t + 1) ω)
      (svrgStormStepSize_antitone gradf q hM hα β x₀ (fun j ↦ idx j ω) (Nat.le_succ t)) p)
    (fun t _ ↦ hηe t t) (fun t _ ↦ hηe t (t + 1)) hstep
  have hA_eq : ∑ t ∈ Finset.range T, 2 * β⁻¹ * A t =
      2 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ (p + 2) / β) * ‖v t ω‖ ^ 2 ∂P := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    change 2 * β⁻¹ * (L ^ 2 * ∫ ω, η t ω ^ (p + 2) * ‖v t ω‖ ^ 2 ∂P) = _
    rw [show 2 * β⁻¹ * (L ^ 2 * ∫ ω, η t ω ^ (p + 2) * ‖v t ω‖ ^ 2 ∂P) =
          2 * L ^ 2 * (β⁻¹ * ∫ ω, η t ω ^ (p + 2) * ‖v t ω‖ ^ 2 ∂P) by ring, ← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  rw [show ∫ ω, η 0 ω ^ p * ‖e 0 ω‖ ^ 2 ∂P = 0 by simp [e, svrgStormErr_zero],
    mul_zero, zero_add, Finset.sum_add_distrib, hA_eq, ← Finset.mul_sum] at htel
  exact htel.trans_eq (by dsimp only [B]; ring)

/-- **Weighted STORM error-recursion bound**: for any horizon `T`,
`∑ t < T, 𝔼[η_t ‖∇F(x_t) - v_t‖^2] ≤ 2 β ∑ t < T, 𝔼[η_t ‖∇F(x_{t+1}) - z_{t+1}‖^2] +
2 L^2 ∑ t < T, 𝔼[(η_t^3 / β) ‖v_t‖^2]`. -/
theorem svrgStorm_weighted_error_sum_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n q : ℕ} (hn : 0 < n) {L M α β : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
    let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
    let z := fun k ω ↦ svrgStormZ gradf q M α β x₀ (fun j ↦ idx j ω) k
    ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P ≤
      2 * β * ∑ t ∈ Finset.range T,
        ∫ ω, η t ω * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P +
      2 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ 3 / β) * ‖v t ω‖ ^ 2 ∂P := by
  simpa only [pow_one] using svrgStorm_storm_pow_error_sum_le (q := q) hn hM hα hβ0 hβ1
    hsmooth x₀ hidx_meas hidx_indep hidx_unif 1

private lemma svrgStorm_unweighted_error_sum_le_raw {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n q : ℕ} (hn : 0 < n) {L M α β : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
    let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
    let z := fun k ω ↦ svrgStormZ gradf q M α β x₀ (fun j ↦ idx j ω) k
    ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P ≤
      2 * β * ∑ t ∈ Finset.range T,
        ∫ ω, ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P +
      2 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ 2 / β) * ‖v t ω‖ ^ 2 ∂P := by
  simpa only [pow_zero, one_mul, zero_add] using svrgStorm_storm_pow_error_sum_le (q := q)
    hn hM hα hβ0 hβ1 hsmooth x₀ hidx_meas hidx_indep hidx_unif 0

private lemma svrgStorm_epoch_pow_error_sum_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {L M α β : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hβ0 : 0 < β) (hqβ : β * (q : ℝ) ^ 2 ≤ β⁻¹)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    (p : ℕ) :
    let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
    let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
    let z := fun k ω ↦ svrgStormZ gradf q M α β x₀ (fun j ↦ idx j ω) k
    2 * β * ∑ t ∈ Finset.range T,
        ∫ ω, η t ω ^ p * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P ≤
      2 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ (p + 2) / β) * ‖v t ω‖ ^ 2 ∂P := by
  let ℱ := svrgFiltration idx hidx_meas
  let x := fun k ω ↦ svrgStormX gradf q M α β x₀ (fun j ↦ idx j ω) k
  let v := fun k ω ↦ svrgStormV gradf q M α β x₀ (fun j ↦ idx j ω) k
  let η := fun k ω ↦ svrgStormStepSize gradf q M α β x₀ (fun j ↦ idx j ω) k
  let z := fun k ω ↦ svrgStormZ gradf q M α β x₀ (fun j ↦ idx j ω) k
  have had := svrgStorm_adapted (M := M) (α := α) (β := β) (q := q) hsmooth x₀ idx hidx_meas
  have hbd := svrgStorm_norm_bounded (q := q) hn hsmooth hM hα (β := β) x₀ idx
  have hind := svrgFiltration_indep idx hidx_meas hidx_indep
  have hη_nn : ∀ t ω, 0 ≤ η t ω := fun t ω ↦ svrgStormStepSize_nonneg _ _ hM _ _ _ _ _
  have hstep_int := fun k r ↦ svrgStorm_step_sq_integrable (P := P) (q := q) hn hsmooth hM hα x₀
    idx hidx_meas k r (β := β)
  have hx_s_sm : ∀ t : ℕ, StronglyMeasurable[ℱ t] (x (Optimization.epochStart q (t + 1))) :=
    fun t ↦ by
      rcases (Optimization.epochStart_le q (t + 1)).lt_or_eq with hlt | heq
      · exact ((had _).1).mono (ℱ.mono (Nat.lt_succ_iff.mp hlt))
      · rw [heq]; exact (had t).2.2.2
  have hdisp_int : ∀ t : ℕ, Integrable
      (fun ω ↦ η t ω ^ p * ‖x (t + 1) ω - x (Optimization.epochStart q (t + 1)) ω‖ ^ 2) P :=
    fun t ↦ by
      obtain ⟨Cx1, _, hCx1⟩ := (hbd (t + 1)).1; obtain ⟨Cs, _, hCs⟩ := (hbd _).1
      exact svrgStorm_pow_mul_integrable hsmooth hM hα x₀ idx hidx_meas t p
        ((MemLp.of_bound (((had t).2.2.2.mono (ℱ.le t)).sub
            ((hx_s_sm t).mono (ℱ.le t))).aestronglyMeasurable (Cx1 + Cs)
          (Eventually.of_forall fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hCx1 ω) (hCs ω)))
          : MemLp _ 2 P).integrable_norm_pow (by norm_num))
  have hterm_le : ∀ t ∈ Finset.range T,
      ∫ ω, η t ω ^ p * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P ≤
        L ^ 2 * (q : ℝ) * ∑ i ∈ Finset.Ico (Optimization.epochStart q (t + 1)) (t + 1),
          ∫ ω, η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 ∂P := fun t ht ↦ by
    obtain ⟨Cx1, _, hCx1⟩ := (hbd (t + 1)).1; obtain ⟨Cs, _, hCs⟩ := (hbd _).1
    have hgd := svrg_condExp_gradDiff (ℱ.le t) hn hsmooth (hidx_meas t) (hind t)
      (hidx_unif t (Finset.mem_range.mp ht)) (had t).2.2.2 (hx_s_sm t) hCx1 hCs
    let δ₂ : Ω → H := fun ω ↦ TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω
    have hδ₂_eq : δ₂ = fun ω ↦ (TauCeti.finiteSumGrad gradf (x (t + 1) ω) -
          TauCeti.finiteSumGrad gradf (x (Optimization.epochStart q (t + 1)) ω)) -
          (gradf (idx t ω) (x (t + 1) ω) -
            gradf (idx t ω) (x (Optimization.epochStart q (t + 1)) ω)) := by
      ext ω; simp only [δ₂, z, x, svrgStormZ_succ]; module
    have hδ₂_sq : Integrable (fun ω ↦ ‖δ₂ ω‖ ^ 2) P :=
      (by rw [hδ₂_eq]; exact hgd.1 : MemLp δ₂ 2 P).integrable_norm_pow (by norm_num)
    have hpull := condExp_mul_of_aestronglyMeasurable_left
      ((had t).2.2.1.pow p).aestronglyMeasurable
      (svrgStorm_pow_mul_integrable hsmooth hM hα x₀ idx hidx_meas t p hδ₂_sq) hδ₂_sq
    have hstep1 : ∫ ω, η t ω ^ p * ‖δ₂ ω‖ ^ 2 ∂P ≤ L ^ 2 * ∫ ω, η t ω ^ p *
        ‖x (t + 1) ω - x (Optimization.epochStart q (t + 1)) ω‖ ^ 2 ∂P := by
      rw [← integral_condExp (ℱ.le t) (μ := P) (f := fun ω ↦ η t ω ^ p * ‖δ₂ ω‖ ^ 2)]
      have hce_le : P[fun ω ↦ ‖δ₂ ω‖ ^ 2 | ℱ t] ≤ᵐ[P]
          fun ω ↦ L ^ 2 * ‖x (t + 1) ω - x (Optimization.epochStart q (t + 1)) ω‖ ^ 2 := by
        rw [show (fun ω ↦ ‖δ₂ ω‖ ^ 2) = _ from
          funext fun ω ↦ congrArg (‖·‖ ^ 2) (congrFun hδ₂_eq ω)]; exact hgd.2.2
      exact (le_of_eq (integral_congr_ae hpull)).trans ((integral_mono_ae
        (integrable_condExp.congr hpull) ((hdisp_int t).const_mul (L ^ 2))
        (hce_le.mono fun ω hω ↦ (mul_le_mul_of_nonneg_left hω (pow_nonneg (hη_nn t ω) p)).trans_eq
          (by ring))).trans_eq (integral_const_mul _ _))
    have hpath : ∀ ω, η t ω ^ p * ‖x (t + 1) ω - x (Optimization.epochStart q (t + 1)) ω‖ ^ 2 ≤
        (q : ℝ) * ∑ i ∈ Finset.Ico (Optimization.epochStart q (t + 1)) (t + 1),
          η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 := fun ω ↦
      (mul_le_mul_of_nonneg_left (svrgStorm_norm_x_sub_epochStart_sq_le hq gradf M α β x₀
        (fun j ↦ idx j ω) t) (pow_nonneg (hη_nn t ω) p)).trans (by
          rw [mul_left_comm, Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (Nat.cast_nonneg q)
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hη_nn t ω)
            (svrgStormStepSize_antitone gradf q hM hα β x₀ (fun j ↦ idx j ω)
              (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2)) p)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by rw [pow_add]; ring))
    have hstep2 := (integral_mono (hdisp_int t) ((integrable_finsetSum _ fun i _ ↦
      hstep_int i (p + 2)).const_mul (q : ℝ)) hpath).trans_eq
      (by rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hstep_int i (p + 2)])
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (sq_nonneg L))).trans_eq (by ring)
  let y : ℕ → ℝ := fun i ↦ if i < T then ∫ ω, η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 ∂P else 0
  have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ by
    dsimp only [y]; split_ifs
    · exact integral_nonneg fun ω ↦ mul_nonneg (pow_nonneg (hη_nn i ω) (p + 2)) (sq_nonneg _)
    · exact le_rfl
  have h1 : ∑ t ∈ Finset.range T,
      ∫ ω, η t ω ^ p * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P ≤
      L ^ 2 * (q : ℝ) * ∑ t ∈ Finset.range T,
        ∑ i ∈ Finset.Ico (Optimization.epochStart q (t + 1)) (t + 1), y i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ (hterm_le t ht).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      simp [y, lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (Nat.succ_le_of_lt (Finset.mem_range.mp ht))]
  have hshift : ∑ t ∈ Finset.range T,
      ∑ i ∈ Finset.Ico (Optimization.epochStart q (t + 1)) (t + 1), y i ≤
      (q : ℝ) * ∑ i ∈ Finset.range T, ∫ ω, η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 ∂P := by
    have hs1 : ∑ t ∈ Finset.range T,
          ∑ i ∈ Finset.Ico (Optimization.epochStart q (t + 1)) (t + 1), y i ≤
        ∑ j ∈ Finset.range (T + 1), ∑ i ∈ Finset.Ico (Optimization.epochStart q j) j, y i := by
      rw [show (∑ t ∈ Finset.range T,
            ∑ i ∈ Finset.Ico (Optimization.epochStart q (t + 1)) (t + 1), y i) =
          ∑ j ∈ Finset.Ico 1 (T + 1), ∑ i ∈ Finset.Ico (Optimization.epochStart q j) j, y i by
        rw [Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel, add_comm 1]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hy_nn _
    have hdbl := (Optimization.sum_range_epoch_double_le hq hy_nn (T + 1)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le q 1 : ((q - 1 : ℕ) : ℝ) ≤ q)
        (Finset.sum_nonneg fun _ _ ↦ hy_nn _))
    refine (hs1.trans hdbl).trans_eq ?_
    congr 1; rw [Finset.sum_range_succ]; simp only [y, lt_self_iff_false, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  have hsum_terms := h1.trans ((mul_le_mul_of_nonneg_left hshift
    (mul_nonneg (sq_nonneg L) (Nat.cast_nonneg q))).trans_eq (by
      rw [← mul_assoc, mul_assoc (L ^ 2), ← sq]))
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range T, ∫ ω, η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦
      mul_nonneg (pow_nonneg (hη_nn i ω) (p + 2)) (sq_nonneg _)
  calc 2 * β * ∑ t ∈ Finset.range T,
          ∫ ω, η t ω ^ p * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P
      ≤ 2 * β * (L ^ 2 * (q : ℝ) ^ 2 *
          ∑ i ∈ Finset.range T, ∫ ω, η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hsum_terms (by positivity)
    _ ≤ 2 * β⁻¹ * (L ^ 2 * ∑ i ∈ Finset.range T, ∫ ω, η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 ∂P) := by
        rw [show 2 * β * (L ^ 2 * (q : ℝ) ^ 2 * ∑ i ∈ Finset.range T,
              ∫ ω, η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 ∂P) = 2 * (β * (q : ℝ) ^ 2) *
            (L ^ 2 * ∑ i ∈ Finset.range T, ∫ ω, η i ω ^ (p + 2) * ‖v i ω‖ ^ 2 ∂P) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqβ zero_le_two)
          (mul_nonneg (sq_nonneg L) hsum_nn)
    _ = 2 * L ^ 2 * ∑ i ∈ Finset.range T, ∫ ω, (η i ω ^ (p + 2) / β) * ‖v i ω‖ ^ 2 ∂P := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

/-- Sharp `2 L^2` SVRG epoch-variance bound for `q = n` and `β = n⁻¹`:
`2 β ∑ t < T, 𝔼[η_t ‖∇F(x_{t+1}) - z_{t+1}‖^2] ≤ 2 L^2 ∑ t < T, 𝔼[(η_t^3 / β) ‖v_t‖^2]`. -/
theorem svrgStorm_epoch_weighted_error_sum_le_sharp {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {L M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    let β : ℝ := (n : ℝ)⁻¹
    let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
    let v := fun k ω ↦ svrgStormV gradf n M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf n M α β x₀ (fun j ↦ idx j ω) k
    let z := fun k ω ↦ svrgStormZ gradf n M α β x₀ (fun j ↦ idx j ω) k
    2 * β * ∑ t ∈ Finset.range T,
        ∫ ω, η t ω * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P ≤
      2 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ 3 / β) * ‖v t ω‖ ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simpa only [pow_one] using svrgStorm_epoch_pow_error_sum_le hn hn hM hα (inv_pos.mpr hn_pos)
    (by rw [inv_inv]; exact le_of_eq (by field_simp [hn_pos.ne'])) hsmooth x₀ hidx_meas
    hidx_indep hidx_unif 1

/-- **SVRG epoch-variance bound**: with `q = n` and `β = n⁻¹`,
`2 β ∑ t < T, 𝔼[η_t ‖∇F(x_{t+1}) - z_{t+1}‖^2] ≤ 12 L^2 ∑ t < T, 𝔼[(η_t^3 / β) ‖v_t‖^2]`. -/
theorem svrgStorm_epoch_weighted_error_sum_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {L M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    let β : ℝ := (n : ℝ)⁻¹
    let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
    let v := fun k ω ↦ svrgStormV gradf n M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf n M α β x₀ (fun j ↦ idx j ω) k
    let z := fun k ω ↦ svrgStormZ gradf n M α β x₀ (fun j ↦ idx j ω) k
    2 * β * ∑ t ∈ Finset.range T,
        ∫ ω, η t ω * ‖TauCeti.finiteSumGrad gradf (x (t + 1) ω) - z (t + 1) ω‖ ^ 2 ∂P ≤
      12 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ 3 / β) * ‖v t ω‖ ^ 2 ∂P := by
  have hsharp := svrgStorm_epoch_weighted_error_sum_le_sharp (M := M) hn hM hα hsmooth x₀
    hidx_meas hidx_indep hidx_unif
  have hnn : 0 ≤ L ^ 2 * ∑ t ∈ Finset.range T,
      ∫ ω, (svrgStormStepSize gradf n M α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) t ^ 3 / (n : ℝ)⁻¹) *
        ‖svrgStormV gradf n M α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) t‖ ^ 2 ∂P :=
    mul_nonneg (sq_nonneg L) (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦
      mul_nonneg (div_nonneg (pow_nonneg (svrgStormStepSize_nonneg _ _ hM _ _ _ _ _) 3)
        (inv_nonneg.mpr (Nat.cast_nonneg n))) (sq_nonneg _))
  linarith

private lemma svrgStorm_epoch_unweighted_error_sum_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {L M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    2 * (n : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖TauCeti.finiteSumGrad gradf
          (svrgStormX gradf n M α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) (t + 1)) -
          svrgStormZ gradf n M α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) (t + 1)‖ ^ 2 ∂P ≤
      2 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω,
        (svrgStormStepSize gradf n M α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) t ^ 2 / (n : ℝ)⁻¹) *
          ‖svrgStormV gradf n M α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) t‖ ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simpa only [pow_zero, one_mul, zero_add] using svrgStorm_epoch_pow_error_sum_le hn hn hM hα
    (inv_pos.mpr hn_pos) (by rw [inv_inv]; exact le_of_eq (by field_simp [hn_pos.ne']))
    hsmooth x₀ hidx_meas hidx_indep hidx_unif 0

/-- **Unweighted SVRG-STORM gradient-error bound**: with `M = √n`, `q = n`, and `β = n⁻¹`,
`∑ t < T, 𝔼[‖∇F(x_t) - v_t‖^2] ≤ 4 n L^2 ∑ t < T, 𝔼[η_t^2 ‖v_t‖^2]`. -/
theorem svrgStorm_unweighted_error_sum_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {L α : ℝ} (hα : 0 < α)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    let M : ℝ := Real.sqrt (n : ℝ)
    let β : ℝ := (n : ℝ)⁻¹
    let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
    let v := fun k ω ↦ svrgStormV gradf n M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf n M α β x₀ (fun j ↦ idx j ω) k
    ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P ≤
      4 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, η t ω ^ 2 * ‖v t ω‖ ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := svrgStorm_unweighted_error_sum_le_raw (M := Real.sqrt (n : ℝ)) (q := n) hn
    (Real.sqrt_nonneg _) hα (inv_pos.mpr hn_pos) (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
    hsmooth x₀ hidx_meas hidx_indep hidx_unif (T := T)
  have h2 := svrgStorm_epoch_unweighted_error_sum_le (M := Real.sqrt (n : ℝ)) hn
    (Real.sqrt_nonneg _) hα hsmooth x₀ hidx_meas hidx_indep hidx_unif (T := T)
  have hsum : 4 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω,
        (svrgStormStepSize gradf n (Real.sqrt (n : ℝ)) α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) t ^ 2 /
          (n : ℝ)⁻¹) * ‖svrgStormV gradf n (Real.sqrt (n : ℝ)) α (n : ℝ)⁻¹ x₀
          (fun j ↦ idx j ω) t‖ ^ 2 ∂P =
      4 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω,
        svrgStormStepSize gradf n (Real.sqrt (n : ℝ)) α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) t ^ 2 *
          ‖svrgStormV gradf n (Real.sqrt (n : ℝ)) α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) t‖ ^ 2 ∂P := by
    rw [mul_assoc 4 (n : ℝ), mul_comm (n : ℝ), ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [div_eq_mul_inv, inv_inv]; ring)
  linarith

/-- Moment-comparison bound for `B = (√n)⁻¹ ∑ t < T, ‖v_t‖^2`: integrability of `B^p` and
Jensen comparison `𝔼[B^p] ≤ (𝔼[B^{1-α}])^{p/(1-α)}` for `0 < p ≤ 1 - α`. -/
theorem svrgStorm_B_rpow_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) {L α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (x₀ : H) {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t)) (T : ℕ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 - α) :
    let M : ℝ := Real.sqrt (n : ℝ)
    let v := fun k ω ↦ svrgStormV gradf n M α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) k
    let B : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ t ∈ Finset.range T, ‖v t ω‖ ^ 2
    Integrable (fun ω ↦ B ω ^ p) P ∧
      ∫ ω, B ω ^ p ∂P ≤ (∫ ω, B ω ^ (1 - α) ∂P) ^ (p / (1 - α)) := by
  let ℱ := svrgFiltration idx hidx_meas
  let M : ℝ := Real.sqrt (n : ℝ)
  let v := fun k ω ↦ svrgStormV gradf n M α (n : ℝ)⁻¹ x₀ (fun j ↦ idx j ω) k
  let B : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ t ∈ Finset.range T, ‖v t ω‖ ^ 2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have had := svrgStorm_adapted (M := M) (α := α) (β := (n : ℝ)⁻¹) (q := n) hsmooth x₀ idx
    hidx_meas
  have hbd := svrgStorm_norm_bounded (M := M) (q := n) hn hsmooth (Real.sqrt_nonneg _) hα0
    (β := (n : ℝ)⁻¹) x₀ idx
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB_meas : Measurable B :=
    ((Finset.stronglyMeasurable_fun_sum (Finset.range T) fun t _ ↦
      ((had t).2.1.mono (ℱ.le t)).norm.pow 2).const_smul M⁻¹).measurable
  let Bmax : ℝ := M⁻¹ * ∑ t ∈ Finset.range T, (((hbd t).2).choose) ^ 2
  have hY_int : Integrable (fun ω ↦ B ω ^ (1 - α)) P := Integrable.of_bound
    ((measurable_rpow_const_real (1 - α)).comp hB_meas).stronglyMeasurable.aestronglyMeasurable
    (Bmax ^ (1 - α)) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hB_nn ω) _)]
      exact Real.rpow_le_rpow (hB_nn ω) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (((hbd t).2).choose_spec.2 ω) 2)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))) h1α.le)
  have hjen := ProbabilityTheory.integral_rpow_le_rpow_integral (div_pos hp0 h1α)
    ((div_le_one h1α).mpr hp1) (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hB_nn ω) _) hY_int
  have hEq : (fun ω ↦ (B ω ^ (1 - α)) ^ (p / (1 - α))) = fun ω ↦ B ω ^ p := funext fun ω ↦ by
    rw [← Real.rpow_mul (hB_nn ω), mul_div_cancel₀ _ h1α.ne']
  rwa [hEq] at hjen

end StormAndEpochError

end Papers.arxiv_2406_01959

end
