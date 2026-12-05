module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2404_06556.ClassicalRigidBody
public import Papers.arxiv_2404_06556.Defs
public import Papers.arxiv_2404_06556.LocalEquivalence
public import Papers.arxiv_2404_06556.SmoothRigidBody

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Smooth Machine-Learning Symmetric Rigid Body Optimal Control (§3.2)

Formalization of the machine-learning rigid body optimal control problem (`\label{rboptcontprobm}`,
L937–L976) of Anthony M. Bloch, Peter E. Crouch, and Tudor S. Ratiu, *Symmetric Discrete Optimal
Control and Deep Learning* (`arXiv:2404.06556`,
`OptDeep_2024m2.tex`).

## Main declarations

- `smooth_ml_rigid_body_optimal_control`: Euler–Lagrange / Pontryagin optimality conditions for
  `smoothMLRigidBodyCost` with shared `so(n)` control and repaired terminal costate condition
  `Pᵃ(T) = -2 • ∇_F φ(Qᵃ(T))` (equivalently `glInner (Pᵃ(T)) H = -fderiv ℝ φ (Qᵃ(T)) H`).
- `smooth_ml_rigid_body_optimal_control_witness`: unconditional non-degenerate `SO(2)`
  joint-hypothesis witness (`M = 2`, `T = 1`, `λ = ![1, 2]`, nonzero constant body velocity and
  linear terminal cost) realizing `smooth_ml_rigid_body_optimal_control` with nonzero costates.
- `smooth_ml_rigid_body_counterexample_terminal_sign`: explicit `SO(2)` global minimizer refuting
  the positive terminal costate sign `+∂φ/∂Qᵃ(T)` printed at L975.

## Source notes

Two discrepancies in the smooth ML formulation (L937–L976) are documented under
`## Formalization Notes` in `Papers/arxiv_2404_06556/README.md`:
1. Def. `\label{rboptcontprobm}` (L938) mentions fixed `Q_T` by copy-paste from `rboptcontprob`,
   whereas L950 frees `Q_Tᵃ` with terminal cost `∑_a φ(Q_Tᵃ)`.
2. L975 prints `P_Tᵃ = +∂φ/∂Q_Tᵃ`, which has the wrong sign (witnessed by
   `smooth_ml_rigid_body_counterexample_terminal_sign`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2404_06556

section SmoothMLRigidBody

open scoped Matrix.Norms.Frobenius

private lemma inertiaOpInv_sum {n : ℕ} (lam : Fin n → ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    inertiaOpInv lam (∑ a ∈ s, f a) = ∑ a ∈ s, inertiaOpInv lam (f a) := by
  ext i j; simp only [inertiaOpInv_apply, Matrix.sum_apply]
  split_ifs
  · simp
  · rw [Finset.sum_div]

/-- **Repaired Smooth ML Symmetric Rigid Body Proposition (Def. `rboptcontprobm`, L937–L976)**:
Let `T > 0`, `IsValidInertiaDiag lam`, `φ : gl(n) → ℝ` differentiable at each `Qᵃ(T)`,
and let `(Q, U)` be `C¹` trajectories in `SO(n)^M × so(n)` satisfying `Q̇ᵃ = Qᵃ U` on `[0, T]`.
If `(Q, U)` is stationary for `smoothMLRigidBodyCost lam T φ` under all `C¹` variations
`Q_εᵃ(t) = Qᵃ(t) exp(ε Ξ(t))` with `Ξ(0) = 0` and free terminal value `Ξ(T) ∈ so(n)`
(for `M > 0`, with induced control `U_ε(t) = (Q_εᵃ(t))ᵀ (d/dt Q_εᵃ(t))`), then there exist
costates `P : Fin M → ℝ → gl(n)` satisfying:
1. `IsSymMLRigidBodySol lam (Icc 0 T) Q P`,
2. `∀ t ∈ Icc 0 T, U(t) = ∑ a, J⁻¹((Qᵃ(t))ᵀ Pᵃ(t) - (Pᵃ(t))ᵀ Qᵃ(t))`,
3. **Repaired terminal condition**: `∀ a : Fin M, Pᵃ(T) = -2 • gradient φ (Qᵃ(T))`
   (equivalently `∀ H, glInner (Pᵃ(T)) H = -fderiv ℝ φ (Qᵃ(T)) H`). -/
theorem smooth_ml_rigid_body_optimal_control {n M : ℕ} [NeZero M] {lam : Fin n → ℝ}
    (hlam : IsValidInertiaDiag lam) {T : ℝ} (hT : 0 < T)
    {φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {Q : Fin M → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {U U' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ_SO : ∀ a : Fin M, ∀ t ∈ Icc 0 T, Q a t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hU_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (U t))
    (hQd : ∀ a : Fin M, ∀ t ∈ Icc 0 T, HasDerivAt (Q a) (Q a t * U t) t)
    (hUd : ∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t)
    (hU'_cont : ContinuousOn U' (Icc 0 T))
    (hφ : ∀ a : Fin M, DifferentiableAt ℝ φ (Q a T))
    (hstat : ∀ (Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc 0 T) →
      Ξ 0 = 0 →
      deriv (fun ε : ℝ ↦
        smoothMLRigidBodyCost lam T φ
          (fun a τ ↦ Q a τ * NormedSpace.exp (ε • Ξ τ))
          (fun t ↦ (Q 0 t * NormedSpace.exp (ε • Ξ t))ᵀ *
            deriv (fun τ ↦ Q 0 τ * NormedSpace.exp (ε • Ξ τ)) t)) 0 = 0) :
    ∃ P : Fin M → ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsSymMLRigidBodySol lam (Icc 0 T) Q P ∧
      (∀ t ∈ Icc 0 T,
        U t = ∑ a : Fin M, inertiaOpInv lam ((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t)) ∧
      (∀ a : Fin M, P a T = -(2 : ℝ) • gradient φ (Q a T)) ∧
      (∀ a : Fin M, ∀ H : Matrix (Fin n) (Fin n) ℝ,
        glInner (P a T) H = -fderiv ℝ φ (Q a T) H) := by
  let Mom : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ inertiaOp lam (U t)
  let Mom' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ inertiaOp lam (U' t)
  have hU_cont : ContinuousOn U (Icc 0 T) := fun t ht ↦ (hUd t ht).continuousAt.continuousWithinAt
  have hMd : ∀ t ∈ Icc 0 T, HasDerivAt Mom (Mom' t) t :=
    fun t ht ↦ hasDerivAt_inertiaOp lam (hUd t ht)
  have hM'_cont : ContinuousOn Mom' (Icc 0 T) := by
    simpa only [Function.comp_def, inertiaOpCLM_apply] using
      (inertiaOpCLM lam).continuous.comp_continuousOn hU'_cont
  have hM_cont : ContinuousOn Mom (Icc 0 T) := by
    simpa only [Function.comp_def, inertiaOpCLM_apply] using
      (inertiaOpCLM lam).continuous.comp_continuousOn hU_cont
  have hvar_ml : ∀ (Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc 0 T) →
      Ξ 0 = 0 →
      (1 / 2 : ℝ) * (soInner (Mom T) (Ξ T) -
          ∫ t in (0 : ℝ)..T, soInner (Mom' t - (Mom t * U t - U t * Mom t)) (Ξ t)) +
        ∑ a : Fin M, ⟪gradient φ (Q a T), Q a T * Ξ T⟫_ℝ = 0 := by
    intro Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0
    have hΞ_cont : ContinuousOn Ξ (Icc 0 T) :=
      fun t ht ↦ (hΞd t ht).continuousAt.continuousWithinAt
    have hcost_eq : ∀ ε : ℝ,
        smoothMLRigidBodyCost lam T φ
          (fun a τ ↦ Q a τ * NormedSpace.exp (ε • Ξ τ))
          (fun t ↦ (Q 0 t * NormedSpace.exp (ε • Ξ t))ᵀ *
            deriv (fun τ ↦ Q 0 τ * NormedSpace.exp (ε • Ξ τ)) t) =
          smoothRigidBodyCost lam T (variedControl U Ξ Ξ' ε) +
            ∑ a : Fin M, φ (Q a T * NormedSpace.exp (ε • Ξ T)) := fun ε ↦ by
      rw [smoothMLRigidBodyCost_apply]; congr 1
      simp only [smoothRigidBodyCost_apply]; congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT.le] at ht
      obtain ⟨hd, halg⟩ := hasDerivAt_varied_state (hQ_SO 0 t ht) (hQd 0 t ht) (hΞ_skew t)
        (hΞd t ht) ε
      have hd_eq : deriv (fun τ ↦ Q 0 τ * NormedSpace.exp (ε • Ξ τ)) t =
          (Q 0 t * NormedSpace.exp (ε • Ξ t)) * variedControl U Ξ Ξ' ε t := hd.deriv
      rw [hd_eq]; dsimp only at halg; rw [halg]
    have hrun := hasDerivAt_smoothRigidBodyCost_variation lam hT hU_cont hΞ_cont hΞ'_cont
    have hterm_a : ∀ a : Fin M,
        HasDerivAt (fun ε : ℝ ↦ φ (Q a T * NormedSpace.exp (ε • Ξ T)))
          ⟪gradient φ (Q a T), Q a T * Ξ T⟫_ℝ 0 := fun a ↦
      hasDerivAt_comp_frobenius_gradient (hφ a)
        (hasDerivAt_const_mul_matrix (Q a T) (hasDerivAt_exp_eps_smul (Ξ T))) (by simp)
    have htot := hrun.fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm_a a)
    have hd0 : (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..T, soInner (Mom t) (U t * Ξ t - Ξ t * U t + Ξ' t)) +
        ∑ a : Fin M, ⟪gradient φ (Q a T), Q a T * Ξ T⟫_ℝ = 0 := by
      have h1 := htot.deriv
      have hs := hstat Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0
      simp only [hcost_eq] at hs; rw [hs] at h1; exact h1.symm
    have hibp := integral_soInner_ibp hT hMd hM'_cont hU_cont hΞd hΞ'_cont
    have h00 : soInner (Mom 0) (Ξ 0) = 0 := by
      rw [hΞ0, soInner_apply, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    rw [h00, sub_zero] at hibp
    rw [hibp] at hd0; exact hd0
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Mom' t - (Mom t * U t - U t * Mom t)
  have hR_cont : ContinuousOn R (Icc 0 T) :=
    hM'_cont.sub ((hM_cont.mul hU_cont).sub (hU_cont.mul hM_cont))
  have hR_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (R t) := fun t ht ↦
    isSkewMatrix_sub (isSkewMatrix_inertiaOp lam (isSkewMatrix_deriv_of_skew hT hU_skew hUd t ht))
      (isSkewMatrix_comm (isSkewMatrix_inertiaOp lam (hU_skew t ht)) (hU_skew t ht))
  have hR0 : ∀ t ∈ Icc 0 T, R t = 0 := eq_zero_of_orth_smooth_bumps hT hR_skew hR_cont fun Ξ Ξ'
      hΞ_skew hΞd hΞ'_cont hΞ0 hΞT ↦ by
    have hv := hvar_ml Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0
    have hsoT : soInner (Mom T) (Ξ T) = 0 := by rw [hΞT, soInner_apply]; simp
    have hsum0 : ∑ a : Fin M, ⟪gradient φ (Q a T), Q a T * Ξ T⟫_ℝ = 0 := by
      rw [hΞT]; simp
    rw [hsoT, hsum0] at hv
    change ∫ t in (0 : ℝ)..T, soInner (Mom' t - (Mom t * U t - U t * Mom t)) (Ξ t) = 0
    linarith
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  let PT : Fin M → Matrix (Fin n) (Fin n) ℝ := fun a ↦ -(2 : ℝ) • gradient φ (Q a T)
  have hMomT : Mom T = ∑ a : Fin M, ((Q a T)ᵀ * PT a - (PT a)ᵀ * Q a T) := by
    let D : Matrix (Fin n) (Fin n) ℝ :=
      Mom T - ∑ a : Fin M, ((Q a T)ᵀ * PT a - (PT a)ᵀ * Q a T)
    have hD_skew : IsSkewMatrix D := by
      have hsum_skew : IsSkewMatrix (∑ a : Fin M, ((Q a T)ᵀ * PT a - (PT a)ᵀ * Q a T)) := by
        rw [isSkewMatrix_iff, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦
          (isSkewMatrix_iff _).mp (isSkewMatrix_sub_transpose_mul (Q a T) (PT a))
      exact isSkewMatrix_sub (isSkewMatrix_inertiaOp lam (hU_skew T hT_mem)) hsum_skew
    have hpair_zero : soInner D D = 0 := by
      have hv := hvar_ml (fun t ↦ (t / T) • D) (fun _ ↦ (1 / T) • D)
        (fun t ↦ isSkewMatrix_smul (t / T) hD_skew)
        (fun t _ ↦ ((hasDerivAt_id t).div_const T).smul_const D) continuousOn_const (by simp)
      have hint0 : ∫ t in (0 : ℝ)..T, soInner (R t) ((t / T) • D) = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..T, soInner (R t) ((t / T) • D) =
            ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hT.le] at ht; rw [hR0 t ht]; simp [soInner_apply]
        rw [hcongr, intervalIntegral.integral_zero]
      have hDT : (T / T) • D = D := by rw [div_self hT.ne', one_smul]
      rw [show (fun t ↦ soInner (Mom' t - (Mom t * U t - U t * Mom t)) ((t / T) • D)) =
          fun t ↦ soInner (R t) ((t / T) • D) from rfl, hint0, sub_zero, hDT] at hv
      have hterm_eq : ∑ a : Fin M, ⟪gradient φ (Q a T), Q a T * D⟫_ℝ =
          -(1 / 2 : ℝ) * soInner (∑ a : Fin M, ((Q a T)ᵀ * PT a - (PT a)ᵀ * Q a T)) D := by
        have hsum_so : soInner (∑ a : Fin M, ((Q a T)ᵀ * PT a - (PT a)ᵀ * Q a T)) D =
            ∑ a : Fin M, soInner ((Q a T)ᵀ * PT a - (PT a)ᵀ * Q a T) D := by
          simp only [soInner_apply, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
        rw [hsum_so, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hgl := glInner_mul_eq_half_soInner_skew (Q a T) (PT a) hD_skew
        have hfrob := glInner_eq_half_frobenius (PT a) (Q a T * D)
        have hsm : ⟪PT a, Q a T * D⟫_ℝ = -(2 : ℝ) * ⟪gradient φ (Q a T), Q a T * D⟫_ℝ :=
          frobenius_real_inner_smul_left (-(2 : ℝ)) (gradient φ (Q a T)) (Q a T * D)
        linarith
      rw [hterm_eq] at hv; rw [soInner_sub_left]; linarith
    by_contra hne
    linarith [soInner_self_pos_of_ne_zero hD_skew (sub_ne_zero.mpr hne)]
  let P : Fin M → ℝ → Matrix (Fin n) (Fin n) ℝ := fun a t ↦ PT a * (Q a T)ᵀ * Q a t
  have hP_T : ∀ a : Fin M, P a T = PT a := fun a ↦ by
    have hQtQ : (Q a T)ᵀ * Q a T = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (hQ_SO a T hT_mem).1
    simp only [P, Matrix.mul_assoc, hQtQ, Matrix.mul_one]
  have hP_deriv : ∀ a : Fin M, ∀ t ∈ Icc 0 T, HasDerivAt (P a) (P a t * U t) t := fun a t ht ↦ by
    simpa [P, Matrix.mul_assoc] using hasDerivAt_const_mul_matrix (PT a * (Q a T)ᵀ) (hQd a t ht)
  let Msum : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    ∑ a : Fin M, ((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t)
  have hMsum_T : Msum T = Mom T := by simp only [Msum, hP_T, hMomT]
  have hMsum_d : ∀ t ∈ Icc 0 T, HasDerivAt Msum (Msum t * U t - U t * Msum t) t := fun t ht ↦ by
    have ha_d : ∀ a : Fin M,
        HasDerivAt (fun τ ↦ (Q a τ)ᵀ * P a τ - (P a τ)ᵀ * Q a τ)
          (((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t) * U t -
            U t * ((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t)) t := fun a ↦ by
      refine (((hasDerivAt_matrix_transpose (hQd a t ht)).fun_mul (hP_deriv a t ht)).fun_sub
        ((hasDerivAt_matrix_transpose (hP_deriv a t ht)).fun_mul (hQd a t ht))).congr_deriv ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSkewMatrix_iff _).mp (hU_skew t ht)]
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    refine (HasDerivAt.fun_sum fun a _ ↦ ha_d a).congr_deriv ?_
    rw [Finset.sum_sub_distrib]
    dsimp only [Msum]
    rw [Finset.sum_mul, Finset.mul_sum]
  let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Msum t - Mom t
  have hE_d : ∀ t ∈ Icc 0 T, HasDerivAt E (E t * U t - U t * E t) t := fun t ht ↦ by
    have hMom_d_eq : HasDerivAt Mom (Mom t * U t - U t * Mom t) t := by
      rw [← sub_eq_zero.mp (hR0 t ht)]; exact hMd t ht
    refine ((hMsum_d t ht).fun_sub hMom_d_eq).congr_deriv ?_
    simp only [E, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hE_norm_d : ∀ t ∈ Icc 0 T, HasDerivAt (fun τ ↦ soInner (E τ) (E τ)) 0 t := fun t ht ↦ by
    refine (hasDerivAt_soInner (hE_d t ht) (hE_d t ht)).congr_deriv ?_
    have hzero : soInner (E t * U t - U t * E t) (E t) = 0 := by
      have h1 := soInner_ad_invariant (E t) (U t) (E t)
      have h2 : soInner (E t) (U t * E t - E t * U t) =
          -soInner (E t) (E t * U t - U t * E t) := by
        simp only [soInner_apply, Matrix.mul_sub, Matrix.trace_sub]; ring
      rw [soInner_symm (E t) (E t * U t - U t * E t)] at h2; linarith
    rw [soInner_symm (E t) (E t * U t - U t * E t), hzero, add_zero]
  have hE_zero : ∀ t ∈ Icc 0 T, E t = 0 := fun t ht ↦ by
    have hconst := eq_of_hasDerivAt_zero_on (convex_Icc 0 T).isPreconnected hE_norm_d hT_mem ht
    simp only [E, hMsum_T, sub_self] at hconst
    have h0 : soInner (0 : Matrix (Fin n) (Fin n) ℝ) 0 = 0 := by simp [soInner_apply]
    rw [h0] at hconst
    have hE_skew : IsSkewMatrix (E t) := by
      have hMsum_skew : IsSkewMatrix (Msum t) := by
        rw [isSkewMatrix_iff, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦
          (isSkewMatrix_iff _).mp (isSkewMatrix_sub_transpose_mul (Q a t) (P a t))
      exact isSkewMatrix_sub hMsum_skew (isSkewMatrix_inertiaOp lam (hU_skew t ht))
    by_contra hne; linarith [soInner_self_pos_of_ne_zero hE_skew hne]
  have hU_eq : ∀ t ∈ Icc 0 T,
      U t = ∑ a : Fin M, inertiaOpInv lam ((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t) := fun t ht ↦ by
    rw [← inertiaOpInv_sum, show ∑ a : Fin M, ((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t) = Mom t from
      sub_eq_zero.mp (hE_zero t ht)]
    exact (inertiaOpInv_inertiaOp hlam (hU_skew t ht)).symm
  refine ⟨P, (isSymMLRigidBodySol_iff lam (Icc 0 T) Q P).mpr fun t ht a ↦ ?_, hU_eq,
    fun a ↦ hP_T a, fun a H ↦ ?_⟩
  · rw [← hU_eq t ht]; exact ⟨hQd a t ht, hP_deriv a t ht⟩
  · rw [hP_T a, glInner_eq_half_frobenius,
      frobenius_real_inner_smul_left (-(2 : ℝ)) (gradient φ (Q a T)) H,
      fderiv_eq_frobenius_inner_gradient H]
    ring

private def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

private def skewJ2 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]

private lemma rotMat_zero : rotMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]

private lemma rotMat_mem_SO (θ : ℝ) : rotMat θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  dsimp only [rotMat]; rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  exact ⟨by ring, by ring, by nlinarith [Real.cos_sq_add_sin_sq θ]⟩

private lemma hasDerivAt_rotMat {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun τ ↦ rotMat (θ τ)) (rotMat (θ t) * (θ' • skewJ2)) t := by
  have hfun : (fun τ ↦ rotMat (θ τ)) =
      fun τ ↦ Real.cos (θ τ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (θ τ) • skewJ2 :=
    funext fun τ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, skewJ2]
  rw [hfun]
  have h1 := ((Real.hasDerivAt_cos (θ t)).comp t hθ).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h2 := ((Real.hasDerivAt_sin (θ t)).comp t hθ).smul_const skewJ2
  refine (h1.fun_add h2).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, skewJ2, Matrix.mul_apply]

private lemma rotMat_eq_exp_smul_skewJ2 (θ : ℝ) : rotMat θ = NormedSpace.exp (θ • skewJ2) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun τ ↦ rotMat τ * NormedSpace.exp (-(τ • skewJ2))) 0 t := by
    intro t
    have h1 := hasDerivAt_rotMat (hasDerivAt_id t)
    have h2 : HasDerivAt (fun τ ↦ NormedSpace.exp (-(τ • skewJ2)))
        (NormedSpace.exp (-(t • skewJ2)) * (-skewJ2)) t := by
      have := hasDerivAt_exp_smul_const_mat (-skewJ2) t
      simpa only [smul_neg] using this
    refine (h1.fun_mul h2).congr_deriv ?_
    have hc : Commute (NormedSpace.exp (-(t • skewJ2))) (-skewJ2) :=
      ((Commute.refl skewJ2).neg_right.smul_left t).neg_left.exp_left
    simp only [one_smul, hc.eq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel]
  have hconst := eq_of_hasDerivAt_zero_on isPreconnected_univ (fun t _ ↦ hd t)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
  simp only [rotMat_zero, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_mul] at hconst
  calc rotMat θ = (rotMat θ * NormedSpace.exp (-(θ • skewJ2))) * NormedSpace.exp (θ • skewJ2) := by
        rw [Matrix.mul_assoc, Matrix.exp_neg_mul_exp, Matrix.mul_one]
    _ = NormedSpace.exp (θ • skewJ2) := by rw [hconst, Matrix.one_mul]

private lemma gradient_half_frob_norm_sq_add {n : ℕ} (C Q : Matrix (Fin n) (Fin n) ℝ) :
    gradient (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖X + C‖ ^ 2) Q = Q + C := by
  have hfd : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖X + C‖ ^ 2)
      (LinearMap.toContinuousLinearMap
        { toFun := fun H ↦ ⟪Q + C, H⟫_ℝ
          map_add' := fun H₁ H₂ ↦ inner_add_right _ _ _
          map_smul' := fun r H ↦ by
            simp only [RingHom.id_apply]
            rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm,
              smul_eq_mul] }) Q := by
    refine hasFDerivAt_iff_tendsto.mpr ?_
    have hexp : ∀ Q' : Matrix (Fin n) (Fin n) ℝ,
        (1 / 2 : ℝ) * ‖Q' + C‖ ^ 2 - (1 / 2 : ℝ) * ‖Q + C‖ ^ 2 - ⟪Q + C, Q' - Q⟫_ℝ =
          (1 / 2 : ℝ) * ‖Q' - Q‖ ^ 2 := fun Q' ↦ by
      rw [show Q' + C = (Q + C) + (Q' - Q) by abel, norm_add_sq_real]
      ring
    have hlim : Tendsto (fun Q' : Matrix (Fin n) (Fin n) ℝ ↦ ‖Q' - Q‖⁻¹ *
        ‖(1 / 2 : ℝ) * ‖Q' - Q‖ ^ 2‖) (𝓝 Q) (𝓝 0) := by
      have h0 : Tendsto (fun Q' : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖Q' - Q‖) (𝓝 Q)
          (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          (((continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).sub
            (continuous_const (y := Q))).norm.continuousAt (x := Q)).tendsto
      refine h0.congr' (Eventually.of_forall fun Q' ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_pow, abs_norm]
      by_cases hq : ‖Q' - Q‖ = 0
      · simp [hq]
      · field_simp [hq]
    refine hlim.congr (fun Q' ↦ ?_)
    rw [← hexp Q']; rfl
  apply ext_inner_right ℝ; intro H
  rw [← fderiv_eq_frobenius_inner_gradient H, hfd.fderiv]; rfl

/-- **Statement discrepancy counterexample (`smooth_ml_rigid_body_counterexample_terminal_sign`,
L975)**:
For `M = 1`, `T = 1`, `n = 2`, `Λ = I₂` (`lam = fun _ ↦ 1`), `Q₀ = I₂`, `C = !![0, -1; 1, 0]`,
and smooth nonnegative terminal cost `φ(Q) = (1 / 2) ‖Q + C‖_F²`, there exists `ω₀ ∈ (-π / 2, 0)`
with `ω₀ + 2 cos ω₀ = 0` such that `U*(t) ≡ ω₀ • C`, `Q*(t) = exp(t ω₀ • C)` globally minimizes
`smoothMLRigidBodyCost lam 1 φ` over all continuous `so(2)`-valued controls on `[0, 1]`. Yet
taking the paper's positive terminal costate sign `P_pos = +∇φ(Q*(1))` (or `+2 • ∇φ(Q*(1))`) yields
`(J⁻¹((Q*(1))ᵀ P_pos - P_posᵀ Q*(1))) 1 0 > 0`, contradicting `U*(1) 1 0 = ω₀ < 0`
(whereas the repaired negative sign `P*(1) = -2 • ∇φ(Q*(1))` gives exact agreement). -/
theorem smooth_ml_rigid_body_counterexample_terminal_sign :
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
    let φ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun Q ↦ (1 / 2 : ℝ) * ‖Q + C‖ ^ 2
    ∃ ω₀ : ℝ, ω₀ ∈ Ioo (-Real.pi / 2) 0 ∧ ω₀ + 2 * Real.cos ω₀ = 0 ∧
      let UStar : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ ω₀ • C
      let QStar : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
        fun _ t ↦ NormedSpace.exp ((t * ω₀) • C)
      IsValidInertiaDiag lam ∧
      (∀ Q, 0 ≤ φ Q) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, QStar 0 t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
        IsSkewMatrix (UStar t) ∧ HasDerivAt (QStar 0) (QStar 0 t * UStar t) t) ∧
      (∀ (Q : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (U : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        Q 0 0 = 1 →
        (∀ t ∈ Icc (0 : ℝ) 1, IsSkewMatrix (U t)) →
        ContinuousOn U (Icc (0 : ℝ) 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (Q 0) (Q 0 t * U t) t) →
        smoothMLRigidBodyCost lam 1 φ QStar UStar ≤ smoothMLRigidBodyCost lam 1 φ Q U) ∧
      (let P_pos := gradient φ (QStar 0 1)
       let P_pos2 := (2 : ℝ) • gradient φ (QStar 0 1)
       let P_neg := -(2 : ℝ) • gradient φ (QStar 0 1)
       0 < inertiaOpInv lam ((QStar 0 1)ᵀ * P_pos - P_posᵀ * QStar 0 1) 1 0 ∧
       0 < inertiaOpInv lam ((QStar 0 1)ᵀ * P_pos2 - P_pos2ᵀ * QStar 0 1) 1 0 ∧
       UStar 1 1 0 < 0 ∧
       inertiaOpInv lam ((QStar 0 1)ᵀ * P_neg - P_negᵀ * QStar 0 1) = UStar 1) := by
  intro lam C φ
  let g : ℝ → ℝ := fun ω ↦ ω + 2 * Real.cos ω
  have hg_cont : Continuous g := continuous_id.add (continuous_const.mul Real.continuous_cos)
  have hga : g (-Real.pi / 2) < 0 := by
    simp only [g, neg_div, Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero]
    linarith [Real.pi_pos]
  have hgb : 0 < g 0 := by simp [g]
  obtain ⟨ω₀, hω₀_icc, hω₀_eq⟩ :=
    intermediate_value_Icc (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ 0)
      hg_cont.continuousOn ⟨hga.le, hgb.le⟩
  have hω₀_ioo : ω₀ ∈ Ioo (-Real.pi / 2) 0 := by
    refine ⟨lt_of_le_of_ne hω₀_icc.1 fun heq ↦ ?_, lt_of_le_of_ne hω₀_icc.2 fun heq ↦ ?_⟩
    · rw [heq, hω₀_eq] at hga; exact lt_irrefl 0 hga
    · rw [heq] at hω₀_eq; linarith
  refine ⟨ω₀, hω₀_ioo, hω₀_eq, ?_⟩
  intro UStar QStar
  have hlam : IsValidInertiaDiag lam := (isValidInertiaDiag_iff lam).mpr fun i j _ ↦ by simp [lam]
  have hC_skew : IsSkewMatrix C := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hφ_nn : ∀ Q, 0 ≤ φ Q := fun Q ↦ by dsimp only [φ]; positivity
  have hQStar_kin : ∀ t ∈ Icc (0 : ℝ) 1,
      QStar 0 t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      IsSkewMatrix (UStar t) ∧ HasDerivAt (QStar 0) (QStar 0 t * UStar t) t := fun t _ ↦ by
    refine ⟨exp_mem_SO_of_skew (isSkewMatrix_smul (t * ω₀) hC_skew),
      isSkewMatrix_smul ω₀ hC_skew, ?_⟩
    have hfun : QStar 0 = fun τ ↦ NormedSpace.exp (τ • (ω₀ • C)) :=
      funext fun τ ↦ by simp only [QStar, smul_smul]
    rw [hfun]; exact hasDerivAt_exp_smul_const_mat (ω₀ • C) t
  have hQStar_rot : ∀ t : ℝ, QStar 0 t = rotMat (t * ω₀) := fun t ↦
    (rotMat_eq_exp_smul_skewJ2 (t * ω₀)).symm
  have hφ_rot : ∀ θ : ℝ, φ (rotMat θ) = 2 + 2 * Real.sin θ := fun θ ↦ by
    dsimp only [φ]
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.add_apply, rotMat, C,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hso_U : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsSkewMatrix A →
      soInner A (inertiaOp lam A) = 2 * (A 1 0) ^ 2 := fun A hA ↦ by
    have hA' := (isSkewMatrix_iff A).mp hA
    have h00 : A 0 0 = 0 := by have := congr_fun (congr_fun hA' 0) 0; simp at this; linarith
    have h11 : A 1 1 = 0 := by have := congr_fun (congr_fun hA' 1) 1; simp at this; linarith
    have h01 : A 0 1 = -A 1 0 := by have := congr_fun (congr_fun hA' 1) 0; simp at this; linarith
    rw [soInner_apply, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, inertiaOp_entry, lam, h00, h11, h01]; ring
  have hf_min : ∀ θ : ℝ, (1 / 2 : ℝ) * ω₀ ^ 2 + (2 + 2 * Real.sin ω₀) ≤
      (1 / 2 : ℝ) * θ ^ 2 + (2 + 2 * Real.sin θ) := by
    let f : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) * θ ^ 2 + (2 + 2 * Real.sin θ)
    have hf_d : ∀ θ : ℝ, HasDerivAt f (g θ) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) θ θ := by
        simpa [mul_assoc] using (hasDerivAt_pow 2 θ).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ 2 + 2 * Real.sin x) (2 * Real.cos θ) θ := by
        simpa using ((Real.hasDerivAt_sin θ).const_mul 2).const_add 2
      exact (h1.fun_add h2).congr_deriv (by ring)
    have hg_d : ∀ x : ℝ, HasDerivAt g (1 - 2 * Real.sin x) x := fun x ↦
      ((hasDerivAt_id x).fun_add ((Real.hasDerivAt_cos x).const_mul 2)).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Icc (-Real.pi / 2) 0) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg_cont.continuousOn
        (fun x _ ↦ (hg_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          have hx' := interior_subset hx
          rw [(hg_d x).deriv]
          have hneg : 0 ≤ Real.sin (-x) :=
            Real.sin_nonneg_of_mem_Icc ⟨by linarith [hx'.2], by linarith [hx'.1, Real.pi_pos]⟩
          rw [Real.sin_neg] at hneg; linarith
    have hg_nonneg : ∀ θ : ℝ, ω₀ ≤ θ → 0 ≤ g θ := by
      intro θ hθ; by_cases h1 : θ ≤ 0
      · rw [← hω₀_eq]
        exact hg_mono ⟨hω₀_ioo.1.le, hω₀_ioo.2.le⟩ ⟨hω₀_ioo.1.le.trans hθ, h1⟩ hθ
      · push Not at h1; by_cases h2 : θ ≤ Real.pi / 2
        · have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩
          dsimp only [g]; linarith
        · push Not at h2; by_cases h3 : θ ≤ 2
          · have hsin := Real.sin_le (by linarith : 0 ≤ θ - Real.pi / 2)
            have hcos : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
              rw [Real.sin_sub_pi_div_two, neg_neg]
            dsimp only [g]; linarith [Real.pi_gt_three]
          · dsimp only [g]; linarith [Real.neg_one_le_cos θ]
    have hg_nonpos : ∀ θ : ℝ, θ ≤ ω₀ → g θ ≤ 0 := by
      intro θ hθ; by_cases h1 : -Real.pi / 2 ≤ θ
      · rw [← hω₀_eq]
        exact hg_mono ⟨h1, hθ.trans hω₀_ioo.2.le⟩ ⟨hω₀_ioo.1.le, hω₀_ioo.2.le⟩ hθ
      · push Not at h1; by_cases h2 : -2 ≤ θ
        · have hcos : Real.cos θ ≤ 0 := by
            rw [← Real.cos_neg]
            exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
              (by linarith [Real.pi_gt_three])).le
          dsimp only [g]; linarith [Real.pi_pos]
        · dsimp only [g]; linarith [Real.cos_le_one θ]
    intro θ; by_cases hle : ω₀ ≤ θ
    · exact monotoneOn_of_deriv_nonneg (convex_Ici ω₀)
        (fun x _ ↦ (hf_d x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf_d x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by rw [(hf_d x).deriv]; exact hg_nonneg x (interior_subset hx)) le_rfl hle hle
    · push Not at hle
      exact antitoneOn_of_deriv_nonpos (convex_Iic ω₀)
        (fun x _ ↦ (hf_d x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf_d x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by rw [(hf_d x).deriv]; exact hg_nonpos x (interior_subset hx))
        hle.le le_rfl hle.le
  have hopt : ∀ (Q : Fin 1 → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (U : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Q 0 0 = 1 → (∀ t ∈ Icc (0 : ℝ) 1, IsSkewMatrix (U t)) → ContinuousOn U (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (Q 0) (Q 0 t * U t) t) →
      smoothMLRigidBodyCost lam 1 φ QStar UStar ≤ smoothMLRigidBodyCost lam 1 φ Q U := by
    intro Q U hQ0 hU_sk hU_cont hQd
    let ω : ℝ → ℝ := fun t ↦ U t 1 0
    have hω_cont : ContinuousOn ω (Icc 0 1) :=
      (continuous_apply (0 : Fin 2)).comp_continuousOn
        ((continuous_apply (1 : Fin 2)).comp_continuousOn hU_cont)
    let ωe : ℝ → ℝ := fun t ↦ ω (Set.projIcc (0 : ℝ) 1 zero_le_one t)
    have hωe_cont : Continuous ωe :=
      hω_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
    have hωe_eq : ∀ t ∈ Icc (0 : ℝ) 1, ωe t = ω t := fun t ht ↦ by
      simp [ωe, Set.projIcc_of_mem zero_le_one ht]
    have hU_eq_ω : ∀ t ∈ Icc (0 : ℝ) 1, U t = ωe t • skewJ2 := fun t ht ↦ by
      rw [hωe_eq t ht]; have hUt := (isSkewMatrix_iff (U t)).mp (hU_sk t ht)
      have h00 : U t 0 0 = 0 := by have := congr_fun (congr_fun hUt 0) 0; simp at this; linarith
      have h11 : U t 1 1 = 0 := by have := congr_fun (congr_fun hUt 1) 1; simp at this; linarith
      have h01 : U t 0 1 = -U t 1 0 := by
        have := congr_fun (congr_fun hUt 1) 0; simp at this; linarith
      ext i j; fin_cases i <;> fin_cases j <;> simp [ω, skewJ2, h00, h11, h01]
    let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ωe s
    have hθ_d : ∀ t : ℝ, HasDerivAt θ (ωe t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hωe_cont.intervalIntegrable 0 t)
        (hωe_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hωe_cont.continuousAt
    have hQ_eq_rot : ∀ t ∈ Icc (0 : ℝ) 1, Q 0 t = rotMat (θ t) := by
      have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ Q 0 τ * (rotMat (θ τ))ᵀ) 0 t := by
        intro t ht
        refine ((hQd t ht).fun_mul
          (hasDerivAt_matrix_transpose (hasDerivAt_rotMat (hθ_d t)))).congr_deriv ?_
        have hJ_skew : skewJ2ᵀ = -skewJ2 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [skewJ2]
        rw [hU_eq_ω t ht, Matrix.transpose_mul, Matrix.transpose_smul, hJ_skew,
          smul_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
      intro t ht
      have hc := eq_of_hasDerivAt_zero_on (convex_Icc (0 : ℝ) 1).isPreconnected hd0
        ⟨le_rfl, zero_le_one⟩ ht
      have h0 : θ 0 = 0 := by simp [θ]
      rw [hQ0, h0, rotMat_zero, Matrix.transpose_one, Matrix.mul_one] at hc
      have hRtR : (rotMat (θ t))ᵀ * rotMat (θ t) = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (rotMat_mem_SO (θ t)).1
      calc Q 0 t = (Q 0 t * (rotMat (θ t))ᵀ) * rotMat (θ t) := by
            rw [Matrix.mul_assoc, hRtR, Matrix.mul_one]
        _ = rotMat (θ t) := by rw [hc, Matrix.one_mul]
    have hcs : (θ 1) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (ωe t) ^ 2 := by
      have hnn := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ ↦
        sq_nonneg (ωe t - θ 1)
      have h1 : IntervalIntegrable (fun t ↦ (ωe t) ^ 2) volume 0 1 :=
        (hωe_cont.pow 2).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun t ↦ 2 * θ 1 * ωe t) volume 0 1 :=
        (continuous_const.mul hωe_cont).intervalIntegrable 0 1
      have hexpand : ∫ t in (0 : ℝ)..1, (ωe t - θ 1) ^ 2 =
          (∫ t in (0 : ℝ)..1, (ωe t) ^ 2) - 2 * θ 1 * θ 1 + (θ 1) ^ 2 := by
        simp_rw [show ∀ t, (ωe t - θ 1) ^ 2 = ((ωe t) ^ 2 - 2 * θ 1 * ωe t) + (θ 1) ^ 2 by
          intro t; ring]
        rw [intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
          intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]; simp [θ]
      linarith
    have hcost_star : smoothMLRigidBodyCost lam 1 φ QStar UStar =
        (1 / 2 : ℝ) * ω₀ ^ 2 + (2 + 2 * Real.sin ω₀) := by
      simp only [smoothMLRigidBodyCost_apply, smoothRigidBodyCost_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have h1 : (∫ t in (0 : ℝ)..1, soInner (UStar t) (inertiaOp lam (UStar t))) = 2 * ω₀ ^ 2 := by
        simp_rw [show ∀ t, soInner (UStar t) (inertiaOp lam (UStar t)) = 2 * ω₀ ^ 2 from fun t ↦ by
          rw [hso_U (UStar t) (isSkewMatrix_smul ω₀ hC_skew)]; simp [UStar, C],
          intervalIntegral.integral_const]; norm_num
      rw [h1, show QStar 0 1 = rotMat ω₀ by simpa using hQStar_rot 1, hφ_rot ω₀]; ring
    have hcost_Q : smoothMLRigidBodyCost lam 1 φ Q U =
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (ωe t) ^ 2) + (2 + 2 * Real.sin (θ 1)) := by
      simp only [smoothMLRigidBodyCost_apply, smoothRigidBodyCost_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have h1 : (∫ t in (0 : ℝ)..1, soInner (U t) (inertiaOp lam (U t))) =
          2 * ∫ t in (0 : ℝ)..1, (ωe t) ^ 2 := by
        have hcon : (∫ t in (0 : ℝ)..1, soInner (U t) (inertiaOp lam (U t))) =
            ∫ t in (0 : ℝ)..1, 2 * (ωe t) ^ 2 :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le zero_le_one] at ht
            rw [hso_U (U t) (hU_sk t ht)]
            change 2 * (ω t) ^ 2 = 2 * (ωe t) ^ 2
            rw [hωe_eq t ht]
        rw [hcon, intervalIntegral.integral_const_mul]
      rw [h1, hQ_eq_rot 1 ⟨zero_le_one, le_rfl⟩, hφ_rot (θ 1)]; ring
    rw [hcost_star, hcost_Q]; linarith [hf_min (θ 1)]
  have hgrad_φ : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, gradient φ Q = Q + C :=
    fun Q ↦ gradient_half_frob_norm_sq_add C Q
  have hcos_pos : 0 < Real.cos ω₀ := by linarith [hω₀_ioo.2]
  have hcalc : ∀ c : ℝ,
      let P := c • gradient φ (QStar 0 1)
      inertiaOpInv lam ((QStar 0 1)ᵀ * P - Pᵀ * QStar 0 1) = (c * Real.cos ω₀) • C := by
    intro c P
    have hQ1 : QStar 0 1 = rotMat ω₀ := by simpa using hQStar_rot 1
    have hP_eq : P = c • (rotMat ω₀ + C) := by simp [P, hgrad_φ, hQ1]
    ext i j; rw [hQ1, hP_eq, inertiaOpInv_apply]
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, C, lam, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨hlam, hφ_nn, hQStar_kin, hopt, ?_⟩
  dsimp only
  have h1 := hcalc 1; have h2 := hcalc 2; have h3 := hcalc (-2)
  simp only [one_smul, one_mul] at h1
  refine ⟨by rw [h1]; simpa [C] using hcos_pos,
    by rw [h2]; have h2' : ((2 * Real.cos ω₀) • C) 1 0 = 2 * Real.cos ω₀ := by simp [C]
       linarith,
    by simpa [UStar, C] using hω₀_ioo.2,
    by rw [h3]; dsimp only [UStar]; congr 1; linarith⟩

/-- Concrete non-degenerate joint-hypothesis witness on `SO(2)^2` for
`smooth_ml_rigid_body_optimal_control`: with `n = 2`, `M = 2`, `T = 1`, `lam = ![1, 2]`,
nonzero constant body angular velocity `U₀ = !![0, -1/3; 1/3, 0] ∈ so(2)`, distinct initial
rotations `Q₀ = ![1, C]`, trajectories `Qᵃ(t) = Q₀ᵃ * exp(t • U₀) ∈ SO(2)`, and linear
terminal cost `φ(X) = trace(Aᵀ X)` with `A = -(1 / 8) • (exp(U₀) * (1 + C) * C)`, all
hypotheses of `smooth_ml_rigid_body_optimal_control` hold simultaneously and yield nonzero
costates `Pᵃ(1) = -2 • gradient φ (Qᵃ(1)) ≠ 0`. -/
theorem smooth_ml_rigid_body_optimal_control_witness :
    let lam : Fin 2 → ℝ := ![1, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -(1 / 3); 1 / 3, 0]
    let U : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ U₀
    let U' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Q₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, C]
    let Q : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a t ↦ Q₀ a * NormedSpace.exp (t • U₀)
    let E : Matrix (Fin 2) (Fin 2) ℝ := NormedSpace.exp U₀
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 / 8 : ℝ) • (E * (1 + C) * C)
    let φ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun X ↦ (Aᵀ * X).trace
    IsValidInertiaDiag lam ∧
      (U₀ ≠ 0 ∧ Q₀ 0 ≠ Q₀ 1) ∧
      (∀ a : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, Q a t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsSkewMatrix (U t)) ∧
      (∀ a : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (Q a) (Q a t * U t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t) ∧
      ContinuousOn U' (Icc (0 : ℝ) 1) ∧
      (∀ a : Fin 2, DifferentiableAt ℝ φ (Q a 1)) ∧
      (∀ (Ξ Ξ' : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ t, IsSkewMatrix (Ξ t)) →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Ξ (Ξ' t) t) →
        ContinuousOn Ξ' (Icc (0 : ℝ) 1) →
        Ξ 0 = 0 →
        deriv (fun ε : ℝ ↦
          smoothMLRigidBodyCost lam 1 φ
            (fun a τ ↦ Q a τ * NormedSpace.exp (ε • Ξ τ))
            (fun t ↦ (Q 0 t * NormedSpace.exp (ε • Ξ t))ᵀ *
              deriv (fun τ ↦ Q 0 τ * NormedSpace.exp (ε • Ξ τ)) t)) 0 = 0) ∧
      (∃ P : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        IsSymMLRigidBodySol lam (Icc (0 : ℝ) 1) Q P ∧
        (∀ a : Fin 2, P a 1 ≠ 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          U t = ∑ a : Fin 2, inertiaOpInv lam ((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t)) ∧
        (∀ a : Fin 2, P a 1 = -(2 : ℝ) • gradient φ (Q a 1))) := by
  intro lam C U₀ U U' Q₀ Q E A φ
  have hlam : IsValidInertiaDiag lam := by
    rw [isValidInertiaDiag_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢ <;> norm_num
  have hU₀_ne : U₀ ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congr_fun h0 1) 0; simp [U₀] at h1
  have hQ₀_ne : Q₀ 0 ≠ Q₀ 1 := fun h0 ↦ by
    have h1 := congr_fun (congr_fun h0 1) 0; simp [Q₀, C] at h1
  have hC_skew : IsSkewMatrix C := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hC_SO : C ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    dsimp only [C]; rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]; norm_num
  have hQ₀_SO : ∀ a : Fin 2, Q₀ a ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := fun a ↦ by
    fin_cases a
    · exact one_mem _
    · exact hC_SO
  have hU₀_skew : IsSkewMatrix U₀ := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [U₀]
  have hQ_SO : ∀ a : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, Q a t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    fun a t _ ↦ mul_mem (hQ₀_SO a) (exp_mem_SO_of_skew (isSkewMatrix_smul t hU₀_skew))
  have hU_skew : ∀ t ∈ Icc (0 : ℝ) 1, IsSkewMatrix (U t) := fun _ _ ↦ hU₀_skew
  have hQd : ∀ a : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (Q a) (Q a t * U t) t := fun a t _ ↦ by
    simpa [Q, U, Matrix.mul_assoc] using
      hasDerivAt_const_mul_matrix (Q₀ a) (hasDerivAt_exp_smul_const_mat U₀ t)
  have hUd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t := fun t _ ↦ hasDerivAt_const t U₀
  have hU'_cont : ContinuousOn U' (Icc (0 : ℝ) 1) := continuousOn_const
  let φL : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := φ
        map_add' := fun X Y ↦ by simp only [φ, Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r X ↦ by
          simp only [φ, RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
  have hφ_all : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, DifferentiableAt ℝ φ X :=
    fun _ ↦ φL.differentiableAt
  have hφ : ∀ a : Fin 2, DifferentiableAt ℝ φ (Q a 1) := fun a ↦ hφ_all (Q a 1)
  have hgrad_φ : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, gradient φ X = A := fun X ↦ by
    have hfd : HasFDerivAt φ φL X := φL.hasFDerivAt
    apply ext_inner_right ℝ; intro H
    rw [← fderiv_eq_frobenius_inner_gradient H, hfd.fderiv]
    change (Aᵀ * H).trace = ⟪A, H⟫_ℝ
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU₀_eq : U₀ = (1 / 3 : ℝ) • C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, C]
  have hU₀C : Commute U₀ C := by
    rw [hU₀_eq]; exact (Commute.refl C).smul_left (1 / 3 : ℝ)
  have hEC : Commute E C := hU₀C.exp_left
  have hE_SO : E ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    simpa [E, one_smul] using exp_mem_SO_of_skew (isSkewMatrix_smul (1 : ℝ) hU₀_skew)
  have hEtE : Eᵀ * E = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hE_SO.1
  have hC_tr : Cᵀ = -C := (isSkewMatrix_iff C).mp hC_skew
  have hC_sq : C * C = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hAE : Aᵀ * E = (1 / 8 : ℝ) • (C * (1 - C)) := by
    have hAt : Aᵀ = (1 / 8 : ℝ) • (C * (1 - C) * Eᵀ) := by
      dsimp only [A]
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_add, Matrix.transpose_one, hC_tr, ← sub_eq_add_neg,
        Matrix.neg_mul, smul_neg, neg_smul, neg_neg, Matrix.mul_assoc]
    rw [hAt, Matrix.smul_mul, Matrix.mul_assoc, hEtE, Matrix.mul_one]
  have hA_ne : A ≠ 0 := fun hA0 ↦ by
    have h0 : (Aᵀ * E) 0 0 = 0 := by simp [hA0]
    have h1 : Aᵀ * E = (1 / 8 : ℝ) • (C + 1) := by
      rw [hAE, Matrix.mul_sub, Matrix.mul_one, hC_sq, sub_neg_eq_add]
    rw [h1] at h0
    simp [C] at h0
  have hM₀ : inertiaOp lam U₀ = C := by
    ext i j; rw [inertiaOp_entry]; fin_cases i <;> fin_cases j <;> simp [U₀, lam, C] <;> ring
  have hstat : ∀ (Ξ Ξ' : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc (0 : ℝ) 1) →
      Ξ 0 = 0 →
      deriv (fun ε : ℝ ↦
        smoothMLRigidBodyCost lam 1 φ
          (fun a τ ↦ Q a τ * NormedSpace.exp (ε • Ξ τ))
          (fun t ↦ (Q 0 t * NormedSpace.exp (ε • Ξ t))ᵀ *
            deriv (fun τ ↦ Q 0 τ * NormedSpace.exp (ε • Ξ τ)) t)) 0 = 0 := by
    intro Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0
    have hΞ_cont : ContinuousOn Ξ (Icc (0 : ℝ) 1) :=
      fun t ht ↦ (hΞd t ht).continuousAt.continuousWithinAt
    have hcost_eq : ∀ ε : ℝ,
        smoothMLRigidBodyCost lam 1 φ
          (fun a τ ↦ Q a τ * NormedSpace.exp (ε • Ξ τ))
          (fun t ↦ (Q 0 t * NormedSpace.exp (ε • Ξ t))ᵀ *
            deriv (fun τ ↦ Q 0 τ * NormedSpace.exp (ε • Ξ τ)) t) =
          smoothRigidBodyCost lam 1 (variedControl U Ξ Ξ' ε) +
            ∑ a : Fin 2, φ (Q a 1 * NormedSpace.exp (ε • Ξ 1)) := fun ε ↦ by
      rw [smoothMLRigidBodyCost_apply]; congr 1
      simp only [smoothRigidBodyCost_apply]; congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      obtain ⟨hd, halg⟩ := hasDerivAt_varied_state (hQ_SO 0 t ht) (hQd 0 t ht) (hΞ_skew t)
        (hΞd t ht) ε
      have hd_eq : deriv (fun τ ↦ Q 0 τ * NormedSpace.exp (ε • Ξ τ)) t =
          (Q 0 t * NormedSpace.exp (ε • Ξ t)) * variedControl U Ξ Ξ' ε t := hd.deriv
      rw [hd_eq]; dsimp only at halg; rw [halg]
    have hrun := hasDerivAt_smoothRigidBodyCost_variation lam zero_lt_one (U := U)
      continuousOn_const hΞ_cont hΞ'_cont
    have hterm_a : ∀ a : Fin 2,
        HasDerivAt (fun ε : ℝ ↦ φ (Q a 1 * NormedSpace.exp (ε • Ξ 1)))
          ⟪gradient φ (Q a 1), Q a 1 * Ξ 1⟫_ℝ 0 := fun a ↦
      hasDerivAt_comp_frobenius_gradient (hφ a)
        (hasDerivAt_const_mul_matrix (Q a 1) (hasDerivAt_exp_eps_smul (Ξ 1))) (by simp)
    have htot := hrun.fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm_a a)
    let Mom : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ C
    have hMom_eq : ∀ t, inertiaOp lam (U t) = Mom t := fun _ ↦ hM₀
    have hibp := integral_soInner_ibp zero_lt_one (M := Mom) (M' := fun _ ↦ 0) (U := U)
      (fun t _ ↦ hasDerivAt_const t C) continuousOn_const continuousOn_const hΞd hΞ'_cont
    have h00 : soInner (Mom 0) (Ξ 0) = 0 := by
      rw [hΞ0, soInner_apply, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    have hcomm : ∀ t, (0 : Matrix (Fin 2) (Fin 2) ℝ) - (Mom t * U t - U t * Mom t) = 0 := by
      intro t; change 0 - (C * U₀ - U₀ * C) = 0
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, U₀]
    have hint_zero : (∫ t in (0 : ℝ)..1,
        soInner ((0 : Matrix (Fin 2) (Fin 2) ℝ) - (Mom t * U t - U t * Mom t)) (Ξ t)) = 0 := by
      have hcon : (∫ t in (0 : ℝ)..1,
          soInner ((0 : Matrix (Fin 2) (Fin 2) ℝ) - (Mom t * U t - U t * Mom t)) (Ξ t)) =
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [hcomm t, soInner_apply, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
      rw [hcon, intervalIntegral.integral_zero]
    rw [h00, hint_zero, sub_zero, sub_zero] at hibp
    have hsum_term : ∑ a : Fin 2, ⟪gradient φ (Q a 1), Q a 1 * Ξ 1⟫_ℝ =
        -(1 / 2 : ℝ) * soInner C (Ξ 1) := by
      have hQ01 : Q 0 1 = E := by simp [Q, Q₀, E]
      have hQ11 : Q 1 1 = E * C := by simp [Q, Q₀, E, hEC.eq]
      have hmat : Aᵀ * Q 0 1 + Aᵀ * Q 1 1 = (1 / 4 : ℝ) • C := by
        rw [hQ01, hQ11, ← Matrix.mul_assoc, hAE, Matrix.smul_mul, ← smul_add]
        have halg : C * (1 - C) + C * (1 - C) * C = (2 : ℝ) • C := by
          rw [Matrix.mul_sub, Matrix.mul_one, hC_sq, sub_neg_eq_add,
            Matrix.add_mul, Matrix.one_mul, hC_sq, two_smul]
          abel
        rw [halg, smul_smul]; norm_num
      simp only [Fin.sum_univ_two, hgrad_φ, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.trace_add,
        ← Matrix.add_mul, hmat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, soInner_apply]
      ring
    simp_rw [hcost_eq]
    rw [htot.deriv]
    simp_rw [hMom_eq]
    rw [hibp, hsum_term]
    ring
  obtain ⟨P, hsym, hU_eq, hPT, _⟩ :=
    smooth_ml_rigid_body_optimal_control hlam zero_lt_one hQ_SO hU_skew hQd hUd hU'_cont hφ hstat
  have hP_ne : ∀ a : Fin 2, P a 1 ≠ 0 := fun a hPa ↦ by
    rw [hPT a, hgrad_φ, smul_eq_zero] at hPa
    rcases hPa with h2 | hA
    · norm_num at h2
    · exact hA_ne hA
  exact ⟨hlam, ⟨hU₀_ne, hQ₀_ne⟩, hQ_SO, hU_skew, hQd, hUd, hU'_cont, hφ, hstat,
    ⟨P, hsym, hP_ne, hU_eq, hPT⟩⟩

end SmoothMLRigidBody

end Papers.arxiv_2404_06556
