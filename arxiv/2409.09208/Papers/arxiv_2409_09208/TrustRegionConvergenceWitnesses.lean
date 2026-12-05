

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kiessling, Sven Leyffer, Charlie
   Vanaret, "A Unified Funnel Restoration SQP Algorithm", arXiv:2409.09208,
   https://arxiv.org/abs/2409.09208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09208.TrustRegionConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses for Trust-Region Funnel-SQP

Non-vacuity and active-trajectory witnesses on `EuclideanSpace ℝ (Fin 2)` exercising
`Optimization.tr_funnel_sqp_global_convergence`,
`Optimization.tr_funnel_sqp_infinite_run_convergence`, and
`Optimization.tr_funnel_sqp_restoration_failure_limit` from `TrustRegionConvergence`.

## Main declarations

- `Optimization.exists_tr_funnel_sqp_convergence_witness_fin2`: active Algorithm 3 trajectory
  converging finitely to the MFCQ KKT minimizer `(1, 0)` on
  `min { (1 / 2) ((y₀ - 1)² + y₁²) | y₀ + y₁ = 1, y ≥ 0 }`.
- `Optimization.exists_tr_funnel_sqp_restoration_witness_fin2`: restoration-failure sequence on the
  everywhere-infeasible system `y₀ + y₁ + 1 = 0, y ≥ 0` where `(TR-QP)` is empty for all `y ≥ 0`
  and restoration converges to an infeasible limit point.

## Source correspondence

- `05-convergence.tex`: Section 5.2 Theorem 2 (lines 264–303),
  Outcomes (1) and (3).

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Metric Optimization Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2409_09208

section Fin2Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev R1 := EuclideanSpace ℝ (Fin 1)

private lemma lin_con_grad_fin2 (k : ℝ) (x : R2) :
    ∇ (fun y : R2 ↦ y 0 + y 1 + k) x = !₂[1, 1] := by
  let L : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1
  have hfun : (fun y : R2 ↦ y 0 + y 1 + k) = fun y ↦ L y + k := by ext y; simp [L]
  have hL : InnerProductSpace.toDual ℝ R2 (!₂[(1 : ℝ), 1]) = L := by
    ext v; change ⟪!₂[(1 : ℝ), 1], v⟫_ℝ = v 0 + v 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
  exact (hasGradientAt_iff_hasFDerivAt.2
    ((hfun ▸ (L.hasFDerivAt.add_const k)).congr_fderiv hL.symm)).gradient

private lemma lin_con_hess_fin2 (k : ℝ) (y : R2) :
    hessianMatrix (fun z : R2 ↦ z 0 + z 1 + k) y = 0 := by
  have h1 : (fun z : R2 ↦ z 0 + z 1 + k) = fun z ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z + k := by ext z; simp
  have hfd : fderiv ℝ (fun z : R2 ↦ z 0 + z 1 + k) = fun _ ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := funext fun _ ↦ by
    simpa [h1] using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add_const k).fderiv
  ext a b; rw [hessianMatrix_apply, hfd]; simp

private lemma norm_one_matrix_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Matrix.toEuclideanLin]

private lemma mem_closedBall2_fin2 {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 4) :
    (!₂[a, b] : R2) ∈ Metric.closedBall (0 : R2) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num; exact h

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness exercising `tr_funnel_sqp_infinite_run_convergence`
and `tr_funnel_sqp_global_convergence` on `min { (1/2) ((y₀ - 1)² + y₁²) | y₀ + y₁ = 1, y ≥ 0 }`
along the exact Trust-Region Funnel-SQP trajectory `(0, 1) ↦ (1/2, 1/2) ↦ (1, 0) ↦ ...` with
`(W₁ ≡ 1, ΔCirc = 1/2, β = κ = δ = σ = γ₁ = γ₂ = 1/2)`. -/
theorem exists_tr_funnel_sqp_convergence_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin 2)))
      (W₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ),
      HasNCOAssumptions f c X 1 ∧ (∀ y ∈ X, ‖W₁ y‖ ≤ 1) ∧
      x 0 ∈ X ∩ nonnegOrthant 2 ∧
      τ 0 = funnelInitWidth 2 1 (ncoInfeasibility c (x 0)) ∧
      (∀ k : ℕ, IsTROuterStep f c X W₁ (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2)
        (x k) (x (k + 1)) (τ k) (τ (k + 1)) (Δ k)) ∧
      (∃ xLim ∈ X ∩ nonnegOrthant 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun r ↦ x (φ r)) Filter.atTop (nhds xLim) ∧
        IsNCOFeasible c xLim ∧ IsNCOMFCQ c xLim ∧ ∃ lam mu, IsNCOKKT f c xLim lam mu) := by
  let f : R2 → ℝ := fun y ↦ (1 / 2 : ℝ) * ((y 0 - 1) ^ 2 + (y 1) ^ 2)
  let c : R2 → R1 := fun y ↦ !₂[y 0 + y 1 - 1]
  let X : Set R2 := Metric.closedBall 0 2
  let W₁ : R2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let x : ℕ → R2
    | 0 => !₂[(0 : ℝ), 1]
    | 1 => !₂[(1 / 2 : ℝ), 1 / 2]
    | _ + 2 => !₂[(1 : ℝ), 0]
  let τ : ℕ → ℝ := fun _ ↦ 2
  let Δ : ℕ → ℕ → ℝ := fun _ j ↦ (1 / 2 : ℝ) ^ (j + 1)
  have hc0 : (fun y : R2 ↦ c y 0) = fun y ↦ y 0 + y 1 + (-1) := by ext y; simp [c]; ring
  have hc_grad : ∀ y : R2, ∇ (fun z ↦ c z 0) y = !₂[(1 : ℝ), 1] := fun y ↦ by
    rw [hc0]; exact lin_con_grad_fin2 (-1) y
  have hf_grad : ∀ y : R2, ∇ f y = !₂[y 0 - 1, y 1] := fun y ↦ by
    let g0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).sub_const 1).pow 2
    let g1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)).pow 2
    have hsum : HasFDerivAt f
        ((y 0 - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          y 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
      have h := (g0.add g1).const_mul (1 / 2 : ℝ)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp; ring
    have hL : InnerProductSpace.toDual ℝ R2 (!₂[y 0 - 1, y 1]) =
        (y 0 - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          y 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v; change ⟪!₂[y 0 - 1, y 1], v⟫_ℝ = (y 0 - 1) * v 0 + y 1 * v 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
    exact (hasGradientAt_iff_hasFDerivAt.2 (hsum.congr_fderiv hL.symm)).gradient
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  have hc_cd : ContDiff ℝ 2 c := contDiff_euclidean_iff.2 fun j ↦ by
    rw [Subsingleton.elim j 0, hc0]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).add contDiff_const
  have hf_hess : ∀ y : R2, hessianMatrix f y = 1 := fun y ↦ by
    have hfd : fderiv ℝ f = fun z : R2 ↦
        (z 0 - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          z 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := funext fun z ↦ by
      rw [← toDual_gradient, hf_grad]
      ext v
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      simp [mul_comm]
    ext a b
    have hd2 : HasFDerivAt (fun z : R2 ↦
        (z 0 - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          z 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) +
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const 1).smul_const _).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.smul_const _)
    rw [hessianMatrix_apply, hfd, hd2.fderiv]
    fin_cases a <;> fin_cases b <;> simp
  have hA : HasNCOAssumptions f c X 1 := (hasNCOAssumptions_iff _ _ _ _).2
    ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩, isCompact_closedBall 0 2,
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, hf_cd.contDiffOn, hc_cd.contDiffOn⟩, one_pos,
      fun y _ ↦ ⟨by rw [hf_hess y]; exact norm_one_matrix_fin2, fun j ↦ by
        rw [Subsingleton.elim j 0, hc0, lin_con_hess_fin2, norm_zero]
        exact zero_le_one⟩⟩
  have hW : ∀ y ∈ X, ‖W₁ y‖ ≤ 1 := fun _ _ ↦ norm_one_matrix_fin2
  have hx_mem : ∀ k : ℕ, x k ∈ X ∩ nonnegOrthant 2 := fun k ↦ by
    rcases k with _ | _ | k <;>
      exact ⟨mem_closedBall2_fin2 (by norm_num),
        (mem_nonnegOrthant_iff _).2 fun i ↦ by fin_cases i <;> norm_num [x]⟩
  have hτ0 : τ 0 = funnelInitWidth 2 1 (ncoInfeasibility c (x 0)) := by
    have h0 : ncoInfeasibility c (x 0) = 0 := by simp [ncoInfeasibility_def, l1VecNorm_def, c, x]
    rw [h0, funnelInitWidth_apply]; norm_num [τ]
  have hopt_step : ∀ (x0 : R2) (d : R2), c x0 0 = 0 →
      d = !₂[(1 / 2 : ℝ), -(1 / 2 : ℝ)] → 0 ≤ x0 0 → x0 0 + 1 / 2 ≤ 1 →
      (1 / 2 : ℝ) ≤ x0 1 → x0 0 + x0 1 = 1 →
      IsTRQPPrimalOpt f c 1 x0 (1 / 2) d ∧
      funnelOptimalityAccepted (1 / 2) (1 / 2) (1 / 2) 2 (ncoInfeasibility c x0)
        (ncoInfeasibility c (x0 + d)) (funnelPredObjRed f 1 x0 d) (funnelActualObjRed f x0 d) ∧
      funnelSwitching (1 / 2) (funnelPredObjRed f 1 x0 d) (ncoInfeasibility c x0) := by
    intro x0 d hc0_x hd hx0_nn hx0_0 hx0_1 hxsum
    have hinf0 : ncoInfeasibility c x0 = 0 := by
      rw [ncoInfeasibility_def, l1VecNorm_def, Fin.sum_univ_one, hc0_x, abs_zero]
    have hd_feas : IsTRQPFeasible c x0 (1 / 2) d := by
      refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, linfVecNorm_le_iff.2 ⟨by norm_num, fun i ↦ ?_⟩⟩
      · rw [Subsingleton.elim j 0, hc0_x, hc_grad, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two, hd]; simp
      · fin_cases i <;> simp [hd] <;> linarith
      · fin_cases i <;> norm_num [hd]
    have hqp_opt : IsTRQPPrimalOpt f c 1 x0 (1 / 2) d := by
      refine ⟨hd_feas, fun q hq ↦ ?_⟩
      have hq1 : q 1 = -q 0 := by
        have := hq.1.1 0
        rw [hc0_x, hc_grad, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, zero_add] at this
        linarith
      have hq0_le : q 0 ≤ 1 / 2 := (abs_le.1 ((abs_apply_le_linfVecNorm q 0).trans hq.2)).2
      have hqp_q : qpObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (∇ f x0).ofLp q.ofLp =
          q 0 ^ 2 + (x0 0 - 1 - x0 1) * q 0 := by
        rw [qpObj_def, hf_grad]; simp [dotProduct, Fin.sum_univ_two, hq1]; ring
      have hqp_d : qpObj (1 : Matrix (Fin 2) (Fin 2) ℝ) (∇ f x0).ofLp d.ofLp =
          (1 / 2 : ℝ) ^ 2 + (x0 0 - 1 - x0 1) * (1 / 2 : ℝ) := by
        rw [qpObj_def, hf_grad]; simp [dotProduct, Fin.sum_univ_two, hd]; ring
      rw [hqp_q, hqp_d]
      nlinarith [show q 0 ≤ 1 / 2 from hq0_le,
        show x0 0 - 1 - x0 1 = -2 * (1 - x0 0) by linarith,
        show (0 : ℝ) ≤ 1 - x0 0 - 1 / 2 by linarith]
    have hinfd : ncoInfeasibility c (x0 + d) = 0 := by
      rw [ncoInfeasibility_def, l1VecNorm_def, Fin.sum_univ_one]
      have hcx : c (x0 + d) 0 = 0 := by simp [c, hd]; linarith
      rw [hcx, abs_zero]
    have hpred : funnelPredObjRed f 1 x0 d = 1 - x0 0 - 1 / 4 := by
      rw [funnelPredObjRed_eq, hf_grad, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp [hd]; linarith
    have harm_eq : funnelActualObjRed f x0 d = funnelPredObjRed f 1 x0 d := by
      rw [funnelActualObjRed_apply, hpred]
      change (1 / 2 : ℝ) * ((x0 0 - 1) ^ 2 + (x0 1) ^ 2) -
        (1 / 2 : ℝ) * (((x0 0 + d 0) - 1) ^ 2 + (x0 1 + d 1) ^ 2) = _
      have hd0 : d 0 = 1 / 2 := by simp [hd]
      have hd1 : d 1 = -(1 / 2) := by simp [hd]
      rw [hd0, hd1]; linarith
    have hpred_nn : 0 ≤ funnelPredObjRed f 1 x0 d := by linarith
    have hsw : funnelSwitching (1 / 2) (funnelPredObjRed f 1 x0 d) (ncoInfeasibility c x0) := by
      rw [hinf0]; exact funnelSwitching_of_zero_violation _ hpred_nn
    exact ⟨hqp_opt, funnelOptimalityAccepted_f_step (by rw [hinfd]; norm_num) hsw
      (by linarith), hsw⟩
  have hstep : ∀ k : ℕ, IsTROuterStep f c X W₁ (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2)
      (1 / 2) (x k) (x (k + 1)) (τ k) (τ (k + 1)) (Δ k) := fun k ↦ by
    refine ⟨by norm_num [Δ], fun j ↦ ⟨by simp [Δ, pow_succ]; ring_nf; rfl,
        by simp [Δ, pow_succ]; ring_nf; rfl⟩, hx_mem (k + 1), Or.inl ⟨0, ?_⟩⟩
    rcases k with _ | _ | k
    · obtain ⟨hopt, hacc, hsw⟩ := hopt_step (x 0) !₂[1 / 2, -(1 / 2)]
        (by simp [c, x]) rfl (by norm_num [x]) (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
      exact ⟨!₂[1 / 2, -(1 / 2)], fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        by simpa [Δ, W₁] using hopt, by simpa [Δ, W₁, τ] using hacc,
        by ext i; fin_cases i <;> norm_num [x], Or.inl ⟨hsw, rfl⟩⟩
    · obtain ⟨hopt, hacc, hsw⟩ := hopt_step (x 1) !₂[1 / 2, -(1 / 2)]
        (by simp [c, x]; norm_num) rfl (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
        (by norm_num [x])
      exact ⟨!₂[1 / 2, -(1 / 2)], fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        by simpa [Δ, W₁] using hopt, by simpa [Δ, W₁, τ] using hacc,
        by ext i; fin_cases i <;> norm_num [x], Or.inl ⟨hsw, rfl⟩⟩
    · let xInf : R2 := !₂[(1 : ℝ), 0]
      have hxInf_eq : x (k + 2) = xInf := rfl
      have hfeas0 : IsTRQPFeasible c xInf (1 / 2) 0 := by
        refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩,
          by rw [(linfVecNorm_eq_zero_iff (0 : R2)).2 rfl]; norm_num⟩
        · rw [Subsingleton.elim j 0]; simp [c, xInf]
        · fin_cases i <;> norm_num [xInf]
      have hkkt0 : IsTRQPPrimalOpt f c 1 xInf (1 / 2) 0 := by
        refine ⟨hfeas0, fun q hq ↦ ?_⟩
        rw [qpObj_def, qpObj_def, hf_grad]
        have hq0 : (0 : R2).ofLp = 0 := rfl
        have h1 : q.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ q.ofLp) =
            (q 0) ^ 2 + (q 1) ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring
        have h2 : !₂[xInf 0 - 1, xInf 1].ofLp ⬝ᵥ q.ofLp = 0 := by
          simp [xInf, dotProduct, Fin.sum_univ_two]
        simp only [hq0, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_add, h1, h2]
        nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have hinf0 : ncoInfeasibility c xInf = 0 := by
        simp [ncoInfeasibility_def, l1VecNorm_def, c, xInf]
      have hsw0 : funnelSwitching (1 / 2) (funnelPredObjRed f 1 xInf 0)
          (ncoInfeasibility c xInf) := by
        rw [hinf0, funnelPredObjRed_zero]; exact funnelSwitching_of_zero_violation _ le_rfl
      have hacc0 : funnelOptimalityAccepted (1 / 2) (1 / 2) (1 / 2) 2 (ncoInfeasibility c xInf)
          (ncoInfeasibility c (xInf + 0)) (funnelPredObjRed f 1 xInf 0)
          (funnelActualObjRed f xInf 0) :=
        funnelOptimalityAccepted_f_step (by rw [add_zero, hinf0]; norm_num) hsw0
          (by rw [funnelPredObjRed_zero, funnelActualObjRed_zero]; norm_num)
      exact ⟨0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        by simpa [Δ, W₁, hxInf_eq] using hkkt0, by simpa [Δ, W₁, τ, hxInf_eq] using hacc0,
        by change xInf = xInf + 0; rw [add_zero], Or.inl ⟨by rw [hxInf_eq]; exact hsw0, rfl⟩⟩
  obtain ⟨_, _, xLim, hxLim, φ, hφ_mono, hφ_lim, hxLim_feas, hkkt_imp, _, _⟩ :=
    tr_funnel_sqp_infinite_run_convergence hA hW (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hx_mem 0) hτ0 hstep
  have hxLim_eq : xLim = !₂[(1 : ℝ), 0] := by
    have hconst : ∀ᶠ r in Filter.atTop, x (φ r) = !₂[(1 : ℝ), 0] :=
      (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 2)).mono fun r hr ↦ by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
        rw [hk, Nat.add_comm]
    exact tendsto_nhds_unique hφ_lim (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  have hmfcq_lim : IsNCOMFCQ c xLim := by
    rw [isNCOMFCQ_iff]; refine ⟨hxLim_feas, ?_, !₂[-1, 1], fun j ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro a ha j
      rw [Subsingleton.elim j 0]; rw [Fin.sum_univ_one, hc_grad] at ha
      simpa using congr_arg (fun v : R2 ↦ v 0) ha
    · rw [Subsingleton.elim j 0, hc_grad, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]; simp
    · fin_cases i
      · exfalso; rw [hxLim_eq] at hi; norm_num at hi
      · norm_num
  exact ⟨f, c, X, W₁, x, τ, Δ, hA, hW, hx_mem 0, hτ0, hstep,
    xLim, hxLim, φ, hφ_mono, hφ_lim, hxLim_feas, hmfcq_lim, hkkt_imp hmfcq_lim⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness exercising `tr_funnel_sqp_restoration_failure_limit`
and the restoration-failure case of `tr_funnel_sqp_global_convergence` on the everywhere-infeasible
constraint `c(y) = !₂[y₀ + y₁ + 1]`: `(TR-QP)` is empty for every `y ∈ nonnegOrthant 2` and `Δ`,
and restoration converges to the infeasible limit point `0` (`1 ≤ ncoInfeasibility c 0`). -/
theorem exists_tr_funnel_sqp_restoration_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin 2)))
      (W₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ)
      (y : ℕ → EuclideanSpace ℝ (Fin 2)) (yLim : EuclideanSpace ℝ (Fin 2)) (ψ : ℕ → ℕ),
      HasNCOAssumptions f c X 1 ∧ (∀ z ∈ X, ‖W₁ z‖ ≤ 1) ∧
      x 0 ∈ X ∩ nonnegOrthant 2 ∧ 0 < τ 0 ∧
      trqpFeasibleSet c (x 0) (Δ 0 0) = ∅ ∧
      (∀ r : ℕ, y r ∈ X ∩ nonnegOrthant 2) ∧
      yLim ∈ X ∩ nonnegOrthant 2 ∧ StrictMono ψ ∧
      Filter.Tendsto (fun r ↦ y (ψ r)) Filter.atTop (nhds yLim) ∧
      0 < ncoInfeasibility c yLim ∧
      (∀ r : ℕ, ∀ Δ' : ℝ, (1 / 2 : ℝ) ≤ Δ' →
        ¬ (ncoInfeasibility c (y r) ≤ (1 / 2 : ℝ) * τ 0 ∧
            ∃ d : EuclideanSpace ℝ (Fin 2), IsTRQPFeasible c (y r) Δ' d)) := by
  let f : R2 → ℝ := fun _ ↦ 0
  let c : R2 → R1 := fun y ↦ !₂[y 0 + y 1 + 1]
  let X : Set R2 := Metric.closedBall 0 1
  let W₁ : R2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let x : ℕ → R2 := fun _ ↦ 0
  let τ : ℕ → ℝ := fun _ ↦ 2
  let Δ : ℕ → ℕ → ℝ := fun _ _ ↦ 1 / 2
  let y : ℕ → R2 := fun _ ↦ 0
  have hc0 : (fun z : R2 ↦ c z 0) = fun z ↦ z 0 + z 1 + 1 := by ext z; simp [c]
  have hc_grad : ∀ z : R2, ∇ (fun w ↦ c w 0) z = !₂[(1 : ℝ), 1] := fun z ↦ by
    rw [hc0]; exact lin_con_grad_fin2 1 z
  have hf_cd : ContDiff ℝ 2 f := contDiff_const
  have hc_cd : ContDiff ℝ 2 c := contDiff_euclidean_iff.2 fun j ↦ by
    rw [Subsingleton.elim j 0, hc0]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).add contDiff_const
  have hA : HasNCOAssumptions f c X 1 := (hasNCOAssumptions_iff _ _ _ _).2
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, hf_cd.contDiffOn, hc_cd.contDiffOn⟩, one_pos,
      fun z _ ↦ ⟨by
        have h0 : hessianMatrix f z = 0 := by
          have hfd : fderiv ℝ f = 0 := funext fun _ ↦ (hasFDerivAt_const _ _).fderiv
          ext a b; rw [hessianMatrix_apply, hfd]; simp
        rw [h0, norm_zero]; exact zero_le_one, fun j ↦ by
        rw [Subsingleton.elim j 0, hc0, lin_con_hess_fin2, norm_zero]
        exact zero_le_one⟩⟩
  have h0_mem : (0 : R2) ∈ X ∩ nonnegOrthant 2 :=
    ⟨Metric.mem_closedBall_self zero_le_one, (mem_nonnegOrthant_iff _).2 fun _ ↦ le_rfl⟩
  have hemp : ∀ z ∈ nonnegOrthant 2, ∀ r : ℝ, trqpFeasibleSet c z r = ∅ := fun z hz r ↦ by
    ext d; simp only [mem_trqpFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hd
    have hlin := hd.1.1 0
    rw [hc_grad, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hlin
    have hd0 : 0 ≤ z 0 + d 0 := hd.1.2 0
    have hd1 : 0 ≤ z 1 + d 1 := hd.1.2 1
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, mul_one] at hlin
    linarith
  have hfail : ∀ r : ℕ, ∀ Δ' : ℝ, (1 / 2 : ℝ) ≤ Δ' →
      ¬ (ncoInfeasibility c (y r) ≤ (1 / 2 : ℝ) * τ 0 ∧
          ∃ d : EuclideanSpace ℝ (Fin 2), IsTRQPFeasible c (y r) Δ' d) :=
    fun r Δ' _ ⟨_, d, hd⟩ ↦ by
      have hm : d ∈ trqpFeasibleSet c (y r) Δ' := (mem_trqpFeasibleSet_iff _ _ _ _).2 hd
      rw [hemp 0 h0_mem.2 Δ'] at hm
      exact hm
  obtain ⟨yLim, hyLim_mem, ψ, hψ_mono, hψ_lim, hcase, hmfcq_pos⟩ :=
    tr_funnel_sqp_restoration_failure_limit hA (by norm_num) (by norm_num : (0 : ℝ) < τ 0)
      (fun _ ↦ h0_mem) hfail
  have hpos : 0 < ncoInfeasibility c yLim := hmfcq_pos fun z _ hfz ↦ by
    exfalso
    have h0 : z 0 + z 1 + 1 = 0 := congr_arg (fun v : R1 ↦ v 0) hfz.1
    linarith [hfz.2 0, hfz.2 1]
  exact ⟨f, c, X, W₁, x, τ, Δ, y, yLim, ψ, hA, fun _ _ ↦ norm_one_matrix_fin2, h0_mem,
    by norm_num [τ], hemp 0 h0_mem.2 (1 / 2), fun _ ↦ h0_mem, hyLim_mem, hψ_mono, hψ_lim, hpos,
    hfail⟩

end Fin2Witnesses

end Papers.arxiv_2409_09208
