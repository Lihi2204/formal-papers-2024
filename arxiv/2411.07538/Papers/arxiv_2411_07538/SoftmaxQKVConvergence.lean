module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingqing Song, Boran Han, Shuai Zhang, Jie
   Ding, Mingyi Hong, "Unraveling the Gradient Descent Dynamics of Transformers",
   arXiv:2411.07538 (v1), https://arxiv.org/abs/2411.07538. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2411_07538.Defs
public import Papers.arxiv_2411_07538.Gradients

import Mathlib.Analysis.Normed.Module.Convex
import Papers.arxiv_2411_07538.SoftmaxGradients
import Papers.arxiv_2411_07538.SoftmaxLipschitz
import Papers.arxiv_2411_07538.SoftmaxPerturbation
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Joint `(W^Q, W^K, W^V)` Convergence and Multi-Head Counterexample for Softmax Attention

This module formalizes joint `(W^Q, W^K, W^V)` gradient descent convergence for multi-head Softmax
Transformers in Song et al. (`arXiv:2411.07538v1`, Section 3.1 and Appendix 1.3) under standard
Lean axioms, along with the `H = 2` stationary-subspace counterexample to the literal
`opNorm W^O` initialization condition (`\label{eq:initialqkv}`) and a concrete non-vacuity witness
in the intended multi-head domain.

## Main declarations

- Multi-head counterexample (`\label{thm:qkv}`, `\label{eq:initialqkv}`):
  `thm_qkv_multihead_counterexample`.
- Initialization bound and repaired global linear convergence (`\label{thm:qkv}`,
  `\label{qkvinduction}`): `softmaxQKVInitBound`, `softmaxQKVInitBound_def`,
  `softmaxQKVInitBound_pos`, `softmaxLoss_gdQKVTraj_le`, `softmaxLoss_gdQKVTraj_le_of_one`,
  `softmaxLoss_gdQKVTraj_le_nonvacuous`.
- Shared Softmax perturbation, drift, and smooth-PL helpers reused by the linear-MLP extension:
  `one_le_d_of_minHeadOutputNorm_pos`, `featureMatrix_softmax_sub_le`, `sqrt_sum_opNorm_sq_le`,
  `headFrobNorm_drift_of_sum_le`, `headFrobNorm_QK_drift_and_opNorm_le`, `pl_bound_gradWVBlock`,
  `sum_res_geom_le`, `div_mul_le_of_four_bound`, `minRowSingularValue_next_ge`,
  `smooth_pl_step_le`.

## Source correspondence

- Section 3.1 (`\label{thm:qkv}`, `\label{eq:initialqkv}`) and Appendix 1.3
  (`\label{qkvinduction}`): `softmaxQKVInitBound`, `softmaxLoss_gdQKVTraj_le`,
  `softmaxLoss_gdQKVTraj_le_of_one`.

## Formalization notes

For `H ≥ 2` heads under block-diagonal `W^V = diag(W_1^V, ..., W_H^V)`, the convergence rate
depends on `minHeadOutputNorm W_O` rather than `opNorm W_O`. In `thm_qkv_multihead_counterexample`,
scaling a single nonzero head slice `W_1^O` while keeping `W_2^O = 0` makes the literal
`\label{eq:initialqkv}` ratio arbitrarily small (`≤ ν`) with `lam_B > 0`, nonzero
`W_Q0, W_K0, W_V0`, and positive initial loss, yet `(W_t^Q, W_t^K, W_{2, t}^V)` remain fixed at
initialization and `softmaxLoss` stays `≥ 1 / 4` for all stepsizes and iterations. The theorem
`softmaxLoss_gdQKVTraj_le` establishes the sharp repaired convergence theorem using
`minHeadOutputNorm W_O` and `softmaxQKVInitBound`, and `softmaxLoss_gdQKVTraj_le_of_one` recovers
the exact single-head (`H = 1`) rate.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace Gradient

namespace Papers.arxiv_2411_07538

section Counterexample

private lemma minRowSingularValue_pos_of_transpose_mulVec_injective
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q] [Nonempty p]
    (A : Matrix p q ℝ) (hinj : ∀ u : p → ℝ, Aᵀ *ᵥ u = 0 → u = 0) :
    0 < minRowSingularValue A := by
  classical
  let T : EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ q := Matrix.toEuclideanLin Aᵀ
  have hadj : T.singularValues (Fintype.card p - 1) = minRowSingularValue A := by
    have hT : T = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; simp [T]
    rw [hT, LinearMap.singularValues_adjoint, minRowSingularValue_def]
  have hidx : Fintype.card p - 1 < Module.finrank ℝ (EuclideanSpace ℝ p) := by
    rw [finrank_euclideanSpace]; have := Fintype.card_pos (α := p); omega
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) := ⟨Fintype.card p - 1, hidx⟩
  let v := T.rightSingularBasis idx
  have hv : ‖v‖ = 1 := T.rightSingularBasis.norm_eq_one idx
  rw [← hadj, ← T.norm_apply_rightSingularBasis idx, norm_pos_iff]
  intro hTv
  have hmul : Aᵀ *ᵥ v.ofLp = 0 := by
    ext j; exact congrArg (fun w : EuclideanSpace ℝ q ↦ w.ofLp j) hTv
  have hv0 : v = 0 := by ext i; exact congrFun (hinj v.ofLp hmul) i
  rw [hv0, norm_zero] at hv; norm_num at hv

private lemma qkvCe_lamB_pos :
    let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun k r ↦ if k = 0 ∧ r = 0 then 1 else 0
    let W_Q0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun h ↦
      Matrix.of fun r _ ↦ if h = 0 then (if r = 1 then 1 else 0) else (if r = 0 then 1 else 0)
    (X 0 * W_Q0 0 = 0) ∧
    (∀ k j : Fin 2, softmaxKernel (X 0) (W_Q0 0) (W_Q0 0) k j = 1 / 2) ∧
    (0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_Q0) X)) := by
  intro X W_Q0
  have hXQ0 : X 0 * W_Q0 0 = 0 := by
    ext k s; fin_cases k <;> fin_cases s <;> simp [X, W_Q0, Matrix.mul_apply]
  have hS0 : ∀ k j : Fin 2, softmaxKernel (X 0) (W_Q0 0) (W_Q0 0) k j = 1 / 2 := fun k j ↦ by
    rw [softmaxKernel_apply, softmaxMatrix_apply]
    have hsc : ∀ q : Fin 2, softmaxScore (X 0) (W_Q0 0) (W_Q0 0) k q = 0 := fun q ↦ by
      rw [softmaxScore_apply, hXQ0, Matrix.zero_mul, Matrix.zero_apply, mul_zero]
    simp only [hsc, Real.exp_zero, Fin.sum_univ_two]; norm_num
  have hS1_00 : softmaxKernel (X 0) (W_Q0 1) (W_Q0 1) 0 0 = Real.exp 1 / (Real.exp 1 + 1) := by
    rw [softmaxKernel_apply, softmaxMatrix_apply, Fin.sum_univ_two]
    have h00 : softmaxScore (X 0) (W_Q0 1) (W_Q0 1) 0 0 = 1 := by
      simp [softmaxScore_apply, X, W_Q0, Matrix.mul_apply]
    have h01 : softmaxScore (X 0) (W_Q0 1) (W_Q0 1) 0 1 = 0 := by
      simp [softmaxScore_apply, X, W_Q0, Matrix.mul_apply]
    rw [h00, h01, Real.exp_zero]
  have hS1_10 : softmaxKernel (X 0) (W_Q0 1) (W_Q0 1) 1 0 = 1 / 2 := by
    rw [softmaxKernel_apply, softmaxMatrix_apply]
    have h1q : ∀ q : Fin 2, softmaxScore (X 0) (W_Q0 1) (W_Q0 1) 1 q = 0 := fun q ↦ by
      fin_cases q <;> simp [softmaxScore_apply, X, W_Q0, Matrix.mul_apply]
    simp only [h1q, Real.exp_zero, Fin.sum_univ_two]; norm_num
  refine ⟨hXQ0, hS0, minRowSingularValue_pos_of_transpose_mulVec_injective _ fun u hu ↦ ?_⟩
  have eq0 := congrFun hu (0, 0); have eq1 := congrFun hu (1, 0)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
    Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, featureMatrix_apply,
    softmaxAttentionKernels_apply, Matrix.mul_apply, Fin.isValue, hS0, hS1_00, hS1_10] at eq0 eq1
  simp only [X, Matrix.of_apply, Fin.isValue, true_and, ↓reduceIte, one_ne_zero, false_and,
    mul_one, mul_zero, add_zero] at eq0 eq1
  have hp : 1 / 2 < Real.exp 1 / (Real.exp 1 + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])]
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hu0 : u (0, 0) = 0 := by nlinarith
  have hu1 : u (0, 1) = 0 := by nlinarith
  ext ⟨i, k⟩; fin_cases i; fin_cases k <;> assumption

private lemma qkvCe_traj_lower (M_val : ℝ) :
    let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun k r ↦ if k = 0 ∧ r = 0 then 1 else 0
    let y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun k _ ↦ if k = 0 then 1 else 0
    let W_Q0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun h ↦
      Matrix.of fun r _ ↦ if h = 0 then (if r = 1 then 1 else 0) else (if r = 0 then 1 else 0)
    let W_V0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
      fun h ↦ Matrix.of fun r _ ↦ if h = 1 ∧ r = 0 then 1 else 0
    let W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ :=
      Matrix.of fun (h, _) _ ↦ if h = 0 then M_val else 0
    ∀ (η : ℝ) (t : ℕ),
      let M_t := gdQKVTraj X y W_O η (W_Q0, W_Q0, W_V0) t
      M_t.1 = W_Q0 ∧ M_t.2.1 = W_Q0 ∧ M_t.2.2 1 = W_V0 1 ∧
      1 / 4 ≤ softmaxLoss X y M_t.1 M_t.2.1 M_t.2.2 W_O := by
  intro X y W_Q0 W_V0 W_O
  obtain ⟨hXQ0, hS0, _⟩ := qkvCe_lamB_pos
  change X 0 * W_Q0 0 = 0 at hXQ0
  change ∀ k j : Fin 2, softmaxKernel (X 0) (W_Q0 0) (W_Q0 0) k j = 1 / 2 at hS0
  have hWO_1 : headOutput W_O 1 = 0 := by
    ext s c; fin_cases s; fin_cases c; simp [headOutput_apply, W_O]
  have hsg1 : ∀ V, softmaxScoreGradSample (X 0) (y 0) W_Q0 W_Q0 V W_O 1 = 0 := fun V ↦ by
    ext k j; rw [softmaxScoreGradSample_apply]; dsimp only
    rw [hWO_1, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul]; simp
  have hgQ : ∀ V, softmaxGradWQ X y W_Q0 W_Q0 V W_O = 0 := fun V ↦ by
    ext h r s; fin_cases h
    · simp [softmaxGradWQ_def, hXQ0]
    · simp [softmaxGradWQ_def, hsg1 V]
  have hgK : ∀ V, softmaxGradWK X y W_Q0 W_Q0 V W_O = 0 := fun V ↦ by
    ext h r s; fin_cases h
    · simp [softmaxGradWK_def, hXQ0]
    · simp [softmaxGradWK_def, hsg1 V]
  have hgV1 : ∀ V, gradWVBlock (softmaxAttentionKernels X W_Q0 W_Q0) X y V W_O 1 = 0 :=
    fun V ↦ by rw [gradWVBlock_def, Fin.sum_univ_one, hWO_1, Matrix.transpose_zero, Matrix.mul_zero]
  have hloss_ge : ∀ V, 1 / 4 ≤ softmaxLoss X y W_Q0 W_Q0 V W_O := fun V ↦ by
    let m := mhSample (softmaxAttentionKernels X W_Q0 W_Q0 0) (X 0) V W_O
    have hm_mat : m = (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) * X 0 * V 0 * headOutput W_O 0 := by
      have hS0_mat : softmaxKernel (X 0) (W_Q0 0) (W_Q0 0) = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
        ext k j; exact hS0 k j
      dsimp only [m]; rw [mhSample_eq_sum_heads, Fin.sum_univ_two, softmaxAttentionKernels_apply,
        hWO_1, Matrix.mul_zero, add_zero, hS0_mat]
    have hm_eq : m 1 0 = m 0 0 := by rw [hm_mat]; simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [softmaxLoss_eq_half_frobNorm_sq, frobNorm_sq, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Matrix.sub_apply, softmaxMHBatch_def, mhBatch_apply,
      stackY_apply, y, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    change 1 / 4 ≤ 1 / 2 * ((m 0 0 - 1) ^ 2 + (m 1 0 - 0) ^ 2)
    rw [hm_eq]; nlinarith only [sq_nonneg (m 0 0 - 1 / 2)]
  intro η t
  have hstat : let M_t := gdQKVTraj X y W_O η (W_Q0, W_Q0, W_V0) t
      M_t.1 = W_Q0 ∧ M_t.2.1 = W_Q0 ∧ M_t.2.2 1 = W_V0 1 := by
    induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
        rcases ih with ⟨hq, hk, hv1⟩; refine ⟨?_, ?_, ?_⟩
        · ext h r s; rw [gdQKVTraj_succ, gdQKVStep_fst, hq, hk, hgQ]; simp
        · ext h r s; rw [gdQKVTraj_succ, gdQKVStep_snd_fst, hq, hk, hgK]; simp
        · rw [gdQKVTraj_succ, gdQKVStep_snd_snd, hq, hk, hgV1, smul_zero, sub_zero, hv1]
  rcases hstat with ⟨hq, hk, hv1⟩
  exact ⟨hq, hk, hv1, hq.symm ▸ hk.symm ▸ hloss_ge _⟩

/-- Multi-head (`H = 2`) stationary-subspace counterexample showing that when `W^O` has a zero
head slice (`headOutput W_O 1 = 0`), scaling `opNorm W_O` makes the literal joint initialization
ratio arbitrarily small (`≤ ν`) under both the `σ_max(W^V)` and `(2 / 3) (1 + σ_max(W^V))`
conventions, with `0 < lam_B`, `0 < opNorm (blockDiag W_V0)`, unit query/key norms on every head,
and positive initial loss, while `(W_t^Q, W_t^K, W_{2, t}^V)` remain stationary, `softmaxLoss`
stays `≥ 1 / 4` for all `η` and `t`, and no `(η, γ)` with `η > 0, γ > 0` yields global linear
convergence. -/
theorem thm_qkv_multihead_counterexample {ν : ℝ} (hν : 0 < ν) :
    ∃ (X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_Q0 W_K0 W_V0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
      let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
      let lam_B := minRowSingularValue B_0
      let lam_V := largestSingularValue (blockDiag W_V0)
      let lam_V' := (2 / 3 : ℝ) * (1 + largestSingularValue (blockDiag W_V0))
      0 < lam_B ∧ 0 < opNorm W_O ∧ 0 < opNorm (blockDiag W_V0) ∧
      (∀ h : Fin 2, opNorm (W_Q0 h) = 1 ∧ opNorm (W_K0 h) = 1) ∧
      headOutput W_O 1 = 0 ∧
      0 < softmaxLoss X y W_Q0 W_K0 W_V0 W_O ∧
      (∀ h : Fin 2,
        (((2 : ℝ) ^ 2 * Real.sqrt (1 * 2) * frobNorm (stackX X) ^ 5 *
            (∑ h' : Fin 2,
              (largestSingularValue (W_Q0 h') ^ 2 + largestSingularValue (W_K0 h') ^ 2)) *
            lam_V) /
          (opNorm W_O * lam_B ^ 2 *
            min (largestSingularValue (W_Q0 h))
              (min (largestSingularValue (W_K0 h)) lam_B))) *
          frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ ν) ∧
      (∀ h : Fin 2,
        (((2 : ℝ) ^ 2 * Real.sqrt (1 * 2) * frobNorm (stackX X) ^ 5 *
            (∑ h' : Fin 2,
              (largestSingularValue (W_Q0 h') ^ 2 + largestSingularValue (W_K0 h') ^ 2)) *
            lam_V') /
          (opNorm W_O * lam_B ^ 2 *
            min (largestSingularValue (W_Q0 h))
              (min (largestSingularValue (W_K0 h)) lam_B))) *
          frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ ν) ∧
      (∀ (η : ℝ) (t : ℕ),
        let M_t := gdQKVTraj X y W_O η (W_Q0, W_K0, W_V0) t
        M_t.1 = W_Q0 ∧ M_t.2.1 = W_K0 ∧ M_t.2.2 1 = W_V0 1 ∧
        1 / 4 ≤ softmaxLoss X y M_t.1 M_t.2.1 M_t.2.2 W_O) ∧
      ¬ ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧ ∀ t : ℕ,
        let M_t := gdQKVTraj X y W_O η (W_Q0, W_K0, W_V0) t
        softmaxLoss X y M_t.1 M_t.2.1 M_t.2.2 W_O ≤
          (1 - η * γ) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun k r ↦ if k = 0 ∧ r = 0 then 1 else 0
  let y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun k _ ↦ if k = 0 then 1 else 0
  let W_Q0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
    fun h ↦ Matrix.of fun r _ ↦ if h = 0 then (if r = 1 then 1 else 0) else (if r = 0 then 1 else 0)
  let W_K0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := W_Q0
  let W_V0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
    fun h ↦ Matrix.of fun r _ ↦ if h = 1 ∧ r = 0 then 1 else 0
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  let lam_B := minRowSingularValue B_0
  obtain ⟨_, _, hlamB⟩ := qkvCe_lamB_pos
  have hQK_op : ∀ h : Fin 2, opNorm (W_Q0 h) = 1 ∧ opNorm (W_K0 h) = 1 := fun h ↦ by
    have hq : opNorm (W_Q0 h) = 1 := by
      rw [opNorm_col_eq_frobNorm]; refine (sq_eq_sq₀ (frobNorm_nonneg _) zero_le_one).mp ?_
      rw [frobNorm_sq]; fin_cases h <;> simp [W_Q0]
    exact ⟨hq, hq⟩
  have hQK_sv : ∀ h : Fin 2,
      largestSingularValue (W_Q0 h) = 1 ∧ largestSingularValue (W_K0 h) = 1 := fun h ↦ by
    simp only [largestSingularValue_eq_opNorm, hQK_op h, and_self]
  have hWV_op : opNorm (blockDiag W_V0) = 1 := by
    refine le_antisymm ?_ ?_
    · refine opNorm_blockDiag_le W_V0 zero_le_one fun h ↦ ?_
      rw [opNorm_col_eq_frobNorm]; refine (sq_le_sq₀ (frobNorm_nonneg _) zero_le_one).mp ?_
      rw [frobNorm_sq]; fin_cases h <;> simp [W_V0]
    · have h1 : opNorm (W_V0 1) = 1 := by
        rw [opNorm_col_eq_frobNorm]; refine (sq_eq_sq₀ (frobNorm_nonneg _) zero_le_one).mp ?_
        rw [frobNorm_sq]; simp [W_V0]
      exact h1.symm.trans_le (opNorm_le_opNorm_blockDiag W_V0 1)
  have hWV_sv : largestSingularValue (blockDiag W_V0) = 1 := by
    rw [largestSingularValue_eq_opNorm, hWV_op]
  let lam_V' : ℝ := (2 / 3 : ℝ) * (1 + largestSingularValue (blockDiag W_V0))
  let num : ℝ := (2 : ℝ) ^ 2 * Real.sqrt (1 * 2) * frobNorm (stackX X) ^ 5 *
    (∑ h' : Fin 2,
      (largestSingularValue (W_Q0 h') ^ 2 + largestSingularValue (W_K0 h') ^ 2)) *
    lam_V' * frobNorm (-stackY y)
  let den : ℝ := lam_B ^ 2 * min 1 (min 1 lam_B)
  have hden : 0 < den :=
    mul_pos (sq_pos_of_pos hlamB) (lt_min zero_lt_one (lt_min zero_lt_one hlamB))
  have hnum_nn : 0 ≤ num := by
    have := frobNorm_nonneg (stackX X); have := largestSingularValue_nonneg (blockDiag W_V0)
    have := frobNorm_nonneg (-stackY y); dsimp only [num, lam_V']; positivity
  let M_val : ℝ := max 1 (num / (den * ν) + 1)
  have hM_pos : 0 < M_val := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_ge : num / (den * ν) ≤ M_val :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  let W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ :=
    Matrix.of fun (h, _) _ ↦ if h = 0 then M_val else 0
  have hWO_op : opNorm W_O = M_val := by
    rw [opNorm_col_eq_frobNorm]; refine (sq_eq_sq₀ (frobNorm_nonneg _) hM_pos.le).mp ?_
    rw [frobNorm_sq, Fintype.sum_prod_type]; simp [W_O]
  have hWO_1 : headOutput W_O 1 = 0 := by
    ext s c; fin_cases s; fin_cases c; simp [headOutput_apply, W_O]
  have hbatch0 : softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y = -stackY y := by
    have h0 : softmaxMHBatch X W_Q0 W_K0 W_V0 W_O = 0 := by
      ext ⟨i, k⟩ c
      rw [Subsingleton.elim i 0, Subsingleton.elim c 0, softmaxMHBatch_def, mhBatch_apply,
        mhSample_eq_sum_heads, Matrix.sum_apply, Fin.sum_univ_two, hWO_1, Matrix.mul_zero,
        Matrix.zero_apply, add_zero]
      have hV0_zero : W_V0 0 = 0 := by ext r s; simp [W_V0]
      rw [hV0_zero, Matrix.mul_zero, Matrix.zero_mul]; rfl
    rw [h0, zero_sub]
  have hinit_le : num / (M_val * den) ≤ ν := by
    rw [div_le_iff₀ (mul_pos hM_pos hden)]
    exact ((div_le_iff₀ (mul_pos hden hν)).mp hM_ge).trans_eq (by ring)
  have hinit2 : ∀ h : Fin 2,
      (((2 : ℝ) ^ 2 * Real.sqrt (1 * 2) * frobNorm (stackX X) ^ 5 *
          (∑ h' : Fin 2,
            (largestSingularValue (W_Q0 h') ^ 2 + largestSingularValue (W_K0 h') ^ 2)) *
          lam_V') /
        (opNorm W_O * lam_B ^ 2 *
          min (largestSingularValue (W_Q0 h))
            (min (largestSingularValue (W_K0 h)) lam_B))) *
        frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ ν := fun h ↦ by
    have hrew : (((2 : ℝ) ^ 2 * Real.sqrt (1 * 2) * frobNorm (stackX X) ^ 5 *
          (∑ h' : Fin 2,
            (largestSingularValue (W_Q0 h') ^ 2 + largestSingularValue (W_K0 h') ^ 2)) *
          lam_V') /
        (opNorm W_O * lam_B ^ 2 *
          min (largestSingularValue (W_Q0 h))
            (min (largestSingularValue (W_K0 h)) lam_B))) *
        frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) = num / (M_val * den) := by
      rw [hWO_op, hbatch0, (hQK_sv h).1]
      dsimp only [num, den, lam_V']; ring
    exact hrew.symm ▸ hinit_le
  have hinit1 : ∀ h : Fin 2,
      (((2 : ℝ) ^ 2 * Real.sqrt (1 * 2) * frobNorm (stackX X) ^ 5 *
          (∑ h' : Fin 2,
            (largestSingularValue (W_Q0 h') ^ 2 + largestSingularValue (W_K0 h') ^ 2)) *
          largestSingularValue (blockDiag W_V0)) /
        (opNorm W_O * lam_B ^ 2 *
          min (largestSingularValue (W_Q0 h))
            (min (largestSingularValue (W_K0 h)) lam_B))) *
        frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ ν := fun h ↦ by
    have hle_lamV : largestSingularValue (blockDiag W_V0) ≤ lam_V' := by
      dsimp only [lam_V']; rw [hWV_sv]; norm_num
    have hden_pos : 0 < opNorm W_O * lam_B ^ 2 *
        min (largestSingularValue (W_Q0 h)) (min (largestSingularValue (W_K0 h)) lam_B) := by
      rw [hWO_op, (hQK_sv h).1]
      exact mul_pos (mul_pos hM_pos (sq_pos_of_pos hlamB))
        (lt_min zero_lt_one (lt_min zero_lt_one hlamB))
    have hpref_nn : 0 ≤ (2 : ℝ) ^ 2 * Real.sqrt (1 * 2) * frobNorm (stackX X) ^ 5 *
        (∑ h' : Fin 2,
          (largestSingularValue (W_Q0 h') ^ 2 + largestSingularValue (W_K0 h') ^ 2)) := by
      have := frobNorm_nonneg (stackX X)
      have hsum_nn : 0 ≤ ∑ h' : Fin 2,
          (largestSingularValue (W_Q0 h') ^ 2 + largestSingularValue (W_K0 h') ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      positivity
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle_lamV hpref_nn) hden_pos.le) (frobNorm_nonneg _)).trans
      (hinit2 h)
  have htraj := qkvCe_traj_lower M_val
  have hL0_ge : 1 / 4 ≤ softmaxLoss X y W_Q0 W_K0 W_V0 W_O := (htraj 1 0).2.2.2
  refine ⟨X, y, W_Q0, W_K0, W_V0, W_O, hlamB, hWO_op ▸ hM_pos, by rw [hWV_op]; norm_num,
    hQK_op, hWO_1, by linarith, hinit1, hinit2, htraj, ?_⟩
  rintro ⟨η, γ, hη, hγ, hconv⟩
  let L0 := softmaxLoss X y W_Q0 W_K0 W_V0 W_O
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hL0_pos : 0 < L0 := lt_of_lt_of_le h14 hL0_ge
  by_cases h1 : 1 < η * γ
  · have hneg : (1 - η * γ) ^ 1 * L0 < 0 := by
      rw [pow_one]; exact mul_neg_of_neg_of_pos (by linarith) hL0_pos
    linarith [hconv 1, (htraj η 1).2.2.2]
  · push Not at h1
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos h14 hL0_pos) (by nlinarith : 1 - η * γ < 1)
    linarith [(lt_div_iff₀ hL0_pos).mp ht, (htraj η t).2.2.2, hconv t]

end Counterexample

section InitBoundAndHelpers

/-- Explicit initialization residual threshold ensuring global linear convergence of joint
`(W^Q, W^K, W^V)` gradient descent `gdQKVTraj` under Softmax attention. -/
def softmaxQKVInitBound {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q0 W_K0 W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : ℝ :=
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  let lam_B := minRowSingularValue B_0
  let μ := (1 / 4) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2
  let B_Q := opNorm (blockDiag W_Q0) + 1; let B_K := opNorm (blockDiag W_K0) + 1
  let B_V := opNorm (blockDiag W_V0) + 1
  let X6 := Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6)
  let C_V := (n : ℝ) * Real.sqrt H * frobNorm (stackX X) * opNorm W_O
  let C_Q := X6 * opNorm W_O * (Real.sqrt H * B_K) * B_V
  let C_K := X6 * opNorm W_O * (Real.sqrt H * B_Q) * B_V
  let C_B := X6 * Real.sqrt H * (B_Q + B_K) * (C_Q + C_K)
  μ * min 1 lam_B / (4 * (1 + C_V + C_Q + C_K + C_B))

/-- Definitional expansion of `softmaxQKVInitBound`. -/
theorem softmaxQKVInitBound_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q0 W_K0 W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    softmaxQKVInitBound X W_Q0 W_K0 W_V0 W_O =
      let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
      let lam_B := minRowSingularValue B_0
      let μ := (1 / 4) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2
      let B_Q := opNorm (blockDiag W_Q0) + 1; let B_K := opNorm (blockDiag W_K0) + 1
      let B_V := opNorm (blockDiag W_V0) + 1
      let X6 := Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6)
      let C_V := (n : ℝ) * Real.sqrt H * frobNorm (stackX X) * opNorm W_O
      let C_Q := X6 * opNorm W_O * (Real.sqrt H * B_K) * B_V
      let C_K := X6 * opNorm W_O * (Real.sqrt H * B_Q) * B_V
      let C_B := X6 * Real.sqrt H * (B_Q + B_K) * (C_Q + C_K)
      μ * min 1 lam_B / (4 * (1 + C_V + C_Q + C_K + C_B)) := by rfl

/-- Strict positivity of `softmaxQKVInitBound` whenever `0 < minRowSingularValue B_0` and
`0 < minHeadOutputNorm W_O`. -/
theorem softmaxQKVInitBound_pos {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q0 W_K0 W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < minHeadOutputNorm W_O) :
    0 < softmaxQKVInitBound X W_Q0 W_K0 W_V0 W_O := by
  rw [softmaxQKVInitBound_def]; dsimp only
  have := add_nonneg (opNorm_nonneg (blockDiag W_Q0)) zero_le_one
  have := add_nonneg (opNorm_nonneg (blockDiag W_K0)) zero_le_one
  have := add_nonneg (opNorm_nonneg (blockDiag W_V0)) zero_le_one
  have := opNorm_nonneg W_O; have := frobNorm_nonneg (stackX X); have := lt_min zero_lt_one hlamB
  positivity

/-- Positivity of the per-head projection dimension `1 ≤ d` implied by
`0 < minHeadOutputNorm W_O`. -/
theorem one_le_d_of_minHeadOutputNorm_pos {H d : ℕ}
    {W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ} (hWO : 0 < minHeadOutputNorm W_O) : 1 ≤ d := by
  by_contra hd0
  have hd : d = 0 := by omega
  subst hd
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [minHeadOutputNorm_def] at hWO; simp [Set.range_eq_empty] at hWO
  · have hle := (minHeadOutputNorm_le W_O ⟨0, hH⟩).trans_eq (opNorm_col_eq_frobNorm _)
    have hf : frobNorm (headOutput W_O ⟨0, hH⟩) = 0 := by
      refine (sq_eq_sq₀ (frobNorm_nonneg _) le_rfl).mp ?_
      rw [frobNorm_sq]; simp
    linarith

private lemma geom_sum_sqrt_le {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ < 1)
    (k : ℕ) : η * (∑ s ∈ Finset.range k, Real.sqrt (1 - η * μ) ^ s) ≤ 2 / μ := by
  let u := Real.sqrt (1 - η * μ)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 1 - η * μ := Real.sq_sqrt (by linarith)
  have htel : ∀ m : ℕ, (1 - u) * (∑ s ∈ Finset.range m, u ^ s) = 1 - u ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀ hμ]
  have hprod : (η * μ) * (∑ s ∈ Finset.range k, u ^ s) = (1 + u) * (1 - u ^ k) := by
    rw [show η * μ = (1 + u) * (1 - u) by nlinarith [hu_sq], mul_assoc, htel k]
  nlinarith [hprod, Real.sqrt_le_one.mpr (show 1 - η * μ ≤ 1 by nlinarith), pow_nonneg hu_nn k]

private lemma headFrobNorm_traj_drift_le {H D d : ℕ}
    (W G : ℕ → Fin H → Matrix (Fin D) (Fin d) ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hstep : ∀ s h, W (s + 1) h = W s h - η • G s h) (t : ℕ) :
    headFrobNorm (fun h ↦ W t h - W 0 h) ≤ η * ∑ s ∈ Finset.range t, headFrobNorm (G s) := by
  induction t with
  | zero => simp [headFrobNorm_def]
  | succ k ih =>
      have hpack : packHead (fun h ↦ W (k + 1) h - W 0 h) =
          packHead (fun h ↦ W k h - W 0 h) - η • packHead (G k) := by
        ext ⟨h, r, s⟩; simp [packHead_def, hstep k h]; ring
      have htri : headFrobNorm (fun h ↦ W (k + 1) h - W 0 h) ≤
          headFrobNorm (fun h ↦ W k h - W 0 h) + η * headFrobNorm (G k) := by
        rw [← norm_packHead, hpack]
        exact (norm_sub_le _ _).trans_eq
          (by rw [norm_smul, Real.norm_of_nonneg hη, norm_packHead, norm_packHead])
      rw [Finset.sum_range_succ, mul_add]; linarith

/-- Frobenius perturbation bound on the Softmax attention feature matrix `B` under simultaneous
changes in query and key weights `(W^Q, W^K)`. -/
theorem featureMatrix_softmax_sub_le {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (Q₁ K₁ Q₂ K₂ : Fin H → Matrix (Fin D) (Fin d) ℝ)
    {B_Q B_K : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K)
    (hK1 : ∀ h, opNorm (K₁ h) ≤ B_K) (hQ2 : ∀ h, opNorm (Q₂ h) ≤ B_Q) :
    frobNorm (featureMatrix (softmaxAttentionKernels X Q₁ K₁) X -
        featureMatrix (softmaxAttentionKernels X Q₂ K₂) X) ≤
      Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * Real.sqrt H * (B_Q + B_K) *
        (headFrobNorm (fun h ↦ Q₁ h - Q₂ h) + headFrobNorm (fun h ↦ K₁ h - K₂ h)) := by
  let S₁ := softmaxAttentionKernels X Q₁ K₁; let S₂ := softmaxAttentionKernels X Q₂ K₂
  let dQ := headFrobNorm (fun h ↦ Q₁ h - Q₂ h); let dK := headFrobNorm (fun h ↦ K₁ h - K₂ h)
  have hdQ_nn : 0 ≤ dQ := headFrobNorm_nonneg _; have hdK_nn : 0 ≤ dK := headFrobNorm_nonneg _
  rw [show featureMatrix S₁ X - featureMatrix S₂ X = featureMatrix (fun i h ↦ S₁ i h - S₂ i h) X
    by ext ⟨i, k⟩ ⟨h, r⟩; simp [featureMatrix_apply, Matrix.sub_mul]]
  refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_; rw [frobNorm_featureMatrix_sq]
  have h1d_sq : (1 / Real.sqrt d) ^ 2 ≤ 1 := by
    have h1 : 1 / Real.sqrt d ≤ 1 := div_le_one_of_le₀
      (by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd)) (Real.sqrt_nonneg _)
    have : 0 ≤ 1 / Real.sqrt d := one_div_nonneg.mpr (Real.sqrt_nonneg _); nlinarith
  have hsumK1 : ∑ h : Fin H, opNorm (K₁ h) ^ 2 ≤ H * B_K ^ 2 :=
    (Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (opNorm_nonneg _) (hK1 h) 2).trans_eq (by simp)
  have hsumQ2 : ∑ h : Fin H, opNorm (Q₂ h) ^ 2 ≤ H * B_Q ^ 2 :=
    (Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (opNorm_nonneg _) (hQ2 h) 2).trans_eq (by simp)
  have hsample : ∀ i : Fin N, ∑ h : Fin H, frobNorm ((S₁ i h - S₂ i h) * X i) ^ 2 ≤
      frobNorm (X i) ^ 6 * (H * (B_Q + B_K) ^ 2 * (dQ + dK) ^ 2) := fun i ↦ by
    have hmul : ∑ h : Fin H, frobNorm ((S₁ i h - S₂ i h) * X i) ^ 2 ≤
        (∑ h : Fin H, frobNorm (S₁ i h - S₂ i h) ^ 2) * frobNorm (X i) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun h _ ↦
        (pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2).trans_eq (mul_pow _ _ 2)
    have hker := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (frobNorm_softmaxKernel_sub_QKV_le (X i) Q₁ K₁ Q₂ K₂) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hker
    have ha : (1 / Real.sqrt d) ^ 2 * (frobNorm (X i) ^ 2) ^ 2 ≤ 1 * frobNorm (X i) ^ 4 :=
      (mul_le_mul_of_nonneg_right h1d_sq (sq_nonneg _)).trans_eq (by ring)
    have hphi : ∀ (W : Fin H → Matrix (Fin D) (Fin d) ℝ) (B : ℝ), 0 ≤ B →
        (∑ h : Fin H, opNorm (W h) ^ 2 ≤ H * B ^ 2) →
        ((1 / Real.sqrt d) * frobNorm (X i) ^ 2 * Real.sqrt (∑ h : Fin H, opNorm (W h) ^ 2)) ^ 2 ≤
          frobNorm (X i) ^ 4 * (H * B ^ 2) := fun W B hB hsum ↦ by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (mul_le_mul ha hsum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hsum_phi : frobNorm (X i) ^ 4 * (H * B_K ^ 2) + frobNorm (X i) ^ 4 * (H * B_Q ^ 2) ≤
        frobNorm (X i) ^ 4 * H * (B_Q + B_K) ^ 2 := by
      have : 0 ≤ frobNorm (X i) ^ 4 * (H : ℝ) := by positivity
      nlinarith [mul_nonneg hBQ hBK]
    have hker1 : ∑ h : Fin H, frobNorm (S₁ i h - S₂ i h) ^ 2 ≤
        ((1 / Real.sqrt d * frobNorm (X i) ^ 2 * Real.sqrt (∑ h, opNorm (K₁ h) ^ 2)) ^ 2 +
         (1 / Real.sqrt d * frobNorm (X i) ^ 2 * Real.sqrt (∑ h, opNorm (Q₂ h) ^ 2)) ^ 2) *
        (dQ ^ 2 + dK ^ 2) := by
      simpa only [S₁, S₂, softmaxAttentionKernels_apply, dQ, dK] using hker
    have hker' : ∑ h : Fin H, frobNorm (S₁ i h - S₂ i h) ^ 2 ≤
        frobNorm (X i) ^ 4 * H * (B_Q + B_K) ^ 2 * (dQ + dK) ^ 2 :=
      hker1.trans (mul_le_mul ((add_le_add (hphi K₁ B_K hBK hsumK1)
        (hphi Q₂ B_Q hBQ hsumQ2)).trans hsum_phi) (by nlinarith)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity))
    exact hmul.trans ((mul_le_mul_of_nonneg_right hker' (sq_nonneg _)).trans_eq (by ring))
  calc ∑ i : Fin N, ∑ h : Fin H, frobNorm ((S₁ i h - S₂ i h) * X i) ^ 2
      ≤ ∑ i : Fin N, frobNorm (X i) ^ 6 * (H * (B_Q + B_K) ^ 2 * (dQ + dK) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hsample i
    _ = (Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * Real.sqrt H * (B_Q + B_K) *
          (dQ + dK)) ^ 2 := by
        rw [← Finset.sum_mul, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (frobNorm_nonneg _) 6),
          Real.sq_sqrt (Nat.cast_nonneg H)]; ring

private lemma opNorm_segment_le {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A₁ A₂ : Matrix p q ℝ) {B τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h1 : opNorm A₁ ≤ B) (h2 : opNorm A₂ ≤ B) : opNorm (A₁ + τ • (A₂ - A₁)) ≤ B := by
  have heq : A₁ + τ • (A₂ - A₁) = (1 - τ) • A₁ + τ • A₂ := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  rw [heq]; refine (opNorm_add_le _ _).trans ?_
  rw [opNorm_smul, opNorm_smul, abs_of_nonneg (by linarith), abs_of_nonneg hτ0]
  nlinarith [(opNorm_nonneg A₁).trans h1]

private lemma opNorm_le_add_sub {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A B : Matrix p q ℝ) : opNorm B ≤ opNorm A + opNorm (B - A) :=
  (congrArg opNorm (add_sub_cancel A B)).symm.trans_le (opNorm_add_le A (B - A))

/-- Bounds `√(∑_h opNorm (W h) ^ 2)` by `√H * B` under a uniform per-head norm bound `B`. -/
theorem sqrt_sum_opNorm_sq_le {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hW : ∀ h, opNorm (W h) ≤ B) :
    Real.sqrt (∑ h : Fin H, opNorm (W h) ^ 2) ≤ Real.sqrt H * B := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg H)]
  exact (Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (opNorm_nonneg _) (hW h) 2).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- Cumulative `headFrobNorm` drift bound along a discrete gradient descent trajectory. -/
theorem headFrobNorm_drift_of_sum_le {H D d : ℕ}
    (W G : ℕ → Fin H → Matrix (Fin D) (Fin d) ℝ) {η C μ r0 : ℝ} {res : ℕ → ℝ} {k : ℕ}
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hstep : ∀ s h, W (s + 1) h = W s h - η • G s h)
    (hsum : η * (∑ s ∈ Finset.range k, res s) ≤ (2 / μ) * r0)
    (hg : ∀ s < k, headFrobNorm (G s) ≤ C * res s) :
    headFrobNorm (fun h ↦ W k h - W 0 h) ≤ (2 * C / μ) * r0 := by
  have hg_sum : ∑ s ∈ Finset.range k, headFrobNorm (G s) ≤ C * ∑ s ∈ Finset.range k, res s := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s hs ↦ hg s (Finset.mem_range.mp hs)
  calc headFrobNorm (fun h ↦ W k h - W 0 h)
      ≤ η * ∑ s ∈ Finset.range k, headFrobNorm (G s) := headFrobNorm_traj_drift_le W G hη hstep k
    _ ≤ η * (C * ∑ s ∈ Finset.range k, res s) := mul_le_mul_of_nonneg_left hg_sum hη
    _ = C * (η * ∑ s ∈ Finset.range k, res s) := by ring
    _ ≤ C * ((2 / μ) * r0) := mul_le_mul_of_nonneg_left hsum hC
    _ = (2 * C / μ) * r0 := by ring

/-- Combined cumulative drift bound and per-head operator norm invariance along a query or key
gradient descent trajectory. -/
theorem headFrobNorm_QK_drift_and_opNorm_le {H D d : ℕ}
    (W G : ℕ → Fin H → Matrix (Fin D) (Fin d) ℝ) {η C μ r0 B : ℝ} {res : ℕ → ℝ} {k : ℕ}
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hB : B = opNorm (blockDiag (W 0)) + 1)
    (hstep : ∀ s h, W (s + 1) h = W s h - η • G s h)
    (hsum : η * (∑ s ∈ Finset.range k, res s) ≤ (2 / μ) * r0)
    (hg : ∀ s < k, headFrobNorm (G s) ≤ C * res s) (hdr : (2 * C / μ) * r0 ≤ 1) :
    headFrobNorm (fun h ↦ W k h - W 0 h) ≤ (2 * C / μ) * r0 ∧ ∀ h, opNorm (W k h) ≤ B := by
  have h1 := headFrobNorm_drift_of_sum_le W G hη hC hstep hsum hg
  refine ⟨h1, fun h ↦ (opNorm_le_add_sub (W 0 h) (W k h)).trans
    (hB ▸ add_le_add (opNorm_le_opNorm_blockDiag (W 0) h)
      ((opNorm_le_frobNorm _).trans ((frobNorm_le_headFrobNorm
        (fun h' ↦ W k h' - W 0 h') h).trans (h1.trans hdr))))⟩

private lemma opNorm_blockDiag_V_next_le {H D d : ℕ}
    (V G : ℕ → Fin H → Matrix (Fin D) (Fin d) ℝ) (W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    {η C_V μ r0 B_V : ℝ} {res : ℕ → ℝ} {k : ℕ}
    (hη : 0 ≤ η) (hCV : 0 ≤ C_V) (hV0 : V 0 = W_V0)
    (hBV0 : opNorm (blockDiag W_V0) + 1 ≤ B_V)
    (hstep : ∀ s h, V (s + 1) h = V s h - η • G s h)
    (hsum : η * (∑ s ∈ Finset.range k, res s) ≤ (2 / μ) * r0)
    (hg : ∀ s < k, headFrobNorm (G s) ≤ C_V * res s)
    (hdr : (2 * C_V / μ) * r0 ≤ 1) : opNorm (blockDiag (V k)) ≤ B_V := by
  have hd := headFrobNorm_drift_of_sum_le V G hη hCV hstep hsum hg
  have hbd : frobNorm (blockDiag (V k) - blockDiag W_V0) =
      headFrobNorm (fun h ↦ V k h - W_V0 h) := by rw [← blockDiag_sub, ← headFrobNorm_blockDiag]
  exact (opNorm_le_add_sub (blockDiag W_V0) (blockDiag (V k))).trans
    ((add_le_add le_rfl ((opNorm_le_frobNorm _).trans
      (hbd.trans_le ((hV0 ▸ hd).trans hdr)))).trans hBV0)

private lemma headFrobNorm_softmaxGradWQ_le_bound {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (Q K V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {M_O B_K B_V : ℝ} (hMO : 0 ≤ M_O) (hBK : 0 ≤ B_K)
    (hWO : opNorm W_O ≤ M_O) (hK : ∀ h, opNorm (K h) ≤ B_K) (hV : opNorm (blockDiag V) ≤ B_V) :
    headFrobNorm (softmaxGradWQ X y Q K V W_O) ≤
      (Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * M_O * (Real.sqrt H * B_K) * B_V) *
        frobNorm (softmaxMHBatch X Q K V W_O - stackY y) :=
  (frobNorm_softmaxGradWQ_le_of_pos hd X y Q K V W_O).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left hWO (Real.sqrt_nonneg _))
      (sqrt_sum_opNorm_sq_le K hBK hK) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hMO)) hV (opNorm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hMO) (mul_nonneg (Real.sqrt_nonneg _) hBK)))
      (frobNorm_nonneg _))

private lemma headFrobNorm_softmaxGradWK_le_bound {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (Q K V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {M_O B_Q B_V : ℝ} (hMO : 0 ≤ M_O) (hBQ : 0 ≤ B_Q)
    (hWO : opNorm W_O ≤ M_O) (hQ : ∀ h, opNorm (Q h) ≤ B_Q) (hV : opNorm (blockDiag V) ≤ B_V) :
    headFrobNorm (softmaxGradWK X y Q K V W_O) ≤
      (Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * M_O * (Real.sqrt H * B_Q) * B_V) *
        frobNorm (softmaxMHBatch X Q K V W_O - stackY y) :=
  (frobNorm_softmaxGradWK_le_of_pos hd X y Q K V W_O).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left hWO (Real.sqrt_nonneg _))
      (sqrt_sum_opNorm_sq_le Q hBQ hQ) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hMO)) hV (opNorm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hMO) (mul_nonneg (Real.sqrt_nonneg _) hBQ)))
      (frobNorm_nonneg _))

/-- Polyak–Łojasiewicz lower bound for `gradWVBlock` under Softmax attention when
`c_O ≤ minHeadOutputNorm W_O` and `c_B ≤ minRowSingularValue B`. -/
theorem pl_bound_gradWVBlock {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (Q K V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {c_O c_B : ℝ} (hcO : 0 ≤ c_O) (hcB : 0 ≤ c_B)
    (hO : c_O ≤ minHeadOutputNorm W_O)
    (hB : c_B ≤ minRowSingularValue (featureMatrix (softmaxAttentionKernels X Q K) X)) :
    2 * (c_O ^ 2 * c_B ^ 2) * softmaxLoss X y Q K V W_O ≤
      headFrobNorm (gradWVBlock (softmaxAttentionKernels X Q K) X y V W_O) ^ 2 := by
  let r := frobNorm (mhBatch (softmaxAttentionKernels X Q K) X V W_O - stackY y)
  have h1 := minRowSingularValue_mul_norm_le_gradWVBlock (softmaxAttentionKernels X Q K) X y V W_O
  have h2 : c_O * c_B * r ≤ minHeadOutputNorm W_O *
      minRowSingularValue (featureMatrix (softmaxAttentionKernels X Q K) X) * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul hO hB hcB (minHeadOutputNorm_nonneg _))
      (frobNorm_nonneg _)
  rw [softmaxLoss_eq_half_frobNorm_sq, softmaxMHBatch_def]
  exact (show 2 * (c_O ^ 2 * c_B ^ 2) * ((1 / 2) * r ^ 2) = (c_O * c_B * r) ^ 2 by ring).trans_le
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hcO hcB) (frobNorm_nonneg _)) (h2.trans h1) 2)

/-- Geometric series bound on `η * ∑_{s ≤ r} res s` from step-wise linear loss decay. -/
theorem sum_res_geom_le {η μ r0 : ℝ} {res : ℕ → ℝ} {r : ℕ}
    (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ < 1) (hr0 : 0 ≤ r0) (hres_nn : ∀ s, 0 ≤ res s)
    (hloss : ∀ s ≤ r, (1 / 2) * res s ^ 2 ≤ (1 - η * μ) ^ s * ((1 / 2) * r0 ^ 2)) :
    η * (∑ s ∈ Finset.range (r + 1), res s) ≤ (2 / μ) * r0 := by
  let u := Real.sqrt (1 - η * μ)
  have hres_s : ∀ s ≤ r, res s ≤ u ^ s * r0 := fun s hs ↦ by
    refine (sq_le_sq₀ (hres_nn s) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) s) hr0)).mp ?_
    rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt (by linarith only [hημ])]
    linarith only [hloss s hs]
  have h1 : ∑ s ∈ Finset.range (r + 1), res s ≤ (∑ s ∈ Finset.range (r + 1), u ^ s) * r0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s hs ↦ hres_s s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  calc η * ∑ s ∈ Finset.range (r + 1), res s
      ≤ η * ((∑ s ∈ Finset.range (r + 1), u ^ s) * r0) := mul_le_mul_of_nonneg_left h1 hη.le
    _ = (η * ∑ s ∈ Finset.range (r + 1), u ^ s) * r0 := by ring
    _ ≤ (2 / μ) * r0 := mul_le_mul_of_nonneg_right (geom_sum_sqrt_le hη hμ hημ (r + 1)) hr0

/-- Arithmetic helper extracting `(2 * C / μ) * r0 ≤ (1 / 2) * B` from the unified initialization
condition `r0 * (4 * (1 + A)) ≤ μ * B`. -/
theorem div_mul_le_of_four_bound {C A B μ r0 : ℝ}
    (hμ : 0 < μ) (hr0 : 0 ≤ r0) (hCA : C ≤ A) (hinit : r0 * (4 * (1 + A)) ≤ μ * B) :
    (2 * C / μ) * r0 ≤ (1 / 2) * B := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hμ]; nlinarith only [hCA, hinit, hr0]

/-- Lower bound `(1 / 2) * lam_B ≤ minRowSingularValue B_1` after bounded `(W^Q, W^K)` drift. -/
theorem minRowSingularValue_next_ge {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (Q₀ K₀ Q₁ K₁ : Fin H → Matrix (Fin D) (Fin d) ℝ)
    {B_Q B_K C_Q C_K C_B μ r0 lam_B : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K)
    (hQ0 : ∀ h, opNorm (Q₀ h) ≤ B_Q) (hK1 : ∀ h, opNorm (K₁ h) ≤ B_K)
    (hdQ : headFrobNorm (fun h ↦ Q₁ h - Q₀ h) ≤ (2 * C_Q / μ) * r0)
    (hdK : headFrobNorm (fun h ↦ K₁ h - K₀ h) ≤ (2 * C_K / μ) * r0)
    (hdB : (2 * C_B / μ) * r0 ≤ (1 / 2) * lam_B)
    (hCB : C_B = Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * Real.sqrt H * (B_Q + B_K) *
      (C_Q + C_K))
    (hlam : lam_B = minRowSingularValue (featureMatrix (softmaxAttentionKernels X Q₀ K₀) X)) :
    (1 / 2) * lam_B ≤ minRowSingularValue (featureMatrix (softmaxAttentionKernels X Q₁ K₁) X) := by
  let B₀ := featureMatrix (softmaxAttentionKernels X Q₀ K₀) X
  have hsub := featureMatrix_softmax_sub_le hd X Q₁ K₁ Q₀ K₀ hBQ hBK hK1 hQ0
  have hqk : headFrobNorm (fun h ↦ Q₁ h - Q₀ h) + headFrobNorm (fun h ↦ K₁ h - K₀ h) ≤
      (2 * (C_Q + C_K) / μ) * r0 := (add_le_add hdQ hdK).trans_eq (by ring)
  have hsub' : frobNorm (featureMatrix (softmaxAttentionKernels X Q₁ K₁) X - B₀) ≤
      (1 / 2) * lam_B :=
    hsub.trans (((mul_le_mul_of_nonneg_left hqk (by positivity)).trans_eq
      (by rw [hCB]; ring)).trans hdB)
  have hw1 := (abs_le.mp ((abs_minRowSingularValue_sub_le _ B₀).trans hsub')).1
  rw [← hlam] at hw1
  exact (show (1 / 2) * lam_B = lam_B + -(1 / 2 * lam_B) by ring).trans_le
    (add_le_of_le_sub_left hw1)

/-- Abstract one-step linear decrease for gradient descent under local `G`-smoothness along a
segment and a partial-gradient Polyak–Łojasiewicz lower bound. -/
theorem smooth_pl_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {x y : E} {G η μ gV : ℝ}
    (hG : 0 < G) (hη : 0 < η) (hηG : η ≤ 1 / (2 * G))
    (hstep : y - x = (-η) • gradient F x)
    (hdesc : F y ≤ F x + ⟪gradient F x, y - x⟫_ℝ + (G / 2) * ‖y - x‖ ^ 2)
    (hgV : gV ^ 2 ≤ ‖gradient F x‖ ^ 2) (hpl : 2 * μ * F x ≤ gV ^ 2) :
    F y ≤ (1 - η * μ) * F x := by
  rw [hstep, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, neg_sq] at hdesc
  have hGη : G * η ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hηG hG.le).trans_eq (by field_simp [hG.ne'])
  have hquad : (G / 2) * (η ^ 2 * ‖gradient F x‖ ^ 2) ≤ (η / 2) * ‖gradient F x‖ ^ 2 := by
    have hnn : 0 ≤ η * ‖gradient F x‖ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
    nlinarith only [hGη, hnn]
  have hhalf : F y ≤ F x - (η / 2) * ‖gradient F x‖ ^ 2 := by linarith only [hdesc, hquad]
  exact hhalf.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left (hpl.trans hgV)
    (by positivity)) _).trans_eq (by ring))

end InitBoundAndHelpers

section JointQKVConvergence

private lemma qkv_step_softmaxLoss_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (Q K V Q' K' V' : Fin H → Matrix (Fin D) (Fin d) ℝ)
    {B_Q B_K B_V G η lam_B : ℝ}
    (hG : 0 < G) (hη : 0 < η) (hηG : η ≤ 1 / (2 * G)) (hlamB : 0 ≤ lam_B)
    (hlip : ∀ p₁ p₂ : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d),
      (∀ h, opNorm (unpackQ p₁ h) ≤ B_Q) → (∀ h, opNorm (unpackK p₁ h) ≤ B_K) →
      (∀ h, opNorm (unpackV p₁ h) ≤ B_V) →
      (∀ h, opNorm (unpackQ p₂ h) ≤ B_Q) → (∀ h, opNorm (unpackK p₂ h) ≤ B_K) →
      (∀ h, opNorm (unpackV p₂ h) ≤ B_V) →
      ‖gradient (fun q ↦ softmaxLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) p₁ -
        gradient (fun q ↦ softmaxLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) p₂‖ ≤
        G * ‖p₁ - p₂‖)
    (hQ : ∀ h, opNorm (Q h) ≤ B_Q) (hK : ∀ h, opNorm (K h) ≤ B_K) (hV : ∀ h, opNorm (V h) ≤ B_V)
    (hQ' : ∀ h, opNorm (Q' h) ≤ B_Q) (hK' : ∀ h, opNorm (K' h) ≤ B_K)
    (hV' : ∀ h, opNorm (V' h) ≤ B_V)
    (hBr : (1 / 2) * lam_B ≤ minRowSingularValue (featureMatrix (softmaxAttentionKernels X Q K) X))
    (hsQ : ∀ h, Q' h = Q h - η • softmaxGradWQ X y Q K V W_O h)
    (hsK : ∀ h, K' h = K h - η • softmaxGradWK X y Q K V W_O h)
    (hsV : ∀ h, V' h = V h - η • gradWVBlock (softmaxAttentionKernels X Q K) X y V W_O h) :
    softmaxLoss X y Q' K' V' W_O ≤
      (1 - η * ((1 / 4) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2)) *
        softmaxLoss X y Q K V W_O := by
  let F := fun q : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d) ↦
    softmaxLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O
  let q_r := packParam Q K V; let q_next := packParam Q' K' V'
  have hstep_q : q_next - q_r = (-η) • gradient F q_r := by
    rw [gradient_softmaxLoss_QKV]; simp only [q_r, q_next, unpackQ_packParam, unpackK_packParam,
      unpackV_packParam]; rw [← packParam_sub, ← packParam_smul]; congr 1
    · ext h : 1; rw [hsQ h, sub_sub_cancel_left, neg_smul]
    · ext h : 1; rw [hsK h, sub_sub_cancel_left, neg_smul]
    · ext h : 1; rw [hsV h, sub_sub_cancel_left, neg_smul]
  have hdesc := descent_lemma_of_segment_lipschitz (f := F) (x := q_r) (y := q_next) (C := G)
    (fun τ _ ↦ differentiableAt_softmaxLoss_QKV X y W_O _) (fun τ hτ ↦ hlip _ _
      (fun h ↦ by
        rw [show unpackQ (q_r + τ • (q_next - q_r)) h = Q h + τ • (Q' h - Q h) by
          ext p s; simp [q_r, q_next, unpackQ_def, packParam_def]]
        exact opNorm_segment_le _ _ hτ.1 hτ.2 (hQ h) (hQ' h))
      (fun h ↦ by
        rw [show unpackK (q_r + τ • (q_next - q_r)) h = K h + τ • (K' h - K h) by
          ext p s; simp [q_r, q_next, unpackK_def, packParam_def]]
        exact opNorm_segment_le _ _ hτ.1 hτ.2 (hK h) (hK' h))
      (fun h ↦ by
        rw [show unpackV (q_r + τ • (q_next - q_r)) h = V h + τ • (V' h - V h) by
          ext p s; simp [q_r, q_next, unpackV_def, packParam_def]]
        exact opNorm_segment_le _ _ hτ.1 hτ.2 (hV h) (hV' h))
      (fun h ↦ by rw [show unpackQ q_r = Q from unpackQ_packParam _ _ _]; exact hQ h)
      (fun h ↦ by rw [show unpackK q_r = K from unpackK_packParam _ _ _]; exact hK h)
      (fun h ↦ by rw [show unpackV q_r = V from unpackV_packParam _ _ _]; exact hV h))
  have hFn : F q_next = softmaxLoss X y Q' K' V' W_O := by
    simp only [F, q_next, unpackQ_packParam, unpackK_packParam, unpackV_packParam]
  have hFr : F q_r = softmaxLoss X y Q K V W_O := by
    simp only [F, q_r, unpackQ_packParam, unpackK_packParam, unpackV_packParam]
  have hgrad_V : headFrobNorm (gradWVBlock (softmaxAttentionKernels X Q K) X y V W_O) ^ 2 ≤
      ‖gradient F q_r‖ ^ 2 := by
    rw [gradient_softmaxLoss_QKV, norm_packParam, paramFrobNorm_sq]
    simp only [q_r, unpackQ_packParam, unpackK_packParam, unpackV_packParam]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpl := (show 2 * ((1 / 4) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2) * F q_r =
      2 * (minHeadOutputNorm W_O ^ 2 * ((1 / 2) * lam_B) ^ 2) * softmaxLoss X y Q K V W_O by
    rw [hFr]; ring).trans_le (pl_bound_gradWVBlock X y Q K V W_O (minHeadOutputNorm_nonneg _)
    (mul_nonneg (by norm_num) hlamB) le_rfl hBr)
  rw [← hFn, ← hFr]
  exact smooth_pl_step_le hG hη hηG hstep_q hdesc hgrad_V hpl

/-- Repaired global linear convergence of joint `(W^Q, W^K, W^V)` gradient descent `gdQKVTraj`
for multi-head (`H`-head) Softmax Transformers whenever `0 < minRowSingularValue B_0`,
`0 < minHeadOutputNorm W_O`, and the initial residual satisfies
`frobNorm (softmaxMHBatch ... - stackY y) ≤ softmaxQKVInitBound ...`. -/
theorem softmaxLoss_gdQKVTraj_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < minHeadOutputNorm W_O)
    (hinit : frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤
      softmaxQKVInitBound X W_Q0 W_K0 W_V0 W_O) :
    let lam_B := minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X)
    let μ := (1 / 4) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2
    ∃ η : ℝ, 0 < η ∧ η * μ < 1 ∧ ∀ t : ℕ,
      let M_t := gdQKVTraj X y W_O η (W_Q0, W_K0, W_V0) t
      softmaxLoss X y M_t.1 M_t.2.1 M_t.2.2 W_O ≤
        (1 - η * μ) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  have hd : 1 ≤ d := one_le_d_of_minHeadOutputNorm_pos hWO
  dsimp only; let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  let lam_B := minRowSingularValue B_0; let ω_O := minHeadOutputNorm W_O
  let μ := (1 / 4) * ω_O ^ 2 * lam_B ^ 2
  have hμ : 0 < μ := by have : 0 < ω_O := hWO; have : 0 < lam_B := hlamB; dsimp only [μ]; positivity
  let B_Q := opNorm (blockDiag W_Q0) + 1; let B_K := opNorm (blockDiag W_K0) + 1
  let B_V := opNorm (blockDiag W_V0) + 1
  have hBQ : 0 ≤ B_Q := add_nonneg (opNorm_nonneg _) zero_le_one
  have hBK : 0 ≤ B_K := add_nonneg (opNorm_nonneg _) zero_le_one
  have hBV : 0 ≤ B_V := add_nonneg (opNorm_nonneg _) zero_le_one
  obtain ⟨G, hG, hlip⟩ := lipschitz_softmaxLoss_grad_QKV X y W_O hBQ hBK hBV
  let η : ℝ := min (1 / (2 * G)) (1 / (2 * μ))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηG : η ≤ 1 / (2 * G) := min_le_left _ _
  have hημ : η * μ < 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le).trans_lt
      (by field_simp [hμ.ne']; norm_num)
  refine ⟨η, hη, hημ, ?_⟩
  let M_traj := gdQKVTraj X y W_O η (W_Q0, W_K0, W_V0)
  let Q_tr := fun s ↦ (M_traj s).1; let K_tr := fun s ↦ (M_traj s).2.1
  let V_tr := fun s ↦ (M_traj s).2.2
  have hQ_step : ∀ s h,
      Q_tr (s + 1) h = Q_tr s h - η • softmaxGradWQ X y (Q_tr s) (K_tr s) (V_tr s) W_O h :=
    fun s h ↦ by dsimp only [Q_tr, K_tr, V_tr, M_traj]; rw [gdQKVTraj_succ, gdQKVStep_fst]
  have hK_step : ∀ s h,
      K_tr (s + 1) h = K_tr s h - η • softmaxGradWK X y (Q_tr s) (K_tr s) (V_tr s) W_O h :=
    fun s h ↦ by dsimp only [Q_tr, K_tr, V_tr, M_traj]; rw [gdQKVTraj_succ, gdQKVStep_snd_fst]
  have hV_step : ∀ s h, V_tr (s + 1) h = V_tr s h -
      η • gradWVBlock (softmaxAttentionKernels X (Q_tr s) (K_tr s)) X y (V_tr s) W_O h :=
    fun s h ↦ by dsimp only [V_tr, Q_tr, K_tr, M_traj]; rw [gdQKVTraj_succ, gdQKVStep_snd_snd]
  let res := fun s ↦ frobNorm (softmaxMHBatch X (Q_tr s) (K_tr s) (V_tr s) W_O - stackY y)
  have hres_nn : ∀ s, 0 ≤ res s := fun _ ↦ frobNorm_nonneg _
  have hWO_nn : 0 ≤ opNorm W_O := opNorm_nonneg W_O
  let X6 := Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6)
  let C_V := (n : ℝ) * Real.sqrt H * frobNorm (stackX X) * opNorm W_O
  let C_Q := X6 * opNorm W_O * (Real.sqrt H * B_K) * B_V
  let C_K := X6 * opNorm W_O * (Real.sqrt H * B_Q) * B_V
  let C_B := X6 * Real.sqrt H * (B_Q + B_K) * (C_Q + C_K)
  have hCV_nn : 0 ≤ C_V := by have := frobNorm_nonneg (stackX X); dsimp only [C_V]; positivity
  have hCQ_nn : 0 ≤ C_Q := by dsimp only [C_Q, X6]; positivity
  have hCK_nn : 0 ≤ C_K := by dsimp only [C_K, X6]; positivity
  have hCB_nn : 0 ≤ C_B := by dsimp only [C_B, X6]; positivity
  let A_sum := C_V + C_Q + C_K + C_B
  have hinit_mul : res 0 * (4 * (1 + A_sum)) ≤ μ * min 1 lam_B := by
    have hD : 0 < 4 * (1 + A_sum) := by dsimp only [A_sum]; linarith
    rw [softmaxQKVInitBound_def] at hinit; dsimp only at hinit
    exact (le_div_iff₀ hD).mp ((show 4 * (1 + C_V + C_Q + C_K + C_B) = 4 * (1 + A_sum) by
      dsimp only [A_sum]; ring) ▸ hinit)
  have hinit1 := hinit_mul.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le)
  have hinitB := hinit_mul.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ.le)
  have h_drift_V : (2 * C_V / μ) * res 0 ≤ 1 :=
    (div_mul_le_of_four_bound hμ (hres_nn 0) (by dsimp only [A_sum]; linarith) hinit1).trans
      (by norm_num)
  have h_drift_Q : (2 * C_Q / μ) * res 0 ≤ 1 :=
    (div_mul_le_of_four_bound hμ (hres_nn 0) (by dsimp only [A_sum]; linarith) hinit1).trans
      (by norm_num)
  have h_drift_K : (2 * C_K / μ) * res 0 ≤ 1 :=
    (div_mul_le_of_four_bound hμ (hres_nn 0) (by dsimp only [A_sum]; linarith) hinit1).trans
      (by norm_num)
  have h_drift_B : (2 * C_B / μ) * res 0 ≤ (1 / 2) * lam_B :=
    div_mul_le_of_four_bound hμ (hres_nn 0) (by dsimp only [A_sum]; linarith) hinitB
  suffices h_ind : ∀ t : ℕ, ∀ s ≤ t,
      (∀ h, opNorm (Q_tr s h) ≤ B_Q) ∧ (∀ h, opNorm (K_tr s h) ≤ B_K) ∧
      opNorm (blockDiag (V_tr s)) ≤ B_V ∧
      (1 / 2) * lam_B ≤ minRowSingularValue
        (featureMatrix (softmaxAttentionKernels X (Q_tr s) (K_tr s)) X) ∧
      softmaxLoss X y (Q_tr s) (K_tr s) (V_tr s) W_O ≤
        (1 - η * μ) ^ s * softmaxLoss X y W_Q0 W_K0 W_V0 W_O from
    fun t ↦ (h_ind t t le_rfl).2.2.2.2
  intro t; induction t with
  | zero =>
      intro s hs; obtain rfl := Nat.le_zero.mp hs
      refine ⟨fun h ↦ (opNorm_le_opNorm_blockDiag W_Q0 h).trans
          (le_add_of_nonneg_right zero_le_one),
        fun h ↦ (opNorm_le_opNorm_blockDiag W_K0 h).trans
          (le_add_of_nonneg_right zero_le_one),
        le_add_of_nonneg_right zero_le_one,
        by change (1 / 2) * lam_B ≤ lam_B; linarith only [hlamB],
        by change softmaxLoss X y W_Q0 W_K0 W_V0 W_O ≤ _; rw [pow_zero, one_mul]⟩
  | succ r ih =>
      have hsum_res : η * (∑ s ∈ Finset.range (r + 1), res s) ≤ (2 / μ) * res 0 :=
        sum_res_geom_le hη hμ hημ (hres_nn 0) hres_nn fun s hs ↦ by
          have hloss := (ih s hs).2.2.2.2
          rwa [softmaxLoss_eq_half_frobNorm_sq, softmaxLoss_eq_half_frobNorm_sq] at hloss
      have hBV_next : opNorm (blockDiag (V_tr (r + 1))) ≤ B_V :=
        opNorm_blockDiag_V_next_le V_tr
          (fun s ↦ gradWVBlock (softmaxAttentionKernels X (Q_tr s) (K_tr s)) X y (V_tr s) W_O)
          W_V0 hη.le hCV_nn rfl le_rfl hV_step hsum_res
          (fun s _ ↦ frobNorm_gradWVBlock_softmax_le X y _ _ _ W_O) h_drift_V
      obtain ⟨hdQ_le, hBQ_next⟩ := headFrobNorm_QK_drift_and_opNorm_le Q_tr
        (fun s ↦ softmaxGradWQ X y (Q_tr s) (K_tr s) (V_tr s) W_O) hη.le hCQ_nn
        rfl hQ_step hsum_res (fun s hs ↦ by
          obtain ⟨_, hKs, hVs, _, _⟩ := ih s (Nat.lt_succ_iff.mp hs)
          exact headFrobNorm_softmaxGradWQ_le_bound hd X y _ _ _ W_O hWO_nn hBK le_rfl hKs hVs)
        h_drift_Q
      obtain ⟨hdK_le, hBK_next⟩ := headFrobNorm_QK_drift_and_opNorm_le K_tr
        (fun s ↦ softmaxGradWK X y (Q_tr s) (K_tr s) (V_tr s) W_O) hη.le hCK_nn
        rfl hK_step hsum_res (fun s hs ↦ by
          obtain ⟨hQs, _, hVs, _, _⟩ := ih s (Nat.lt_succ_iff.mp hs)
          exact headFrobNorm_softmaxGradWK_le_bound hd X y _ _ _ W_O hWO_nn hBQ le_rfl hQs hVs)
        h_drift_K
      have hB_next := minRowSingularValue_next_ge hd X W_Q0 W_K0 (Q_tr (r + 1)) (K_tr (r + 1))
        hBQ hBK (fun h ↦ (opNorm_le_opNorm_blockDiag W_Q0 h).trans
          (le_add_of_nonneg_right zero_le_one))
        hBK_next hdQ_le hdK_le h_drift_B rfl rfl
      have hloss_next : softmaxLoss X y (Q_tr (r + 1)) (K_tr (r + 1)) (V_tr (r + 1)) W_O ≤
          (1 - η * μ) ^ (r + 1) * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
        obtain ⟨hQr, hKr, hVr, hBr, hloss_r⟩ := ih r le_rfl
        have hstep_loss : softmaxLoss X y (Q_tr (r + 1)) (K_tr (r + 1)) (V_tr (r + 1)) W_O ≤
            (1 - η * μ) * softmaxLoss X y (Q_tr r) (K_tr r) (V_tr r) W_O :=
          qkv_step_softmaxLoss_le X y W_O (Q_tr r) (K_tr r) (V_tr r)
            (Q_tr (r + 1)) (K_tr (r + 1)) (V_tr (r + 1)) hG hη hηG hlamB.le hlip
            hQr hKr (fun h ↦ (opNorm_le_opNorm_blockDiag _ h).trans hVr)
            hBQ_next hBK_next (fun h ↦ (opNorm_le_opNorm_blockDiag _ h).trans hBV_next)
            hBr (hQ_step r) (hK_step r) (hV_step r)
        rw [pow_succ', mul_assoc]
        exact hstep_loss.trans (mul_le_mul_of_nonneg_left hloss_r (by linarith only [hημ]))
      intro s hs; rcases Nat.of_le_succ hs with hsr | rfl
      · exact ih s hsr
      · exact ⟨hBQ_next, hBK_next, hBV_next, hB_next, hloss_next⟩

/-- Single-head (`H = 1`) specialization of `softmaxLoss_gdQKVTraj_le` with contraction rate
`μ = (1 / 4) * opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2`. -/
theorem softmaxLoss_gdQKVTraj_le_of_one {N n D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 W_V0 : Fin 1 → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin 1 × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < opNorm W_O)
    (hinit : frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤
      softmaxQKVInitBound X W_Q0 W_K0 W_V0 W_O) :
    let lam_B := minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X)
    let μ := (1 / 4) * opNorm W_O ^ 2 * lam_B ^ 2
    ∃ η : ℝ, 0 < η ∧ η * μ < 1 ∧ ∀ t : ℕ,
      let M_t := gdQKVTraj X y W_O η (W_Q0, W_K0, W_V0) t
      softmaxLoss X y M_t.1 M_t.2.1 M_t.2.2 W_O ≤
        (1 - η * μ) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  simpa only [minHeadOutputNorm_eq_of_one] using
    softmaxLoss_gdQKVTraj_le X y W_Q0 W_K0 W_V0 W_O hlamB
      (by rwa [minHeadOutputNorm_eq_of_one]) hinit

/-- Intended-domain joint non-vacuity witness (`N = 1, n = 2, H = 2, D = 2, d = 1`) for
`softmaxLoss_gdQKVTraj_le`: exhibits non-degenerate weights and targets satisfying
`0 < minRowSingularValue B_0`, `0 < minHeadOutputNorm W_O`,
`frobNorm (... - stackY y) ≤ softmaxQKVInitBound ...`, and `0 < softmaxLoss ...` at
initialization, together with linear convergence along `gdQKVTraj`. -/
theorem softmaxLoss_gdQKVTraj_le_nonvacuous :
    ∃ (X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_Q0 W_K0 W_V0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
      let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
      let lam_B := minRowSingularValue B_0
      let μ := (1 / 4) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2
      0 < lam_B ∧ 0 < minHeadOutputNorm W_O ∧
      frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤
        softmaxQKVInitBound X W_Q0 W_K0 W_V0 W_O ∧
      0 < softmaxLoss X y W_Q0 W_K0 W_V0 W_O ∧
      ∃ η : ℝ, 0 < η ∧ η * μ < 1 ∧ ∀ t : ℕ,
        let M_t := gdQKVTraj X y W_O η (W_Q0, W_K0, W_V0) t
        softmaxLoss X y M_t.1 M_t.2.1 M_t.2.2 W_O ≤
          (1 - η * μ) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let W_Q0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
    fun h ↦ Matrix.of fun r _ ↦ if r.1 = h.1 then 1 else 0
  let W_K0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := W_Q0
  let W_V0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  have hS0_00 : softmaxKernel (X 0) (W_Q0 0) (W_K0 0) 0 0 = Real.exp 1 / (Real.exp 1 + 1) := by
    rw [softmaxKernel_apply, softmaxMatrix_apply, Fin.sum_univ_two]
    have h00 : softmaxScore (X 0) (W_Q0 0) (W_K0 0) 0 0 = 1 := by
      simp [softmaxScore_apply, X, W_Q0, W_K0, Matrix.mul_apply]
    have h01 : softmaxScore (X 0) (W_Q0 0) (W_K0 0) 0 1 = 0 := by
      simp [softmaxScore_apply, X, W_Q0, W_K0, Matrix.mul_apply]
    rw [h00, h01, Real.exp_zero]
  have hS0_10 : softmaxKernel (X 0) (W_Q0 0) (W_K0 0) 1 0 = 1 / 2 := by
    rw [softmaxKernel_apply, softmaxMatrix_apply]
    have h1q : ∀ q : Fin 2, softmaxScore (X 0) (W_Q0 0) (W_K0 0) 1 q = 0 := fun q ↦ by
      fin_cases q <;> simp [softmaxScore_apply, X, W_Q0, W_K0, Matrix.mul_apply]
    simp only [h1q, Real.exp_zero, Fin.sum_univ_two]; norm_num
  have hS0_01 : softmaxKernel (X 0) (W_Q0 0) (W_K0 0) 0 1 = 1 / (Real.exp 1 + 1) := by
    rw [softmaxKernel_apply, softmaxMatrix_apply, Fin.sum_univ_two]
    have h00 : softmaxScore (X 0) (W_Q0 0) (W_K0 0) 0 0 = 1 := by
      simp [softmaxScore_apply, X, W_Q0, W_K0, Matrix.mul_apply]
    have h01 : softmaxScore (X 0) (W_Q0 0) (W_K0 0) 0 1 = 0 := by
      simp [softmaxScore_apply, X, W_Q0, W_K0, Matrix.mul_apply]
    rw [h00, h01, Real.exp_zero]
  have hS0_11 : softmaxKernel (X 0) (W_Q0 0) (W_K0 0) 1 1 = 1 / 2 := by
    rw [softmaxKernel_apply, softmaxMatrix_apply]
    have h1q : ∀ q : Fin 2, softmaxScore (X 0) (W_Q0 0) (W_K0 0) 1 q = 0 := fun q ↦ by
      fin_cases q <;> simp [softmaxScore_apply, X, W_Q0, W_K0, Matrix.mul_apply]
    simp only [h1q, Real.exp_zero, Fin.sum_univ_two]; norm_num
  have hlamB : 0 < minRowSingularValue B_0 := by
    refine minRowSingularValue_pos_of_transpose_mulVec_injective B_0 fun u hu ↦ ?_
    have eq0 := congrFun hu (0, 0); have eq1 := congrFun hu (0, 1)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, B_0, featureMatrix_apply,
      softmaxAttentionKernels_apply, Matrix.mul_one, X, hS0_00, hS0_01, hS0_10, hS0_11] at eq0 eq1
    have hp : 1 / (Real.exp 1 + 1) < Real.exp 1 / (Real.exp 1 + 1) :=
      div_lt_div_of_pos_right (Real.one_lt_exp_iff.mpr zero_lt_one)
        (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
    have hu0 : u (0, 0) = 0 := by nlinarith
    have hu1 : u (0, 1) = 0 := by rw [hu0, mul_zero, zero_add] at eq1; linarith
    ext ⟨i, k⟩; fin_cases i; fin_cases k <;> assumption
  have hWO : 0 < minHeadOutputNorm W_O := by
    refine lt_of_lt_of_le zero_lt_one (le_minHeadOutputNorm (by decide) W_O fun h ↦ ?_)
    rw [opNorm_col_eq_frobNorm]; refine (sq_le_sq₀ zero_le_one (frobNorm_nonneg _)).mp ?_
    rw [frobNorm_sq]; simp [W_O]
  let θ := softmaxQKVInitBound X W_Q0 W_K0 W_V0 W_O
  have hθ : 0 < θ := softmaxQKVInitBound_pos X W_Q0 W_K0 W_V0 W_O hlamB hWO
  let y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦
    softmaxMH (X 0) W_Q0 W_K0 W_V0 W_O + Matrix.of fun k _ ↦ if k = 0 then (1 / 2) * θ else 0
  have herr_sq :
      frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ^ 2 = ((1 / 2) * θ) ^ 2 := by
    rw [frobNorm_sq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp [y, softmaxMHBatch_def, softmaxAttentionKernels_def, softmaxMH_def]
  have hinit : frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ θ := by
    have h := (sq_eq_sq₀ (frobNorm_nonneg _) (by positivity : 0 ≤ (1 / 2 : ℝ) * θ)).mp herr_sq
    linarith
  have hloss_pos : 0 < softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
    rw [softmaxLoss_eq_half_frobNorm_sq, herr_sq]; positivity
  exact ⟨X, y, W_Q0, W_K0, W_V0, W_O, hlamB, hWO, hinit, hloss_pos,
    softmaxLoss_gdQKVTraj_le X y W_Q0 W_K0 W_V0 W_O hlamB hWO hinit⟩

end JointQKVConvergence

end Papers.arxiv_2411_07538
