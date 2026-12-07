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

public import Papers.arxiv_2411_07538.Defs
public import Papers.arxiv_2411_07538.Gradients

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2411_07538.LinearMLPLemmas
import Papers.arxiv_2411_07538.SoftmaxGradients
import Papers.arxiv_2411_07538.SoftmaxLipschitz
import Papers.arxiv_2411_07538.SoftmaxPerturbation
import Papers.arxiv_2411_07538.SoftmaxQKVConvergence
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Global Linear Convergence of Softmax Transformers with a Downstream Linear MLP

This module formalizes Corollary 1 (Eq. (12)) of Song et al. (`arXiv:2411.07538v1`,
Section 4.1) under standard Lean axioms, showing that attaching an `L`-layer downstream linear
MLP satisfying `dims 0 = 1`, `dims (Fin.last L) = 1`, and nonincreasing layer widths
`n_1 ≥ n_2 ≥ ... ≥ n_L` preserves global linear convergence under joint gradient descent,
together with the `H = 1` specialization, a concrete `L = 3`, `H = 2` non-vacuity witness
exhibiting `n_1 = 3 > n_0 = 1` and `n_1 ≥ n_2 ≥ n_3`, and an `H = 2` counterexample showing
that `0 < minHeadOutputNorm W_O` cannot be weakened to `0 < opNorm W_O`.

## Main declarations

- Joint Softmax + `L`-layer linear MLP convergence (Eq. (12)):
  `exists_gdMLPTraj_linear_convergence`, `exists_gdMLPTraj_linear_convergence_of_one`.
- Non-vacuity witness (`L = 3`, `dims = ![1, 3, 2, 1]`, `H = 2`):
  `exists_gdMLPTraj_linear_convergence_nonvacuous`.
- Multi-head (`H = 2`) counterexample for `0 < opNorm W_O` without `0 < minHeadOutputNorm W_O`:
  `thm_mlp_multihead_counterexample`.

## Source correspondence

- Section 4.1 (Eq. (12), Corollary 1): `exists_gdMLPTraj_linear_convergence`,
  `exists_gdMLPTraj_linear_convergence_of_one`.

## Formalization notes

See `README.md#formalization-notes` and `SoftmaxQKVConvergence.lean` regarding the multi-head
`minHeadOutputNorm W_O` vs `opNorm W_O` dependence for `H ≥ 2`.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace Gradient

namespace Papers.arxiv_2411_07538

section LinearMLPConvergence

private lemma opNorm_le_add_sub_mat {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A B : Matrix p q ℝ) : opNorm B ≤ opNorm A + opNorm (B - A) :=
  (congrArg opNorm (add_sub_cancel A B)).symm.trans_le (opNorm_add_le A (B - A))

private lemma frobNorm_traj_drift_of_sum_le {p q : Type*} [Fintype p] [Fintype q]
    (W G : ℕ → Matrix p q ℝ) {η C μ r0 : ℝ} {res : ℕ → ℝ} {k : ℕ}
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hstep : ∀ s, W (s + 1) = W s - η • G s)
    (hsum : η * (∑ s ∈ Finset.range k, res s) ≤ (2 / μ) * r0)
    (hg : ∀ s < k, frobNorm (G s) ≤ C * res s) :
    frobNorm (W k - W 0) ≤ (2 * C / μ) * r0 := by
  have hdr : ∀ m : ℕ, frobNorm (W m - W 0) ≤ η * ∑ s ∈ Finset.range m, frobNorm (G s) := by
    intro m; induction m with
    | zero => simp
    | succ j ih =>
        rw [show W (j + 1) - W 0 = (W j - W 0) + (-η) • G j by
          rw [hstep j, sub_eq_add_neg, neg_smul]; abel, Finset.sum_range_succ, mul_add]
        linarith [(frobNorm_add_le (W j - W 0) ((-η) • G j)).trans_eq
          (by rw [frobNorm_smul, abs_neg, abs_of_nonneg hη])]
  have hg_sum : ∑ s ∈ Finset.range k, frobNorm (G s) ≤ C * ∑ s ∈ Finset.range k, res s := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s hs ↦ hg s (Finset.mem_range.mp hs)
  calc frobNorm (W k - W 0)
      ≤ η * (C * ∑ s ∈ Finset.range k, res s) :=
        (hdr k).trans (mul_le_mul_of_nonneg_left hg_sum hη)
    _ ≤ C * ((2 / μ) * r0) := by
        rw [show η * (C * ∑ s ∈ Finset.range k, res s) = C * (η * ∑ s ∈ Finset.range k, res s)
          by ring]
        exact mul_le_mul_of_nonneg_left hsum hC
    _ = (2 * C / μ) * r0 := by ring

private lemma packMLP_mem_closedBall {H D d L : ℕ} {dims : Fin (L + 1) → ℕ}
    {B_Q B_K B_V : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V)
    (Q K V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
    (hQ : ∀ h, opNorm (Q h) ≤ B_Q) (hK : ∀ h, opNorm (K h) ≤ B_K)
    (hV : opNorm (blockDiag V) ≤ B_V) (hW : ∀ l, frobNorm (W l) ≤ 2) :
    packMLP Q K V W ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d))
        (Real.sqrt ((H : ℝ) * d * (B_Q ^ 2 + B_K ^ 2 + B_V ^ 2) + 4 * (L : ℝ))) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [norm_packMLP_sq, paramFrobNorm_sq, Real.sq_sqrt (by positivity)]
  have hbd_frob : ∀ (U : Fin H → Matrix (Fin D) (Fin d) ℝ) (B : ℝ), 0 ≤ B →
      (∀ h, opNorm (U h) ≤ B) → headFrobNorm U ^ 2 ≤ (H : ℝ) * d * B ^ 2 := fun U B hB hU ↦ by
    rw [headFrobNorm_sq]
    exact (Finset.sum_le_sum fun h _ ↦ (pow_le_pow_left₀ (frobNorm_nonneg _)
      ((frobNorm_le_sqrt_card_mul_opNorm (U h)).trans
        (mul_le_mul_of_nonneg_left (hU h) (Real.sqrt_nonneg _))) 2).trans_eq
      (by rw [Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)])).trans_eq
      (by simp [mul_assoc])
  have hq2 := hbd_frob Q B_Q hBQ hQ; have hk2 := hbd_frob K B_K hBK hK
  have hv2 := hbd_frob V B_V hBV fun h ↦ (opNorm_le_opNorm_blockDiag V h).trans hV
  have hw2 : ∑ l : Fin L, frobNorm (W l) ^ 2 ≤ 4 * (L : ℝ) :=
    (Finset.sum_le_sum fun l _ ↦ (pow_le_pow_left₀ (frobNorm_nonneg _) (hW l) 2).trans_eq
      (show (2 : ℝ) ^ 2 = 4 by norm_num)).trans_eq (by simp [mul_comm])
  linarith

private lemma mlp_step_loss_le {N n H D d L : ℕ}
    (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {G_lip η μ R_ball : ℝ} (hG : 0 < G_lip) (hη : 0 < η) (hηG : η ≤ 1 / (2 * G_lip))
    (hlip : ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d)) R_ball,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d)) R_ball,
      ‖gradient (fun z ↦ mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z))
        (unpackK (unpackMLPQKV z)) (unpackV (unpackMLPQKV z)) W_O (unpackMLPLayers z)) z₂ -
        gradient (fun z ↦ mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z))
          (unpackK (unpackMLPQKV z)) (unpackV (unpackMLPQKV z)) W_O (unpackMLPLayers z)) z₁‖ ≤
        G_lip * ‖z₂ - z₁‖)
    {Q_r K_r V_r Q_n K_n V_n : Fin H → Matrix (Fin D) (Fin d) ℝ}
    {W_r W_n : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    (hzr : packMLP Q_r K_r V_r W_r ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d)) R_ball)
    (hzn : packMLP Q_n K_n V_n W_n ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d)) R_ball)
    {ω_O lam_B : ℝ} (hω : 0 ≤ ω_O) (hlam : 0 ≤ lam_B)
    (hμ_eq : μ = (1 / 16) * ω_O ^ 2 * lam_B ^ 2)
    (hp_low : (1 / 2) * ω_O ≤ minHeadOutputNorm (W_O * mlpOutMat dims h0 hL W_r))
    (hBr : (1 / 2) * lam_B ≤
      minRowSingularValue (featureMatrix (softmaxAttentionKernels X Q_r K_r) X))
    (hQ_s : ∀ h, Q_n h = Q_r h -
      η • softmaxGradWQ X y Q_r K_r V_r (W_O * mlpOutMat dims h0 hL W_r) h)
    (hK_s : ∀ h, K_n h = K_r h -
      η • softmaxGradWK X y Q_r K_r V_r (W_O * mlpOutMat dims h0 hL W_r) h)
    (hV_s : ∀ h, V_n h = V_r h - η • gradWVBlock (softmaxAttentionKernels X Q_r K_r) X y V_r
      (W_O * mlpOutMat dims h0 hL W_r) h)
    (hW_s : ∀ l, W_n l = W_r l - η • mlpGradLayer dims h0 hL X y Q_r K_r V_r W_O W_r l) :
    mlpLoss dims h0 hL X y Q_n K_n V_n W_O W_n ≤
      (1 - η * μ) * mlpLoss dims h0 hL X y Q_r K_r V_r W_O W_r := by
  let E := EuclideanSpace ℝ (IdxMLP dims H D d)
  let F : E → ℝ := fun z ↦ mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z))
    (unpackK (unpackMLPQKV z)) (unpackV (unpackMLPQKV z)) W_O (unpackMLPLayers z)
  let z_r := packMLP Q_r K_r V_r W_r; let z_n := packMLP Q_n K_n V_n W_n
  have hcd_F : ContDiff ℝ 2 F := contDiff_mlpLoss dims h0 hL X y W_O
  have hgrad_r : gradient F z_r = packMLP
      (softmaxGradWQ X y Q_r K_r V_r (W_O * mlpOutMat dims h0 hL W_r))
      (softmaxGradWK X y Q_r K_r V_r (W_O * mlpOutMat dims h0 hL W_r))
      (gradWVBlock (softmaxAttentionKernels X Q_r K_r) X y V_r (W_O * mlpOutMat dims h0 hL W_r))
      (mlpGradLayer dims h0 hL X y Q_r K_r V_r W_O W_r) := by
    simpa only [F, z_r, unpackQKV_MLP_packMLP, unpackLayers_MLP_packMLP, unpackQ_packParam,
      unpackK_packParam, unpackV_packParam] using gradient_mlpLoss dims h0 hL X y W_O z_r
  have hstep_z : z_n - z_r = (-η) • gradient F z_r := by
    dsimp only [z_n, z_r]; rw [hgrad_r, ← packMLP_sub, ← packMLP_smul]; congr 1
    · ext h : 1; rw [hQ_s h, sub_sub_cancel_left, neg_smul]
    · ext h : 1; rw [hK_s h, sub_sub_cancel_left, neg_smul]
    · ext h : 1; rw [hV_s h, sub_sub_cancel_left, neg_smul]
    · ext l : 1; rw [hW_s l, sub_sub_cancel_left, neg_smul]
  have hdesc := descent_lemma_of_segment_lipschitz (f := F) (x := z_r) (y := z_n) (C := G_lip)
    (fun τ _ ↦ hcd_F.contDiffAt.differentiableAt (by norm_num)) (fun τ hτ ↦ by
      have hseg : z_r + τ • (z_n - z_r) = (1 - τ) • z_r + τ • z_n := by
        ext idx; simp [smul_eq_mul]; ring
      refine hlip z_r hzr _ (hseg ▸ convex_closedBall (0 : E) R_ball hzr hzn
        (by linarith [hτ.2]) hτ.1 (by ring)))
  have hFr : F z_r = mlpLoss dims h0 hL X y Q_r K_r V_r W_O W_r := by
    simp only [F, z_r, unpackQKV_MLP_packMLP, unpackLayers_MLP_packMLP, unpackQ_packParam,
      unpackK_packParam, unpackV_packParam]
  have hFn : F z_n = mlpLoss dims h0 hL X y Q_n K_n V_n W_O W_n := by
    simp only [F, z_n, unpackQKV_MLP_packMLP, unpackLayers_MLP_packMLP, unpackQ_packParam,
      unpackK_packParam, unpackV_packParam]
  have hgV_le : headFrobNorm (gradWVBlock (softmaxAttentionKernels X Q_r K_r) X y V_r
      (W_O * mlpOutMat dims h0 hL W_r)) ^ 2 ≤ ‖gradient F z_r‖ ^ 2 := by
    rw [hgrad_r, norm_packMLP_sq, paramFrobNorm_sq]
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦
      sq_nonneg (frobNorm (mlpGradLayer dims h0 hL X y Q_r K_r V_r W_O W_r l))
    linarith [sq_nonneg (headFrobNorm (softmaxGradWQ X y Q_r K_r V_r
        (W_O * mlpOutMat dims h0 hL W_r))),
      sq_nonneg (headFrobNorm (softmaxGradWK X y Q_r K_r V_r (W_O * mlpOutMat dims h0 hL W_r)))]
  have hpl : 2 * μ * F z_r ≤ headFrobNorm (gradWVBlock
      (softmaxAttentionKernels X Q_r K_r) X y V_r (W_O * mlpOutMat dims h0 hL W_r)) ^ 2 := by
    have h1 := minRowSingularValue_mul_norm_le_gradWVBlock
      (softmaxAttentionKernels X Q_r K_r) X y V_r (W_O * mlpOutMat dims h0 hL W_r)
    let res_r := frobNorm (mhBatch (softmaxAttentionKernels X Q_r K_r) X V_r
      (W_O * mlpOutMat dims h0 hL W_r) - stackY y)
    have h2 : ((1 / 2) * ω_O) * ((1 / 2) * lam_B) * res_r ≤
        minHeadOutputNorm (W_O * mlpOutMat dims h0 hL W_r) *
          minRowSingularValue (featureMatrix (softmaxAttentionKernels X Q_r K_r) X) * res_r :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hp_low hBr (by positivity) (minHeadOutputNorm_nonneg _)) (frobNorm_nonneg _)
    have hFr_eq : F z_r = (1 / 2) * res_r ^ 2 := by
      have hm : mlpLoss dims h0 hL X y Q_r K_r V_r W_O W_r =
          softmaxLoss X y Q_r K_r V_r (W_O * mlpOutMat dims h0 hL W_r) := by
        rw [mlpLoss_def, mlpOutMat_def]
      rw [hFr, hm, softmaxLoss_eq_half_frobNorm_sq, softmaxMHBatch_def]
    exact (show 2 * μ * F z_r = (((1 / 2) * ω_O) * ((1 / 2) * lam_B) * res_r) ^ 2 by
      rw [hFr_eq, hμ_eq]; ring).trans_le
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (frobNorm_nonneg _)) (h2.trans h1) 2)
  have hstep1 := smooth_pl_step_le hG hη hηG hstep_z hdesc hgV_le hpl
  rwa [hFn, hFr] at hstep1

private lemma mlp_traj_ind_step {N n H D d L : ℕ} (hd : 1 ≤ d)
    (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (hdims : ∀ l : Fin L, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (hWO : 0 < minHeadOutputNorm W_O)
    {lam_B μ B_Q B_K B_V δ_mlp G_lip R_ball η C_V C_Q C_K C_B C_mlp : ℝ}
    (hlamB : lam_B = minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hμ_eq : μ = (1 / 16) * minHeadOutputNorm W_O ^ 2 * lam_B ^ 2)
    (hlam : 0 < lam_B) (hμ : 0 < μ) (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V)
    (hBQ0 : B_Q = opNorm (blockDiag W_Q0) + 1) (hBK0 : B_K = opNorm (blockDiag W_K0) + 1)
    (hV0_op : opNorm (blockDiag W_V0) + 1 ≤ B_V)
    (hδ_eq : δ_mlp = 1 / (2 * ((L : ℝ) + 1) * (2 : ℝ) ^ L))
    (hG_pos : 0 < G_lip) (hη : 0 < η) (hηG : η ≤ 1 / (2 * G_lip)) (hημ : η * μ < 1)
    (hCV_eq : C_V = (n : ℝ) * Real.sqrt H * frobNorm (stackX X) * (2 * opNorm W_O))
    (hCQ_eq : C_Q = Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * (2 * opNorm W_O) *
      (Real.sqrt H * B_K) * B_V)
    (hCK_eq : C_K = Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * (2 * opNorm W_O) *
      (Real.sqrt H * B_Q) * B_V)
    (hCB_eq : C_B = Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * Real.sqrt H * (B_Q + B_K) *
      (C_Q + C_K))
    (hCmlp_eq : C_mlp = (n : ℝ) * Real.sqrt H * frobNorm (stackX X) * B_V * opNorm W_O *
      ((2 : ℝ) ^ L) ^ 2)
    (hCV_nn : 0 ≤ C_V) (hCQ_nn : 0 ≤ C_Q) (hCK_nn : 0 ≤ C_K) (hCmlp_nn : 0 ≤ C_mlp)
    (hlip_ball : ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d)) R_ball,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d)) R_ball,
      ‖gradient (fun z ↦ mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z))
        (unpackK (unpackMLPQKV z)) (unpackV (unpackMLPQKV z)) W_O (unpackMLPLayers z)) z₂ -
        gradient (fun z ↦ mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z))
          (unpackK (unpackMLPQKV z)) (unpackV (unpackMLPQKV z)) W_O (unpackMLPLayers z)) z₁‖ ≤
        G_lip * ‖z₂ - z₁‖)
    (hR_eq : R_ball = Real.sqrt ((H : ℝ) * d * (B_Q ^ 2 + B_K ^ 2 + B_V ^ 2) + 4 * (L : ℝ)))
    (hd_V : (2 * C_V / μ) * frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0
      (W_O * mlpOutMat dims h0 hL (initMLP dims)) - stackY y) ≤ 1)
    (hd_Q : (2 * C_Q / μ) * frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0
      (W_O * mlpOutMat dims h0 hL (initMLP dims)) - stackY y) ≤ 1)
    (hd_K : (2 * C_K / μ) * frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0
      (W_O * mlpOutMat dims h0 hL (initMLP dims)) - stackY y) ≤ 1)
    (hd_B : (2 * C_B / μ) * frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0
      (W_O * mlpOutMat dims h0 hL (initMLP dims)) - stackY y) ≤ (1 / 2) * lam_B)
    (hd_M : (2 * C_mlp / μ) * frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0
      (W_O * mlpOutMat dims h0 hL (initMLP dims)) - stackY y) ≤ δ_mlp)
    (r : ℕ)
    (ih : ∀ s ≤ r,
      let M_s := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, initMLP dims) s
      (∀ h, opNorm (M_s.1 h) ≤ B_Q) ∧ (∀ h, opNorm (M_s.2.1 h) ≤ B_K) ∧
      opNorm (blockDiag M_s.2.2.1) ≤ B_V ∧
      (∀ l, frobNorm (M_s.2.2.2 l - initMLP dims l) ≤ δ_mlp) ∧
      (1 / 2) * lam_B ≤ minRowSingularValue
        (featureMatrix (softmaxAttentionKernels X M_s.1 M_s.2.1) X) ∧
      mlpLoss dims h0 hL X y M_s.1 M_s.2.1 M_s.2.2.1 W_O M_s.2.2.2 ≤
        (1 - η * μ) ^ s * mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O (initMLP dims)) :
    let M_n := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, initMLP dims) (r + 1)
    (∀ h, opNorm (M_n.1 h) ≤ B_Q) ∧ (∀ h, opNorm (M_n.2.1 h) ≤ B_K) ∧
    opNorm (blockDiag M_n.2.2.1) ≤ B_V ∧
    (∀ l, frobNorm (M_n.2.2.2 l - initMLP dims l) ≤ δ_mlp) ∧
    (1 / 2) * lam_B ≤ minRowSingularValue
      (featureMatrix (softmaxAttentionKernels X M_n.1 M_n.2.1) X) ∧
    mlpLoss dims h0 hL X y M_n.1 M_n.2.1 M_n.2.2.1 W_O M_n.2.2.2 ≤
      (1 - η * μ) ^ (r + 1) * mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O (initMLP dims) := by
  let M_traj := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, initMLP dims)
  let Q_tr := fun s ↦ (M_traj s).1; let K_tr := fun s ↦ (M_traj s).2.1
  let V_tr := fun s ↦ (M_traj s).2.2.1; let W_tr := fun s ↦ (M_traj s).2.2.2
  let P_tr := fun s ↦ mlpOutMat dims h0 hL (W_tr s)
  let res := fun s ↦
    frobNorm (softmaxMHBatch X (Q_tr s) (K_tr s) (V_tr s) (W_O * P_tr s) - stackY y)
  have hres_nn : ∀ s, 0 ≤ res s := fun _ ↦ frobNorm_nonneg _
  have hQ_step : ∀ s h, Q_tr (s + 1) h = Q_tr s h -
      η • softmaxGradWQ X y (Q_tr s) (K_tr s) (V_tr s) (W_O * P_tr s) h := fun s h ↦ by
    dsimp only [Q_tr, K_tr, V_tr, P_tr, W_tr, M_traj]
    rw [gdMLPTraj_succ, gdMLPStep_def]; dsimp only; rw [gdQKVStep_fst, mlpOutMat_def]
  have hK_step : ∀ s h, K_tr (s + 1) h = K_tr s h -
      η • softmaxGradWK X y (Q_tr s) (K_tr s) (V_tr s) (W_O * P_tr s) h := fun s h ↦ by
    dsimp only [Q_tr, K_tr, V_tr, P_tr, W_tr, M_traj]
    rw [gdMLPTraj_succ, gdMLPStep_def]; dsimp only; rw [gdQKVStep_snd_fst, mlpOutMat_def]
  have hV_step : ∀ s h, V_tr (s + 1) h = V_tr s h -
      η • gradWVBlock (softmaxAttentionKernels X (Q_tr s) (K_tr s)) X y (V_tr s)
        (W_O * P_tr s) h := fun s h ↦ by
    dsimp only [Q_tr, K_tr, V_tr, P_tr, W_tr, M_traj]
    rw [gdMLPTraj_succ, gdMLPStep_def]; dsimp only; rw [gdQKVStep_snd_snd, mlpOutMat_def]
  have hW_step : ∀ l s, W_tr (s + 1) l = W_tr s l -
      η • mlpGradLayer dims h0 hL X y (Q_tr s) (K_tr s) (V_tr s) W_O (W_tr s) l := fun l s ↦ by
    dsimp only [Q_tr, K_tr, V_tr, W_tr, M_traj]; rw [gdMLPTraj_succ, gdMLPStep_def]
  have hr0_eq : res 0 = frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0
      (W_O * mlpOutMat dims h0 hL (initMLP dims)) - stackY y) := by
    dsimp only [res, P_tr, Q_tr, K_tr, V_tr, W_tr, M_traj]; rw [gdMLPTraj_zero]
  have hP_b : ∀ s ≤ r,
      (∀ l, frobNorm (W_tr s l) ≤ 2) ∧ opNorm (W_O * P_tr s) ≤ 2 * opNorm W_O ∧
      (1 / 2) * minHeadOutputNorm W_O ≤ minHeadOutputNorm (W_O * P_tr s) := fun s hs ↦ by
    have hWs := (ih s hs).2.2.2.1
    rw [hδ_eq] at hWs
    exact mlpOutMat_bounds_of_drift dims h0 hL hdims W_O hWO hWs
  have hsum_res : η * (∑ s ∈ Finset.range (r + 1), res s) ≤ (2 / μ) * res 0 :=
    sum_res_geom_le hη hμ hημ (hres_nn 0) hres_nn fun s hs ↦ by
      have hloss := (ih s hs).2.2.2.2.2
      rw [mlpLoss_def, mlpLoss_def, ← mlpOutMat_def dims h0 hL (W_tr s),
        ← mlpOutMat_def dims h0 hL (initMLP dims), softmaxLoss_eq_half_frobNorm_sq,
        softmaxLoss_eq_half_frobNorm_sq] at hloss
      rw [hr0_eq]; dsimp only [res, P_tr]; exact hloss
  have hgradV : ∀ s < r + 1, headFrobNorm (gradWVBlock (softmaxAttentionKernels X (Q_tr s) (K_tr s))
      X y (V_tr s) (W_O * P_tr s)) ≤ C_V * res s := fun s hs ↦ by
    have hp_b := (hP_b s (Nat.lt_succ_iff.mp hs)).2.1
    rw [hCV_eq]
    exact (frobNorm_gradWVBlock_softmax_le X y _ _ _ (W_O * P_tr s)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_b
        (by have := frobNorm_nonneg (stackX X); positivity)) (hres_nn s))
  have hdV_le : headFrobNorm (fun h ↦ V_tr (r + 1) h - W_V0 h) ≤ (2 * C_V / μ) * res 0 := by
    have hV0_eq : V_tr 0 = W_V0 := rfl
    rw [← hV0_eq]
    exact headFrobNorm_drift_of_sum_le V_tr
      (fun s ↦ gradWVBlock (softmaxAttentionKernels X (Q_tr s) (K_tr s)) X y (V_tr s)
        (W_O * P_tr s)) hη.le hCV_nn hV_step hsum_res hgradV
  have hBV_next : opNorm (blockDiag (V_tr (r + 1))) ≤ B_V := by
    have hbd : frobNorm (blockDiag (V_tr (r + 1)) - blockDiag W_V0) =
        headFrobNorm (fun h ↦ V_tr (r + 1) h - W_V0 h) := by
      rw [← blockDiag_sub, ← headFrobNorm_blockDiag]
    have hV0_le : opNorm (blockDiag W_V0) ≤ B_V - 1 := by linarith
    exact (opNorm_le_add_sub_mat (blockDiag W_V0) (blockDiag (V_tr (r + 1)))).trans
      ((add_le_add hV0_le ((opNorm_le_frobNorm _).trans
        (hbd.trans_le (hdV_le.trans (hd_V.trans_eq' (congrArg _ hr0_eq)))))).trans_eq (by ring))
  have hdQ0 : (2 * C_Q / μ) * res 0 ≤ 1 := by rw [hr0_eq]; exact hd_Q
  have hdK0 : (2 * C_K / μ) * res 0 ≤ 1 := by rw [hr0_eq]; exact hd_K
  have hdB0 : (2 * C_B / μ) * res 0 ≤ (1 / 2) * lam_B := by rw [hr0_eq]; exact hd_B
  have hdM0 : (2 * C_mlp / μ) * res 0 ≤ δ_mlp := by rw [hr0_eq]; exact hd_M
  obtain ⟨hdQ_le, hBQ_next⟩ := headFrobNorm_QK_drift_and_opNorm_le Q_tr
    (fun s ↦ softmaxGradWQ X y (Q_tr s) (K_tr s) (V_tr s) (W_O * P_tr s)) hη.le hCQ_nn rfl
    hQ_step hsum_res (fun s hs ↦ by
      obtain ⟨_, hKs, hVs, _, _, _⟩ := ih s (Nat.lt_succ_iff.mp hs)
      have hp_b := (hP_b s (Nat.lt_succ_iff.mp hs)).2.1
      rw [hCQ_eq]
      exact (frobNorm_softmaxGradWQ_le_of_pos hd X y _ _ _ (W_O * P_tr s)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left hp_b (Real.sqrt_nonneg _))
          (sqrt_sum_opNorm_sq_le _ hBK hKs) (Real.sqrt_nonneg _)
          (by have := opNorm_nonneg W_O; positivity)) hVs (opNorm_nonneg _)
          (by have := opNorm_nonneg W_O; positivity)) (hres_nn s)))
    hdQ0
  obtain ⟨hdK_le, hBK_next⟩ := headFrobNorm_QK_drift_and_opNorm_le K_tr
    (fun s ↦ softmaxGradWK X y (Q_tr s) (K_tr s) (V_tr s) (W_O * P_tr s)) hη.le hCK_nn rfl
    hK_step hsum_res (fun s hs ↦ by
      obtain ⟨hQs, _, hVs, _, _, _⟩ := ih s (Nat.lt_succ_iff.mp hs)
      have hp_b := (hP_b s (Nat.lt_succ_iff.mp hs)).2.1
      rw [hCK_eq]
      exact (frobNorm_softmaxGradWK_le_of_pos hd X y _ _ _ (W_O * P_tr s)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left hp_b (Real.sqrt_nonneg _))
          (sqrt_sum_opNorm_sq_le _ hBQ hQs) (Real.sqrt_nonneg _)
          (by have := opNorm_nonneg W_O; positivity)) hVs (opNorm_nonneg _)
          (by have := opNorm_nonneg W_O; positivity)) (hres_nn s)))
    hdK0
  have hBQ_next' : ∀ h, opNorm (Q_tr (r + 1) h) ≤ B_Q := fun h ↦ by
    simpa only [Q_tr, M_traj, gdMLPTraj_zero, ← hBQ0] using hBQ_next h
  have hBK_next' : ∀ h, opNorm (K_tr (r + 1) h) ≤ B_K := fun h ↦ by
    simpa only [K_tr, M_traj, gdMLPTraj_zero, ← hBK0] using hBK_next h
  have hW_next : ∀ l, frobNorm (W_tr (r + 1) l - initMLP dims l) ≤ δ_mlp := fun l ↦
    (frobNorm_traj_drift_of_sum_le (fun s ↦ W_tr s l)
      (fun s ↦ mlpGradLayer dims h0 hL X y (Q_tr s) (K_tr s) (V_tr s) W_O (W_tr s) l)
      hη.le hCmlp_nn (hW_step l) hsum_res fun s hs ↦ by
        obtain ⟨_, _, hVs, _, _, _⟩ := ih s (Nat.lt_succ_iff.mp hs)
        exact (frobNorm_mlpGradLayer_le dims h0 hL X y _ _ _ W_O hVs
          (hP_b s (Nat.lt_succ_iff.mp hs)).1 l).trans_eq
          (by rw [hCmlp_eq])).trans hdM0
  have hP_next := mlpOutMat_bounds_of_drift dims h0 hL hdims W_O hWO
    (hδ_eq ▸ hW_next : ∀ l, frobNorm (W_tr (r + 1) l - initMLP dims l) ≤
      1 / (2 * ((L : ℝ) + 1) * (2 : ℝ) ^ L))
  have hB_next : (1 / 2) * lam_B ≤ minRowSingularValue
      (featureMatrix (softmaxAttentionKernels X (Q_tr (r + 1)) (K_tr (r + 1))) X) :=
    minRowSingularValue_next_ge hd X W_Q0 W_K0 (Q_tr (r + 1)) (K_tr (r + 1)) hBQ hBK
      (fun h ↦ (opNorm_le_opNorm_blockDiag W_Q0 h).trans
        (by rw [hBQ0]; exact le_add_of_nonneg_right zero_le_one))
      hBK_next' hdQ_le hdK_le hdB0 hCB_eq hlamB
  have hloss_next : mlpLoss dims h0 hL X y (Q_tr (r + 1)) (K_tr (r + 1)) (V_tr (r + 1))
      W_O (W_tr (r + 1)) ≤
      (1 - η * μ) ^ (r + 1) * mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O (initMLP dims) := by
    obtain ⟨hQr, hKr, hVr, _, hBr, hloss_r⟩ := ih r le_rfl
    have hzr : packMLP (Q_tr r) (K_tr r) (V_tr r) (W_tr r) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d)) R_ball := by
      rw [hR_eq]; exact packMLP_mem_closedBall hBQ hBK hBV _ _ _ _ hQr hKr hVr (hP_b r le_rfl).1
    have hzn : packMLP (Q_tr (r + 1)) (K_tr (r + 1)) (V_tr (r + 1)) (W_tr (r + 1)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (IdxMLP dims H D d)) R_ball := by
      rw [hR_eq]
      exact packMLP_mem_closedBall hBQ hBK hBV _ _ _ _ hBQ_next' hBK_next' hBV_next hP_next.1
    have hstep1 : mlpLoss dims h0 hL X y (Q_tr (r + 1)) (K_tr (r + 1)) (V_tr (r + 1))
        W_O (W_tr (r + 1)) ≤
        (1 - η * μ) * mlpLoss dims h0 hL X y (Q_tr r) (K_tr r) (V_tr r) W_O (W_tr r) :=
      mlp_step_loss_le dims h0 hL X y W_O hG_pos hη hηG hlip_ball hzr hzn hWO.le hlam.le hμ_eq
        (hP_b r le_rfl).2.2 hBr (hQ_step r) (hK_step r) (hV_step r) (fun l ↦ hW_step l r)
    rw [pow_succ', mul_assoc]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hloss_r (by linarith only [hημ]))
  exact ⟨hBQ_next', hBK_next', hBV_next, hW_next, hB_next, hloss_next⟩

/-- Global linear convergence of joint gradient descent `gdMLPTraj` for Softmax Transformers with
a downstream `L`-layer linear MLP (`dims 0 = 1`, `dims (Fin.last L) = 1`, and
`∀ l : Fin L, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc`) when `0 < minRowSingularValue B_0`
and `0 < minHeadOutputNorm W_O`. -/
theorem exists_gdMLPTraj_linear_convergence {N n H D d L : ℕ}
    (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (hdims : ∀ l : Fin L, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < minHeadOutputNorm W_O) :
    ∃ (W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
      (W_mlp0 : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
      (η c : ℝ),
      0 < η ∧ 0 ≤ c ∧ c < 1 ∧
      (stackY y ≠ 0 → 0 < mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O W_mlp0) ∧
      ∀ t : ℕ,
        let M_t := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, W_mlp0) t
        mlpLoss dims h0 hL X y M_t.1 M_t.2.1 M_t.2.2.1 W_O M_t.2.2.2 ≤
          c ^ t * mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O W_mlp0 := by
  have hd : 1 ≤ d := one_le_d_of_minHeadOutputNorm_pos hWO
  obtain ⟨V_star, hV_star⟩ := exists_surj_V_star X y W_Q0 W_K0 W_O hlamB hWO
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  let lam_B := minRowSingularValue B_0; let ω_O := minHeadOutputNorm W_O
  let μ := (1 / 16) * ω_O ^ 2 * lam_B ^ 2
  have hμ : 0 < μ := by have : 0 < ω_O := hWO; have : 0 < lam_B := hlamB; dsimp only [μ]; positivity
  let B_Q := opNorm (blockDiag W_Q0) + 1; let B_K := opNorm (blockDiag W_K0) + 1
  let B_V := opNorm (blockDiag V_star) + 1
  have hBQ : 0 ≤ B_Q := add_nonneg (opNorm_nonneg _) zero_le_one
  have hBK : 0 ≤ B_K := add_nonneg (opNorm_nonneg _) zero_le_one
  have hBV : 0 ≤ B_V := add_nonneg (opNorm_nonneg _) zero_le_one
  let δ_mlp : ℝ := 1 / (2 * ((L : ℝ) + 1) * (2 : ℝ) ^ L)
  have hδ_pos : 0 < δ_mlp := by dsimp only [δ_mlp]; positivity
  let E := EuclideanSpace ℝ (IdxMLP dims H D d)
  let F : E → ℝ := fun z ↦ mlpLoss dims h0 hL X y (unpackQ (unpackMLPQKV z))
    (unpackK (unpackMLPQKV z)) (unpackV (unpackMLPQKV z)) W_O (unpackMLPLayers z)
  let R_ball := Real.sqrt ((H : ℝ) * d * (B_Q ^ 2 + B_K ^ 2 + B_V ^ 2) + 4 * (L : ℝ))
  have hcd_F : ContDiff ℝ 2 F := contDiff_mlpLoss dims h0 hL X y W_O
  have hcd_grad : ContDiff ℝ 1 (gradient F) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hcd_F.fderiv_right (by norm_num))
  obtain ⟨G₀, hG₀⟩ := (isCompact_closedBall (0 : E) R_ball).exists_bound_of_continuousOn
    (hcd_grad.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn
  let G_lip := max 1 G₀
  have hG_pos : 0 < G_lip := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlip_ball : ∀ z₁ ∈ Metric.closedBall (0 : E) R_ball,
      ∀ z₂ ∈ Metric.closedBall (0 : E) R_ball,
      ‖gradient F z₂ - gradient F z₁‖ ≤ G_lip * ‖z₂ - z₁‖ := fun z₁ hz₁ z₂ hz₂ ↦
    (convex_closedBall (0 : E) R_ball).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hcd_grad.contDiffAt.differentiableAt one_ne_zero)
      (fun z hz ↦ (hG₀ z hz).trans (le_max_right _ _)) hz₁ hz₂
  let η : ℝ := min (1 / (2 * G_lip)) (1 / (2 * μ))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηG : η ≤ 1 / (2 * G_lip) := min_le_left _ _
  have hημ : η * μ < 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le).trans_lt
      (by field_simp [hμ.ne']; norm_num)
  let X6 := Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6)
  let C_V := (n : ℝ) * Real.sqrt H * frobNorm (stackX X) * (2 * opNorm W_O)
  let C_Q := X6 * (2 * opNorm W_O) * (Real.sqrt H * B_K) * B_V
  let C_K := X6 * (2 * opNorm W_O) * (Real.sqrt H * B_Q) * B_V
  let C_B := X6 * Real.sqrt H * (B_Q + B_K) * (C_Q + C_K)
  let C_mlp := (n : ℝ) * Real.sqrt H * frobNorm (stackX X) * B_V * opNorm W_O * ((2 : ℝ) ^ L) ^ 2
  have hCV_nn : 0 ≤ C_V := by
    have := frobNorm_nonneg (stackX X); have := opNorm_nonneg W_O; dsimp only [C_V]; positivity
  have hCQ_nn : 0 ≤ C_Q := by have := opNorm_nonneg W_O; dsimp only [C_Q, X6]; positivity
  have hCK_nn : 0 ≤ C_K := by have := opNorm_nonneg W_O; dsimp only [C_K, X6]; positivity
  have hCmlp_nn : 0 ≤ C_mlp := by
    have := frobNorm_nonneg (stackX X); have := opNorm_nonneg W_O; dsimp only [C_mlp]; positivity
  have hCB_nn : 0 ≤ C_B := by dsimp only [C_B, X6]; positivity
  let A_all := C_V + C_Q + C_K + C_B + C_mlp
  have hD_pos : 0 < 4 * (1 + A_all) := by dsimp only [A_all]; linarith
  let req := μ * min 1 (min lam_B δ_mlp) / (4 * (1 + A_all))
  have hreq_pos : 0 < req := div_pos (mul_pos hμ (lt_min zero_lt_one (lt_min hlamB hδ_pos))) hD_pos
  let θ : ℝ := min (1 / 2) (req / (frobNorm (stackY y) + 1))
  have hθ_pos : 0 < θ := lt_min (by norm_num)
    (div_pos hreq_pos (by have := frobNorm_nonneg (stackY y); positivity))
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  let W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ := fun h ↦ (1 - θ) • V_star h
  let W_mlp0 := initMLP dims
  have hres0_vec : softmaxMHBatch X W_Q0 W_K0 W_V0 (W_O * mlpOutMat dims h0 hL W_mlp0) - stackY y =
      (-θ) • stackY y := by
    rw [mlpOutMat_initMLP dims h0 hL hdims, Matrix.mul_one, softmaxMHBatch_def,
      mhBatch_eq_featureMatrix_mul_blockDiag_mul, blockDiag_smul, Matrix.mul_smul, Matrix.smul_mul,
      show B_0 * blockDiag V_star * W_O = stackY y by
        rwa [softmaxMHBatch_def, mhBatch_eq_featureMatrix_mul_blockDiag_mul] at hV_star]
    ext ik c; simp [sub_mul]
  refine ⟨W_V0, W_mlp0, η, 1 - η * μ, hη, by linarith, by nlinarith, ?_, ?_⟩
  · intro hy_ne
    have hy_pos : 0 < frobNorm (stackY y) := by
      refine lt_of_le_of_ne (frobNorm_nonneg _) fun h0_eq ↦ hy_ne ?_
      have hsq : ∑ ik : Fin N × Fin n, ∑ c : Fin 1, stackY y ik c ^ 2 = 0 := by
        rw [← frobNorm_sq, h0_eq.symm]; norm_num
      ext ik c; rw [Subsingleton.elim c 0]
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
          hsq ik (Finset.mem_univ ik)) 0 (Finset.mem_univ 0))
    rw [mlpLoss_def, ← mlpOutMat_def dims h0 hL W_mlp0, softmaxLoss_eq_half_frobNorm_sq,
      hres0_vec, frobNorm_smul, abs_neg, abs_of_pos hθ_pos]; positivity
  · let M_traj := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, W_mlp0)
    let res0 := frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V0
      (W_O * mlpOutMat dims h0 hL W_mlp0) - stackY y)
    have hres0_nn : 0 ≤ res0 := frobNorm_nonneg _
    have hres0_eq : res0 = θ * frobNorm (stackY y) := by
      dsimp only [res0]; rw [hres0_vec, frobNorm_smul, abs_neg, abs_of_pos hθ_pos]
    have hres0_req : res0 * (4 * (1 + A_all)) ≤ μ * min 1 (min lam_B δ_mlp) := by
      have hy1_pos : 0 < frobNorm (stackY y) + 1 := by
        have := frobNorm_nonneg (stackY y); positivity
      have hθ_req : θ * (frobNorm (stackY y) + 1) ≤ req :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hy1_pos.le).trans_eq
          (div_mul_cancel₀ req hy1_pos.ne')
      exact (le_div_iff₀ hD_pos).mp
        (by rw [hres0_eq]; nlinarith [hθ_pos, frobNorm_nonneg (stackY y)])
    have hinit1 := hres0_req.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le)
    have hinitB := hres0_req.trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hμ.le)
    have hinitM := hres0_req.trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hμ.le)
    have hCVA : C_V ≤ A_all := by dsimp only [A_all]; linarith
    have hCQA : C_Q ≤ A_all := by dsimp only [A_all]; linarith
    have hCKA : C_K ≤ A_all := by dsimp only [A_all]; linarith
    have hCBA : C_B ≤ A_all := by dsimp only [A_all]; linarith
    have hCMA : C_mlp ≤ A_all := by dsimp only [A_all]; linarith
    have hd_V : (2 * C_V / μ) * res0 ≤ 1 :=
      (div_mul_le_of_four_bound hμ hres0_nn hCVA hinit1).trans (by norm_num)
    have hd_Q : (2 * C_Q / μ) * res0 ≤ 1 :=
      (div_mul_le_of_four_bound hμ hres0_nn hCQA hinit1).trans (by norm_num)
    have hd_K : (2 * C_K / μ) * res0 ≤ 1 :=
      (div_mul_le_of_four_bound hμ hres0_nn hCKA hinit1).trans (by norm_num)
    have hd_B : (2 * C_B / μ) * res0 ≤ (1 / 2) * lam_B :=
      div_mul_le_of_four_bound hμ hres0_nn hCBA hinitB
    have hd_M : (2 * C_mlp / μ) * res0 ≤ δ_mlp :=
      (div_mul_le_of_four_bound hμ hres0_nn hCMA hinitM).trans (by linarith)
    have hV0_op : opNorm (blockDiag W_V0) + 1 ≤ B_V := by
      rw [blockDiag_smul, opNorm_smul, abs_of_nonneg (by linarith)]
      linarith [mul_le_of_le_one_left (opNorm_nonneg (blockDiag V_star)) (by linarith : 1 - θ ≤ 1)]
    suffices h_ind : ∀ t : ℕ, ∀ s ≤ t,
        (∀ h, opNorm ((M_traj s).1 h) ≤ B_Q) ∧ (∀ h, opNorm ((M_traj s).2.1 h) ≤ B_K) ∧
        opNorm (blockDiag (M_traj s).2.2.1) ≤ B_V ∧
        (∀ l, frobNorm ((M_traj s).2.2.2 l - W_mlp0 l) ≤ δ_mlp) ∧
        (1 / 2) * lam_B ≤ minRowSingularValue
          (featureMatrix (softmaxAttentionKernels X (M_traj s).1 (M_traj s).2.1) X) ∧
        mlpLoss dims h0 hL X y (M_traj s).1 (M_traj s).2.1 (M_traj s).2.2.1 W_O (M_traj s).2.2.2 ≤
          (1 - η * μ) ^ s * mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O W_mlp0 from
      fun t ↦ (h_ind t t le_rfl).2.2.2.2.2
    intro t; induction t with
    | zero =>
        intro s hs; obtain rfl := Nat.le_zero.mp hs
        refine ⟨fun h ↦ (opNorm_le_opNorm_blockDiag W_Q0 h).trans
            (le_add_of_nonneg_right zero_le_one),
          fun h ↦ (opNorm_le_opNorm_blockDiag W_K0 h).trans
            (le_add_of_nonneg_right zero_le_one),
          by rw [show (M_traj 0).2.2.1 = W_V0 from rfl]; linarith,
          fun l ↦ by simp [M_traj, hδ_pos.le],
          by dsimp only [M_traj, lam_B, B_0]; rw [gdMLPTraj_zero]; linarith,
          by dsimp only [M_traj]; rw [gdMLPTraj_zero, pow_zero, one_mul]⟩
    | succ r ih =>
        have hsucc := mlp_traj_ind_step hd dims h0 hL hdims X y W_Q0 W_K0 W_V0 W_O hWO
          rfl rfl hlamB hμ hBQ hBK hBV rfl rfl hV0_op rfl hG_pos hη hηG hημ rfl rfl rfl rfl rfl
          hCV_nn hCQ_nn hCK_nn hCmlp_nn hlip_ball rfl hd_V hd_Q hd_K hd_B hd_M r ih
        intro s hs; rcases Nat.of_le_succ hs with hsr | rfl
        · exact ih s hsr
        · exact hsucc

/-- Single-head (`H = 1`) specialization of `exists_gdMLPTraj_linear_convergence` under
`0 < opNorm W_O`. -/
theorem exists_gdMLPTraj_linear_convergence_of_one {N n D d L : ℕ}
    (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
    (hdims : ∀ l : Fin L, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 : Fin 1 → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin 1 × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < opNorm W_O) :
    ∃ (W_V0 : Fin 1 → Matrix (Fin D) (Fin d) ℝ)
      (W_mlp0 : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
      (η c : ℝ),
      0 < η ∧ 0 ≤ c ∧ c < 1 ∧
      (stackY y ≠ 0 → 0 < mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O W_mlp0) ∧
      ∀ t : ℕ,
        let M_t := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, W_mlp0) t
        mlpLoss dims h0 hL X y M_t.1 M_t.2.1 M_t.2.2.1 W_O M_t.2.2.2 ≤
          c ^ t * mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O W_mlp0 :=
  exists_gdMLPTraj_linear_convergence dims h0 hL hdims X y W_Q0 W_K0 W_O hlamB
    (by rwa [minHeadOutputNorm_eq_of_one])

/-- Intended-domain joint non-vacuity witness for `exists_gdMLPTraj_linear_convergence` with a
3-layer linear MLP (`L = 3`, `dims = ![1, 3, 2, 1]`, satisfying `n_1 = 3 > n_0 = 1` and
`n_1 ≥ n_2 ≥ n_3 = 1`), `H = 2` heads, nonzero target `stackY y ≠ 0`, strictly positive initial
loss `0 < mlpLoss`, and linear convergence to `0` along `gdMLPTraj`. -/
theorem exists_gdMLPTraj_linear_convergence_nonvacuous :
    let dims : Fin 4 → ℕ := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 1
    ∃ (h0 : dims 0 = 1) (hL : dims (Fin.last 3) = 1)
      (X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_Q0 W_K0 W_V0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ)
      (W_mlp0 : ∀ l : Fin 3, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
      (η c : ℝ),
      0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X) ∧
      0 < minHeadOutputNorm W_O ∧
      stackY y ≠ 0 ∧
      0 < η ∧ 0 ≤ c ∧ c < 1 ∧
      0 < mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O W_mlp0 ∧
      ∀ t : ℕ,
        let M_t := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, W_mlp0) t
        mlpLoss dims h0 hL X y M_t.1 M_t.2.1 M_t.2.2.1 W_O M_t.2.2.2 ≤
          c ^ t * mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O W_mlp0 := by
  let dims : Fin 4 → ℕ := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 1
  have h0 : dims 0 = 1 := rfl
  have hL : dims (Fin.last 3) = 1 := rfl
  have hdims : ∀ l : Fin 3, 1 ≤ (l : ℕ) → dims l.succ ≤ dims l.castSucc := fun l hl ↦ by
    fin_cases l
    · exact absurd hl (by decide)
    · decide
    · decide
  obtain ⟨X, _, W_Q0, W_K0, _, W_O, hlamB, hWO, _⟩ := softmaxLoss_gdQKVTraj_le_nonvacuous
  let y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  have hy : stackY y ≠ 0 := by
    intro hzero
    have h00 : stackY y (0, 0) 0 = 0 := congrArg (fun M ↦ M (0, 0) 0) hzero
    simp [y, stackY_apply] at h00
  obtain ⟨W_V0, W_mlp0, η, c, hη, hc0, hc1, hpos, hconv⟩ :=
    exists_gdMLPTraj_linear_convergence dims h0 hL hdims X y W_Q0 W_K0 W_O hlamB hWO
  exact ⟨h0, hL, X, y, W_Q0, W_K0, W_V0, W_O, W_mlp0, η, c, hlamB, hWO, hy, hη, hc0, hc1,
    hpos hy, hconv⟩

private lemma mlp_ce_minRowSingularValue_pos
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

/-- Multi-head (`H = 2`) counterexample showing that the positivity hypothesis
`0 < minHeadOutputNorm W_O` cannot be weakened to `0 < opNorm W_O` in Corollary 1
(`exists_gdMLPTraj_linear_convergence`): when `W_O = (1, 0)ᵀ`, we have `0 < minRowSingularValue B_0`
and `0 < opNorm W_O` (with `headOutput W_O 1 = 0`), yet for every MLP depth `L` and width profile
`dims` with `dims 0 = 1` and `dims (Fin.last L) = 1`, and for every initialization
`(W_V0, W_mlp0)`, stepsize `η`, and contraction factor `c < 1`, `mlpLoss` stays bounded below by
`1 / 2` along `gdMLPTraj` and fails to converge linearly to `0`. -/
theorem thm_mlp_multihead_counterexample :
    ∃ (X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_Q0 W_K0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
      0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X) ∧
      0 < opNorm W_O ∧
      headOutput W_O 1 = 0 ∧
      (∀ (L : ℕ) (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
        (W_V0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
        (W_mlp0 : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
        (η : ℝ) (t : ℕ),
        let M_t := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, W_mlp0) t
        1 / 2 ≤ mlpLoss dims h0 hL X y M_t.1 M_t.2.1 M_t.2.2.1 W_O M_t.2.2.2) ∧
      ¬ ∃ (L : ℕ) (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
        (W_V0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
        (W_mlp0 : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ)
        (η c : ℝ),
        0 < η ∧ 0 ≤ c ∧ c < 1 ∧
        ∀ t : ℕ,
          let M_t := gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_K0, W_V0, W_mlp0) t
          mlpLoss dims h0 hL X y M_t.1 M_t.2.1 M_t.2.2.1 W_O M_t.2.2.2 ≤
            c ^ t * mlpLoss dims h0 hL X y W_Q0 W_K0 W_V0 W_O W_mlp0 := by
  let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun k r ↦ if k = 0 ∧ r = 0 then 1 else 0
  let y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun k _ ↦ if k = 0 then 1 else -1
  let W_Q0 : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun h ↦
    Matrix.of fun r _ ↦ if h = 0 then (if r = 1 then 1 else 0) else (if r = 0 then 1 else 0)
  let W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ :=
    Matrix.of fun (h, _) _ ↦ if h = 0 then 1 else 0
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
  have hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_Q0) X) := by
    refine mlp_ce_minRowSingularValue_pos _ fun u hu ↦ ?_
    have eq0 := congrFun hu (0, 0); have eq1 := congrFun hu (1, 0)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, featureMatrix_apply,
      softmaxAttentionKernels_apply, Matrix.mul_apply, Fin.isValue, hS0, hS1_00, hS1_10]
      at eq0 eq1
    simp only [X, Matrix.of_apply, Fin.isValue, true_and, ↓reduceIte, one_ne_zero, false_and,
      mul_one, mul_zero, add_zero] at eq0 eq1
    have hp : 1 / 2 < Real.exp 1 / (Real.exp 1 + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])]
      linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    have hu0 : u (0, 0) = 0 := by nlinarith
    have hu1 : u (0, 1) = 0 := by nlinarith
    ext ⟨i, k⟩; fin_cases i; fin_cases k <;> assumption
  have hWO_op : 0 < opNorm W_O := by
    have h1 := abs_apply_le_opNorm W_O (0, 0) 0
    simp only [W_O, Matrix.of_apply, ↓reduceIte, abs_one] at h1
    linarith
  have hWO_1 : headOutput W_O 1 = 0 := by
    ext s c; fin_cases s; fin_cases c; simp [headOutput_apply, W_O]
  have hloss_ge : ∀ (L : ℕ) (dims : Fin (L + 1) → ℕ) (h0 : dims 0 = 1) (hL : dims (Fin.last L) = 1)
      (Q K V : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (W_mlp : ∀ l : Fin L, Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ),
      1 / 2 ≤ mlpLoss dims h0 hL X y Q K V W_O W_mlp := by
    intro L dims h0 hL Q K V W_mlp
    rw [mlpLoss_def, softmaxLoss_def, Fin.sum_univ_one, frobNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Matrix.sub_apply]
    let P := (mlpProdRange dims W_mlp 0 L (Nat.zero_le L) le_rfl).submatrix
      (finCongr h0.symm) (finCongr hL.symm)
    have hWP1 : headOutput (W_O * P) 1 = 0 := by
      ext s c; fin_cases s; fin_cases c
      simp [headOutput_apply, Matrix.mul_apply, W_O]
    let s0 := softmaxKernel (X 0) (Q 0) (K 0) 0 0
    let s1 := softmaxKernel (X 0) (Q 0) (K 0) 1 0
    let cval := V 0 0 0 * (W_O * P) (0, 0) 0
    have hm0 : softmaxMH (X 0) Q K V (W_O * P) 0 0 = s0 * cval := by
      rw [softmaxMH_def, mhSample_eq_sum_heads, Matrix.sum_apply, Fin.sum_univ_two, hWP1,
        Matrix.mul_zero, Matrix.zero_apply, add_zero]
      simp [Matrix.mul_apply, X, headOutput_apply, s0, cval]; ring
    have hm1 : softmaxMH (X 0) Q K V (W_O * P) 1 0 = s1 * cval := by
      rw [softmaxMH_def, mhSample_eq_sum_heads, Matrix.sum_apply, Fin.sum_univ_two, hWP1,
        Matrix.mul_zero, Matrix.zero_apply, add_zero]
      simp [Matrix.mul_apply, X, headOutput_apply, s1, cval]; ring
    have hs0 : 0 < s0 := softmaxKernel_pos (by decide) (X 0) (Q 0) (K 0) 0 0
    have hs1 : 0 < s1 := softmaxKernel_pos (by decide) (X 0) (Q 0) (K 0) 1 0
    have hy0 : y 0 0 0 = 1 := by simp [y]
    have hy1 : y 0 1 0 = -1 := by simp [y]
    change 1 / 2 ≤ 1 / 2 *
      ((softmaxMH (X 0) Q K V (W_O * P) 0 0 - y 0 0 0) ^ 2 +
       (softmaxMH (X 0) Q K V (W_O * P) 1 0 - y 0 1 0) ^ 2)
    rw [hm0, hm1, hy0, hy1]
    rcases le_or_gt 0 cval with hc | hc
    · have h1 : 1 ≤ (s1 * cval - (-1)) ^ 2 := by nlinarith [mul_nonneg hs1.le hc]
      nlinarith [sq_nonneg (s0 * cval - 1)]
    · have h0' : 1 ≤ (s0 * cval - 1) ^ 2 := by nlinarith [mul_neg_of_pos_of_neg hs0 hc]
      nlinarith [sq_nonneg (s1 * cval - (-1))]
  refine ⟨X, y, W_Q0, W_Q0, W_O, hlamB, hWO_op, hWO_1, ?_, ?_⟩
  · intro L dims h0 hL W_V0 W_mlp0 η t
    exact hloss_ge L dims h0 hL _ _ _ _
  · rintro ⟨L, dims, h0, hL, W_V0, W_mlp0, η, c, _, hc0, hc1, hconv⟩
    let L0 := mlpLoss dims h0 hL X y W_Q0 W_Q0 W_V0 W_O W_mlp0
    have hL0 : 1 / 2 ≤ L0 := hloss_ge L dims h0 hL W_Q0 W_Q0 W_V0 W_mlp0
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 2) / L0 by positivity) hc1
    have hct : c ^ t * L0 < 1 / 2 := (lt_div_iff₀ (by linarith)).mp ht
    have hlow := hloss_ge L dims h0 hL
      (gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_Q0, W_V0, W_mlp0) t).1
      (gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_Q0, W_V0, W_mlp0) t).2.1
      (gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_Q0, W_V0, W_mlp0) t).2.2.1
      (gdMLPTraj dims h0 hL X y W_O η (W_Q0, W_Q0, W_V0, W_mlp0) t).2.2.2
    linarith [hconv t]

end LinearMLPConvergence

end Papers.arxiv_2411_07538
