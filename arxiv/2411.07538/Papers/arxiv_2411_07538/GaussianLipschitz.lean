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

import Papers.arxiv_2411_07538.GaussianLemmas

/-!
# Local Lipschitz Smoothness for Gaussian Attention Transformers

This module establishes bounded-ball Lipschitz continuity for the Gaussian multi-head attention
model (`gaussianMHBatch`), query gradient (`gaussianGradWQ`), and `W^Q`-objective gradient
(`lipschitz_gaussianLoss_grad_WQ`), split from `GaussianLemmas` for modular compilation.

## Main declarations

- `frobNorm_gaussianMHBatch_sub_WQ_le`: bounded-ball `W^Q`-Lipschitz estimate for
  `gaussianMHBatch`.
- `frobNorm_gaussianMHBatch_sub_le`: joint bounded-ball `(W^Q, W^K, W^V)`-Lipschitz estimate for
  `gaussianMHBatch`.
- `exists_lipschitz_gaussianGradWQ`: Lipschitz continuity of `gaussianGradWQ` on `opNorm` balls.
- `lipschitz_gaussianLoss_grad_WQ`: local Lipschitz continuity of `gradient (gaussianLoss ...)`
  in `W^Q` on bounded `opNorm` balls.

## Source correspondence

- Appendix 1.4 (`\label{lemma:gaussiangap}`): model and query-gradient Lipschitz bounds on
  bounded operator-norm balls.
-/

@[expose] public section

noncomputable section

open scoped Matrix Gradient

namespace Papers.arxiv_2411_07538

section Helpers

private lemma frobNorm_sum_le {ι p q : Type*} [Fintype p] [Fintype q]
    (s : Finset ι) (f : ι → Matrix p q ℝ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma frobNorm_batch_sq {N n : ℕ} (A : Matrix (Fin N × Fin n) (Fin 1) ℝ)
    (f : Fin N → Matrix (Fin n) (Fin 1) ℝ) (hf : ∀ i k c, A (i, k) c = f i k c) :
    frobNorm A ^ 2 = ∑ i : Fin N, frobNorm (f i) ^ 2 := by
  rw [frobNorm_sq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [frobNorm_sq]; simp [hf]

private lemma frobNorm_batch_le_of_sample {N n : ℕ} (A : Matrix (Fin N × Fin n) (Fin 1) ℝ)
    (f : Fin N → Matrix (Fin n) (Fin 1) ℝ) (hf : ∀ i k c, A (i, k) c = f i k c)
    (c : Fin N → ℝ) {R : ℝ} (hR : 0 ≤ R) (hsample : ∀ i, frobNorm (f i) ≤ c i * R) :
    frobNorm A ≤ Real.sqrt (∑ i : Fin N, c i ^ 2) * R := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp ?_
  rw [frobNorm_batch_sq A f hf, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    have h1 := pow_le_pow_left₀ (frobNorm_nonneg _) (hsample i) 2; rwa [mul_pow] at h1

private lemma sum_frobNorm_le_sqrt_H_mul_headFrobNorm {H D d : ℕ}
    (A : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    ∑ h : Fin H, frobNorm (A h) ≤ Real.sqrt H * headFrobNorm A := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (headFrobNorm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg H), headFrobNorm_sq]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin H ↦ (1 : ℝ))
    (fun h ↦ frobNorm (A h))

private lemma sqrt_div_le_sqrt (a b : ℕ) : Real.sqrt ((a : ℝ) / (b : ℝ)) ≤ Real.sqrt a := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · exact Real.sqrt_le_sqrt (div_le_self (Nat.cast_nonneg a) (Nat.one_le_cast.mpr hb))

private lemma frobNorm_head_block_mul_le {n H D d : ℕ}
    (S_h : Matrix (Fin n) (Fin n) ℝ) (X_i : Matrix (Fin n) (Fin D) ℝ)
    (V_h : Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    frobNorm ((S_h * X_i * V_h) * headOutput W_O h) ≤
      frobNorm S_h * frobNorm X_i * opNorm V_h * opNorm W_O :=
  (frobNorm_mul_opNorm_le _ _).trans (mul_le_mul ((frobNorm_mul_opNorm_le _ _).trans
    (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (opNorm_nonneg _)))
    (opNorm_headOutput_le W_O h) (opNorm_nonneg _)
    (mul_nonneg (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) (opNorm_nonneg _)))

private lemma frobNorm_err_mul_headOutput_mul_XV_le {n H D d : ℕ}
    (E_i : Matrix (Fin n) (Fin 1) ℝ) (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (h : Fin H) :
    frobNorm (E_i * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ) ≤
      frobNorm E_i * opNorm W_O * (frobNorm X_i * opNorm (blockDiag W_V)) := by
  have h1 := (frobNorm_mul_opNorm_le (E_i * (headOutput W_O h)ᵀ) (X_i * W_V h)ᵀ).trans
    (mul_le_mul_of_nonneg_right (frobNorm_mul_opNorm_le E_i (headOutput W_O h)ᵀ) (opNorm_nonneg _))
  rw [opNorm_transpose, opNorm_transpose] at h1
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (opNorm_headOutput_le W_O h)
    (frobNorm_nonneg _)) ((opNorm_mul_le _ _).trans (mul_le_mul (opNorm_le_frobNorm X_i)
    (opNorm_le_opNorm_blockDiag W_V h) (opNorm_nonneg _) (frobNorm_nonneg _)))
    (opNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _)))

private lemma transpose_gaussianScore {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) :
    (gaussianScore X_i W_Q W_K)ᵀ = gaussianScore X_i W_K W_Q := by
  ext k j; rw [Matrix.transpose_apply, gaussianScore_apply, gaussianScore_apply]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Helpers

/-! ### Bounded-Ball Lipschitz Smoothness for Gaussian Attention -/

section Lemma8

private lemma frobNorm_gaussianScore_sub_WQ_allD {n D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_Q2 W_Kh : Matrix (Fin D) (Fin d) ℝ)
    {B_Q : ℝ} (hB : 0 ≤ B_Q) (hQ1 : opNorm W_Q1 ≤ B_Q) (hQ2 : opNorm W_Q2 ≤ B_Q) :
    frobNorm (gaussianScore X_i W_Q1 W_Kh - gaussianScore X_i W_Q2 W_Kh) ≤
      Real.sqrt (2 * n) * frobNorm X_i ^ 2 *
        Real.sqrt (B_Q ^ 2 + opNorm W_Kh ^ 2) * frobNorm (W_Q1 - W_Q2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : W_Q1 = W_Q2 := by ext _ s; exact Fin.elim0 s
    rw [h0, sub_self, frobNorm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (Real.sqrt_nonneg _)) (frobNorm_nonneg _)
  · exact (frobNorm_gaussianScore_sub_WQ_le hd X_i W_Q1 W_Q2 W_Kh hB hQ1 hQ2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simpa [Nat.cast_mul] using sqrt_div_le_sqrt (2 * n) d) (sq_nonneg _))
        (Real.sqrt_nonneg _)) (frobNorm_nonneg _))

private lemma frobNorm_gaussianKernel_sub_WQ_ball {n D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_Q2 W_Kh : Matrix (Fin D) (Fin d) ℝ)
    {B_Q B_K : ℝ} (hBQ : 0 ≤ B_Q) (hQ1 : opNorm W_Q1 ≤ B_Q) (hQ2 : opNorm W_Q2 ≤ B_Q)
    (hK : opNorm W_Kh ≤ B_K) :
    frobNorm (gaussianKernel X_i W_Q1 W_Kh - gaussianKernel X_i W_Q2 W_Kh) ≤
      Real.sqrt (2 * n) * frobNorm X_i ^ 2 *
        Real.sqrt (B_Q ^ 2 + B_K ^ 2) * frobNorm (W_Q1 - W_Q2) :=
  (frobNorm_gaussianKernel_sub_WQ_le X_i W_Q1 W_Q2 W_Kh).trans
    ((frobNorm_gaussianScore_sub_WQ_allD X_i W_Q1 W_Q2 W_Kh hBQ hQ1 hQ2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ (opNorm_nonneg _) hK 2]))
        (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))) (frobNorm_nonneg _)))

private lemma frobNorm_gaussianKernel_sub_WK_ball {n D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Qh W_K1 W_K2 : Matrix (Fin D) (Fin d) ℝ)
    {B_Q B_K : ℝ} (hBK : 0 ≤ B_K) (hQ : opNorm W_Qh ≤ B_Q)
    (hK1 : opNorm W_K1 ≤ B_K) (hK2 : opNorm W_K2 ≤ B_K) :
    frobNorm (gaussianKernel X_i W_Qh W_K1 - gaussianKernel X_i W_Qh W_K2) ≤
      Real.sqrt (2 * n) * frobNorm X_i ^ 2 *
        Real.sqrt (B_Q ^ 2 + B_K ^ 2) * frobNorm (W_K1 - W_K2) := by
  refine (frobNorm_gaussianKernel_sub_le_score_sub X_i W_Qh W_K1 W_Qh W_K2).trans ?_
  rw [show gaussianScore X_i W_Qh W_K1 - gaussianScore X_i W_Qh W_K2 =
      (gaussianScore X_i W_K1 W_Qh - gaussianScore X_i W_K2 W_Qh)ᵀ by
    rw [Matrix.transpose_sub, transpose_gaussianScore, transpose_gaussianScore], frobNorm_transpose]
  exact (frobNorm_gaussianScore_sub_WQ_allD X_i W_K1 W_K2 W_Qh hBK hK1 hK2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ (opNorm_nonneg _) hQ 2]))
      (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))) (frobNorm_nonneg _))

private lemma frobNorm_gaussianMH_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    frobNorm (gaussianMH X_i W_Q W_K W_V W_O) ≤
      (H : ℝ) * (n : ℝ) * frobNorm X_i * opNorm (blockDiag W_V) * opNorm W_O := by
  rw [gaussianMH_def, mhSample_eq_sum_heads]
  exact (frobNorm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun h _ ↦
    (frobNorm_head_block_mul_le _ X_i (W_V h) W_O h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (frobNorm_gaussianKernel_le_sqrt X_i (W_Q h) (W_K h))
        (frobNorm_nonneg _)) (opNorm_le_opNorm_blockDiag W_V h) (opNorm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg n) (frobNorm_nonneg _)))
      (opNorm_nonneg _))).trans_eq (by simp [mul_assoc]))

private lemma frobNorm_gaussianMH_sub_y_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    frobNorm (gaussianMH X_i W_Q W_K W_V W_O - y_i) ≤
      (H : ℝ) * (n : ℝ) * frobNorm X_i * opNorm (blockDiag W_V) * opNorm W_O + frobNorm y_i := by
  linarith [frobNorm_sub_le (gaussianMH X_i W_Q W_K W_V W_O) y_i,
    frobNorm_gaussianMH_le X_i W_Q W_K W_V W_O]

private lemma frobNorm_gaussianMH_sub_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q1 W_K1 W_V1 W_Q2 W_K2 W_V2 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {B_Q B_K B_V : ℝ}
    (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V)
    (hQ1 : ∀ h, opNorm (W_Q1 h) ≤ B_Q) (hQ2 : ∀ h, opNorm (W_Q2 h) ≤ B_Q)
    (hK1 : ∀ h, opNorm (W_K1 h) ≤ B_K) (hK2 : ∀ h, opNorm (W_K2 h) ≤ B_K)
    (hV1 : ∀ h, opNorm (W_V1 h) ≤ B_V) :
    frobNorm (gaussianMH X_i W_Q1 W_K1 W_V1 W_O - gaussianMH X_i W_Q2 W_K2 W_V2 W_O) ≤
      Real.sqrt H * frobNorm X_i * opNorm W_O *
        (B_V * Real.sqrt (2 * n) * frobNorm X_i ^ 2 * Real.sqrt (B_Q ^ 2 + B_K ^ 2) *
          (headFrobNorm (fun h ↦ W_Q1 h - W_Q2 h) + headFrobNorm (fun h ↦ W_K1 h - W_K2 h)) +
          n * headFrobNorm (fun h ↦ W_V1 h - W_V2 h)) := by
  rw [gaussianMH_def, gaussianMH_def, mhSample_eq_sum_heads, mhSample_eq_sum_heads,
    ← Finset.sum_sub_distrib]
  refine (frobNorm_sum_le Finset.univ _).trans ?_
  have hhead : ∀ h : Fin H,
      frobNorm ((gaussianKernel X_i (W_Q1 h) (W_K1 h) * X_i * W_V1 h) * headOutput W_O h -
        (gaussianKernel X_i (W_Q2 h) (W_K2 h) * X_i * W_V2 h) * headOutput W_O h) ≤
      frobNorm X_i * opNorm W_O *
        (B_V * Real.sqrt (2 * n) * frobNorm X_i ^ 2 * Real.sqrt (B_Q ^ 2 + B_K ^ 2) *
          (frobNorm (W_Q1 h - W_Q2 h) + frobNorm (W_K1 h - W_K2 h)) +
          n * frobNorm (W_V1 h - W_V2 h)) := fun h ↦ by
    let S1 := gaussianKernel X_i (W_Q1 h) (W_K1 h)
    let S2 := gaussianKernel X_i (W_Q2 h) (W_K2 h)
    rw [show (S1 * X_i * W_V1 h) * headOutput W_O h - (S2 * X_i * W_V2 h) * headOutput W_O h =
        ((S1 - S2) * X_i * W_V1 h) * headOutput W_O h +
          (S2 * X_i * (W_V1 h - W_V2 h)) * headOutput W_O h by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.add_mul,
        sub_add_sub_cancel, Matrix.sub_mul]]
    have hS_diff : frobNorm (S1 - S2) ≤
        Real.sqrt (2 * n) * frobNorm X_i ^ 2 * Real.sqrt (B_Q ^ 2 + B_K ^ 2) *
          (frobNorm (W_Q1 h - W_Q2 h) + frobNorm (W_K1 h - W_K2 h)) := by
      rw [show S1 - S2 = (gaussianKernel X_i (W_Q1 h) (W_K1 h) -
          gaussianKernel X_i (W_Q2 h) (W_K1 h)) +
          (gaussianKernel X_i (W_Q2 h) (W_K1 h) - gaussianKernel X_i (W_Q2 h) (W_K2 h)) by abel]
      linarith [frobNorm_add_le (gaussianKernel X_i (W_Q1 h) (W_K1 h) -
          gaussianKernel X_i (W_Q2 h) (W_K1 h))
          (gaussianKernel X_i (W_Q2 h) (W_K1 h) - gaussianKernel X_i (W_Q2 h) (W_K2 h)),
        frobNorm_gaussianKernel_sub_WQ_ball X_i (W_Q1 h) (W_Q2 h) (W_K1 h) hBQ (hQ1 h) (hQ2 h)
          (hK1 h),
        frobNorm_gaussianKernel_sub_WK_ball X_i (W_Q2 h) (W_K1 h) (W_K2 h) hBK (hQ2 h) (hK1 h)
          (hK2 h)]
    have hS_nonneg : 0 ≤ Real.sqrt (2 * n) * frobNorm X_i ^ 2 *
        Real.sqrt (B_Q ^ 2 + B_K ^ 2) *
        (frobNorm (W_Q1 h - W_Q2 h) + frobNorm (W_K1 h - W_K2 h)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        (Real.sqrt_nonneg _)) (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
    have ht1 : frobNorm (((S1 - S2) * X_i * W_V1 h) * headOutput W_O h) ≤
        frobNorm X_i * opNorm W_O * (B_V * Real.sqrt (2 * n) * frobNorm X_i ^ 2 *
          Real.sqrt (B_Q ^ 2 + B_K ^ 2) *
          (frobNorm (W_Q1 h - W_Q2 h) + frobNorm (W_K1 h - W_K2 h))) :=
      (frobNorm_head_block_mul_le (S1 - S2) X_i (W_V1 h) W_O h).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hS_diff
          (frobNorm_nonneg _)) (hV1 h) (opNorm_nonneg _)
          (mul_nonneg hS_nonneg (frobNorm_nonneg _))) (opNorm_nonneg _)).trans_eq (by ring))
    have ht2 : frobNorm ((S2 * X_i * (W_V1 h - W_V2 h)) * headOutput W_O h) ≤
        frobNorm X_i * opNorm W_O * (n * frobNorm (W_V1 h - W_V2 h)) :=
      ((frobNorm_mul_opNorm_le _ _).trans (mul_le_mul
        ((frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((frobNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (frobNorm_gaussianKernel_le_sqrt X_i (W_Q2 h) (W_K2 h))
            (frobNorm_nonneg _))) (frobNorm_nonneg _))) (opNorm_headOutput_le W_O h)
        (opNorm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (frobNorm_nonneg _))
          (frobNorm_nonneg _)))).trans_eq (by ring)
    exact (frobNorm_add_le _ _).trans (by linarith)
  calc ∑ h : Fin H,
          frobNorm ((gaussianKernel X_i (W_Q1 h) (W_K1 h) * X_i * W_V1 h) * headOutput W_O h -
            (gaussianKernel X_i (W_Q2 h) (W_K2 h) * X_i * W_V2 h) * headOutput W_O h)
      ≤ ∑ h : Fin H, frobNorm X_i * opNorm W_O * (B_V * Real.sqrt (2 * n) * frobNorm X_i ^ 2 *
          Real.sqrt (B_Q ^ 2 + B_K ^ 2) * (frobNorm (W_Q1 h - W_Q2 h) +
            frobNorm (W_K1 h - W_K2 h)) + n * frobNorm (W_V1 h - W_V2 h)) :=
        Finset.sum_le_sum fun h _ ↦ hhead h
    _ = frobNorm X_i * opNorm W_O * (B_V * Real.sqrt (2 * n) * frobNorm X_i ^ 2 *
          Real.sqrt (B_Q ^ 2 + B_K ^ 2) * ((∑ h : Fin H, frobNorm (W_Q1 h - W_Q2 h)) +
            (∑ h : Fin H, frobNorm (W_K1 h - W_K2 h))) +
          n * (∑ h : Fin H, frobNorm (W_V1 h - W_V2 h))) := by
        simp_rw [← Finset.mul_sum]; rw [Finset.sum_add_distrib]
        simp_rw [← Finset.mul_sum]; rw [Finset.sum_add_distrib]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
          (sum_frobNorm_le_sqrt_H_mul_headFrobNorm _) (sum_frobNorm_le_sqrt_H_mul_headFrobNorm _))
          (mul_nonneg (mul_nonneg (mul_nonneg hBV (Real.sqrt_nonneg _)) (sq_nonneg _))
            (Real.sqrt_nonneg _))) (mul_le_mul_of_nonneg_left
          (sum_frobNorm_le_sqrt_H_mul_headFrobNorm _) (Nat.cast_nonneg n)))
          (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _))).trans_eq (by ring)

private lemma frobNorm_gaussianMH_sub_WQ_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q1 W_Q2 W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {B_Q : ℝ} (hBQ : 0 ≤ B_Q)
    (hQ1 : ∀ h, opNorm (W_Q1 h) ≤ B_Q) (hQ2 : ∀ h, opNorm (W_Q2 h) ≤ B_Q) :
    frobNorm (gaussianMH X_i W_Q1 W_K W_V W_O - gaussianMH X_i W_Q2 W_K W_V W_O) ≤
      Real.sqrt H * Real.sqrt (2 * n) * frobNorm X_i ^ 3 * opNorm W_O *
        opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + opNorm (blockDiag W_K) ^ 2) *
        headFrobNorm (fun h ↦ W_Q1 h - W_Q2 h) := by
  have h := frobNorm_gaussianMH_sub_le X_i W_Q1 W_K W_V W_Q2 W_K W_V W_O hBQ (opNorm_nonneg _)
    (opNorm_nonneg _) hQ1 hQ2 (fun h ↦ opNorm_le_opNorm_blockDiag W_K h)
    (fun h ↦ opNorm_le_opNorm_blockDiag W_K h) (fun h ↦ opNorm_le_opNorm_blockDiag W_V h)
  have h0 : ∀ A : Fin H → Matrix (Fin D) (Fin d) ℝ,
      headFrobNorm (fun h ↦ A h - A h) = 0 := fun _ ↦ by simp [headFrobNorm_def]
  rw [h0 W_K, h0 W_V] at h; exact h.trans_eq (by ring)

/-- Batch Lipschitz bound for `gaussianMHBatch` when only `W^Q` varies on a bounded ball. -/
theorem frobNorm_gaussianMHBatch_sub_WQ_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_Q2 W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {B_Q : ℝ} (hBQ : 0 ≤ B_Q)
    (hQ1 : ∀ h, opNorm (W_Q1 h) ≤ B_Q) (hQ2 : ∀ h, opNorm (W_Q2 h) ≤ B_Q) :
    frobNorm (gaussianMHBatch X W_Q1 W_K W_V W_O - gaussianMHBatch X W_Q2 W_K W_V W_O) ≤
      Real.sqrt (∑ i : Fin N, (Real.sqrt H * Real.sqrt (2 * n) * frobNorm (X i) ^ 3 *
        opNorm W_O * opNorm (blockDiag W_V) *
        Real.sqrt (B_Q ^ 2 + opNorm (blockDiag W_K) ^ 2)) ^ 2) *
        headFrobNorm (fun h ↦ W_Q1 h - W_Q2 h) :=
  frobNorm_batch_le_of_sample
    (gaussianMHBatch X W_Q1 W_K W_V W_O - gaussianMHBatch X W_Q2 W_K W_V W_O)
    (fun i ↦ gaussianMH (X i) W_Q1 W_K W_V W_O - gaussianMH (X i) W_Q2 W_K W_V W_O)
    (fun _ _ _ ↦ rfl) _ (headFrobNorm_nonneg _)
    (fun i ↦ frobNorm_gaussianMH_sub_WQ_le (X i) W_Q1 W_Q2 W_K W_V W_O hBQ hQ1 hQ2)

/-- Joint batch Lipschitz bound for `gaussianMHBatch` with respect to `(W^Q, W^K, W^V)` on
bounded operator-norm balls. -/
theorem frobNorm_gaussianMHBatch_sub_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q B_K B_V : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V) :
    ∃ Z' > 0, ∀ W_Q1 W_K1 W_V1 W_Q2 W_K2 W_V2 : Fin H → Matrix (Fin D) (Fin d) ℝ,
      (∀ h, opNorm (W_Q1 h) ≤ B_Q) → (∀ h, opNorm (W_Q2 h) ≤ B_Q) →
      (∀ h, opNorm (W_K1 h) ≤ B_K) → (∀ h, opNorm (W_K2 h) ≤ B_K) →
      (∀ h, opNorm (W_V1 h) ≤ B_V) → (∀ h, opNorm (W_V2 h) ≤ B_V) →
      frobNorm (gaussianMHBatch X W_Q1 W_K1 W_V1 W_O - gaussianMHBatch X W_Q2 W_K2 W_V2 W_O) ≤
        Z' * paramFrobNorm (fun h ↦ W_Q1 h - W_Q2 h)
          (fun h ↦ W_K1 h - W_K2 h) (fun h ↦ W_V1 h - W_V2 h) := by
  let c : Fin N → ℝ := fun i ↦ Real.sqrt H * frobNorm (X i) * opNorm W_O *
    (2 * B_V * Real.sqrt (2 * n) * frobNorm (X i) ^ 2 * Real.sqrt (B_Q ^ 2 + B_K ^ 2) + n)
  let Z' : ℝ := 1 + Real.sqrt (∑ i : Fin N, c i ^ 2)
  refine ⟨Z', by linarith [Real.sqrt_nonneg (∑ i : Fin N, c i ^ 2)],
    fun W_Q1 W_K1 W_V1 W_Q2 W_K2 W_V2 hQ1 hQ2 hK1 hK2 hV1 _ ↦ ?_⟩
  let P := paramFrobNorm (fun h ↦ W_Q1 h - W_Q2 h)
    (fun h ↦ W_K1 h - W_K2 h) (fun h ↦ W_V1 h - W_V2 h)
  have hP0 : 0 ≤ P := paramFrobNorm_nonneg _ _ _
  have hPQ : headFrobNorm (fun h ↦ W_Q1 h - W_Q2 h) ≤ P :=
    (sq_le_sq₀ (headFrobNorm_nonneg _) hP0).mp (by rw [paramFrobNorm_sq]; nlinarith)
  have hPK : headFrobNorm (fun h ↦ W_K1 h - W_K2 h) ≤ P :=
    (sq_le_sq₀ (headFrobNorm_nonneg _) hP0).mp (by rw [paramFrobNorm_sq]; nlinarith)
  have hPV : headFrobNorm (fun h ↦ W_V1 h - W_V2 h) ≤ P :=
    (sq_le_sq₀ (headFrobNorm_nonneg _) hP0).mp (by rw [paramFrobNorm_sq]; nlinarith)
  exact (frobNorm_batch_le_of_sample
    (gaussianMHBatch X W_Q1 W_K1 W_V1 W_O - gaussianMHBatch X W_Q2 W_K2 W_V2 W_O)
    (fun i ↦ gaussianMH (X i) W_Q1 W_K1 W_V1 W_O - gaussianMH (X i) W_Q2 W_K2 W_V2 W_O)
    (fun _ _ _ ↦ rfl) c hP0 fun i ↦ (frobNorm_gaussianMH_sub_le (X i) W_Q1 W_K1 W_V1
      W_Q2 W_K2 W_V2 W_O hBQ hBK hBV hQ1 hQ2 hK1 hK2 hV1).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hPQ hPK) (mul_nonneg (mul_nonneg
          (mul_nonneg hBV (Real.sqrt_nonneg _)) (sq_nonneg _)) (Real.sqrt_nonneg _)))
          (mul_le_mul_of_nonneg_left hPV (Nat.cast_nonneg n)))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _))
          (opNorm_nonneg _))).trans_eq (by simp only [c]; ring))).trans
    (mul_le_mul_of_nonneg_right (by simp only [Z']; linarith) hP0)

private def mhLipSample {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (B_Q : ℝ) : ℝ := Real.sqrt H * Real.sqrt (2 * n) * frobNorm X_i ^ 3 * opNorm W_O *
  opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + opNorm (blockDiag W_K) ^ 2)

private def scoreGradBoundSample {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : ℝ := frobNorm X_i * opNorm W_O *
  opNorm (blockDiag W_V) * ((H : ℝ) * (n : ℝ) * frobNorm X_i * opNorm (blockDiag W_V) *
    opNorm W_O + frobNorm y_i)

private def jacWQBoundSample {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (B_Q : ℝ) : ℝ :=
  Real.sqrt (2 * n) * frobNorm X_i ^ 2 * Real.sqrt (B_Q ^ 2 + opNorm (blockDiag W_K) ^ 2)

private def gradWQLipSample {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (B_Q : ℝ) : ℝ :=
  Real.sqrt n * frobNorm X_i ^ 2 * scoreGradBoundSample X_i y_i W_V W_O +
    jacWQBoundSample X_i W_K B_Q * (mhLipSample X_i W_K W_V W_O B_Q * opNorm W_O * frobNorm X_i *
      opNorm (blockDiag W_V) + scoreGradBoundSample X_i y_i W_V W_O * jacWQBoundSample X_i W_K B_Q)

private lemma scoreGradBoundSample_nonneg {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : 0 ≤ scoreGradBoundSample X_i y_i W_V W_O :=
  mul_nonneg (mul_nonneg (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _)) (opNorm_nonneg _))
    (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg H)
      (Nat.cast_nonneg n)) (frobNorm_nonneg _)) (opNorm_nonneg _)) (opNorm_nonneg _))
      (frobNorm_nonneg _))

private lemma jacWQBoundSample_nonneg {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (B_Q : ℝ) : 0 ≤ jacWQBoundSample X_i W_K B_Q :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)

private lemma gradWQLipSample_nonneg {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (B_Q : ℝ) :
    0 ≤ gradWQLipSample X_i y_i W_K W_V W_O B_Q :=
  add_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (scoreGradBoundSample_nonneg X_i y_i W_V W_O))
    (mul_nonneg (jacWQBoundSample_nonneg X_i W_K B_Q) (add_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _))
        (opNorm_nonneg _)) (Real.sqrt_nonneg _)) (opNorm_nonneg _)) (frobNorm_nonneg _))
      (opNorm_nonneg _)) (mul_nonneg (scoreGradBoundSample_nonneg X_i y_i W_V W_O)
        (jacWQBoundSample_nonneg X_i W_K B_Q))))

private lemma frobNorm_gaussianScoreGradSample_le_bound {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (h : Fin H) : frobNorm (gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h) ≤
      scoreGradBoundSample X_i y_i W_V W_O :=
  (frobNorm_gaussianScoreGradSample_le X_i y_i W_Q W_K W_V W_O h).trans
    (mul_le_mul_of_nonneg_left (frobNorm_gaussianMH_sub_y_le X_i y_i W_Q W_K W_V W_O)
      (mul_nonneg (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _)) (opNorm_nonneg _)))

private lemma frobNorm_gaussianScoreJacWQSample_le_ball {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Qh : Matrix (Fin D) (Fin d) ℝ)
    (W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) {B_Q : ℝ} (hQ : opNorm W_Qh ≤ B_Q) :
    frobNorm (gaussianScoreJacWQSample X_i W_Qh (W_K h)) ≤ jacWQBoundSample X_i W_K B_Q :=
  (frobNorm_gaussianScoreJacWQSample_le X_i W_Qh (W_K h)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by simpa [Nat.cast_mul] using sqrt_div_le_sqrt (2 * n) d)
      (sq_nonneg _)) (Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (opNorm_nonneg _) hQ 2)
      (pow_le_pow_left₀ (opNorm_nonneg _) (opNorm_le_opNorm_blockDiag W_K h) 2)))
    (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))

private lemma frobNorm_gaussianGradWQSample_sub_WQ_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_Q1 W_Q2 W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (h : Fin H) {B_Q : ℝ} (hBQ : 0 ≤ B_Q) (hQ1 : ∀ h', opNorm (W_Q1 h') ≤ B_Q)
    (hQ2 : ∀ h', opNorm (W_Q2 h') ≤ B_Q) :
    frobNorm (gaussianGradWQSample X_i y_i W_Q1 W_K W_V W_O h -
      gaussianGradWQSample X_i y_i W_Q2 W_K W_V W_O h) ≤
      gradWQLipSample X_i y_i W_K W_V W_O B_Q * headFrobNorm (fun h' ↦ W_Q1 h' - W_Q2 h') := by
  have hdQh := frobNorm_le_headFrobNorm (fun h' ↦ W_Q1 h' - W_Q2 h') h
  have hvec_diff :
      frobNorm (gaussianGradWQSample X_i y_i W_Q1 W_K W_V W_O h -
        gaussianGradWQSample X_i y_i W_Q2 W_K W_V W_O h) ≤
      frobNorm (gaussianScoreJacWQSample X_i (W_Q1 h) (W_K h) -
          gaussianScoreJacWQSample X_i (W_Q2 h) (W_K h)) *
        frobNorm (vecRow (gaussianScoreGradSample X_i y_i W_Q1 W_K W_V W_O h)) +
      frobNorm (gaussianScoreJacWQSample X_i (W_Q2 h) (W_K h)) *
        frobNorm (vecRow (gaussianScoreGradSample X_i y_i W_Q1 W_K W_V W_O h) -
          vecRow (gaussianScoreGradSample X_i y_i W_Q2 W_K W_V W_O h)) := by
    rw [← frobNorm_vecRow, vecRow_sub, vecRow_gaussianGradWQSample_eq_transpose_mul,
      vecRow_gaussianGradWQSample_eq_transpose_mul, show
        (gaussianScoreJacWQSample X_i (W_Q1 h) (W_K h))ᵀ *
          vecRow (gaussianScoreGradSample X_i y_i W_Q1 W_K W_V W_O h) -
        (gaussianScoreJacWQSample X_i (W_Q2 h) (W_K h))ᵀ *
          vecRow (gaussianScoreGradSample X_i y_i W_Q2 W_K W_V W_O h) =
        (gaussianScoreJacWQSample X_i (W_Q1 h) (W_K h) -
          gaussianScoreJacWQSample X_i (W_Q2 h) (W_K h))ᵀ *
          vecRow (gaussianScoreGradSample X_i y_i W_Q1 W_K W_V W_O h) +
        (gaussianScoreJacWQSample X_i (W_Q2 h) (W_K h))ᵀ *
          (vecRow (gaussianScoreGradSample X_i y_i W_Q1 W_K W_V W_O h) -
            vecRow (gaussianScoreGradSample X_i y_i W_Q2 W_K W_V W_O h)) by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]]
    exact ((frobNorm_add_le _ _).trans (add_le_add (frobNorm_mul_le _ _)
      (frobNorm_mul_le _ _))).trans_eq (by rw [frobNorm_transpose, frobNorm_transpose])
  have hJ12 := (frobNorm_gaussianScoreJacWQSample_sub_le X_i (W_Q1 h) (W_Q2 h) (W_K h)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (sqrt_div_le_sqrt n d) (sq_nonneg _)) hdQh
      (frobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
  have hU1 : frobNorm (vecRow (gaussianScoreGradSample X_i y_i W_Q1 W_K W_V W_O h)) ≤
      scoreGradBoundSample X_i y_i W_V W_O := by
    rw [frobNorm_vecRow]; exact frobNorm_gaussianScoreGradSample_le_bound X_i y_i W_Q1 W_K W_V W_O h
  have hU12 : frobNorm (vecRow (gaussianScoreGradSample X_i y_i W_Q1 W_K W_V W_O h) -
        vecRow (gaussianScoreGradSample X_i y_i W_Q2 W_K W_V W_O h)) ≤
      (mhLipSample X_i W_K W_V W_O B_Q * opNorm W_O * frobNorm X_i * opNorm (blockDiag W_V) +
        scoreGradBoundSample X_i y_i W_V W_O * jacWQBoundSample X_i W_K B_Q) *
        headFrobNorm (fun h' ↦ W_Q1 h' - W_Q2 h') := by
    rw [← vecRow_sub, frobNorm_vecRow]
    let R1 := (gaussianMH X_i W_Q1 W_K W_V W_O - y_i) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ
    let R2 := (gaussianMH X_i W_Q2 W_K W_V W_O - y_i) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ
    let S1 := gaussianKernel X_i (W_Q1 h) (W_K h); let S2 := gaussianKernel X_i (W_Q2 h) (W_K h)
    rw [show gaussianScoreGradSample X_i y_i W_Q1 W_K W_V W_O h -
        gaussianScoreGradSample X_i y_i W_Q2 W_K W_V W_O h = (R1 - R2) ⊙ S1 + R2 ⊙ (S1 - S2) by
      rw [gaussianScoreGradSample_def, gaussianScoreGradSample_def]
      ext k j; simp [R1, R2, S1, S2, Matrix.hadamard_apply]; ring]
    have hR12 : frobNorm (R1 - R2) ≤ mhLipSample X_i W_K W_V W_O B_Q * opNorm W_O * frobNorm X_i *
        opNorm (blockDiag W_V) * headFrobNorm (fun h' ↦ W_Q1 h' - W_Q2 h') := by
      rw [show R1 - R2 = (gaussianMH X_i W_Q1 W_K W_V W_O -
          gaussianMH X_i W_Q2 W_K W_V W_O) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ by
        dsimp only [R1, R2]; rw [← Matrix.sub_mul, ← Matrix.sub_mul, sub_sub_sub_cancel_right]]
      exact (frobNorm_err_mul_headOutput_mul_XV_le _ X_i W_V W_O h).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (frobNorm_gaussianMH_sub_WQ_le X_i W_Q1 W_Q2 W_K W_V W_O hBQ hQ1 hQ2) (opNorm_nonneg _))
          (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _))).trans_eq
          (by dsimp only [mhLipSample]; ring))
    have hR2 : frobNorm R2 ≤ scoreGradBoundSample X_i y_i W_V W_O :=
      (frobNorm_err_mul_headOutput_mul_XV_le _ X_i W_V W_O h).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (frobNorm_gaussianMH_sub_y_le X_i y_i W_Q2 W_K W_V W_O)
          (opNorm_nonneg _)) (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _))).trans_eq
        (by dsimp only [scoreGradBoundSample]; ring))
    have hS12 : frobNorm (S1 - S2) ≤
        jacWQBoundSample X_i W_K B_Q * headFrobNorm (fun h' ↦ W_Q1 h' - W_Q2 h') :=
      (frobNorm_gaussianKernel_sub_WQ_ball X_i (W_Q1 h) (W_Q2 h) (W_K h) hBQ (hQ1 h) (hQ2 h)
        (opNorm_le_opNorm_blockDiag W_K h)).trans (mul_le_mul_of_nonneg_left hdQh
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)))
    exact ((frobNorm_add_le _ _).trans (add_le_add (frobNorm_hadamard_le_of_nonneg_le_one (R1 - R2)
      S1 (fun k j ↦ (gaussianKernel_pos X_i (W_Q1 h) (W_K h) k j).le)
      (fun k j ↦ gaussianKernel_le_one X_i (W_Q1 h) (W_K h) k j))
      (frobNorm_hadamard_le_mul R2 (S1 - S2)))).trans ((add_le_add hR12 (mul_le_mul hR2 hS12
        (frobNorm_nonneg _) (scoreGradBoundSample_nonneg X_i y_i W_V W_O))).trans
        (le_of_eq (by ring)))
  dsimp only [gradWQLipSample]
  exact hvec_diff.trans ((add_le_add
    (mul_le_mul hJ12 hU1 (frobNorm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (sq_nonneg _)) (headFrobNorm_nonneg _)))
    (mul_le_mul (frobNorm_gaussianScoreJacWQSample_le_ball X_i (W_Q2 h) W_K h (hQ2 h)) hU12
      (frobNorm_nonneg _) (jacWQBoundSample_nonneg X_i W_K B_Q))).trans (le_of_eq (by ring)))

/-- Lipschitz continuity of `gaussianGradWQ` on bounded operator-norm balls for fixed `W^K, W^V`. -/
theorem exists_lipschitz_gaussianGradWQ {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {B_Q : ℝ} (hBQ : 0 ≤ B_Q) :
    ∃ G' > 0, ∀ W_Q1 W_Q2 : Fin H → Matrix (Fin D) (Fin d) ℝ,
      (∀ h, opNorm (W_Q1 h) ≤ B_Q) → (∀ h, opNorm (W_Q2 h) ≤ B_Q) →
      headFrobNorm (fun h ↦ gaussianGradWQ X y W_Q1 W_K W_V W_O h -
        gaussianGradWQ X y W_Q2 W_K W_V W_O h) ≤
        G' * headFrobNorm (fun h ↦ W_Q1 h - W_Q2 h) := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, gradWQLipSample (X i) (y i) W_K W_V W_O B_Q :=
    Finset.sum_nonneg fun i _ ↦ gradWQLipSample_nonneg (X i) (y i) W_K W_V W_O B_Q
  refine ⟨1 + Real.sqrt H * ∑ i : Fin N, gradWQLipSample (X i) (y i) W_K W_V W_O B_Q,
    by linarith [mul_nonneg (Real.sqrt_nonneg H) hsum_nonneg], fun W_Q1 W_Q2 hQ1 hQ2 ↦ ?_⟩
  have hhead : ∀ h : Fin H,
      frobNorm (gaussianGradWQ X y W_Q1 W_K W_V W_O h -
        gaussianGradWQ X y W_Q2 W_K W_V W_O h) ≤
      (∑ i : Fin N, gradWQLipSample (X i) (y i) W_K W_V W_O B_Q) *
        headFrobNorm (fun h' ↦ W_Q1 h' - W_Q2 h') := fun h ↦ by
    rw [gaussianGradWQ_eq_sum_sample, gaussianGradWQ_eq_sum_sample, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    exact (frobNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦
      frobNorm_gaussianGradWQSample_sub_WQ_le (X i) (y i) W_Q1 W_Q2 W_K W_V W_O h hBQ hQ1 hQ2)
  have htotal : headFrobNorm (fun h ↦ gaussianGradWQ X y W_Q1 W_K W_V W_O h -
      gaussianGradWQ X y W_Q2 W_K W_V W_O h) ≤
      (Real.sqrt H * ∑ i : Fin N, gradWQLipSample (X i) (y i) W_K W_V W_O B_Q) *
        headFrobNorm (fun h' ↦ W_Q1 h' - W_Q2 h') := by
    refine (sq_le_sq₀ (headFrobNorm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg H) hsum_nonneg) (headFrobNorm_nonneg _))).mp ?_
    rw [headFrobNorm_sq]
    exact (Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hhead h) 2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
          ring)
  exact htotal.trans (mul_le_mul_of_nonneg_right (by linarith) (headFrobNorm_nonneg _))

/-- Local Lipschitz continuity of the `W^Q`-gradient of `gaussianLoss` on bounded operator-norm
balls in `EuclideanSpace`. -/
theorem lipschitz_gaussianLoss_grad_WQ {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {B_Q : ℝ} (hBQ : 0 ≤ B_Q) :
    ∃ G' > 0, ∀ p₁ p₂ : EuclideanSpace ℝ (Fin H × Fin D × Fin d),
      (∀ h, opNorm (unpackHead p₁ h) ≤ B_Q) → (∀ h, opNorm (unpackHead p₂ h) ≤ B_Q) →
      ‖gradient (fun p ↦ gaussianLoss X y (unpackHead p) W_K W_V W_O) p₁ -
        gradient (fun p ↦ gaussianLoss X y (unpackHead p) W_K W_V W_O) p₂‖ ≤
        G' * ‖p₁ - p₂‖ := by
  obtain ⟨G', hG', hlip⟩ := exists_lipschitz_gaussianGradWQ X y W_K W_V W_O hBQ
  refine ⟨G', hG', fun p₁ p₂ hp₁ hp₂ ↦ ?_⟩
  rw [gradient_gaussianLoss_WQ, gradient_gaussianLoss_WQ, ← packHead_sub, norm_packHead,
    show ‖p₁ - p₂‖ = headFrobNorm (fun h ↦ unpackHead p₁ h - unpackHead p₂ h) by
      conv_lhs => rw [← packHead_unpackHead p₁, ← packHead_unpackHead p₂]
      rw [← packHead_sub, norm_packHead]]
  exact hlip (unpackHead p₁) (unpackHead p₂) hp₁ hp₂

end Lemma8

end Papers.arxiv_2411_07538
