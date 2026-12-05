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

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Papers.arxiv_2411_07538.SoftmaxGradients
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Global Convergence of Softmax Transformers under Value-Weight Gradient Descent

This module formalizes value-weight (`W^V`) gradient descent convergence for multi-head Softmax
Transformers in Song et al. (`arXiv:2411.07538v1`, Section 3.1 and Appendix 1.2) under standard
Lean axioms, covering both block-diagonal `W^V = diag(W_1^V, ..., W_H^V)` and unconstrained dense
`W ∈ ℝ^{HD × Hd}`, along with the `H = 2` counterexample for the literal `‖W^O‖_2^2` contraction
rate under block-diagonal updates.

## Main declarations

- Dense value-matrix objective, exact gradient, and trajectory (`\label{thm:softlemma}`(1)):
  `softmaxLossDense`, `softmaxLossDense_def`, `softmaxLossDense_blockDiag`,
  `hasGradientAt_softmaxLossDense_V`, `differentiableAt_softmaxLossDense_V`,
  `gradient_softmaxLossDense_V`, `gdVStepDense`, `gdVTrajDense`.
- Block-diagonal `W^V` convergence (`\label{thm:wv}`): `softmaxLoss_gdVTraj_le`,
  `exists_softmaxLoss_gdVTraj_le`, `softmaxLoss_gdVTraj_le_of_one`,
  `exists_softmaxLoss_gdVTraj_le_of_one`.
- Dense `W^V` convergence (`\label{thm:wv}`): `softmaxLoss_denseV_le`,
  `exists_softmaxLoss_denseV_le`.
- Multi-head (`H = 2`) counterexamples to literal `‖W^O‖_2^2` contraction under block-diagonal
  `W^V`: `thm_wv_multihead_rate_counterexample`,
  `thm_wv_multihead_rate_counterexample_nonzero_heads`.

## Source correspondence

- Appendix 1.2 (`\label{thm:softlemma}`(1)): `hasGradientAt_softmaxLossDense_V`,
  `gradient_softmaxLossDense_V`.
- Section 3.1 (`\label{thm:wv}`): `softmaxLoss_gdVTraj_le`, `exists_softmaxLoss_gdVTraj_le`,
  `softmaxLoss_gdVTraj_le_of_one`, `softmaxLoss_denseV_le`, `exists_softmaxLoss_denseV_le`.

## Formalization notes

For `H ≥ 2` under block-diagonal `W^V = diag(W_1^V, ..., W_H^V)`, the per-head output slice norms
enter through `minHeadOutputNorm W_O` rather than `opNorm W_O`:
`thm_wv_multihead_rate_counterexample` (`W^O = (1, 0)ᵀ`) and
`thm_wv_multihead_rate_counterexample_nonzero_heads` (`W^O = (1, 1)ᵀ`, where
`minHeadOutputNorm W_O = 1 > 0`) show that for every `η > 0`, the literal `opNorm W_O ^ 2`
contraction inequality fails already at step `1`. Meanwhile `softmaxLoss_gdVTraj_le`,
`softmaxLoss_gdVTraj_le_of_one`, and `softmaxLoss_denseV_le` establish the sharp general-`H`,
`H = 1`, and dense-`W^V` rates.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace Gradient

namespace Papers.arxiv_2411_07538

section Helpers

private lemma minRowSingularValue_le_opNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix p q ℝ) : minRowSingularValue A ≤ opNorm A := by
  rw [minRowSingularValue_def, ← largestSingularValue_eq_opNorm, largestSingularValue_def]
  exact (Matrix.toEuclideanLin A).singularValues_antitone (Nat.zero_le _)

private lemma minHeadOutputNorm_le_opNorm {H d : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    minHeadOutputNorm W_O ≤ opNorm W_O := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [minHeadOutputNorm_def]; simp [Set.range_eq_empty, opNorm_nonneg]
  · exact (minHeadOutputNorm_le W_O ⟨0, hH⟩).trans (opNorm_headOutput_le W_O ⟨0, hH⟩)

private lemma col_frobNorm_sub_smul_sq {p : Type*} [Fintype p]
    (r u : Matrix p (Fin 1) ℝ) (η : ℝ) : frobNorm (r - η • u) ^ 2 =
      frobNorm r ^ 2 - 2 * η * (∑ i : p, r i 0 * u i 0) + η ^ 2 * frobNorm u ^ 2 := by
  simp only [frobNorm_sq, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (∑ i : p, (r i 0 - η * u i 0) ^ 2) = (∑ i : p, r i 0 ^ 2) -
      (∑ i : p, 2 * η * (r i 0 * u i 0)) + ∑ i : p, η ^ 2 * u i 0 ^ 2 by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma sum_col_mul_bilinear {p q s : Type*} [Fintype p] [Fintype q] [Fintype s]
    (B : Matrix p q ℝ) (r : Matrix p (Fin 1) ℝ) (Δ : Matrix q s ℝ) (W_O : Matrix s (Fin 1) ℝ) :
    (∑ i : p, r i 0 * (B * Δ * W_O) i 0) = ∑ a : q, ∑ b : s, Δ a b * (Bᵀ * r * W_Oᵀ) a b := by
  have h1 : ∀ i : p, r i 0 * (B * Δ * W_O) i 0 =
      ∑ a : q, ∑ b : s, r i 0 * B i a * Δ a b * W_O b 0 := fun i ↦ by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma half_frobNorm_step_le {p q s : Type*} [Fintype p] [Fintype q] [Fintype s]
    [DecidableEq q] (B : Matrix p q ℝ) (W Δ : Matrix q s ℝ) (W_O : Matrix s (Fin 1) ℝ)
    (y : Matrix p (Fin 1) ℝ) {η α : ℝ} (hη_pos : 0 < η)
    (hη_le : η * (opNorm B ^ 2 * opNorm W_O ^ 2) ≤ 1)
    (hinner : (∑ a : q, ∑ b : s, Δ a b * (Bᵀ * (B * W * W_O - y) * W_Oᵀ) a b) = frobNorm Δ ^ 2)
    (hpl : α * frobNorm (B * W * W_O - y) ^ 2 ≤ frobNorm Δ ^ 2) :
    (1 / 2) * frobNorm (B * (W - η • Δ) * W_O - y) ^ 2 ≤
      (1 - η * α) * ((1 / 2) * frobNorm (B * W * W_O - y) ^ 2) := by
  let r := B * W * W_O - y; let u := B * Δ * W_O
  have hsub : B * (W - η • Δ) * W_O - y = r - η • u := by
    simp only [r, u, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; abel
  have hu_le : frobNorm u ^ 2 ≤ (opNorm B ^ 2 * opNorm W_O ^ 2) * frobNorm Δ ^ 2 :=
    (pow_le_pow_left₀ (frobNorm_nonneg u) ((frobNorm_mul_opNorm_le _ W_O).trans
      (mul_le_mul_of_nonneg_right (frobNorm_opNorm_mul_le B Δ) (opNorm_nonneg W_O))) 2).trans_eq
      (by ring)
  rw [hsub, col_frobNorm_sub_smul_sq, sum_col_mul_bilinear, hinner]
  have h1 := (mul_le_mul_of_nonneg_left hu_le (sq_nonneg η)).trans_eq
    (show η ^ 2 * ((opNorm B ^ 2 * opNorm W_O ^ 2) * frobNorm Δ ^ 2) =
      η * ((η * (opNorm B ^ 2 * opNorm W_O ^ 2)) * frobNorm Δ ^ 2) by ring)
  nlinarith [hpl, h1, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hη_le (sq_nonneg (frobNorm Δ))) hη_pos.le]

end Helpers

section DenseValueAndGradient

/-- Empirical `ℓ²` objective `(1 / 2) * ‖B_0 W W^O - y‖_F²` for an unconstrained dense value
matrix `W ∈ ℝ^{(H × D) × (H × d)}` under Softmax attention. -/
def softmaxLossDense {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : ℝ :=
  (1 / 2) * frobNorm (featureMatrix (softmaxAttentionKernels X W_Q W_K) X * W * W_O - stackY y) ^ 2

/-- Definitional expansion of `softmaxLossDense`. -/
theorem softmaxLossDense_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    softmaxLossDense X y W_Q W_K W W_O = (1 / 2) * frobNorm
      (featureMatrix (softmaxAttentionKernels X W_Q W_K) X * W * W_O - stackY y) ^ 2 := by rfl

/-- `softmaxLossDense` restricted to `blockDiag W_V` coincides with `softmaxLoss`. -/
theorem softmaxLossDense_blockDiag {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    softmaxLossDense X y W_Q W_K (blockDiag W_V) W_O = softmaxLoss X y W_Q W_K W_V W_O := by
  rw [softmaxLossDense_def, softmaxLoss_eq_half_frobNorm_sq, softmaxMHBatch_def,
    mhBatch_eq_featureMatrix_mul_blockDiag_mul]

private lemma hasGradientAt_of_hasFDerivAt_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {L : EuclideanSpace ℝ ι →L[ℝ] ℝ}
    {x g : EuclideanSpace ℝ ι} (hf : HasFDerivAt f L x)
    (hg : ∀ i : ι, L (EuclideanSpace.single i 1) = g.ofLp i) : HasGradientAt f g x := by
  have hgrad : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm L = g := by
    ext i
    have h1 : ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm L,
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm L).ofLp i := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [← h1, InnerProductSpace.toDual_symm_apply, hg i]
  rw [← hgrad]; exact hf.hasGradientAt

/-- Exact Fréchet gradient of `softmaxLossDense` with respect to an unconstrained dense value
matrix `W`, matching `B_0ᵀ (B_0 W W^O - y) (W^O)ᵀ`. -/
theorem hasGradientAt_softmaxLossDense_V {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (p : EuclideanSpace ℝ ((Fin H × Fin D) × (Fin H × Fin d))) :
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q W_K) X
    let W : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ := Matrix.of fun r s ↦ p.ofLp (r, s)
    HasGradientAt
      (fun q : EuclideanSpace ℝ ((Fin H × Fin D) × (Fin H × Fin d)) ↦
        softmaxLossDense X y W_Q W_K (Matrix.of fun r s ↦ q.ofLp (r, s)) W_O)
      (WithLp.toLp 2 (fun rs : (Fin H × Fin D) × (Fin H × Fin d) ↦
        (B_0ᵀ * (B_0 * W * W_O - stackY y) * W_Oᵀ) rs.1 rs.2) :
        EuclideanSpace ℝ ((Fin H × Fin D) × (Fin H × Fin d))) p := by
  classical
  dsimp only
  let E := EuclideanSpace ℝ ((Fin H × Fin D) × (Fin H × Fin d))
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q W_K) X
  let W : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ := Matrix.of fun r s ↦ p.ofLp (r, s)
  let pr := fun idx : (Fin H × Fin D) × (Fin H × Fin d) ↦
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : (Fin H × Fin D) × (Fin H × Fin d) ↦ ℝ) idx
  have hlin : ∀ ik : Fin N × Fin n, HasFDerivAt
      (fun q : E ↦ (B_0 * (Matrix.of fun r s ↦ q.ofLp (r, s)) * W_O - stackY y) ik 0)
      (∑ a : Fin H × Fin D, ∑ b : Fin H × Fin d, (B_0 ik a * W_O b 0) • pr (a, b)) p :=
    fun ik ↦ by
      have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun b _ ↦
          (pr (a, b)).hasFDerivAt.const_mul (B_0 ik a * W_O b 0)).sub
        (hasFDerivAt_const (stackY y ik 0) p)
      have hfun : ((fun q : E ↦ ∑ a : Fin H × Fin D, ∑ b : Fin H × Fin d,
          B_0 ik a * W_O b 0 * (pr (a, b)) q) - fun _ : E ↦ stackY y ik 0) =
          fun q : E ↦ (B_0 * (Matrix.of fun r s ↦ q.ofLp (r, s)) * W_O - stackY y) ik 0 := by
        ext q; simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
          Finset.sum_mul, pr, PiLp.proj_apply]
        congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfun, sub_zero] at hd; exact hd
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun ik _ ↦ (hlin ik).pow 2).const_mul
    (1 / 2 : ℝ)
  have hfun : (fun q : E ↦ (1 / 2 : ℝ) * ∑ ik : Fin N × Fin n,
        ((B_0 * (Matrix.of fun r s ↦ q.ofLp (r, s)) * W_O - stackY y) ik 0) ^ 2) =
      fun q : E ↦ softmaxLossDense X y W_Q W_K (Matrix.of fun r s ↦ q.ofLp (r, s)) W_O := by
    ext q; rw [softmaxLossDense_def, frobNorm_sq]; dsimp only [B_0]; simp
  rw [hfun] at hd
  refine hasGradientAt_of_hasFDerivAt_euclidean hd fun ⟨r, s⟩ ↦ ?_
  have hpow : (2 : ℕ) - 1 = 1 := rfl
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, hpow, pow_one, pr, PiLp.proj_apply]
  have hsingle : ∀ ik : Fin N × Fin n,
      (∑ a : Fin H × Fin D, ∑ b : Fin H × Fin d, (B_0 ik a * W_O b 0) *
        (EuclideanSpace.single (r, s) (1 : ℝ)).ofLp (a, b)) = B_0 ik r * W_O s 0 := fun ik ↦ by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  simp_rw [hsingle]
  dsimp only [B_0, W]
  rw [Finset.mul_sum, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ik _ ↦ by simp only [Matrix.transpose_apply]; ring

/-- Differentiability of `softmaxLossDense` with respect to an unconstrained dense value matrix. -/
theorem differentiableAt_softmaxLossDense_V {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (p : EuclideanSpace ℝ ((Fin H × Fin D) × (Fin H × Fin d))) :
    DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ ((Fin H × Fin D) × (Fin H × Fin d)) ↦
        softmaxLossDense X y W_Q W_K (Matrix.of fun r s ↦ q.ofLp (r, s)) W_O) p := by
  have h := hasGradientAt_softmaxLossDense_V X y W_Q W_K W_O p
  dsimp only at h
  exact h.differentiableAt

/-- Exact `gradient` evaluation of `softmaxLossDense` with respect to an unconstrained dense value
matrix `W`. -/
theorem gradient_softmaxLossDense_V {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (p : EuclideanSpace ℝ ((Fin H × Fin D) × (Fin H × Fin d))) :
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q W_K) X
    let W : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ := Matrix.of fun r s ↦ p.ofLp (r, s)
    gradient (fun q : EuclideanSpace ℝ ((Fin H × Fin D) × (Fin H × Fin d)) ↦
        softmaxLossDense X y W_Q W_K (Matrix.of fun r s ↦ q.ofLp (r, s)) W_O) p =
      WithLp.toLp 2 fun rs ↦ (B_0ᵀ * (B_0 * W * W_O - stackY y) * W_Oᵀ) rs.1 rs.2 := by
  dsimp only
  have h := hasGradientAt_softmaxLossDense_V X y W_Q W_K W_O p
  dsimp only at h
  exact h.gradient

/-- When evaluated at `blockDiag W_V`, the dense value gradient `B_0ᵀ (B_0 W W^O - y) (W^O)ᵀ`
coincides with `gradWVDense`. -/
theorem gradWVDense_eq_dense_mul_blockDiag {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    let S := softmaxAttentionKernels X W_Q W_K
    let B_0 := featureMatrix S X
    B_0ᵀ * (B_0 * blockDiag W_V * W_O - stackY y) * W_Oᵀ = gradWVDense S X y W_V W_O := by
  dsimp only; rw [gradWVDense_def, mhBatch_eq_featureMatrix_mul_blockDiag_mul]

/-- One gradient descent step updating an unconstrained dense value matrix
`W ∈ ℝ^{(H × D) × (H × d)}` under Softmax attention. -/
def gdVStepDense {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ) : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ :=
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q W_K) X
  W - η • (B_0ᵀ * (B_0 * W * W_O - stackY y) * W_Oᵀ)

/-- Definitional expansion of `gdVStepDense`. -/
theorem gdVStepDense_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ) : gdVStepDense X y W_Q W_K W_O η W =
      let B_0 := featureMatrix (softmaxAttentionKernels X W_Q W_K) X
      W - η • (B_0ᵀ * (B_0 * W * W_O - stackY y) * W_Oᵀ) := by rfl

/-- Discrete gradient descent trajectory `t ↦ W_t` updating an unconstrained dense value matrix
under Softmax attention. -/
def gdVTrajDense {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_0 : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ) :
    ℕ → Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ
  | 0 => W_0
  | t + 1 => gdVStepDense X y W_Q W_K W_O η (gdVTrajDense X y W_Q W_K W_O η W_0 t)

@[simp] theorem gdVTrajDense_zero {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_0 : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ) :
    gdVTrajDense X y W_Q W_K W_O η W_0 0 = W_0 := by rfl

@[simp] theorem gdVTrajDense_succ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (η : ℝ)
    (W_0 : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ) (t : ℕ) :
    gdVTrajDense X y W_Q W_K W_O η W_0 (t + 1) =
      gdVStepDense X y W_Q W_K W_O η (gdVTrajDense X y W_Q W_K W_O η W_0 t) := by rfl

end DenseValueAndGradient

section ValueConvergence

/-- Sharp global linear convergence of `gdVTraj` for general multi-head (`H`-head) Softmax
Transformers when updating block-diagonal value weights `W^V`. -/
theorem softmaxLoss_gdVTraj_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η * (opNorm (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X) ^ 2 *
      opNorm W_O ^ 2) ≤ 1) (t : ℕ) :
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
    let α := minHeadOutputNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
    softmaxLoss X y W_Q0 W_K0 (gdVTraj X y W_Q0 W_K0 W_O η W_V0 t) W_O ≤
      (1 - η * α) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  dsimp only; let S := softmaxAttentionKernels X W_Q0 W_K0; let B_0 := featureMatrix S X
  let α := minHeadOutputNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
  have hα_le : α ≤ opNorm B_0 ^ 2 * opNorm W_O ^ 2 :=
    (mul_le_mul (pow_le_pow_left₀ (minHeadOutputNorm_nonneg _) (minHeadOutputNorm_le_opNorm _) 2)
      (pow_le_pow_left₀ (minRowSingularValue_nonneg _) (minRowSingularValue_le_opNorm _) 2)
      (sq_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have h1mα : 0 ≤ 1 - η * α := by nlinarith
  have hstep : ∀ W_V, softmaxLoss X y W_Q0 W_K0 (gdVStep X y W_Q0 W_K0 W_O η W_V) W_O ≤
      (1 - η * α) * softmaxLoss X y W_Q0 W_K0 W_V W_O := fun W_V ↦ by
    let G := gradWVBlock S X y W_V W_O
    rw [← softmaxLossDense_blockDiag, ← softmaxLossDense_blockDiag, softmaxLossDense_def,
      softmaxLossDense_def, gdVStep_def, blockDiag_sub, blockDiag_smul]
    refine half_frobNorm_step_le B_0 (blockDiag W_V) (blockDiag G) W_O (stackY y) hη_pos hη_le
      ?_ ?_
    · rw [gradWVDense_eq_dense_mul_blockDiag, frobNorm_sq]
      refine Finset.sum_congr rfl fun ⟨h₁, j⟩ _ ↦ Finset.sum_congr rfl fun ⟨h₂, s⟩ _ ↦ ?_
      by_cases hh : h₁ = h₂
      · subst hh; rw [blockDiag_apply_same, gradWVDense_diag_block_eq, sq]
      · simp [hh]
    · rw [← headFrobNorm_blockDiag G, ← mhBatch_eq_featureMatrix_mul_blockDiag_mul]
      exact (show α * frobNorm (mhBatch S X W_V W_O - stackY y) ^ 2 =
        (minHeadOutputNorm W_O * minRowSingularValue B_0 *
          frobNorm (mhBatch S X W_V W_O - stackY y)) ^ 2 by dsimp only [α]; ring).trans_le
        (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (minHeadOutputNorm_nonneg W_O)
          (minRowSingularValue_nonneg B_0)) (frobNorm_nonneg _))
          (minRowSingularValue_mul_norm_le_gradWVBlock S X y W_V W_O) 2)
  induction t with
  | zero => simp
  | succ k ih =>
      rw [gdVTraj_succ, pow_succ', mul_assoc]
      exact (hstep _).trans (mul_le_mul_of_nonneg_left ih h1mα)

/-- Existence of a positive stepsize `η` yielding global linear convergence of `gdVTraj` for
general multi-head (`H`-head) Softmax Transformers whenever `0 < minRowSingularValue B_0` and
`0 < minHeadOutputNorm W_O`. -/
theorem exists_softmaxLoss_gdVTraj_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 W_V0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < minHeadOutputNorm W_O) :
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
    let α := minHeadOutputNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
    0 < α ∧ ∃ η : ℝ, 0 < η ∧ η * α < 1 ∧ ∀ t : ℕ,
      softmaxLoss X y W_Q0 W_K0 (gdVTraj X y W_Q0 W_K0 W_O η W_V0 t) W_O ≤
        (1 - η * α) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  dsimp only; let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  let α := minHeadOutputNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
  have hα : 0 < α := mul_pos (sq_pos_of_pos hWO) (sq_pos_of_pos hlamB)
  have hB_op : 0 < opNorm B_0 := hlamB.trans_le (minRowSingularValue_le_opNorm B_0)
  have hO_op : 0 < opNorm W_O := hWO.trans_le (minHeadOutputNorm_le_opNorm W_O)
  let M := opNorm B_0 ^ 2 * opNorm W_O ^ 2
  have hM : 0 < M := mul_pos (sq_pos_of_pos hB_op) (sq_pos_of_pos hO_op)
  let η : ℝ := 1 / (2 * M)
  have hη : 0 < η := by positivity
  have hηM : η * M ≤ 1 := by
    dsimp only [η]; rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]; linarith
  have hα_le : α ≤ M :=
    (mul_le_mul (pow_le_pow_left₀ (minHeadOutputNorm_nonneg _) (minHeadOutputNorm_le_opNorm _) 2)
      (pow_le_pow_left₀ (minRowSingularValue_nonneg _) (minRowSingularValue_le_opNorm _) 2)
      (sq_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hηα : η * α < 1 := by
    calc η * α ≤ η * M := mul_le_mul_of_nonneg_left hα_le hη.le
      _ = 1 / 2 := by dsimp only [η]; field_simp [hM.ne']
      _ < 1 := by norm_num
  exact ⟨hα, η, hη, hηα, fun t ↦ softmaxLoss_gdVTraj_le X y W_Q0 W_K0 W_V0 W_O hη hηM t⟩

/-- Single-head (`H = 1`) specialization of `softmaxLoss_gdVTraj_le`, recovering the exact
contraction rate `α = opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2`. -/
theorem softmaxLoss_gdVTraj_le_of_one {N n D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 W_V0 : Fin 1 → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin 1 × Fin d) (Fin 1) ℝ) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η * (opNorm (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X) ^ 2 *
      opNorm W_O ^ 2) ≤ 1) (t : ℕ) :
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
    let α := opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
    softmaxLoss X y W_Q0 W_K0 (gdVTraj X y W_Q0 W_K0 W_O η W_V0 t) W_O ≤
      (1 - η * α) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  simpa only [minHeadOutputNorm_eq_of_one] using
    softmaxLoss_gdVTraj_le X y W_Q0 W_K0 W_V0 W_O hη_pos hη_le t

/-- Single-head (`H = 1`) existential specialization of `exists_softmaxLoss_gdVTraj_le` with
contraction rate `α = opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2`. -/
theorem exists_softmaxLoss_gdVTraj_le_of_one {N n D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 W_V0 : Fin 1 → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin 1 × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < opNorm W_O) :
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
    let α := opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
    0 < α ∧ ∃ η : ℝ, 0 < η ∧ η * α < 1 ∧ ∀ t : ℕ,
      softmaxLoss X y W_Q0 W_K0 (gdVTraj X y W_Q0 W_K0 W_O η W_V0 t) W_O ≤
        (1 - η * α) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  simpa only [minHeadOutputNorm_eq_of_one] using
    exists_softmaxLoss_gdVTraj_le X y W_Q0 W_K0 W_V0 W_O hlamB
      (by rwa [minHeadOutputNorm_eq_of_one])

/-- Global linear convergence of dense value-matrix gradient descent `gdVTrajDense`, recovering
the contraction rate `α = opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2` for every head count `H`. -/
theorem softmaxLoss_denseV_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_0 : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η * (opNorm (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X) ^ 2 *
      opNorm W_O ^ 2) ≤ 1) (t : ℕ) :
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
    let α := opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
    softmaxLossDense X y W_Q0 W_K0 (gdVTrajDense X y W_Q0 W_K0 W_O η W_0 t) W_O ≤
      (1 - η * α) ^ t * softmaxLossDense X y W_Q0 W_K0 W_0 W_O := by
  dsimp only; let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  let α := opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
  have hα_le : α ≤ opNorm B_0 ^ 2 * opNorm W_O ^ 2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (minRowSingularValue_nonneg B_0) (minRowSingularValue_le_opNorm B_0) 2)
      (sq_nonneg _)).trans_eq (mul_comm _ _)
  have h1mα : 0 ≤ 1 - η * α := by nlinarith
  have hstep : ∀ W, softmaxLossDense X y W_Q0 W_K0 (gdVStepDense X y W_Q0 W_K0 W_O η W) W_O ≤
      (1 - η * α) * softmaxLossDense X y W_Q0 W_K0 W W_O := fun W ↦ by
    let r := B_0 * W * W_O - stackY y; let G := B_0ᵀ * r * W_Oᵀ
    rw [softmaxLossDense_def, softmaxLossDense_def, gdVStepDense_def]
    refine half_frobNorm_step_le B_0 W G W_O (stackY y) hη_pos hη_le
      (by rw [frobNorm_sq]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ (sq _).symm) ?_
    have hfact : frobNorm G ^ 2 = frobNorm (B_0ᵀ * r) ^ 2 * opNorm W_O ^ 2 := by
      rw [opNorm_col_eq_frobNorm W_O, frobNorm_sq, frobNorm_sq, frobNorm_sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Finset.mul_sum,
          mul_pow]
    rw [hfact]
    exact (show α * frobNorm r ^ 2 = (minRowSingularValue B_0 * frobNorm r) ^ 2 * opNorm W_O ^ 2
      by dsimp only [α]; ring).trans_le (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (minRowSingularValue_nonneg B_0) (frobNorm_nonneg r))
          (minRowSingularValue_mul_frobNorm_le_transpose_mul B_0 r) 2) (sq_nonneg _))
  induction t with
  | zero => simp
  | succ k ih =>
      rw [gdVTrajDense_succ, pow_succ', mul_assoc]
      exact (hstep _).trans (mul_le_mul_of_nonneg_left ih h1mα)

/-- Existence of a positive stepsize `η` yielding global linear convergence of `gdVTrajDense` at
the rate `opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2` whenever `0 < minRowSingularValue B_0`
and `0 < opNorm W_O`. -/
theorem exists_softmaxLoss_denseV_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K0 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_0 : Matrix (Fin H × Fin D) (Fin H × Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (hlamB : 0 < minRowSingularValue (featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X))
    (hWO : 0 < opNorm W_O) :
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
    let α := opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
    0 < α ∧ ∃ η : ℝ, 0 < η ∧ η * α < 1 ∧ ∀ t : ℕ,
      softmaxLossDense X y W_Q0 W_K0 (gdVTrajDense X y W_Q0 W_K0 W_O η W_0 t) W_O ≤
        (1 - η * α) ^ t * softmaxLossDense X y W_Q0 W_K0 W_0 W_O := by
  dsimp only; let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
  let α := opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
  have hα : 0 < α := mul_pos (sq_pos_of_pos hWO) (sq_pos_of_pos hlamB)
  have hB_op : 0 < opNorm B_0 := hlamB.trans_le (minRowSingularValue_le_opNorm B_0)
  let M := opNorm B_0 ^ 2 * opNorm W_O ^ 2
  have hM : 0 < M := mul_pos (sq_pos_of_pos hB_op) (sq_pos_of_pos hWO)
  let η : ℝ := 1 / (2 * M)
  have hη : 0 < η := by positivity
  have hηM : η * M ≤ 1 := by
    dsimp only [η]; rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]; linarith
  have hα_le : α ≤ M :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (minRowSingularValue_nonneg B_0)
      (minRowSingularValue_le_opNorm B_0) 2) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hηα : η * α < 1 := by
    calc η * α ≤ η * M := mul_le_mul_of_nonneg_left hα_le hη.le
      _ = 1 / 2 := by dsimp only [η]; field_simp [hM.ne']
      _ < 1 := by norm_num
  exact ⟨hα, η, hη, hηα, fun t ↦ softmaxLoss_denseV_le X y W_Q0 W_K0 W_0 W_O hη hηM t⟩

private lemma two_head_B0_norm_eq :
    let X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let W_Q0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_Q0) X
    softmaxKernel (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 ∧
    opNorm B_0 ^ 2 = 2 ∧ minRowSingularValue B_0 = opNorm B_0 := by
  let X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let W_Q0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_Q0) X
  have hS : softmaxKernel (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    rw [softmaxKernel_apply, softmaxMatrix_apply]; simp [softmaxScore_apply]
  have hB_entry : ∀ h : Fin 2, B_0 (0, 0) (h, 0) = 1 := fun h ↦ by
    dsimp only [B_0]; rw [featureMatrix_apply, softmaxAttentionKernels_apply, Matrix.mul_apply,
      Fin.sum_univ_one]
    change softmaxKernel (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (X 0 0 0) = 1
    rw [hS]; simp [X]
  have hB_op_sq : opNorm B_0 ^ 2 = 2 := by
    have hf : frobNorm B_0 ^ 2 = 2 := by
      rw [frobNorm_sq, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, Fintype.sum_prod_type, Fin.sum_univ_two, hB_entry]; norm_num
    refine le_antisymm
      ((pow_le_pow_left₀ (opNorm_nonneg _) (opNorm_le_frobNorm _) 2).trans_eq hf) ?_
    have hentry : (B_0 * B_0ᵀ) (0, 0) (0, 0) = 2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply, hB_entry]; norm_num
    have h1 := abs_apply_le_opNorm (B_0 * B_0ᵀ) (0, 0) (0, 0)
    rw [hentry, abs_of_pos (by norm_num)] at h1
    have h2 := opNorm_mul_le B_0 B_0ᵀ; rw [opNorm_transpose] at h2; nlinarith [h1.trans h2]
  have hB_min : minRowSingularValue B_0 = opNorm B_0 := by
    rw [minRowSingularValue_def, Fintype.card_prod, Fintype.card_fin]
    simpa [← largestSingularValue_def] using largestSingularValue_eq_opNorm B_0
  exact ⟨hS, hB_op_sq, hB_min⟩

/-- Multi-head (`H = 2`) counterexample showing that under block-diagonal value updates `gdVTraj`,
the literal contraction rate `α_lit = opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2` fails at step
`1` for every `η > 0`, and no `η > 0` with `η * α_lit < 1` satisfies the literal contraction bound
for all `t`, even though `η = 1 / 4` satisfies both `η * α_lit < 1` and
`η * (opNorm B_0 ^ 2 * opNorm W_O ^ 2) ≤ 1`. -/
theorem thm_wv_multihead_rate_counterexample :
    ∃ (X y : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (W_Q0 W_K0 W_V0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
      let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
      let α_lit := opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
      0 < minRowSingularValue B_0 ∧ 0 < opNorm W_O ∧ 0 < α_lit ∧
      (1 / 4 : ℝ) * α_lit < 1 ∧ (1 / 4 : ℝ) * (opNorm B_0 ^ 2 * opNorm W_O ^ 2) ≤ 1 ∧
      (∀ {η : ℝ}, 0 < η →
        (1 - η * α_lit) ^ 1 * softmaxLoss X y W_Q0 W_K0 W_V0 W_O <
          softmaxLoss X y W_Q0 W_K0 (gdVTraj X y W_Q0 W_K0 W_O η W_V0 1) W_O) ∧
      ¬ ∃ η : ℝ, 0 < η ∧ η * α_lit < 1 ∧ ∀ t : ℕ,
        softmaxLoss X y W_Q0 W_K0 (gdVTraj X y W_Q0 W_K0 W_O η W_V0 t) W_O ≤
          (1 - η * α_lit) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  let X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let W_Q0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
  let W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ := Matrix.of fun (h, _) _ ↦ if h = 0 then 1 else 0
  refine ⟨X, X, W_Q0, W_Q0, W_Q0, W_O, ?_⟩
  rcases two_head_B0_norm_eq with ⟨hS, hB_op_sq, hB_min⟩
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_Q0) X
  have hWO_op : opNorm W_O = 1 := by
    rw [opNorm_col_eq_frobNorm]; refine (sq_eq_sq₀ (frobNorm_nonneg W_O) zero_le_one).mp ?_
    rw [frobNorm_sq, Fintype.sum_prod_type]; simp [W_O]
  have hloss0 : softmaxLoss X X W_Q0 W_Q0 W_Q0 W_O = 1 / 2 := by
    rw [softmaxLoss_def, Fin.sum_univ_one, frobNorm_sq]
    simp [softmaxMH_def, mhSample_eq_sum_heads, W_Q0, X]
  have hstep1 : ∀ η : ℝ,
      softmaxLoss X X W_Q0 W_Q0 (gdVTraj X X W_Q0 W_Q0 W_O η W_Q0 1) W_O =
        (1 / 2 : ℝ) * (η - 1) ^ 2 := fun η ↦ by
    let V1 := gdVTraj X X W_Q0 W_Q0 W_O η W_Q0 1
    have hV1_0 : V1 0 0 0 = η := by
      rw [show V1 0 0 0 = (gdVStep X X W_Q0 W_Q0 W_O η W_Q0) 0 0 0 from rfl, gdVStep_apply,
        Matrix.sub_apply, Matrix.smul_apply, gradWVBlock_def]
      simp only [W_Q0, Pi.zero_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_one,
        Matrix.mul_apply, Matrix.transpose_apply, softmaxAttentionKernels_apply,
        mhSample_eq_sum_heads, zero_sub, headOutput_apply, W_O, ↓reduceIte, X, Matrix.neg_apply,
        Matrix.of_apply, hS, Matrix.zero_mul, Finset.sum_const_zero, mul_zero]
      ring
    have hMH1 : softmaxMH (X 0) W_Q0 W_Q0 V1 W_O 0 0 = η := by
      rw [softmaxMH_def, mhSample_eq_sum_heads, Matrix.sum_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, headOutput_apply, W_O, Fin.isValue,
        ↓reduceIte, one_ne_zero, mul_zero, add_zero, X, W_Q0, Pi.zero_apply, Matrix.of_apply,
        hV1_0, hS]
      ring
    rw [softmaxLoss_def, Fin.sum_univ_one, frobNorm_sq]
    change (1 / 2 : ℝ) * ∑ _k : Fin 1,
        ∑ _c : Fin 1, (softmaxMH (X 0) W_Q0 W_Q0 V1 W_O 0 0 - X 0 0 0) ^ 2 =
      (1 / 2 : ℝ) * (η - 1) ^ 2
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hMH1]; simp only [X, Matrix.of_apply]
  have hstrict : ∀ {η : ℝ}, 0 < η →
      (1 - η * (opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2)) ^ 1 *
          softmaxLoss X X W_Q0 W_Q0 W_Q0 W_O <
        softmaxLoss X X W_Q0 W_Q0 (gdVTraj X X W_Q0 W_Q0 W_O η W_Q0 1) W_O := fun {η} hη ↦ by
    rw [hB_min, hWO_op, hloss0, hstep1]
    have hα : opNorm B_0 ^ 2 = 2 := hB_op_sq
    nlinarith [sq_pos_of_pos hη]
  dsimp only
  refine ⟨?_, by rw [hWO_op]; norm_num, ?_, ?_, ?_, hstrict, ?_⟩
  · rw [hB_min]; nlinarith [opNorm_nonneg B_0, hB_op_sq]
  · rw [hB_min, hWO_op]; nlinarith [hB_op_sq]
  · rw [hB_min, hWO_op]; nlinarith [hB_op_sq]
  · rw [hWO_op]; nlinarith [hB_op_sq]
  · rintro ⟨η, hη, _, hconv⟩
    linarith [hstrict hη, hconv 1]

/-- Strengthened multi-head (`H = 2`) counterexample with **every** head slice nonzero
(`W_O = (1, 1)ᵀ`, so `0 < minHeadOutputNorm W_O = 1`): even when `0 < minHeadOutputNorm W_O` and
`η = 1 / 8` satisfies `η * α_lit < 1` and `η * (opNorm B_0 ^ 2 * opNorm W_O ^ 2) ≤ 1`, the
literal `opNorm W_O ^ 2` contraction inequality fails at step `1` for every `η > 0`. -/
theorem thm_wv_multihead_rate_counterexample_nonzero_heads :
    ∃ (X y : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (W_Q0 W_K0 W_V0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
      let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_K0) X
      let α_lit := opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2
      0 < minRowSingularValue B_0 ∧ 0 < minHeadOutputNorm W_O ∧ 0 < α_lit ∧
      (1 / 8 : ℝ) * α_lit < 1 ∧ (1 / 8 : ℝ) * (opNorm B_0 ^ 2 * opNorm W_O ^ 2) ≤ 1 ∧
      (∀ {η : ℝ}, 0 < η →
        (1 - η * α_lit) ^ 1 * softmaxLoss X y W_Q0 W_K0 W_V0 W_O <
          softmaxLoss X y W_Q0 W_K0 (gdVTraj X y W_Q0 W_K0 W_O η W_V0 1) W_O) ∧
      ¬ ∃ η : ℝ, 0 < η ∧ η * α_lit < 1 ∧ ∀ t : ℕ,
        softmaxLoss X y W_Q0 W_K0 (gdVTraj X y W_Q0 W_K0 W_O η W_V0 t) W_O ≤
          (1 - η * α_lit) ^ t * softmaxLoss X y W_Q0 W_K0 W_V0 W_O := by
  let X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let W_Q0 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
  let W_O : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨X, X, W_Q0, W_Q0, W_Q0, W_O, ?_⟩
  rcases two_head_B0_norm_eq with ⟨hS, hB_op_sq, hB_min⟩
  let B_0 := featureMatrix (softmaxAttentionKernels X W_Q0 W_Q0) X
  have hWO_op_sq : opNorm W_O ^ 2 = 2 := by
    rw [opNorm_col_eq_frobNorm, frobNorm_sq, Fintype.sum_prod_type]
    simp [W_O]
  have hWO_min : minHeadOutputNorm W_O = 1 := by
    have hhead : ∀ h : Fin 2, opNorm (headOutput W_O h) = 1 := fun h ↦ by
      rw [opNorm_col_eq_frobNorm]; refine (sq_eq_sq₀ (frobNorm_nonneg _) zero_le_one).mp ?_
      rw [frobNorm_sq]; simp [W_O, headOutput_apply]
    exact le_antisymm ((minHeadOutputNorm_le W_O 0).trans_eq (hhead 0))
      (le_minHeadOutputNorm (by decide) W_O fun h ↦ (hhead h).ge)
  have hloss0 : softmaxLoss X X W_Q0 W_Q0 W_Q0 W_O = 1 / 2 := by
    rw [softmaxLoss_def, Fin.sum_univ_one, frobNorm_sq]
    simp [softmaxMH_def, mhSample_eq_sum_heads, W_Q0, X]
  have hstep1 : ∀ η : ℝ,
      softmaxLoss X X W_Q0 W_Q0 (gdVTraj X X W_Q0 W_Q0 W_O η W_Q0 1) W_O =
        (1 / 2 : ℝ) * (2 * η - 1) ^ 2 := fun η ↦ by
    let V1 := gdVTraj X X W_Q0 W_Q0 W_O η W_Q0 1
    have hV1_h : ∀ h : Fin 2, V1 h 0 0 = η := fun h ↦ by
      rw [show V1 h 0 0 = (gdVStep X X W_Q0 W_Q0 W_O η W_Q0) h 0 0 from rfl, gdVStep_apply,
        Matrix.sub_apply, Matrix.smul_apply, gradWVBlock_def]
      simp only [W_Q0, Pi.zero_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_one,
        Matrix.mul_apply, Matrix.transpose_apply, softmaxAttentionKernels_apply,
        mhSample_eq_sum_heads, zero_sub, headOutput_apply, W_O, X, Matrix.neg_apply,
        Matrix.of_apply, hS, Matrix.zero_mul, Finset.sum_const_zero, mul_zero]
      ring
    have hMH1 : softmaxMH (X 0) W_Q0 W_Q0 V1 W_O 0 0 = 2 * η := by
      rw [softmaxMH_def, mhSample_eq_sum_heads, Matrix.sum_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, headOutput_apply, W_O, X, W_Q0, Pi.zero_apply,
        Matrix.of_apply, hV1_h 0, hV1_h 1, hS]
      ring
    rw [softmaxLoss_def, Fin.sum_univ_one, frobNorm_sq]
    change (1 / 2 : ℝ) * ∑ _k : Fin 1,
        ∑ _c : Fin 1, (softmaxMH (X 0) W_Q0 W_Q0 V1 W_O 0 0 - X 0 0 0) ^ 2 =
      (1 / 2 : ℝ) * (2 * η - 1) ^ 2
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hMH1]; simp only [X, Matrix.of_apply]
  have hstrict : ∀ {η : ℝ}, 0 < η →
      (1 - η * (opNorm W_O ^ 2 * minRowSingularValue B_0 ^ 2)) ^ 1 *
          softmaxLoss X X W_Q0 W_Q0 W_Q0 W_O <
        softmaxLoss X X W_Q0 W_Q0 (gdVTraj X X W_Q0 W_Q0 W_O η W_Q0 1) W_O := fun {η} hη ↦ by
    rw [hB_min, hloss0, hstep1]
    have : opNorm W_O ^ 2 * opNorm B_0 ^ 2 = 4 := by rw [hWO_op_sq, hB_op_sq]; norm_num
    nlinarith [sq_pos_of_pos hη]
  dsimp only
  refine ⟨?_, by rw [hWO_min]; norm_num, ?_, ?_, ?_, hstrict, ?_⟩
  · rw [hB_min]; nlinarith [opNorm_nonneg B_0, hB_op_sq]
  · rw [hB_min, hWO_op_sq, hB_op_sq]; norm_num
  · rw [hB_min, hWO_op_sq, hB_op_sq]; norm_num
  · rw [hWO_op_sq, hB_op_sq]; norm_num
  · rintro ⟨η, hη, _, hconv⟩
    linarith [hstrict hη, hconv 1]

end ValueConvergence

end Papers.arxiv_2411_07538
