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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2411_07538.GaussianLemmas
import Papers.arxiv_2411_07538.GaussianLipschitz
import Papers.arxiv_2411_07538.SoftmaxGradients
import Papers.arxiv_2411_07538.SoftmaxLipschitz
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Query-Only Gradient Descent Dynamics: Gaussian Convergence vs. Softmax Vanishing Gradients

This module formalizes the query-only (`W^Q`) gradient descent results in Song et al.
(`arXiv:2411.07538v1`, Section 3.2, Appendix 1.4, and Appendix 1.5) under standard Lean axioms,
contrasting linear global convergence for Gaussian kernel attention against stationary-point
descent and vanishing gradients for Softmax kernel attention.

## Main declarations

- Joint `(W^Q, W^K, W^V)` Gaussian gradient smoothness (`\label{lemma:gaussiangap}`(2)):
  `lipschitz_gaussianLoss_grad_QKV`.
- Score-Jacobian multi-head rank obstruction and initialization counterexample:
  `minRowSingularValue_gaussianScoreJacAllWQ_eq_zero`, `thm_Q_initial_cond_counterexample`.
- Repaired Gaussian `W^Q` global linear convergence: `gaussianWQInitBound`,
  `gaussianWQInitBound_pos`, `gaussianLoss_gdGaussianQTraj_le`.
- Softmax `W^Q` bounded-trajectory descent inequality: `softmaxLoss_gdSoftmaxQTraj_descent`.
- Softmax vanishing-gradient counterexample: `softmaxVanishingX`, `softmaxVanishingWV`,
  `softmaxVanishingWO`, `softmaxVanishingWQ0`, `softmaxVanishingWK0`, `softmaxVanishingY`,
  `softmaxVanishingMatchedY`, `softmaxVanishing_scoreGrad_eq_zero`,
  `softmaxVanishing_gradWQ_eq_zero`, `softmaxVanishing_gdSoftmaxQTraj_const`,
  `softmaxLoss_gdSoftmaxQTraj_softmaxVanishingY`,
  `softmaxVanishing_nonoptimal_and_init_satisfied`, `softmaxVanishing_literal_init_satisfied`.

## Source correspondence

- Appendix 1.4 (`\label{lemma:gaussiangap}`(2)): `lipschitz_gaussianLoss_grad_QKV`.
- Section 3.2 (`\label{thm:Q}`(1), `\label{eq:initialQ}`, `\label{eq:Gaussian_w_q}`) and
  Appendix 1.5 (`\label{qinduction}`, `\label{eq:iniq}`): `gaussianWQInitBound`,
  `gaussianLoss_gdGaussianQTraj_le`.
- Section 3.2 (`\label{thm:Q}`(2)) and Appendix 1.5: `softmaxLoss_gdSoftmaxQTraj_descent`.
- Section 3.2 (`\label{eq:equalloss}`): `softmaxVanishing_scoreGrad_eq_zero`,
  `softmaxVanishing_gradWQ_eq_zero`, `softmaxVanishing_gdSoftmaxQTraj_const`,
  `softmaxVanishing_nonoptimal_and_init_satisfied`, `softmaxVanishing_literal_init_satisfied`.

## Formalization notes

1. In `\label{thm:Q}`(1), the main-text initialization condition `\label{eq:initialQ}` (with
   `\nu' = 1 / 8` from Appendix 1.5) omits the `\delta_h^2` factor present in the Appendix 1.5
   derivation `\label{eq:iniq}`. `thm_Q_initial_cond_counterexample` constructs a non-degenerate
   `1 × 1` single-head Gaussian Transformer (`N = n = H = D = d = 1`) satisfying literal
   `\label{eq:initialQ}` with `\nu' = 1 / 8` (under both `σ_max(W_0^V)` and
   `(2 / 3) (1 + σ_max(W_0^V))` conventions) whose Gaussian objective remains bounded below by
   `(1 / 2) δ^4 > 0` for all stepsizes and iterations. `gaussianLoss_gdGaussianQTraj_le` proves
   the sharp repaired linear convergence result under `gaussianWQInitBound`.
2. In `\label{thm:Q}`, `\delta_h` is written with the full score Jacobian
   `\partial C / \partial W_h^Q` in the main text and the per-head score Jacobian
   `\partial C_h / \partial W_h^Q` in Appendix 1.5. The theorem
   `minRowSingularValue_gaussianScoreJacAllWQ_eq_zero` shows that the full Jacobian has
   identically zero rows on heads `h' ≠ h` whenever `2 ≤ H`, so per-head `gaussianScoreJacWQ`
   is required.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace Gradient

namespace Papers.arxiv_2411_07538

/-! ### 1. Auxiliary Norm, Singular-Value, and Segment-Descent Helpers -/

section Helpers

private lemma exp_five_le : Real.exp 5 ≤ 1024 := by
  have h_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h2 : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h3 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  rw [show (5 : ℝ) = (10 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h_half 10).trans (by norm_num)

private lemma frobNorm_card_one {p q : Type*} [Fintype p] [Fintype q]
    (hp : Fintype.card p = 1) (hq : Fintype.card q = 1) (A : Matrix p q ℝ) (i₀ : p) (j₀ : q) :
    frobNorm A = |A i₀ j₀| := by
  have : Subsingleton p := Fintype.card_le_one_iff_subsingleton.mp hp.le
  have : Subsingleton q := Fintype.card_le_one_iff_subsingleton.mp hq.le
  refine (sq_eq_sq₀ (frobNorm_nonneg A) (abs_nonneg _)).mp ?_
  rw [frobNorm_sq, sq_abs, Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · intro j _ hne; exact absurd (Subsingleton.elim j j₀) hne
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  · intro i _ hne; exact absurd (Subsingleton.elim i i₀) hne
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

private lemma opNorm_card_one {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (hp : Fintype.card p = 1) (hq : Fintype.card q = 1) (A : Matrix p q ℝ) (i₀ : p) (j₀ : q) :
    opNorm A = |A i₀ j₀| :=
  le_antisymm ((opNorm_le_frobNorm A).trans_eq (frobNorm_card_one hp hq A i₀ j₀))
    (abs_apply_le_opNorm A i₀ j₀)

private lemma minRowSingularValue_card_one {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (hp : Fintype.card p = 1) (hq : Fintype.card q = 1) (A : Matrix p q ℝ) (i₀ : p) (j₀ : q) :
    minRowSingularValue A = |A i₀ j₀| := by
  rw [minRowSingularValue_def, hp, Nat.sub_self, ← largestSingularValue_def,
    largestSingularValue_eq_opNorm, opNorm_card_one hp hq A i₀ j₀]

private lemma le_minRowSingularValue_of_mul_transpose_eq_one {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Nonempty p]
    (A B : Matrix p q ℝ) (hinv : B * Aᵀ = 1) (hB : 0 < frobNorm B) :
    1 / frobNorm B ≤ minRowSingularValue A := by
  let T : EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ q := Matrix.toEuclideanLin Aᵀ
  have hcard : 0 < Fintype.card p := Fintype.card_pos
  have hidx : Fintype.card p - 1 < Module.finrank ℝ (EuclideanSpace ℝ p) := by
    rw [finrank_euclideanSpace]; omega
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) := ⟨Fintype.card p - 1, hidx⟩
  let v : EuclideanSpace ℝ p := T.rightSingularBasis idx
  have hv : ‖v‖ = 1 := T.rightSingularBasis.norm_eq_one idx
  have hadj : T.singularValues (Fintype.card p - 1) = minRowSingularValue A := by
    have hT : T = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; simp [T]
    rw [hT, LinearMap.singularValues_adjoint, minRowSingularValue_def]
  let r : Matrix p (Fin 1) ℝ := Matrix.of fun i _ ↦ v.ofLp i
  have hr : frobNorm r = 1 := by
    rw [← hv]; refine (sq_eq_sq₀ (frobNorm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobNorm_sq, EuclideanSpace.norm_sq_eq]; simp [r, Real.norm_eq_abs, sq_abs]
  have hAr : frobNorm (Aᵀ * r) = minRowSingularValue A := by
    rw [← hadj, ← T.norm_apply_rightSingularBasis idx]
    refine (sq_eq_sq₀ (frobNorm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobNorm_sq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [T, v, r, Matrix.mul_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have h1 : 1 ≤ frobNorm B * minRowSingularValue A := by
    calc (1 : ℝ) = frobNorm ((1 : Matrix p p ℝ) * r) := by rw [Matrix.one_mul, hr]
      _ = frobNorm (B * (Aᵀ * r)) := by rw [← hinv, Matrix.mul_assoc]
      _ ≤ frobNorm B * frobNorm (Aᵀ * r) := frobNorm_mul_le B (Aᵀ * r)
      _ = frobNorm B * minRowSingularValue A := by rw [hAr]
  rwa [div_le_iff₀ hB, mul_comm]

private lemma dims_pos_of_minAbsEntry_valueStackMatrix_pos {N n H D d : ℕ}
    {X : Fin N → Matrix (Fin n) (Fin D) ℝ} {W_V : Fin H → Matrix (Fin D) (Fin d) ℝ}
    {W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ}
    (hV : 0 < minAbsEntry (valueStackMatrix X W_V * W_O)) :
    1 ≤ N ∧ 1 ≤ H ∧ 1 ≤ n ∧ 1 ≤ d := by
  have hNHn : Nonempty (Fin N × Fin H × Fin n × Fin 1) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : IsEmpty ((Fin N × Fin H × Fin n) × Fin 1) :=
      ⟨fun ⟨⟨i, h, k⟩, c⟩ ↦ hemp.false (i, h, k, c)⟩
    rw [minAbsEntry_def, Set.range_eq_empty] at hV; simp at hV
  rcases hNHn with ⟨i₀, h₀, k₀, c₀⟩
  refine ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt i₀.isLt),
    Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h₀.isLt),
    Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt k₀.isLt), ?_⟩
  by_contra hd0
  have hd_zero : d = 0 := by omega
  subst hd_zero
  have hle := minAbsEntry_le (valueStackMatrix X W_V * W_O) (i₀, h₀, k₀) c₀
  have hz : (valueStackMatrix X W_V * W_O) (i₀, h₀, k₀) c₀ = 0 := by rw [Matrix.mul_apply]; simp
  rw [hz, abs_zero] at hle; linarith

private lemma opNorm_unpackHead_segment_le {H D d : ℕ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin H × Fin D × Fin d)} {B_Q : ℝ}
    (hp₁ : ∀ h, opNorm (unpackHead p₁ h) ≤ B_Q) (hp₂ : ∀ h, opNorm (unpackHead p₂ h) ≤ B_Q)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : Fin H) :
    opNorm (unpackHead (p₁ + s • (p₂ - p₁)) h) ≤ B_Q := by
  have hlin : unpackHead (p₁ + s • (p₂ - p₁)) h =
      (1 - s) • unpackHead p₁ h + s • unpackHead p₂ h := by
    ext r c; simp [unpackHead_def]; ring
  rw [hlin]
  calc opNorm ((1 - s) • unpackHead p₁ h + s • unpackHead p₂ h)
      ≤ opNorm ((1 - s) • unpackHead p₁ h) + opNorm (s • unpackHead p₂ h) := opNorm_add_le _ _
    _ = (1 - s) * opNorm (unpackHead p₁ h) + s * opNorm (unpackHead p₂ h) := by
        rw [opNorm_smul, opNorm_smul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
    _ ≤ (1 - s) * B_Q + s * B_Q :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁ h) (by linarith [hs.2]))
          (mul_le_mul_of_nonneg_left (hp₂ h) hs.1)
    _ = B_Q := by ring

private lemma gd_wq_step_descent {H D d : ℕ}
    (loss : (Fin H → Matrix (Fin D) (Fin d) ℝ) → ℝ)
    (gradWQ : (Fin H → Matrix (Fin D) (Fin d) ℝ) → Fin H → Matrix (Fin D) (Fin d) ℝ)
    (hdiff : ∀ p : EuclideanSpace ℝ (Fin H × Fin D × Fin d),
      DifferentiableAt ℝ (fun q ↦ loss (unpackHead q)) p)
    (hgrad : ∀ p : EuclideanSpace ℝ (Fin H × Fin D × Fin d),
      gradient (fun q ↦ loss (unpackHead q)) p = packHead (gradWQ (unpackHead p)))
    {B_Q C η : ℝ} (hC : 0 < C) (hη0 : 0 < η) (hη : η ≤ 1 / C)
    (hlip : ∀ p₁ p₂ : EuclideanSpace ℝ (Fin H × Fin D × Fin d),
      (∀ h, opNorm (unpackHead p₁ h) ≤ B_Q) → (∀ h, opNorm (unpackHead p₂ h) ≤ B_Q) →
      ‖gradient (fun q ↦ loss (unpackHead q)) p₁ -
        gradient (fun q ↦ loss (unpackHead q)) p₂‖ ≤ C * ‖p₁ - p₂‖)
    (W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ) (hQ : ∀ h, opNorm (W_Q h) ≤ B_Q)
    (hQ_next : ∀ h, opNorm (W_Q h - η • gradWQ W_Q h) ≤ B_Q) :
    loss (fun h ↦ W_Q h - η • gradWQ W_Q h) ≤
      loss W_Q - (η / 2) * headFrobNorm (gradWQ W_Q) ^ 2 := by
  let f : EuclideanSpace ℝ (Fin H × Fin D × Fin d) → ℝ := fun q ↦ loss (unpackHead q)
  let x := packHead W_Q
  let y := packHead (fun h ↦ W_Q h - η • gradWQ W_Q h)
  let g := packHead (gradWQ W_Q)
  have hx : ∀ h, opNorm (unpackHead x h) ≤ B_Q := fun h ↦ by rw [unpackHead_packHead]; exact hQ h
  have hy : ∀ h, opNorm (unpackHead y h) ≤ B_Q := fun h ↦ by
    rw [unpackHead_packHead]; exact hQ_next h
  have hstep := descent_lemma_of_segment_lipschitz (f := f) (x := x) (y := y) (C := C)
    (fun s _ ↦ hdiff _) (fun s hs ↦ hlip _ x (opNorm_unpackHead_segment_le hx hy hs) hx)
  have hyx : y - x = -(η • g) := by
    dsimp only [x, y, g]; rw [← packHead_sub, ← packHead_smul]; ext ⟨h, r, s⟩; simp [packHead_def]
  have hgf : gradient f x = g := by dsimp only [f, x, g]; rw [hgrad, unpackHead_packHead]
  have hCη : C * η ≤ 1 := by rwa [le_div_iff₀ hC, mul_comm] at hη
  have hfx : f x = loss W_Q := by dsimp only [f, x]; rw [unpackHead_packHead]
  have hfy : f y = loss (fun h ↦ W_Q h - η • gradWQ W_Q h) := by
    dsimp only [f, y]; rw [unpackHead_packHead]
  rw [hfx, hfy, hgf, hyx, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0, mul_pow,
    norm_packHead (gradWQ W_Q)] at hstep
  have hquad : (C * η - 1) * (η / 2) * headFrobNorm (gradWQ W_Q) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  linarith

private lemma headFrobNorm_gaussianGradWQ_le_of_ball {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {B_Q : ℝ} (hQ : ∀ h, opNorm (W_Q h) ≤ B_Q) :
    headFrobNorm (gaussianGradWQ X y W_Q W_K W_V W_O) ≤
      (Real.sqrt H * Real.sqrt (2 * n) * frobNorm (stackX X) ^ 3 * opNorm W_O *
        opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + opNorm (blockDiag W_K) ^ 2)) *
        frobNorm (gaussianMHBatch X W_Q W_K W_V W_O - stackY y) := by
  let B_K := opNorm (blockDiag W_K)
  let M_h := Real.sqrt (2 * n) * frobNorm (stackX X) ^ 3 * opNorm W_O *
    opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + B_K ^ 2)
  let E := frobNorm (gaussianMHBatch X W_Q W_K W_V W_O - stackY y)
  have hM0 : 0 ≤ M_h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _)) (opNorm_nonneg _))
    (Real.sqrt_nonneg _)
  have hE0 : 0 ≤ E := frobNorm_nonneg _
  have hper_head : ∀ h : Fin H,
      frobNorm (gaussianGradWQ X y W_Q W_K W_V W_O h) ≤ M_h * E := fun h ↦ by
    refine (frobNorm_gaussianGradWQ_le (by omega) X y W_Q W_K W_V W_O h).trans
      (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (Real.sqrt_nonneg _) hM0).mp ?_) hE0)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hdiv : (2 * (n : ℝ)) / (d : ℝ) ≤ 2 * (n : ℝ) :=
      div_le_self (by positivity) (Nat.one_le_cast.mpr hd)
    have hrad : opNorm (W_Q h) ^ 2 + opNorm (W_K h) ^ 2 ≤ B_Q ^ 2 + B_K ^ 2 :=
      add_le_add (pow_le_pow_left₀ (opNorm_nonneg _) (hQ h) 2)
        (pow_le_pow_left₀ (opNorm_nonneg _) (opNorm_le_opNorm_blockDiag W_K h) 2)
    have hsum_x6 : ∑ i : Fin N, frobNorm (X i) ^ 6 ≤ frobNorm (stackX X) ^ 6 := by
      calc ∑ i : Fin N, frobNorm (X i) ^ 6
          = ∑ i : Fin N, frobNorm (X i) ^ 2 * frobNorm (X i) ^ 4 :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i : Fin N, frobNorm (X i) ^ 2 * frobNorm (stackX X) ^ 4 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_le_frobNorm_stackX X i) 4)
              (sq_nonneg _)
        _ = frobNorm (stackX X) ^ 6 := by rw [← Finset.sum_mul, ← frobNorm_stackX_sq]; ring
    calc ∑ i : Fin N, (Real.sqrt (2 * n / d) * frobNorm (X i) ^ 3 * opNorm W_O *
            opNorm (blockDiag W_V) * Real.sqrt (opNorm (W_Q h) ^ 2 + opNorm (W_K h) ^ 2)) ^ 2
        ≤ ∑ i : Fin N, (Real.sqrt (2 * n) * frobNorm (X i) ^ 3 * opNorm W_O *
            opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + B_K ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _)) (opNorm_nonneg _))
              (Real.sqrt_nonneg _))
            (mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiv)
                    (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _)) (opNorm_nonneg _))
              (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
                (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _)) (opNorm_nonneg _))) 2
      _ = (Real.sqrt (2 * n) * opNorm W_O * opNorm (blockDiag W_V) *
            Real.sqrt (B_Q ^ 2 + B_K ^ 2)) ^ 2 * ∑ i : Fin N, frobNorm (X i) ^ 6 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Real.sqrt (2 * n) * opNorm W_O * opNorm (blockDiag W_V) *
            Real.sqrt (B_Q ^ 2 + B_K ^ 2)) ^ 2 * frobNorm (stackX X) ^ 6 :=
          mul_le_mul_of_nonneg_left hsum_x6 (sq_nonneg _)
      _ = M_h ^ 2 := by dsimp only [M_h]; ring
  have htot0 : 0 ≤ (Real.sqrt H * Real.sqrt (2 * n) * frobNorm (stackX X) ^ 3 * opNorm W_O *
      opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + B_K ^ 2)) * E :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _))
      (opNorm_nonneg _)) (Real.sqrt_nonneg _)) hE0
  refine (sq_le_sq₀ (headFrobNorm_nonneg _) htot0).mp ?_
  rw [headFrobNorm_sq]
  calc ∑ h : Fin H, frobNorm (gaussianGradWQ X y W_Q W_K W_V W_O h) ^ 2
      ≤ ∑ _h : Fin H, (M_h * E) ^ 2 :=
        Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hper_head h) 2
    _ = ((Real.sqrt H * M_h) * E) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
        ring
    _ = ((Real.sqrt H * Real.sqrt (2 * n) * frobNorm (stackX X) ^ 3 * opNorm W_O *
          opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + B_K ^ 2)) * E) ^ 2 := by
        dsimp only [M_h]; ring

end Helpers

section GaussianGap

private lemma contDiff_gaussianLoss_QKV {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d) ↦
      gaussianLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) := by
  let E := EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)
  have hproj : ∀ idx : Fin 3 × Fin H × Fin D × Fin d, ContDiff ℝ 2 (fun q : E ↦ q.ofLp idx) :=
    fun idx ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 × Fin H × Fin D × Fin d ↦ ℝ) idx).contDiff
  have hQ : ∀ h r s, ContDiff ℝ 2 (fun q : E ↦ unpackQ q h r s) := fun h r s ↦ by
    simpa [unpackQ_def] using hproj (0, h, r, s)
  have hK : ∀ h r s, ContDiff ℝ 2 (fun q : E ↦ unpackK q h r s) := fun h r s ↦ by
    simpa [unpackK_def] using hproj (1, h, r, s)
  have hV : ∀ h r s, ContDiff ℝ 2 (fun q : E ↦ unpackV q h r s) := fun h r s ↦ by
    simpa [unpackV_def] using hproj (2, h, r, s)
  have hsc : ∀ i h k j, ContDiff ℝ 2 (fun q : E ↦
      gaussianScore (X i) (unpackQ q h) (unpackK q h) k j) := fun i h k j ↦ by
    have hfun : (fun q : E ↦ gaussianScore (X i) (unpackQ q h) (unpackK q h) k j) =
        fun q : E ↦ -(2 * Real.sqrt d)⁻¹ * ∑ s : Fin d,
          ((∑ r : Fin D, X i k r * unpackQ q h r s) -
           (∑ r : Fin D, X i j r * unpackK q h r s)) ^ 2 := by
      ext q; simp only [gaussianScore_apply, Matrix.mul_apply]; ring
    rw [hfun]
    exact contDiff_const.mul (ContDiff.sum fun s _ ↦
      ((ContDiff.sum fun r _ ↦ contDiff_const.mul (hQ h r s)).sub
        (ContDiff.sum fun r _ ↦ contDiff_const.mul (hK h r s))).pow 2)
  have hker : ∀ i h k j, ContDiff ℝ 2 (fun q : E ↦
      gaussianKernel (X i) (unpackQ q h) (unpackK q h) k j) := fun i h k j ↦ by
    have hfun : (fun q : E ↦ gaussianKernel (X i) (unpackQ q h) (unpackK q h) k j) =
        fun q : E ↦ Real.exp (gaussianScore (X i) (unpackQ q h) (unpackK q h) k j) := rfl
    rw [hfun]; exact Real.contDiff_exp.comp (hsc i h k j)
  have hmh : ∀ i k, ContDiff ℝ 2 (fun q : E ↦
      gaussianMH (X i) (unpackQ q) (unpackK q) (unpackV q) W_O k 0) := fun i k ↦ by
    have hfun : (fun q : E ↦ gaussianMH (X i) (unpackQ q) (unpackK q) (unpackV q) W_O k 0) =
        fun q : E ↦ ∑ h : Fin H, ∑ s : Fin d,
          (∑ j : Fin n, ∑ r : Fin D,
            gaussianKernel (X i) (unpackQ q h) (unpackK q h) k j * X i j r * unpackV q h r s) *
            headOutput W_O h s 0 := by
      ext q; rw [gaussianMH_def, mhSample_eq_sum_heads, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun h _ ↦ ?_; simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ congrArg (· * headOutput W_O h s 0) ?_
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hfun]; exact ContDiff.sum fun h _ ↦ ContDiff.sum fun s _ ↦
      (ContDiff.sum fun j _ ↦ ContDiff.sum fun r _ ↦
        ((hker i h k j).mul contDiff_const).mul (hV h r s)).mul contDiff_const
  have hloss : (fun q : E ↦ gaussianLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) =
      fun q : E ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ k : Fin n,
        (gaussianMH (X i) (unpackQ q) (unpackK q) (unpackV q) W_O k 0 - y i k 0) ^ 2 := by
    ext q; rw [gaussianLoss_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobNorm_sq]; simp
  rw [hloss]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦
    ((hmh i k).sub contDiff_const).pow 2)

/-- Joint bounded-ball Lipschitz continuity of `gradient (gaussianLoss X y · · · W_O)` with
respect to `(W^Q, W^K, W^V)`. -/
theorem lipschitz_gaussianLoss_grad_QKV {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q B_K B_V : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V) :
    ∃ G' > 0, ∀ q₁ q₂ : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d),
      (∀ h, opNorm (unpackQ q₁ h) ≤ B_Q) → (∀ h, opNorm (unpackK q₁ h) ≤ B_K) →
      (∀ h, opNorm (unpackV q₁ h) ≤ B_V) →
      (∀ h, opNorm (unpackQ q₂ h) ≤ B_Q) → (∀ h, opNorm (unpackK q₂ h) ≤ B_K) →
      (∀ h, opNorm (unpackV q₂ h) ≤ B_V) →
      ‖gradient (fun q ↦ gaussianLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) q₁ -
        gradient (fun q ↦ gaussianLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) q₂‖ ≤
        G' * ‖q₁ - q₂‖ := by
  let E := EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)
  let F : E → ℝ := fun q ↦ gaussianLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O
  let R : ℝ := Real.sqrt ((H : ℝ) * d * (B_Q ^ 2 + B_K ^ 2 + B_V ^ 2))
  have hcd_F : ContDiff ℝ 2 F := contDiff_gaussianLoss_QKV X y W_O
  have hcd_grad : ContDiff ℝ 1 (gradient F) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hcd_F.fderiv_right (by norm_num))
  obtain ⟨G₀, hG₀⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hcd_grad.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn
  have hmem : ∀ q : E, (∀ h, opNorm (unpackQ q h) ≤ B_Q) →
      (∀ h, opNorm (unpackK q h) ≤ B_K) → (∀ h, opNorm (unpackV q h) ≤ B_V) →
      q ∈ Metric.closedBall (0 : E) R := fun q hQ hK hV ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    have hq_norm : ‖q‖ ^ 2 = headFrobNorm (unpackQ q) ^ 2 + headFrobNorm (unpackK q) ^ 2 +
        headFrobNorm (unpackV q) ^ 2 := by
      conv_lhs => rw [← packParam_unpack q]
      rw [norm_packParam, paramFrobNorm_sq]
    have hbd : ∀ (U : Fin H → Matrix (Fin D) (Fin d) ℝ) (B : ℝ), 0 ≤ B →
        (∀ h, opNorm (U h) ≤ B) → headFrobNorm U ^ 2 ≤ (H : ℝ) * d * B ^ 2 := fun U B hB hU ↦ by
      rw [headFrobNorm_sq]
      exact (Finset.sum_le_sum fun h _ ↦ (pow_le_pow_left₀ (frobNorm_nonneg _)
        ((frobNorm_le_sqrt_card_mul_opNorm (U h)).trans
          (mul_le_mul_of_nonneg_left (hU h) (Real.sqrt_nonneg _))) 2).trans_eq
        (by rw [Fintype.card_fin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)])).trans_eq
        (by simp [mul_assoc])
    rw [hq_norm, Real.sq_sqrt (by positivity)]
    linarith [hbd (unpackQ q) B_Q hBQ hQ, hbd (unpackK q) B_K hBK hK, hbd (unpackV q) B_V hBV hV]
  refine ⟨max 1 G₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun q₁ q₂ hQ1 hK1 hV1 hQ2 hK2 hV2 ↦ ?_⟩
  exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hcd_grad.contDiffAt.differentiableAt one_ne_zero)
    (fun z hz ↦ (hG₀ z hz).trans (le_max_right _ _))
    (hmem q₂ hQ2 hK2 hV2) (hmem q₁ hQ1 hK1 hV1)

end GaussianGap

/-! ### 2. Gaussian `W^Q` Errata Disproofs and Repaired Global Convergence -/

section GaussianWQConvergence

/-- For `2 ≤ H`, the full multi-head score Jacobian `gaussianScoreJacAllWQ` vanishes on every
row belonging to a head `h' ≠ h`, forcing its smallest row singular value to be zero. -/
theorem minRowSingularValue_gaussianScoreJacAllWQ_eq_zero {N n H D d : ℕ} (hH : 2 ≤ H)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (h : Fin H) :
    minRowSingularValue (gaussianScoreJacAllWQ X W_Q W_K h) = 0 := by
  by_cases hcard : Fintype.card (Fin N × Fin H × Fin n × Fin n) = 0
  · rw [minRowSingularValue_def, LinearMap.singularValues_of_finrank_le_right]
    simp [finrank_euclideanSpace, hcard]
  · have hpos : 0 < Fintype.card (Fin N × Fin H × Fin n × Fin n) := Nat.pos_of_ne_zero hcard
    simp only [Fintype.card_prod, Fintype.card_fin] at hpos
    have hN : 0 < N := by
      by_contra hN0; have : N = 0 := by omega
      simp [this] at hpos
    have hn : 0 < n := by
      by_contra hn0; have : n = 0 := by omega
      simp [this] at hpos
    let h' : Fin H := if h.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : h' ≠ h := by
      intro heq; have hval : h'.1 = h.1 := congrArg Fin.val heq
      dsimp only [h'] at hval; split_ifs at hval <;> simp only at hval <;> omega
    exact minRowSingularValue_eq_zero_of_exists_zero_row (gaussianScoreJacAllWQ X W_Q W_K h)
      (i₀ := (⟨0, hN⟩, h', (⟨0, hn⟩, ⟨0, hn⟩)))
      (fun rs ↦ by rw [gaussianScoreJacAllWQ_apply]; exact ite_eq_right_iff.mpr (absurd · hne))

/-- Counterexample showing that the literal unsquared-`δ_h` initialization inequality with
threshold `1 / 8` fails to imply linear convergence of `gaussianLoss` to zero: on a `1 × 1`
single-head Gaussian Transformer (`N = n = H = D = d = 1`), all standing rank and initialization
bounds hold (under both the `σ_max(W_0^V)` and `(2 / 3) * (1 + σ_max(W_0^V))` conventions), yet
`gaussianLoss` stays bounded below by `(1 / 2) * δ ^ 4 > 0` for every stepsize and iteration. -/
theorem thm_Q_initial_cond_counterexample :
    ∃ (δ : ℝ) (X y : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (W_Q0 W_K0 W_V0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (W_O : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ),
      0 < δ ∧
      minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 0) = δ ∧
      minRowSingularValue (gaussianScoreJacAllWQ X W_Q0 W_K0 0) = δ ∧
      minAbsEntry (valueStackMatrix X W_V0 * W_O) = 1 ∧
      (∀ h : Fin 1,
        (1 : ℝ) * frobNorm (stackX X) ^ 5 *
            (largestSingularValue (W_Q0 h) + largestSingularValue (W_K0 h)) *
            Real.exp ((9 / 4 : ℝ) * frobNorm (stackX X) ^ 2 *
              (largestSingularValue (W_Q0 h) ^ 2 + largestSingularValue (W_K0 h) ^ 2)) /
            (minAbsEntry (valueStackMatrix X W_V0 * W_O) ^ 2 *
              min (minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 h))
                (largestSingularValue (W_Q0 h))) *
            largestSingularValue (blockDiag W_V0) * opNorm W_O *
            frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ 1 / 8) ∧
      (∀ h : Fin 1,
        (1 : ℝ) * frobNorm (stackX X) ^ 5 *
            (largestSingularValue (W_Q0 h) + largestSingularValue (W_K0 h)) *
            Real.exp ((9 / 4 : ℝ) * frobNorm (stackX X) ^ 2 *
              (largestSingularValue (W_Q0 h) ^ 2 + largestSingularValue (W_K0 h) ^ 2)) /
            (minAbsEntry (valueStackMatrix X W_V0 * W_O) ^ 2 *
              min (minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 h))
                (largestSingularValue (W_Q0 h))) *
            ((2 / 3 : ℝ) * (1 + largestSingularValue (blockDiag W_V0))) * opNorm W_O *
            frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ 1 / 8) ∧
      (∀ (η : ℝ) (t : ℕ),
        (1 / 2 : ℝ) * δ ^ 4 ≤
          gaussianLoss X y (gdGaussianQTraj X y W_K0 W_V0 W_O η W_Q0 t) W_K0 W_V0 W_O) ∧
      ¬ ∃ (η γ : ℝ), 0 < η ∧ 0 < γ ∧
        ∀ t : ℕ,
          gaussianLoss X y (gdGaussianQTraj X y W_K0 W_V0 W_O η W_Q0 t) W_K0 W_V0 W_O ≤
            (1 - η * γ) ^ t * gaussianLoss X y W_Q0 W_K0 W_V0 W_O := by
  set δ : ℝ := 1 / 100000 with hδ_def
  let X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let y : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 + δ ^ 2 : ℝ) • 1
  let W_Q0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 + δ : ℝ) • 1
  let W_K0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let W_V0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let W_O : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hδ : 0 < δ := by rw [hδ_def]; norm_num
  have hjac_entry : gaussianScoreJacWQSample (X 0) (W_Q0 0) (W_K0 0) (0, 0) (0, 0) = -δ := by
    simp [X, W_Q0, W_K0, gaussianScoreJacWQSample_apply]
  have hjac_wq : minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 0) = δ := by
    rw [minRowSingularValue_card_one (by decide) (by decide) _ (0, (0, 0)) (0, 0),
      gaussianScoreJacWQ_apply, hjac_entry, abs_neg, abs_of_pos hδ]
  have hjac_all : minRowSingularValue (gaussianScoreJacAllWQ X W_Q0 W_K0 0) = δ := by
    rw [minRowSingularValue_card_one (by decide) (by decide) _ (0, 0, (0, 0)) (0, 0),
      gaussianScoreJacAllWQ_apply, ite_eq_left_iff.mpr (absurd rfl ·),
      hjac_entry, abs_neg, abs_of_pos hδ]
  have hminV : minAbsEntry (valueStackMatrix X W_V0 * W_O) = 1 := by
    have hentry : ∀ idx : Fin 1 × Fin 1 × Fin 1, ∀ c : Fin 1,
        (valueStackMatrix X W_V0 * W_O) idx c = 1 := by
      rintro ⟨i, h, k⟩ c
      rw [Subsingleton.elim i 0, Subsingleton.elim h 0, Subsingleton.elim k 0,
        Subsingleton.elim c 0, valueStackMatrix_mul_apply]
      simp [X, W_V0, W_O, headOutput_apply]
    exact le_antisymm ((minAbsEntry_le _ (0, 0, 0) 0).trans_eq (by simp [hentry (0, 0, 0) 0]))
      (le_minAbsEntry _ fun idx c ↦ by simp [hentry idx c])
  have hmh_apply : ∀ W_Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ,
      gaussianMH (X 0) W_Q W_K0 W_V0 W_O 0 0 = gaussianKernel (X 0) (W_Q 0) (W_K0 0) 0 0 := by
    intro W_Q
    rw [gaussianMH_def, mhSample_eq_sum_heads, Matrix.sum_apply, Fin.sum_univ_one]
    simp [X, W_V0, W_O, Matrix.mul_apply, headOutput_apply]
  have hloss_ge : ∀ W_Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ,
      (1 / 2 : ℝ) * δ ^ 4 ≤ gaussianLoss X y W_Q W_K0 W_V0 W_O := by
    intro W_Q
    rw [gaussianLoss_def, Fin.sum_univ_one, frobNorm_card_one (by decide) (by decide) _ 0 0,
      sq_abs, Matrix.sub_apply, hmh_apply]
    have hk1 := gaussianKernel_le_one (X 0) (W_Q 0) (W_K0 0) 0 0
    have hy0 : y 0 0 0 = 1 + δ ^ 2 := by simp [y]
    rw [hy0]; nlinarith [sq_nonneg δ]
  have hfX : frobNorm (stackX X) = 1 := by
    rw [frobNorm_card_one (by decide) (by decide) _ (0, 0) 0]; simp [X, stackX_apply]
  have hsQ : largestSingularValue (W_Q0 0) = 1 + δ := by
    rw [largestSingularValue_eq_opNorm, opNorm_card_one (by decide) (by decide) _ 0 0]
    simp [W_Q0, abs_of_pos (by linarith : (0 : ℝ) < 1 + δ)]
  have hsK : largestSingularValue (W_K0 0) = 1 := by
    rw [largestSingularValue_eq_opNorm, opNorm_card_one (by decide) (by decide) _ 0 0]; simp [W_K0]
  have hsV : largestSingularValue (blockDiag W_V0) = 1 := by
    rw [largestSingularValue_eq_opNorm, opNorm_card_one (by decide) (by decide) _ (0, 0) (0, 0)]
    simp [W_V0]
  have hoO : opNorm W_O = 1 := by
    rw [opNorm_card_one (by decide) (by decide) _ (0, 0) 0]; simp [W_O]
  have herr : frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤
      (3 / 2 : ℝ) * δ ^ 2 := by
    rw [frobNorm_card_one (by decide) (by decide) _ (0, 0) 0, Matrix.sub_apply,
      gaussianMHBatch_def, mhBatch_apply, stackY_apply,
      show mhSample (gaussianAttentionKernels X W_Q0 W_K0 0) (X 0) W_V0 W_O =
        gaussianMH (X 0) W_Q0 W_K0 W_V0 W_O from rfl, hmh_apply, gaussianKernel_apply]
    have hscore : gaussianScore (X 0) (W_Q0 0) (W_K0 0) 0 0 = -(δ ^ 2 / 2) := by
      rw [gaussianScore_apply, Fin.sum_univ_one]; simp [X, W_Q0, W_K0]; ring
    rw [hscore]
    have hexp_le : Real.exp (-(δ ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hexp_ge : 1 - δ ^ 2 / 2 ≤ Real.exp (-(δ ^ 2 / 2)) := by
      linarith [Real.add_one_le_exp (-(δ ^ 2 / 2))]
    have hy0 : y 0 0 0 = 1 + δ ^ 2 := by simp [y]
    rw [hy0, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hexp_bound : Real.exp ((9 / 4 : ℝ) * 1 ^ 2 * ((1 + δ) ^ 2 + 1 ^ 2)) ≤ 1024 :=
    (Real.exp_le_exp.mpr (by rw [hδ_def]; norm_num)).trans exp_five_le
  have h1 : (1 : ℝ) * 1 ^ 5 * (1 + δ + 1) *
      Real.exp ((9 / 4 : ℝ) * 1 ^ 2 * ((1 + δ) ^ 2 + 1 ^ 2)) / (1 ^ 2 * δ) ≤
      (2 + δ) * 1024 / δ := by
    rw [show (1 : ℝ) * 1 ^ 5 * (1 + δ + 1) *
        Real.exp ((9 / 4 : ℝ) * 1 ^ 2 * ((1 + δ) ^ 2 + 1 ^ 2)) / (1 ^ 2 * δ) =
        (2 + δ) * Real.exp ((9 / 4 : ℝ) * 1 ^ 2 * ((1 + δ) ^ 2 + 1 ^ 2)) / δ by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_bound (by linarith)) hδ.le
  have hbound_app : (1 : ℝ) * 1 ^ 5 * (1 + δ + 1) *
      Real.exp ((9 / 4 : ℝ) * 1 ^ 2 * ((1 + δ) ^ 2 + 1 ^ 2)) / (1 ^ 2 * δ) *
      ((2 / 3 : ℝ) * (1 + 1)) * 1 *
      frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ 1 / 8 := by
    have hmul : (1 : ℝ) * 1 ^ 5 * (1 + δ + 1) *
        Real.exp ((9 / 4 : ℝ) * 1 ^ 2 * ((1 + δ) ^ 2 + 1 ^ 2)) / (1 ^ 2 * δ) *
        ((2 / 3 : ℝ) * (1 + 1)) * 1 *
        frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤
        ((2 + δ) * 1024 / δ) * (4 / 3) * ((3 / 2 : ℝ) * δ ^ 2) := by
      have hh := mul_le_mul h1 herr (frobNorm_nonneg _) (div_nonneg (by linarith) hδ.le)
      nlinarith
    exact hmul.trans (by rw [hδ_def]; norm_num)
  have hinit1 : ∀ h : Fin 1,
      (1 : ℝ) * frobNorm (stackX X) ^ 5 *
          (largestSingularValue (W_Q0 h) + largestSingularValue (W_K0 h)) *
          Real.exp ((9 / 4 : ℝ) * frobNorm (stackX X) ^ 2 *
            (largestSingularValue (W_Q0 h) ^ 2 + largestSingularValue (W_K0 h) ^ 2)) /
          (minAbsEntry (valueStackMatrix X W_V0 * W_O) ^ 2 *
            min (minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 h))
              (largestSingularValue (W_Q0 h))) *
          largestSingularValue (blockDiag W_V0) * opNorm W_O *
          frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ 1 / 8 := by
    intro h; rw [Subsingleton.elim h 0, hfX, hsQ, hsK, hsV, hoO, hminV, hjac_wq,
      min_eq_left (by linarith : δ ≤ 1 + δ)]
    have hq_nn : 0 ≤ (1 : ℝ) * 1 ^ 5 * (1 + δ + 1) *
        Real.exp ((9 / 4 : ℝ) * 1 ^ 2 * ((1 + δ) ^ 2 + 1 ^ 2)) / (1 ^ 2 * δ) *
        frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) := by
      exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (by positivity))
        (frobNorm_nonneg _)
    nlinarith [hbound_app]
  have hinit2 : ∀ h : Fin 1,
      (1 : ℝ) * frobNorm (stackX X) ^ 5 *
          (largestSingularValue (W_Q0 h) + largestSingularValue (W_K0 h)) *
          Real.exp ((9 / 4 : ℝ) * frobNorm (stackX X) ^ 2 *
            (largestSingularValue (W_Q0 h) ^ 2 + largestSingularValue (W_K0 h) ^ 2)) /
          (minAbsEntry (valueStackMatrix X W_V0 * W_O) ^ 2 *
            min (minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 h))
              (largestSingularValue (W_Q0 h))) *
          ((2 / 3 : ℝ) * (1 + largestSingularValue (blockDiag W_V0))) * opNorm W_O *
          frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V0 W_O - stackY y) ≤ 1 / 8 := by
    intro h; rw [Subsingleton.elim h 0, hfX, hsQ, hsK, hsV, hoO, hminV, hjac_wq,
      min_eq_left (by linarith : δ ≤ 1 + δ)]
    exact hbound_app
  refine ⟨δ, X, y, W_Q0, W_K0, W_V0, W_O, hδ, hjac_wq, hjac_all, hminV, hinit1, hinit2,
    fun η t ↦ hloss_ge _, ?_⟩
  rintro ⟨η, γ, hη, hγ, hconv⟩
  let L0 := gaussianLoss X y W_Q0 W_K0 W_V0 W_O
  have hδ4 : (0 : ℝ) < (1 / 2) * δ ^ 4 := by positivity
  have hL0_pos : 0 < L0 := lt_of_lt_of_le hδ4 (hloss_ge W_Q0)
  by_cases h1 : 1 < η * γ
  · have hneg : (1 - η * γ) ^ 1 * L0 < 0 := by
      rw [pow_one]; exact mul_neg_of_neg_of_pos (by linarith) hL0_pos
    linarith [hconv 1, hloss_ge (gdGaussianQTraj X y W_K0 W_V0 W_O η W_Q0 1)]
  · push Not at h1
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos hδ4 hL0_pos) (by nlinarith : 1 - η * γ < 1)
    linarith [(lt_div_iff₀ hL0_pos).mp ht,
      hloss_ge (gdGaussianQTraj X y W_K0 W_V0 W_O η W_Q0 t), hconv t]

/-- Explicit positive initialization threshold for query-only gradient descent under Gaussian
kernel attention, incorporating the squared singular-value factor `δ ^ 2` required to keep the
trajectory inside the local unit Frobenius ball where the score Jacobian stays full-rank. -/
def gaussianWQInitBound {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q0 W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (δ : ℝ) : ℝ :=
  let B_Q := 1 + headFrobNorm W_Q0
  let B_K := opNorm (blockDiag W_K)
  let κ := Real.exp (-(frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2)))
  let γ := (1 / 4) * δ ^ 2 * κ ^ 2 * minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2
  let C_grad := 1 + Real.sqrt H * Real.sqrt (2 * n) * frobNorm (stackX X) ^ 3 *
    opNorm W_O * opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + B_K ^ 2)
  (γ / (2 * C_grad)) * min 1 ((δ / 2) / (1 + Real.sqrt n * frobNorm (stackX X) ^ 2))

/-- Definitional expansion of `gaussianWQInitBound`. -/
theorem gaussianWQInitBound_def {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q0 W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (δ : ℝ) :
    gaussianWQInitBound X W_Q0 W_K W_V W_O δ =
      let B_Q := 1 + headFrobNorm W_Q0
      let B_K := opNorm (blockDiag W_K)
      let κ := Real.exp (-(frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2)))
      let γ := (1 / 4) * δ ^ 2 * κ ^ 2 * minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2
      let C_grad := 1 + Real.sqrt H * Real.sqrt (2 * n) * frobNorm (stackX X) ^ 3 *
        opNorm W_O * opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + B_K ^ 2)
      (γ / (2 * C_grad)) * min 1 ((δ / 2) / (1 + Real.sqrt n * frobNorm (stackX X) ^ 2)) := by
  rfl

/-- Strict positivity of `gaussianWQInitBound` whenever `δ > 0` and `minAbsEntry (V' W^O) > 0`. -/
theorem gaussianWQInitBound_pos {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q0 W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hV : 0 < minAbsEntry (valueStackMatrix X W_V * W_O)) :
    0 < gaussianWQInitBound X W_Q0 W_K W_V W_O δ := by
  rw [gaussianWQInitBound_def]; dsimp only
  refine mul_pos (div_pos ?_ ?_) (lt_min zero_lt_one (div_pos (by linarith) ?_))
  · exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hδ0 2))
      (pow_pos (Real.exp_pos _) 2)) (pow_pos hV 2)
  · exact mul_pos zero_lt_two (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _))
        (opNorm_nonneg _)) (Real.sqrt_nonneg _)))
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

private lemma gaussianQ_drift_succ_le {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {η γ C_grad M_rad : ℝ}
    (hη0 : 0 < η) (hγ0 : 0 < γ) (hηγ_half : η * γ ≤ 1 / 2) (hCg0 : 0 ≤ C_grad)
    (hC_eq : C_grad = 1 + Real.sqrt H * Real.sqrt (2 * n) * frobNorm (stackX X) ^ 3 *
      opNorm W_O * opNorm (blockDiag W_V) *
      Real.sqrt ((1 + headFrobNorm W_Q0) ^ 2 + opNorm (blockDiag W_K) ^ 2))
    (hrad_init : (2 * C_grad / γ) * frobNorm (gaussianMHBatch X W_Q0 W_K W_V W_O - stackY y) ≤
      M_rad)
    (k : ℕ)
    (ih : ∀ r ≤ k, headFrobNorm (fun h ↦ gdGaussianQTraj X y W_K W_V W_O η W_Q0 r h - W_Q0 h) ≤ 1 ∧
      gaussianLoss X y (gdGaussianQTraj X y W_K W_V W_O η W_Q0 r) W_K W_V W_O ≤
        (1 - η * γ) ^ r * gaussianLoss X y W_Q0 W_K W_V W_O) :
    headFrobNorm (fun h ↦ gdGaussianQTraj X y W_K W_V W_O η W_Q0 (k + 1) h - W_Q0 h) ≤ M_rad := by
  let W_traj := gdGaussianQTraj X y W_K W_V W_O η W_Q0
  let E0 := frobNorm (gaussianMHBatch X W_Q0 W_K W_V W_O - stackY y)
  let B_Q := 1 + headFrobNorm W_Q0
  have hop_of_dist : ∀ W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ,
      headFrobNorm (fun h ↦ W_Q h - W_Q0 h) ≤ 1 → ∀ h, opNorm (W_Q h) ≤ B_Q := fun W_Q hdist h ↦ by
    calc opNorm (W_Q h) = opNorm ((W_Q h - W_Q0 h) + W_Q0 h) := by rw [sub_add_cancel]
      _ ≤ opNorm (W_Q h - W_Q0 h) + opNorm (W_Q0 h) := opNorm_add_le _ _
      _ ≤ frobNorm (W_Q h - W_Q0 h) + frobNorm (W_Q0 h) :=
          add_le_add (opNorm_le_frobNorm _) (opNorm_le_frobNorm _)
      _ ≤ headFrobNorm (fun h' ↦ W_Q h' - W_Q0 h') + headFrobNorm W_Q0 :=
          add_le_add (frobNorm_le_headFrobNorm (fun h' ↦ W_Q h' - W_Q0 h') h)
            (frobNorm_le_headFrobNorm W_Q0 h)
      _ ≤ 1 + headFrobNorm W_Q0 := by linarith
  have hηγ0 : 0 < η * γ := mul_pos hη0 hγ0
  let u := Real.sqrt (1 - η * γ)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hu_sq : u ^ 2 = 1 - η * γ := Real.sq_sqrt (by linarith)
  have hstep_norm : ∀ s ≤ k,
      ‖packHead (W_traj (s + 1)) - packHead (W_traj s)‖ ≤ η * C_grad * E0 * u ^ s := by
    intro s hs; obtain ⟨hd_s, hloss_s⟩ := ih s hs
    have hstep_eq : W_traj (s + 1) =
        fun h ↦ W_traj s h - η • gaussianGradWQ X y (W_traj s) W_K W_V W_O h := by
      dsimp only [W_traj]; rw [gdGaussianQTraj_succ, gdGaussianQStep_def]
    have hpack_diff : packHead (W_traj (s + 1)) - packHead (W_traj s) =
        -(η • packHead (gaussianGradWQ X y (W_traj s) W_K W_V W_O)) := by
      rw [hstep_eq, ← packHead_sub, ← packHead_smul]; ext ⟨h, r₀, c₀⟩; simp [packHead_def]
    rw [hpack_diff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0, norm_packHead]
    have hgrad_s : headFrobNorm (gaussianGradWQ X y (W_traj s) W_K W_V W_O) ≤
        C_grad * frobNorm (gaussianMHBatch X (W_traj s) W_K W_V W_O - stackY y) :=
      (headFrobNorm_gaussianGradWQ_le_of_ball hd X y (W_traj s) W_K W_V W_O
        (hop_of_dist (W_traj s) hd_s)).trans
        (mul_le_mul_of_nonneg_right (by rw [hC_eq]; dsimp only [B_Q]; linarith)
          (frobNorm_nonneg _))
    have herr_s : frobNorm (gaussianMHBatch X (W_traj s) W_K W_V W_O - stackY y) ≤
        u ^ s * E0 := by
      refine (sq_le_sq₀ (frobNorm_nonneg _)
        (mul_nonneg (pow_nonneg hu0 s) (frobNorm_nonneg _))).mp ?_
      rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul, hu_sq]
      rw [gaussianLoss_eq_half_frobNorm_sq, gaussianLoss_eq_half_frobNorm_sq] at hloss_s; linarith
    calc η * headFrobNorm (gaussianGradWQ X y (W_traj s) W_K W_V W_O)
        ≤ η * (C_grad * (u ^ s * E0)) :=
          mul_le_mul_of_nonneg_left (hgrad_s.trans (mul_le_mul_of_nonneg_left herr_s hCg0)) hη0.le
      _ = η * C_grad * E0 * u ^ s := by ring
  have htele : ∀ m ≤ k + 1, ‖packHead (W_traj m) - packHead W_Q0‖ ≤
      ∑ s ∈ Finset.range m, (η * C_grad * E0 * u ^ s) := by
    intro m; induction m with
    | zero =>
        intro _; simp [show W_traj 0 = W_Q0 from gdGaussianQTraj_zero X y W_K W_V W_O η W_Q0]
    | succ m ihm =>
        intro hm; rw [Finset.sum_range_succ]
        calc ‖packHead (W_traj (m + 1)) - packHead W_Q0‖
            = ‖(packHead (W_traj m) - packHead W_Q0) +
                (packHead (W_traj (m + 1)) - packHead (W_traj m))‖ := by abel_nf
          _ ≤ ‖packHead (W_traj m) - packHead W_Q0‖ +
                ‖packHead (W_traj (m + 1)) - packHead (W_traj m)‖ := norm_add_le _ _
          _ ≤ (∑ s ∈ Finset.range m, (η * C_grad * E0 * u ^ s)) +
                η * C_grad * E0 * u ^ m := add_le_add (ihm (by omega)) (hstep_norm m (by omega))
  have hgeom : η * (∑ s ∈ Finset.range (k + 1), u ^ s) ≤ 2 / γ := by
    let S := ∑ s ∈ Finset.range (k + 1), u ^ s
    have h1u : (1 - u) * S = 1 - u ^ (k + 1) := by
      dsimp only [S]; clear S
      induction (k + 1) with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring
    have h1u_le : (1 - u) * S ≤ 1 := by rw [h1u]; linarith [pow_nonneg hu0 (k + 1)]
    have h1u2 : η * γ * S ≤ 2 := calc
      η * γ * S = (1 - u ^ 2) * S := by rw [hu_sq]; ring
      _ = (1 + u) * ((1 - u) * S) := by ring
      _ ≤ (1 + u) * 1 := mul_le_mul_of_nonneg_left h1u_le (by linarith)
      _ ≤ 2 := by linarith
    rw [le_div_iff₀ hγ0]; linarith
  rw [← norm_packHead, packHead_sub]
  calc ‖packHead (W_traj (k + 1)) - packHead W_Q0‖
      ≤ ∑ s ∈ Finset.range (k + 1), (η * C_grad * E0 * u ^ s) := htele (k + 1) le_rfl
    _ = C_grad * E0 * (η * ∑ s ∈ Finset.range (k + 1), u ^ s) := by rw [← Finset.mul_sum]; ring
    _ ≤ C_grad * E0 * (2 / γ) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCg0 (frobNorm_nonneg _))
    _ = (2 * C_grad / γ) * E0 := by ring
    _ ≤ M_rad := hrad_init

/-- Global linear convergence of query-only gradient descent (`gdGaussianQTraj`) for multi-head
Transformers with Gaussian kernel attention under non-degenerate per-head initial score
Jacobians, nonzero value-output entries, and initial residual bounded by `gaussianWQInitBound`. -/
theorem gaussianLoss_gdGaussianQTraj_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q0 W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ h : Fin H, δ ≤ minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K h))
    (hV : 0 < minAbsEntry (valueStackMatrix X W_V * W_O))
    (hinit : frobNorm (gaussianMHBatch X W_Q0 W_K W_V W_O - stackY y) ≤
      gaussianWQInitBound X W_Q0 W_K W_V W_O δ) :
    let B_Q := 1 + headFrobNorm W_Q0
    let B_K := opNorm (blockDiag W_K)
    let κ := Real.exp (-(frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2)))
    let γ := (1 / 4) * δ ^ 2 * κ ^ 2 * minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2
    ∃ η : ℝ, 0 < η ∧ η * γ < 1 ∧ ∀ t : ℕ,
      gaussianLoss X y (gdGaussianQTraj X y W_K W_V W_O η W_Q0 t) W_K W_V W_O ≤
        (1 - η * γ) ^ t * gaussianLoss X y W_Q0 W_K W_V W_O := by
  rcases dims_pos_of_minAbsEntry_valueStackMatrix_pos hV with ⟨_, hH, hn, hd⟩
  let B_Q := 1 + headFrobNorm W_Q0
  let B_K := opNorm (blockDiag W_K)
  let κ := Real.exp (-(frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2)))
  let γ := (1 / 4) * δ ^ 2 * κ ^ 2 * minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2
  let C_grad := 1 + Real.sqrt H * Real.sqrt (2 * n) * frobNorm (stackX X) ^ 3 *
    opNorm W_O * opNorm (blockDiag W_V) * Real.sqrt (B_Q ^ 2 + B_K ^ 2)
  have hBQ : 0 ≤ B_Q := by linarith [headFrobNorm_nonneg W_Q0]
  have hBK : 0 ≤ B_K := opNorm_nonneg _
  have hκ0 : 0 < κ := Real.exp_pos _
  have hγ0 : 0 < γ := mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hδ0 2))
    (pow_pos hκ0 2)) (pow_pos hV 2)
  have hCg0 : 0 < C_grad := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _))
      (opNorm_nonneg _)) (Real.sqrt_nonneg _))
  obtain ⟨G', hG', hlip⟩ := lipschitz_gaussianLoss_grad_WQ X y W_K W_V W_O hBQ
  let η := min (1 / G') (1 / (2 * γ))
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hηG : η ≤ 1 / G' := min_le_left _ _
  have hηγ_half : η * γ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right (1 / G') (1 / (2 * γ))) hγ0.le).trans_eq
      (by field_simp [hγ0.ne'])
  have hηγ_lt : η * γ < 1 := by linarith
  refine ⟨η, hη0, hηγ_lt, ?_⟩
  let W_traj := gdGaussianQTraj X y W_K W_V W_O η W_Q0
  let E0 := frobNorm (gaussianMHBatch X W_Q0 W_K W_V W_O - stackY y)
  let M_rad := min (1 : ℝ) ((δ / 2) / (1 + Real.sqrt n * frobNorm (stackX X) ^ 2))
  have hrad_init : (2 * C_grad / γ) * E0 ≤ M_rad := by
    have h1 := mul_le_mul_of_nonneg_left hinit
      (div_nonneg (mul_nonneg zero_le_two hCg0.le) hγ0.le)
    have h2 : gaussianWQInitBound X W_Q0 W_K W_V W_O δ = (γ / (2 * C_grad)) * M_rad := by
      rw [gaussianWQInitBound_def]
    rw [h2] at h1
    have h2C : 2 * C_grad ≠ 0 := (mul_pos zero_lt_two hCg0).ne'
    exact h1.trans_eq (by field_simp [hγ0.ne', h2C])
  have hop_of_dist : ∀ W_Q : Fin H → Matrix (Fin D) (Fin d) ℝ,
      headFrobNorm (fun h ↦ W_Q h - W_Q0 h) ≤ 1 → ∀ h, opNorm (W_Q h) ≤ B_Q := by
    intro W_Q hdist h
    calc opNorm (W_Q h) = opNorm ((W_Q h - W_Q0 h) + W_Q0 h) := by rw [sub_add_cancel]
      _ ≤ opNorm (W_Q h - W_Q0 h) + opNorm (W_Q0 h) := opNorm_add_le _ _
      _ ≤ frobNorm (W_Q h - W_Q0 h) + frobNorm (W_Q0 h) :=
          add_le_add (opNorm_le_frobNorm _) (opNorm_le_frobNorm _)
      _ ≤ headFrobNorm (fun h' ↦ W_Q h' - W_Q0 h') + headFrobNorm W_Q0 :=
          add_le_add (frobNorm_le_headFrobNorm (fun h' ↦ W_Q h' - W_Q0 h') h)
            (frobNorm_le_headFrobNorm W_Q0 h)
      _ ≤ 1 + headFrobNorm W_Q0 := by linarith
  suffices hind : ∀ t : ℕ, ∀ r ≤ t,
      headFrobNorm (fun h ↦ W_traj r h - W_Q0 h) ≤ 1 ∧
      (∀ h, (1 / 2) * δ ≤ minRowSingularValue (gaussianScoreJacWQ X (W_traj r) W_K h)) ∧
      (∀ i h k j, κ ≤ gaussianKernel (X i) (W_traj r h) (W_K h) k j) ∧
      gaussianLoss X y (W_traj r) W_K W_V W_O ≤
        (1 - η * γ) ^ r * gaussianLoss X y W_Q0 W_K W_V W_O by
    exact fun t ↦ (hind t t le_rfl).2.2.2
  intro t; induction t with
  | zero =>
      intro r hr; obtain rfl : r = 0 := by omega
      rw [show W_traj 0 = W_Q0 from gdGaussianQTraj_zero X y W_K W_V W_O η W_Q0]
      have hd0 : headFrobNorm (fun h ↦ W_Q0 h - W_Q0 h) ≤ 1 := by rw [headFrobNorm_def]; simp
      exact ⟨hd0, fun h ↦ by linarith [hδ h], fun i h k j ↦
        gaussianKernel_ge_exp_neg_frobNorm_sq hd X W_Q0 W_K hBQ hBK
          (hop_of_dist W_Q0 hd0) (opNorm_le_opNorm_blockDiag W_K) i h k j, by simp⟩
  | succ k ih =>
      have hdist_succ : headFrobNorm (fun h ↦ W_traj (k + 1) h - W_Q0 h) ≤ M_rad :=
        gaussianQ_drift_succ_le hd X y W_Q0 W_K W_V W_O hη0 hγ0 hηγ_half hCg0.le rfl
          hrad_init k fun r hr ↦ ⟨(ih r hr).1, (ih r hr).2.2.2⟩
      have hd_k1 : headFrobNorm (fun h ↦ W_traj (k + 1) h - W_Q0 h) ≤ 1 :=
        hdist_succ.trans (min_le_left _ _)
      have hjac_k1 : ∀ h,
          (1 / 2) * δ ≤ minRowSingularValue (gaussianScoreJacWQ X (W_traj (k + 1)) W_K h) := by
        intro h
        have hpert := (frobNorm_gaussianScoreJacWQ_sub_le hd X (W_traj (k + 1)) W_Q0 W_K h).trans
          (mul_le_mul_of_nonneg_left
            ((frobNorm_le_headFrobNorm (fun h' ↦ W_traj (k + 1) h' - W_Q0 h') h).trans
              (hdist_succ.trans (min_le_right _ _)))
            (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
        have hden_pos : 0 < 1 + Real.sqrt n * frobNorm (stackX X) ^ 2 :=
          add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        have hhalf : Real.sqrt n * frobNorm (stackX X) ^ 2 *
            (δ / 2 / (1 + Real.sqrt n * frobNorm (stackX X) ^ 2)) ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_right (by linarith)
            (div_nonneg (by linarith) hden_pos.le)).trans_eq (mul_div_cancel₀ _ hden_pos.ne')
        have hweyl := abs_minRowSingularValue_sub_le
          (gaussianScoreJacWQ X (W_traj (k + 1)) W_K h) (gaussianScoreJacWQ X W_Q0 W_K h)
        linarith [(abs_le.mp hweyl).1, hpert, hhalf, hδ h]
      have hker_k1 : ∀ i h r c, κ ≤ gaussianKernel (X i) (W_traj (k + 1) h) (W_K h) r c :=
        fun i h r c ↦ gaussianKernel_ge_exp_neg_frobNorm_sq hd X (W_traj (k + 1)) W_K hBQ hBK
          (hop_of_dist (W_traj (k + 1)) hd_k1) (opNorm_le_opNorm_blockDiag W_K) i h r c
      obtain ⟨hd_k, hjac_k, hker_k, hloss_k⟩ := ih k le_rfl
      have hloss_k1 : gaussianLoss X y (W_traj (k + 1)) W_K W_V W_O ≤
          (1 - η * γ) ^ (k + 1) * gaussianLoss X y W_Q0 W_K W_V W_O := by
        have hstep_eq : W_traj (k + 1) =
            fun h ↦ W_traj k h - η • gaussianGradWQ X y (W_traj k) W_K W_V W_O h := by
          dsimp only [W_traj]; rw [gdGaussianQTraj_succ, gdGaussianQStep_def]
        have hdesc : gaussianLoss X y (W_traj (k + 1)) W_K W_V W_O ≤
            gaussianLoss X y (W_traj k) W_K W_V W_O -
              (η / 2) * headFrobNorm (gaussianGradWQ X y (W_traj k) W_K W_V W_O) ^ 2 := by
          rw [hstep_eq]
          exact gd_wq_step_descent (fun W_Q ↦ gaussianLoss X y W_Q W_K W_V W_O)
            (fun W_Q ↦ gaussianGradWQ X y W_Q W_K W_V W_O)
            (differentiableAt_gaussianLoss_WQ X y W_K W_V W_O)
            (gradient_gaussianLoss_WQ X y W_K W_V W_O)
            hG' hη0 hηG hlip (W_traj k) (hop_of_dist (W_traj k) hd_k)
            (fun h ↦ by simpa [hstep_eq] using hop_of_dist (W_traj (k + 1)) hd_k1 h)
        have hpl_γ : 2 * γ * gaussianLoss X y (W_traj k) W_K W_V W_O ≤
            headFrobNorm (gaussianGradWQ X y (W_traj k) W_K W_V W_O) ^ 2 :=
          le_of_eq_of_le (by dsimp only [γ]; ring)
            (gaussianGradWQ_pl_bound hH hn X y (W_traj k) W_K W_V W_O
              (by positivity : 0 ≤ (1 / 2) * δ) hjac_k hκ0.le hker_k)
        have hstep_lin : gaussianLoss X y (W_traj (k + 1)) W_K W_V W_O ≤
            (1 - η * γ) * gaussianLoss X y (W_traj k) W_K W_V W_O := by
          nlinarith [hdesc, mul_le_mul_of_nonneg_left hpl_γ (by positivity : 0 ≤ η / 2)]
        calc gaussianLoss X y (W_traj (k + 1)) W_K W_V W_O
            ≤ (1 - η * γ) * gaussianLoss X y (W_traj k) W_K W_V W_O := hstep_lin
          _ ≤ (1 - η * γ) * ((1 - η * γ) ^ k * gaussianLoss X y W_Q0 W_K W_V W_O) :=
              mul_le_mul_of_nonneg_left hloss_k (by linarith)
          _ = (1 - η * γ) ^ (k + 1) * gaussianLoss X y W_Q0 W_K W_V W_O := by
              rw [pow_succ']; ring
      intro r hr
      rcases Nat.of_le_succ hr with hrk | rfl
      · exact ih r hrk
      · exact ⟨hd_k1, hjac_k1, hker_k1, hloss_k1⟩

end GaussianWQConvergence

/-! ### 3. Softmax `W^Q` Bounded-Trajectory Descent Inequality -/

section SoftmaxWQDescent

/-- Under Softmax kernel attention, whenever the query-only gradient descent trajectory remains
inside an operator-norm ball of radius `B_Q ≥ 0`, there exists a smoothness constant `G > 0`
such that for every stepsize `0 < η ≤ 1 / G`, the cumulative squared gradient norms are bounded
by the objective decrease. -/
theorem softmaxLoss_gdSoftmaxQTraj_descent {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q : ℝ} (hBQ : 0 ≤ B_Q) :
    ∃ G > 0, ∀ {η : ℝ}, 0 < η → η ≤ 1 / G →
      ∀ (W_Q0 : Fin H → Matrix (Fin D) (Fin d) ℝ) (t : ℕ),
        (∀ r ≤ t, ∀ h, opNorm (gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 r h) ≤ B_Q) →
        softmaxLoss X y (gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 t) W_K W_V W_O ≤
          softmaxLoss X y W_Q0 W_K W_V W_O -
            (η / 2) * ∑ r ∈ Finset.range t,
              headFrobNorm (softmaxGradWQ X y (gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 r)
                W_K W_V W_O) ^ 2 := by
  obtain ⟨G, hG, hlip⟩ := lipschitz_softmaxLoss_grad_WQ X y W_K W_V W_O hBQ
  refine ⟨G, hG, fun {η} hη0 hη W_Q0 t hbound ↦ ?_⟩
  induction t with
  | zero => rw [gdSoftmaxQTraj_zero, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]
  | succ k ih =>
      have hk := ih fun r hr ↦ hbound r (by omega)
      let W_k := gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 k
      have hsucc : gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 (k + 1) =
          fun h ↦ W_k h - η • softmaxGradWQ X y W_k W_K W_V W_O h := by
        rw [gdSoftmaxQTraj_succ, gdSoftmaxQStep_def]
      have hstep : softmaxLoss X y (gdSoftmaxQTraj X y W_K W_V W_O η W_Q0 (k + 1)) W_K W_V W_O ≤
          softmaxLoss X y W_k W_K W_V W_O -
            (η / 2) * headFrobNorm (softmaxGradWQ X y W_k W_K W_V W_O) ^ 2 := by
        rw [hsucc]
        exact gd_wq_step_descent (fun W_Q ↦ softmaxLoss X y W_Q W_K W_V W_O)
          (fun W_Q ↦ softmaxGradWQ X y W_Q W_K W_V W_O)
          (differentiableAt_softmaxLoss_WQ X y W_K W_V W_O)
          (gradient_softmaxLoss_WQ X y W_K W_V W_O)
          hG hη0 hη hlip W_k (hbound k (by omega))
          (fun h ↦ by simpa [hsucc] using hbound (k + 1) le_rfl h)
      rw [Finset.sum_range_succ]; linarith

end SoftmaxWQDescent

/-! ### 4. Softmax Vanishing-Gradient Counterexample (`N = 1, n = 2, H = 1, D = 2, d = 2`) -/

section SoftmaxVanishingExample

/-- Single-sample `2 × 2` identity input `X_1 = I_2` for the Softmax vanishing-gradient
example. -/
def softmaxVanishingX : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- Definitional expansion of `softmaxVanishingX`. -/
theorem softmaxVanishingX_def :
    softmaxVanishingX = fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Sample evaluation of `softmaxVanishingX`. -/
@[simp]
theorem softmaxVanishingX_apply (i : Fin 1) : softmaxVanishingX i = 1 := by rfl

/-- Single-head `2 × 2` symmetric value weight matrix with diagonal entries `2a` and
off-diagonal entries `a`. -/
def softmaxVanishingWV (a : ℝ) : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ Matrix.of fun r s ↦ if r = s then 2 * a else a

/-- Definitional expansion of `softmaxVanishingWV`. -/
theorem softmaxVanishingWV_def (a : ℝ) :
    softmaxVanishingWV a = fun _ ↦ Matrix.of fun r s ↦ if r = s then 2 * a else a := by rfl

/-- Entrywise evaluation of `softmaxVanishingWV`. -/
@[simp]
theorem softmaxVanishingWV_apply (a : ℝ) (h : Fin 1) (r s : Fin 2) :
    softmaxVanishingWV a h r s = if r = s then 2 * a else a := by rfl

/-- Output projection vector `(1 / a, 1 / a)ᵀ` for the Softmax vanishing-gradient example. -/
def softmaxVanishingWO (a : ℝ) : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / a

/-- Definitional expansion of `softmaxVanishingWO`. -/
theorem softmaxVanishingWO_def (a : ℝ) :
    softmaxVanishingWO a = Matrix.of fun _ _ ↦ 1 / a := by rfl

/-- Entrywise evaluation of `softmaxVanishingWO`. -/
@[simp]
theorem softmaxVanishingWO_apply (a : ℝ) (hs : Fin 1 × Fin 2) (c : Fin 1) :
    softmaxVanishingWO a hs c = 1 / a := by rfl

/-- Initial query weight `W_0^Q = (1 / 2) I_2` for the Softmax vanishing-gradient example. -/
def softmaxVanishingWQ0 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `softmaxVanishingWQ0`. -/
theorem softmaxVanishingWQ0_def :
    softmaxVanishingWQ0 = fun _ : Fin 1 ↦ (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Head evaluation of `softmaxVanishingWQ0`. -/
@[simp]
theorem softmaxVanishingWQ0_apply (h : Fin 1) :
    softmaxVanishingWQ0 h = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Initial key weight `W_0^K = I_2` for the Softmax vanishing-gradient example. -/
def softmaxVanishingWK0 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

/-- Definitional expansion of `softmaxVanishingWK0`. -/
theorem softmaxVanishingWK0_def :
    softmaxVanishingWK0 = fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Head evaluation of `softmaxVanishingWK0`. -/
@[simp]
theorem softmaxVanishingWK0_apply (h : Fin 1) : softmaxVanishingWK0 h = 1 := by rfl

/-- Perturbed target vector `(3 + ε, 3)ᵀ` around the constant Softmax output `(3, 3)ᵀ`. -/
def softmaxVanishingY (ε : ℝ) : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of fun k _ ↦ if k = 0 then 3 + ε else 3

/-- Definitional expansion of `softmaxVanishingY`. -/
theorem softmaxVanishingY_def (ε : ℝ) :
    softmaxVanishingY ε = fun _ ↦ Matrix.of fun k _ ↦ if k = 0 then 3 + ε else 3 := by rfl

/-- Entrywise evaluation of `softmaxVanishingY`. -/
@[simp]
theorem softmaxVanishingY_apply (ε : ℝ) (i : Fin 1) (k : Fin 2) (c : Fin 1) :
    softmaxVanishingY ε i k c = if k = 0 then 3 + ε else 3 := by rfl

/-- Target vector in the `gaussianWQInitBound` neighborhood of the initial Gaussian output at
`softmaxVanishingWQ0`, on which Gaussian `W^Q`-GD converges linearly to zero loss while Softmax
`W^Q`-GD has vanishing gradients and remains stuck at positive loss. -/
def softmaxVanishingMatchedY : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ :=
  let g0 := gaussianMH (softmaxVanishingX 0) softmaxVanishingWQ0 softmaxVanishingWK0
    (softmaxVanishingWV 1) (softmaxVanishingWO 1)
  let δ₀ := minRowSingularValue
    (gaussianScoreJacWQ softmaxVanishingX softmaxVanishingWQ0 softmaxVanishingWK0 0)
  let ε := (1 / 2) * gaussianWQInitBound softmaxVanishingX softmaxVanishingWQ0
    softmaxVanishingWK0 (softmaxVanishingWV 1) (softmaxVanishingWO 1) δ₀
  fun _ ↦ Matrix.of fun k c ↦ if k = 0 then g0 k c + ε else g0 k c

/-- Definitional expansion of `softmaxVanishingMatchedY`. -/
theorem softmaxVanishingMatchedY_def :
    softmaxVanishingMatchedY =
      let g0 := gaussianMH (softmaxVanishingX 0) softmaxVanishingWQ0 softmaxVanishingWK0
        (softmaxVanishingWV 1) (softmaxVanishingWO 1)
      let δ₀ := minRowSingularValue
        (gaussianScoreJacWQ softmaxVanishingX softmaxVanishingWQ0 softmaxVanishingWK0 0)
      let ε := (1 / 2) * gaussianWQInitBound softmaxVanishingX softmaxVanishingWQ0
        softmaxVanishingWK0 (softmaxVanishingWV 1) (softmaxVanishingWO 1) δ₀
      fun _ ↦ Matrix.of fun k c ↦ if k = 0 then g0 k c + ε else g0 k c := by rfl

/-- Entrywise evaluation of `softmaxVanishingMatchedY`. -/
@[simp]
theorem softmaxVanishingMatchedY_apply (i : Fin 1) (k : Fin 2) (c : Fin 1) :
    softmaxVanishingMatchedY i k c =
      let g0 := gaussianMH (softmaxVanishingX 0) softmaxVanishingWQ0 softmaxVanishingWK0
        (softmaxVanishingWV 1) (softmaxVanishingWO 1)
      let δ₀ := minRowSingularValue
        (gaussianScoreJacWQ softmaxVanishingX softmaxVanishingWQ0 softmaxVanishingWK0 0)
      let ε := (1 / 2) * gaussianWQInitBound softmaxVanishingX softmaxVanishingWQ0
        softmaxVanishingWK0 (softmaxVanishingWV 1) (softmaxVanishingWO 1) δ₀
      if k = 0 then g0 k c + ε else g0 k c := by rfl

private lemma softmaxVanishing_XVWO_apply {a : ℝ} (ha : a ≠ 0) (j : Fin 2) (c : Fin 1) :
    ((softmaxVanishingX 0 * softmaxVanishingWV a 0) *
      headOutput (softmaxVanishingWO a) 0) j c = 3 := by
  rw [Subsingleton.elim c 0]
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, headOutput_apply] <;>
    field_simp [ha] <;> ring

private lemma softmaxMH_softmaxVanishing_apply {a : ℝ} (ha : a ≠ 0)
    (W_Q W_K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2) (c : Fin 1) :
    softmaxMH (softmaxVanishingX 0) W_Q W_K (softmaxVanishingWV a)
      (softmaxVanishingWO a) k c = 3 := by
  rw [Subsingleton.elim c 0, softmaxMH_def, mhSample_eq_sum_heads, Matrix.sum_apply,
    Fin.sum_univ_one, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [← Matrix.mul_assoc (softmaxVanishingX 0), softmaxVanishing_XVWO_apply ha _ 0,
    ← Finset.sum_mul, sum_softmaxKernel_row (by decide : 0 < 2) (softmaxVanishingX 0)
      (W_Q 0) (W_K 0) k, one_mul]

/-- Identically zero Softmax score gradient on the symmetric `2 × 2` value-output configuration
for all `a ≠ 0`, all query/key weights `W_Q, W_K`, and all labels `y`. -/
theorem softmaxVanishing_scoreGrad_eq_zero {a : ℝ} (ha : a ≠ 0)
    (y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (W_Q W_K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) :
    softmaxScoreGradSample (softmaxVanishingX 0) (y 0) W_Q W_K
      (softmaxVanishingWV a) (softmaxVanishingWO a) 0 = 0 := by
  ext k j; rw [softmaxScoreGradSample_apply, Matrix.zero_apply]; dsimp only
  let e := softmaxMH (softmaxVanishingX 0) W_Q W_K (softmaxVanishingWV a)
    (softmaxVanishingWO a) - y 0
  have hR : ∀ q : Fin 2,
      (e * (headOutput (softmaxVanishingWO a) 0)ᵀ *
        (softmaxVanishingX 0 * softmaxVanishingWV a 0)ᵀ) k q = 3 * e k 0 := fun q ↦ by
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, softmaxVanishing_XVWO_apply ha q 0]; ring
  change softmaxKernel (softmaxVanishingX 0) (W_Q 0) (W_K 0) k j *
      ((e * (headOutput (softmaxVanishingWO a) 0)ᵀ *
        (softmaxVanishingX 0 * softmaxVanishingWV a 0)ᵀ) k j -
      ∑ q : Fin 2, softmaxKernel (softmaxVanishingX 0) (W_Q 0) (W_K 0) k q *
        (e * (headOutput (softmaxVanishingWO a) 0)ᵀ *
          (softmaxVanishingX 0 * softmaxVanishingWV a 0)ᵀ) k q) = 0
  simp_rw [hR, ← Finset.sum_mul,
    sum_softmaxKernel_row (by decide : 0 < 2) (softmaxVanishingX 0) (W_Q 0) (W_K 0) k,
    one_mul, sub_self, mul_zero]

/-- Identically zero Softmax `W^Q`-gradient on the symmetric `2 × 2` configuration for all
`a ≠ 0`, all query/key weights `W_Q, W_K`, and all labels `y`. -/
theorem softmaxVanishing_gradWQ_eq_zero {a : ℝ} (ha : a ≠ 0)
    (y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (W_Q W_K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) :
    softmaxGradWQ softmaxVanishingX y W_Q W_K
      (softmaxVanishingWV a) (softmaxVanishingWO a) = 0 := by
  ext h r s
  rw [Subsingleton.elim h 0, softmaxGradWQ_def, Fin.sum_univ_one,
    softmaxVanishing_scoreGrad_eq_zero ha]; simp

/-- Complete stationarity (`W_t^Q = W_0^Q` for all `t` and `η`) of Softmax query-only gradient
descent on the symmetric `2 × 2` configuration. -/
theorem softmaxVanishing_gdSoftmaxQTraj_const {a : ℝ} (ha : a ≠ 0)
    (y : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ)
    (W_Q0 W_K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ) (t : ℕ) :
    gdSoftmaxQTraj softmaxVanishingX y W_K (softmaxVanishingWV a) (softmaxVanishingWO a)
      η W_Q0 t = W_Q0 := by
  induction t with
  | zero => exact gdSoftmaxQTraj_zero _ _ _ _ _ _ _
  | succ k ih =>
      rw [gdSoftmaxQTraj_succ, ih, gdSoftmaxQStep_def, softmaxVanishing_gradWQ_eq_zero ha]
      ext h r s; simp

/-- Constant Softmax objective `(1 / 2) * ε ^ 2` along `gdSoftmaxQTraj` for target
`softmaxVanishingY ε`. -/
theorem softmaxLoss_gdSoftmaxQTraj_softmaxVanishingY {a : ℝ} (ha : a ≠ 0) (ε : ℝ)
    (W_Q0 W_K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ) (t : ℕ) :
    softmaxLoss softmaxVanishingX (softmaxVanishingY ε)
      (gdSoftmaxQTraj softmaxVanishingX (softmaxVanishingY ε) W_K
        (softmaxVanishingWV a) (softmaxVanishingWO a) η W_Q0 t)
      W_K (softmaxVanishingWV a) (softmaxVanishingWO a) = (1 / 2 : ℝ) * ε ^ 2 := by
  rw [softmaxVanishing_gdSoftmaxQTraj_const ha, softmaxLoss_def, Fin.sum_univ_one,
    frobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Matrix.sub_apply, softmaxMH_softmaxVanishing_apply ha, softmaxVanishingY_apply,
    ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]; ring

private lemma minRowSingularValue_softmaxVanishing_pos :
    0 < minRowSingularValue
      (gaussianScoreJacWQ softmaxVanishingX softmaxVanishingWQ0 softmaxVanishingWK0 0) := by
  let J := gaussianScoreJacWQ softmaxVanishingX softmaxVanishingWQ0 softmaxVanishingWK0 0
  let B : Matrix (Fin 1 × Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun ⟨_, k, j⟩ ⟨r, s⟩ ↦
      if r = k then (2 * Real.sqrt 2) * (if s = k then (if j = k then 1 else 0) else 1 / 2) else 0
  have hsqrt : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinv : B * Jᵀ = 1 := by
    ext ⟨i₁, k₁, j₁⟩ ⟨i₂, k₂, j₂⟩; rw [Subsingleton.elim i₁ 0, Subsingleton.elim i₂ 0]
    fin_cases k₁ <;> fin_cases j₁ <;> fin_cases k₂ <;> fin_cases j₂ <;>
      simp [B, J, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        gaussianScoreJacWQ_apply, gaussianScoreJacWQSample_apply, Matrix.one_apply] <;>
      nlinarith [hsqrt]
  have hB_pos : 0 < frobNorm B := by
    have h00 := abs_apply_le_frobNorm B (0, (0, 0)) (0, 0)
    have hval : B (0, (0, 0)) (0, 0) = 2 * Real.sqrt 2 := by simp [B]
    rw [hval, abs_of_pos (by positivity)] at h00
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  exact lt_of_lt_of_le (by positivity)
    (le_minRowSingularValue_of_mul_transpose_eq_one J B hinv hB_pos)

private lemma minAbsEntry_softmaxVanishing_eq_three :
    minAbsEntry (valueStackMatrix softmaxVanishingX (softmaxVanishingWV 1) *
      softmaxVanishingWO 1) = 3 := by
  have hentry : ∀ idx : Fin 1 × Fin 1 × Fin 2, ∀ c : Fin 1,
      (valueStackMatrix softmaxVanishingX (softmaxVanishingWV 1) *
        softmaxVanishingWO 1) idx c = 3 := by
    rintro ⟨i, h, k⟩ c
    rw [Subsingleton.elim i 0, Subsingleton.elim h 0, valueStackMatrix_mul_apply]
    exact softmaxVanishing_XVWO_apply one_ne_zero k c
  exact le_antisymm
    ((minAbsEntry_le _ (0, 0, 0) 0).trans_eq (by rw [hentry (0, 0, 0) 0]; norm_num))
    (le_minAbsEntry _ fun idx c ↦ by rw [hentry idx c]; norm_num)

/-- Complete separation between Gaussian and Softmax query-only gradient descent on the `2 × 2`
single-head model (`a = 1`, `W_0^Q = (1 / 2) I_2`, `W_0^K = I_2`):
1. For `y_1 = (3 + 1 / 1000, 3)ᵀ`, `softmaxLoss` stays stuck at `(1 / 2) * (1 / 1000) ^ 2 > 0`
   for all `t` and `η`.
2. Both non-degeneracy conditions `minRowSingularValue (gaussianScoreJacWQ ...) > 0` and
   `minAbsEntry (valueStackMatrix ... * W_O) > 0` hold at initialization, and for
   `y_1 = softmaxVanishingY ((1 / 2) * θ)` (`θ = gaussianWQInitBound ...`), the Softmax residual
   is bounded by `θ` while `softmaxLoss = (1 / 8) * θ ^ 2 > 0` forever along `gdSoftmaxQTraj`.
3. At `softmaxVanishingMatchedY`, the Gaussian residual is bounded by `θ` with positive initial
   `gaussianLoss`, so Gaussian `W^Q`-GD converges linearly to zero loss while Softmax `W^Q`-GD on
   the identical dataset and initialization stays stuck at `softmaxLoss ≥ 9 / 32 > 0`. -/
theorem softmaxVanishing_nonoptimal_and_init_satisfied :
    let X := softmaxVanishingX
    let W_Q0 := softmaxVanishingWQ0
    let W_K0 := softmaxVanishingWK0
    let W_V := softmaxVanishingWV 1
    let W_O := softmaxVanishingWO 1
    let δ₀ := minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 0)
    let θ := gaussianWQInitBound X W_Q0 W_K0 W_V W_O δ₀
    (∀ (η : ℝ) (t : ℕ),
      softmaxLoss X (softmaxVanishingY (1 / 1000))
        (gdSoftmaxQTraj X (softmaxVanishingY (1 / 1000)) W_K0 W_V W_O η W_Q0 t)
        W_K0 W_V W_O = (1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2) ∧
    0 < δ₀ ∧
    0 < minAbsEntry (valueStackMatrix X W_V * W_O) ∧
    frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V W_O - stackY (softmaxVanishingY ((1 / 2) * θ))) ≤ θ ∧
    (∀ (η : ℝ) (t : ℕ),
      0 < softmaxLoss X (softmaxVanishingY ((1 / 2) * θ))
        (gdSoftmaxQTraj X (softmaxVanishingY ((1 / 2) * θ)) W_K0 W_V W_O η W_Q0 t)
        W_K0 W_V W_O) ∧
    frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V W_O - stackY softmaxVanishingMatchedY) ≤ θ ∧
    0 < gaussianLoss X softmaxVanishingMatchedY W_Q0 W_K0 W_V W_O ∧
    (∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧ η * γ < 1 ∧ ∀ t : ℕ,
      gaussianLoss X softmaxVanishingMatchedY
        (gdGaussianQTraj X softmaxVanishingMatchedY W_K0 W_V W_O η W_Q0 t) W_K0 W_V W_O ≤
        (1 - η * γ) ^ t * gaussianLoss X softmaxVanishingMatchedY W_Q0 W_K0 W_V W_O) ∧
    (∀ (η : ℝ) (t : ℕ),
      (9 / 32 : ℝ) ≤ softmaxLoss X softmaxVanishingMatchedY
        (gdSoftmaxQTraj X softmaxVanishingMatchedY W_K0 W_V W_O η W_Q0 t) W_K0 W_V W_O) := by
  let X := softmaxVanishingX
  let W_Q0 := softmaxVanishingWQ0
  let W_K0 := softmaxVanishingWK0
  let W_V := softmaxVanishingWV 1
  let W_O := softmaxVanishingWO 1
  let δ₀ := minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 0)
  let θ := gaussianWQInitBound X W_Q0 W_K0 W_V W_O δ₀
  have hδ0 : 0 < δ₀ := minRowSingularValue_softmaxVanishing_pos
  have hV : 0 < minAbsEntry (valueStackMatrix X W_V * W_O) := by
    dsimp only [X, W_V, W_O]; rw [minAbsEntry_softmaxVanishing_eq_three]; norm_num
  have hθ : 0 < θ := gaussianWQInitBound_pos X W_Q0 W_K0 W_V W_O hδ0 hV
  have hsoft_err_sq :
      frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V W_O -
        stackY (softmaxVanishingY ((1 / 2) * θ))) ^ 2 = ((1 / 2 : ℝ) * θ) ^ 2 := by
    dsimp only [X, W_Q0, W_K0, W_V, W_O]
    rw [frobNorm_sq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.sub_apply, softmaxMHBatch_def, mhBatch_apply, stackY_apply,
      show mhSample (softmaxAttentionKernels softmaxVanishingX softmaxVanishingWQ0
          softmaxVanishingWK0 0) (softmaxVanishingX 0) (softmaxVanishingWV 1)
          (softmaxVanishingWO 1) =
        softmaxMH (softmaxVanishingX 0) softmaxVanishingWQ0 softmaxVanishingWK0
          (softmaxVanishingWV 1) (softmaxVanishingWO 1) from rfl,
      softmaxMH_softmaxVanishing_apply one_ne_zero, softmaxVanishingY_apply, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hsoft_init : frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V W_O -
      stackY (softmaxVanishingY ((1 / 2) * θ))) ≤ θ := by
    have h := (sq_eq_sq₀ (frobNorm_nonneg _) (by positivity : 0 ≤ (1 / 2 : ℝ) * θ)).mp
      hsoft_err_sq
    linarith
  have hsoft_pos : ∀ (η' : ℝ) (t : ℕ),
      0 < softmaxLoss X (softmaxVanishingY ((1 / 2) * θ))
        (gdSoftmaxQTraj X (softmaxVanishingY ((1 / 2) * θ)) W_K0 W_V W_O η' W_Q0 t)
        W_K0 W_V W_O := fun η' t ↦ by
    rw [softmaxLoss_gdSoftmaxQTraj_softmaxVanishingY one_ne_zero ((1 / 2) * θ) W_Q0 W_K0 η' t]
    positivity
  have herr_sq :
      frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V W_O - stackY softmaxVanishingMatchedY) ^ 2 =
        ((1 / 2 : ℝ) * θ) ^ 2 := by
    rw [frobNorm_sq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Matrix.sub_apply, gaussianMHBatch_def, mhBatch_apply, stackY_apply,
      show mhSample (gaussianAttentionKernels X W_Q0 W_K0 0) (X 0) W_V W_O =
        gaussianMH (X 0) W_Q0 W_K0 W_V W_O from rfl,
      softmaxVanishingMatchedY_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    dsimp only [X, W_Q0, W_K0, W_V, W_O, δ₀, θ]; ring
  have hinit : frobNorm (gaussianMHBatch X W_Q0 W_K0 W_V W_O - stackY softmaxVanishingMatchedY) ≤
      θ := by
    have h := (sq_eq_sq₀ (frobNorm_nonneg _) (by positivity : 0 ≤ (1 / 2 : ℝ) * θ)).mp herr_sq
    linarith
  have hgloss_pos : 0 < gaussianLoss X softmaxVanishingMatchedY W_Q0 W_K0 W_V W_O := by
    rw [gaussianLoss_eq_half_frobNorm_sq, herr_sq]; positivity
  have hδ_all : ∀ h : Fin 1, δ₀ ≤ minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 h) :=
    fun h ↦ by rw [Subsingleton.elim h 0]
  obtain ⟨η, hη0, hηγ, hconv⟩ :=
    gaussianLoss_gdGaussianQTraj_le X softmaxVanishingMatchedY W_Q0 W_K0 W_V W_O hδ0 hδ_all hV
      hinit
  let B_Q := 1 + headFrobNorm W_Q0
  let B_K := opNorm (blockDiag W_K0)
  let κ := Real.exp (-(frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2)))
  let γ := (1 / 4) * δ₀ ^ 2 * κ ^ 2 * minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2
  have hγ0 : 0 < γ := mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hδ0 2))
    (pow_pos (Real.exp_pos _) 2)) (pow_pos hV 2)
  have hsoft_stuck : ∀ (η' : ℝ) (t : ℕ),
      (9 / 32 : ℝ) ≤ softmaxLoss X softmaxVanishingMatchedY
        (gdSoftmaxQTraj X softmaxVanishingMatchedY W_K0 W_V W_O η' W_Q0 t) W_K0 W_V W_O := by
    intro η' t
    dsimp only [X, W_Q0, W_K0, W_V, W_O]
    rw [softmaxVanishing_gdSoftmaxQTraj_const one_ne_zero, softmaxLoss_def, Fin.sum_univ_one,
      frobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have hsm1 := softmaxMH_softmaxVanishing_apply one_ne_zero softmaxVanishingWQ0
      softmaxVanishingWK0 1 0
    have hmy1 : softmaxVanishingMatchedY 0 1 0 =
        gaussianMH (softmaxVanishingX 0) softmaxVanishingWQ0 softmaxVanishingWK0
          (softmaxVanishingWV 1) (softmaxVanishingWO 1) 1 0 := by
      simp [softmaxVanishingMatchedY_apply]
    have hgmh1 : (15 / 4 : ℝ) ≤ gaussianMH (softmaxVanishingX 0) softmaxVanishingWQ0
        softmaxVanishingWK0 (softmaxVanishingWV 1) (softmaxVanishingWO 1) 1 0 := by
      rw [gaussianMH_def, mhSample_eq_sum_heads, Matrix.sum_apply, Fin.sum_univ_one,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
      simp_rw [← Matrix.mul_assoc (softmaxVanishingX 0)]
      rw [softmaxVanishing_XVWO_apply one_ne_zero 0 0,
        softmaxVanishing_XVWO_apply one_ne_zero 1 0]
      have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hden : (8 : ℝ) ≤ 8 * Real.sqrt 2 := by linarith
      have hs10 : gaussianScore (softmaxVanishingX 0) (softmaxVanishingWQ0 0)
          (softmaxVanishingWK0 0) 1 0 = -5 / (8 * Real.sqrt 2) := by
        rw [gaussianScore_apply, Fin.sum_univ_two]
        simp [softmaxVanishingX_apply, softmaxVanishingWQ0_apply, softmaxVanishingWK0_apply]; ring
      have hs11 : gaussianScore (softmaxVanishingX 0) (softmaxVanishingWQ0 0)
          (softmaxVanishingWK0 0) 1 1 = -1 / (8 * Real.sqrt 2) := by
        rw [gaussianScore_apply, Fin.sum_univ_two]
        simp [softmaxVanishingX_apply, softmaxVanishingWQ0_apply, softmaxVanishingWK0_apply]; ring
      have hk10 : (3 / 8 : ℝ) ≤ gaussianKernel (softmaxVanishingX 0) (softmaxVanishingWQ0 0)
          (softmaxVanishingWK0 0) 1 0 := by
        rw [gaussianKernel_apply, hs10]
        have hge : -(5 / 8 : ℝ) ≤ -5 / (8 * Real.sqrt 2) := by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        linarith [Real.add_one_le_exp (-(5 / 8 : ℝ)), Real.exp_le_exp.mpr hge]
      have hk11 : (7 / 8 : ℝ) ≤ gaussianKernel (softmaxVanishingX 0) (softmaxVanishingWQ0 0)
          (softmaxVanishingWK0 0) 1 1 := by
        rw [gaussianKernel_apply, hs11]
        have hge : -(1 / 8 : ℝ) ≤ -1 / (8 * Real.sqrt 2) := by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ)), Real.exp_le_exp.mpr hge]
      linarith
    have h0_sq := sq_nonneg ((softmaxMH (softmaxVanishingX 0) softmaxVanishingWQ0
      softmaxVanishingWK0 (softmaxVanishingWV 1) (softmaxVanishingWO 1) -
      softmaxVanishingMatchedY 0) 0 0)
    simp only [Matrix.sub_apply] at h0_sq ⊢
    rw [hsm1, hmy1]; nlinarith
  exact ⟨fun η' t ↦ softmaxLoss_gdSoftmaxQTraj_softmaxVanishingY one_ne_zero (1 / 1000)
      W_Q0 W_K0 η' t,
    hδ0, hV, hsoft_init, hsoft_pos, hinit, hgloss_pos, ⟨η, γ, hη0, hγ0, hηγ, hconv⟩, hsoft_stuck⟩

/-- For any positive threshold `ν' > 0`, there exists `ε > 0` such that the `2 × 2` Softmax
vanishing-gradient configuration (`y_1 = softmaxVanishingY ε`, `a = 1`, `W_0^Q = (1 / 2) I_2`,
`W_0^K = I_2`) satisfies both conventions of the literal query-initialization ratio bound `≤ ν'`
and the `gaussianWQInitBound` neighborhood bound, has positive Softmax loss `(1 / 2) * ε ^ 2`, and
keeps Softmax query-only gradient descent permanently stationary for all `η` and `t`. -/
theorem softmaxVanishing_literal_init_satisfied {ν' : ℝ} (hν' : 0 < ν') :
    let X := softmaxVanishingX
    let W_Q0 := softmaxVanishingWQ0
    let W_K0 := softmaxVanishingWK0
    let W_V := softmaxVanishingWV 1
    let W_O := softmaxVanishingWO 1
    let δ₀ := minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 0)
    ∃ ε > 0,
      let y := softmaxVanishingY ε
      (∀ h : Fin 1,
        (2 : ℝ) * frobNorm (stackX X) ^ 5 *
            (largestSingularValue (W_Q0 h) + largestSingularValue (W_K0 h)) *
            Real.exp ((9 / 4 : ℝ) * frobNorm (stackX X) ^ 2 *
              (largestSingularValue (W_Q0 h) ^ 2 + largestSingularValue (W_K0 h) ^ 2)) /
            (minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2 *
              min (minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 h))
                (largestSingularValue (W_Q0 h))) *
            largestSingularValue (blockDiag W_V) * opNorm W_O *
            frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V W_O - stackY y) ≤ ν') ∧
      (∀ h : Fin 1,
        (2 : ℝ) * frobNorm (stackX X) ^ 5 *
            (largestSingularValue (W_Q0 h) + largestSingularValue (W_K0 h)) *
            Real.exp ((9 / 4 : ℝ) * frobNorm (stackX X) ^ 2 *
              (largestSingularValue (W_Q0 h) ^ 2 + largestSingularValue (W_K0 h) ^ 2)) /
            (minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2 *
              min (minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 h))
                (largestSingularValue (W_Q0 h))) *
            ((2 / 3 : ℝ) * (1 + largestSingularValue (blockDiag W_V))) * opNorm W_O *
            frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V W_O - stackY y) ≤ ν') ∧
      frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V W_O - stackY y) ≤
        gaussianWQInitBound X W_Q0 W_K0 W_V W_O δ₀ ∧
      0 < softmaxLoss X y W_Q0 W_K0 W_V W_O ∧
      ∀ (η : ℝ) (t : ℕ),
        gdSoftmaxQTraj X y W_K0 W_V W_O η W_Q0 t = W_Q0 ∧
        softmaxLoss X y (gdSoftmaxQTraj X y W_K0 W_V W_O η W_Q0 t) W_K0 W_V W_O =
          (1 / 2 : ℝ) * ε ^ 2 := by
  let X := softmaxVanishingX
  let W_Q0 := softmaxVanishingWQ0
  let W_K0 := softmaxVanishingWK0
  let W_V := softmaxVanishingWV 1
  let W_O := softmaxVanishingWO 1
  let δ₀ := minRowSingularValue (gaussianScoreJacWQ X W_Q0 W_K0 0)
  let θ := gaussianWQInitBound X W_Q0 W_K0 W_V W_O δ₀
  have hδ0 : 0 < δ₀ := minRowSingularValue_softmaxVanishing_pos
  have hV : 0 < minAbsEntry (valueStackMatrix X W_V * W_O) := by
    dsimp only [X, W_V, W_O]; rw [minAbsEntry_softmaxVanishing_eq_three]; norm_num
  have hθ : 0 < θ := gaussianWQInitBound_pos X W_Q0 W_K0 W_V W_O hδ0 hV
  have hsQ_pos : 0 < largestSingularValue (W_Q0 0) := by
    rw [largestSingularValue_eq_opNorm]
    have h00 := abs_apply_le_opNorm (W_Q0 0) 0 0
    have hval : W_Q0 0 0 0 = 1 / 2 := by simp [W_Q0]
    rw [hval, abs_of_pos (by norm_num)] at h00; linarith
  let pref : ℝ := (2 : ℝ) * frobNorm (stackX X) ^ 5 *
      (largestSingularValue (W_Q0 0) + largestSingularValue (W_K0 0)) *
      Real.exp ((9 / 4 : ℝ) * frobNorm (stackX X) ^ 2 *
        (largestSingularValue (W_Q0 0) ^ 2 + largestSingularValue (W_K0 0) ^ 2)) /
      (minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2 * min δ₀ (largestSingularValue (W_Q0 0))) *
      opNorm W_O
  have hpref_nn : 0 ≤ pref := by
    have := frobNorm_nonneg (stackX X); have := largestSingularValue_nonneg (W_K0 0)
    have := opNorm_nonneg W_O; have := lt_min hδ0 hsQ_pos; dsimp only [pref]; positivity
  let K₁ := pref * largestSingularValue (blockDiag W_V)
  let K₂ := pref * ((2 / 3 : ℝ) * (1 + largestSingularValue (blockDiag W_V)))
  have hK1_nn : 0 ≤ K₁ := mul_nonneg hpref_nn (largestSingularValue_nonneg _)
  have hK2_nn : 0 ≤ K₂ :=
    mul_nonneg hpref_nn (mul_nonneg (by norm_num) (add_nonneg zero_le_one
      (largestSingularValue_nonneg _)))
  have hden_pos : 0 < max K₁ K₂ + 1 := by linarith [le_max_left K₁ K₂]
  let ε := min θ (ν' / (max K₁ K₂ + 1))
  have hε : 0 < ε := lt_min hθ (div_pos hν' hden_pos)
  let y := softmaxVanishingY ε
  have herr : frobNorm (softmaxMHBatch X W_Q0 W_K0 W_V W_O - stackY y) = ε := by
    refine (sq_eq_sq₀ (frobNorm_nonneg _) hε.le).mp ?_
    dsimp only [X, W_Q0, W_K0, W_V, W_O, y]
    rw [frobNorm_sq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp only [Matrix.sub_apply, softmaxMHBatch_def, mhBatch_apply, stackY_apply,
      show mhSample (softmaxAttentionKernels softmaxVanishingX softmaxVanishingWQ0
          softmaxVanishingWK0 0) (softmaxVanishingX 0) (softmaxVanishingWV 1)
          (softmaxVanishingWO 1) =
        softmaxMH (softmaxVanishingX 0) softmaxVanishingWQ0 softmaxVanishingWK0
          (softmaxVanishingWV 1) (softmaxVanishingWO 1) from rfl,
      softmaxMH_softmaxVanishing_apply one_ne_zero, softmaxVanishingY_apply, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hK1_bound : K₁ * ε ≤ ν' := by
    calc K₁ * ε ≤ K₁ * (ν' / (max K₁ K₂ + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK1_nn
      _ ≤ (max K₁ K₂ + 1) * (ν' / (max K₁ K₂ + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left K₁ K₂])
            (div_nonneg hν'.le hden_pos.le)
      _ = ν' := mul_div_cancel₀ ν' hden_pos.ne'
  have hK2_bound : K₂ * ε ≤ ν' := by
    calc K₂ * ε ≤ K₂ * (ν' / (max K₁ K₂ + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK2_nn
      _ ≤ (max K₁ K₂ + 1) * (ν' / (max K₁ K₂ + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right K₁ K₂])
            (div_nonneg hν'.le hden_pos.le)
      _ = ν' := mul_div_cancel₀ ν' hden_pos.ne'
  refine ⟨ε, hε, fun h ↦ ?_, fun h ↦ ?_, herr.trans_le (min_le_left _ _), ?_, fun η t ↦ ?_⟩
  · rw [Subsingleton.elim h 0, herr]
    exact (show _ = K₁ * ε by dsimp only [K₁, pref]; ring).trans_le hK1_bound
  · rw [Subsingleton.elim h 0, herr]
    exact (show _ = K₂ * ε by dsimp only [K₂, pref]; ring).trans_le hK2_bound
  · rw [← gdSoftmaxQTraj_zero softmaxVanishingX (softmaxVanishingY ε)
        softmaxVanishingWK0 (softmaxVanishingWV 1) (softmaxVanishingWO 1) 0 softmaxVanishingWQ0,
      softmaxLoss_gdSoftmaxQTraj_softmaxVanishingY one_ne_zero]
    positivity
  · exact ⟨softmaxVanishing_gdSoftmaxQTraj_const one_ne_zero y W_Q0 W_K0 η t,
      softmaxLoss_gdSoftmaxQTraj_softmaxVanishingY one_ne_zero ε W_Q0 W_K0 η t⟩

end SoftmaxVanishingExample

end Papers.arxiv_2411_07538
