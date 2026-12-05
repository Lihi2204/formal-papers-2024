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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian Attention Gradients and Perturbation Bounds

This module establishes the analytical gradient formulas, score-Jacobian factorizations,
perturbation bounds, and Polyak–Łojasiewicz (PL) lower bounds for multi-head Transformers with
Gaussian kernel attention studied in Song et al. (`arXiv:2411.07538v1`). Local Lipschitz bounds
on bounded balls are split into `GaussianLipschitz`.

## Main declarations

- Exact Gaussian gradients and Jacobian factorization: `gaussianScoreGradCol`,
  `gaussianGradWQSample`, `hasGradientAt_gaussianLoss_WQ`, `differentiableAt_gaussianLoss_WQ`,
  `gradient_gaussianLoss_WQ`, `hasGradientAt_gaussianLoss_QKV`,
  `differentiableAt_gaussianLoss_QKV`, `gradient_gaussianLoss_QKV`,
  `vecRow_gaussianGradWQ_eq_transpose_mul`, `minRowSingularValue_mul_scoreGrad_le_gaussianGradWQ`.
- Perturbation, Jacobian Lipschitz, PL lower bound, and gradient upper bound:
  `frobNorm_gaussianScore_sub_WQ_le`, `frobNorm_gaussianKernel_sub_WQ_le`,
  `frobNorm_gaussianScoreJacWQSample_sub_le`, `frobNorm_gaussianScoreJacWQ_sub_le`,
  `frobNorm_gaussianScoreGradSample_sq_sum_ge`, `gaussianGradWQ_pl_bound`,
  `frobNorm_gaussianGradWQSample_le`, `frobNorm_gaussianGradWQ_le`,
  `gaussianKernel_ge_exp_neg_frobNorm_sq`.

## Source correspondence

- Section 3.2 (`\label{eq:gaussian}`, `\label{thm:Q}`): Gaussian kernel lower bound
  `gaussianKernel_ge_exp_neg_frobNorm_sq` and PL inequality `gaussianGradWQ_pl_bound`.
- Appendix 1.4 (`\label{lemma:gaussian}`, `\label{lemma:gaussianattention}`): exact gradients,
  score-Jacobian factorization, score and Jacobian perturbation bounds, and gradient norm bounds.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace Gradient

namespace Papers.arxiv_2411_07538

/-! ### 1. Auxiliary Norm, Cauchy–Schwarz, and Calculus Helpers -/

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
private lemma frobNorm_col_sq {p : Type*} [Fintype p] (v : Matrix p (Fin 1) ℝ) :
    frobNorm v ^ 2 = ∑ k : p, v k 0 ^ 2 := by rw [frobNorm_sq]; simp
private lemma frobNorm_row_mul_le {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (M : Matrix (Fin D) (Fin d) ℝ) (k : Fin n) :
    ∑ s : Fin d, (X_i * M) k s ^ 2 ≤ (∑ r : Fin D, X_i k r ^ 2) * opNorm M ^ 2 := by
  let row : Matrix (Fin 1) (Fin D) ℝ := Matrix.of fun _ r ↦ X_i k r
  have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_opNorm_le row M) 2
  rwa [show frobNorm (row * M) ^ 2 = ∑ s : Fin d, (X_i * M) k s ^ 2 by
      rw [frobNorm_sq]; simp [row, Matrix.mul_apply],
    mul_pow, show frobNorm row ^ 2 = ∑ r : Fin D, X_i k r ^ 2 by rw [frobNorm_sq]; simp [row]]
    at hsq
private lemma frobNorm_row_mul_le_frobNorm {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (M : Matrix (Fin D) (Fin d) ℝ) (k : Fin n) :
    ∑ s : Fin d, (X_i * M) k s ^ 2 ≤ (∑ r : Fin D, X_i k r ^ 2) * frobNorm M ^ 2 :=
  (frobNorm_row_mul_le X_i M k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (opNorm_nonneg M) (opNorm_le_frobNorm M) 2)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
private lemma sum_sq_row_mul_sub_le {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (A B : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    ∑ s : Fin d, ((X_i * A) k s - (X_i * B) j s) ^ 2 ≤
      (opNorm A ^ 2 + opNorm B ^ 2) *
        ((∑ r : Fin D, X_i k r ^ 2) + (∑ r : Fin D, X_i j r ^ 2)) := by
  let r1 := Real.sqrt (∑ s : Fin d, (X_i * A) k s ^ 2)
  let r2 := Real.sqrt (∑ s : Fin d, (X_i * B) j s ^ 2)
  let xk := Real.sqrt (∑ r : Fin D, X_i k r ^ 2)
  let xj := Real.sqrt (∑ r : Fin D, X_i j r ^ 2)
  have hr1_sq : r1 ^ 2 = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hr2_sq : r2 ^ 2 = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hxk_sq : xk ^ 2 = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hxj_sq : xj ^ 2 = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsub_sq : ∑ s : Fin d, ((X_i * A) k s - (X_i * B) j s) ^ 2 =
      r1 ^ 2 + r2 ^ 2 - 2 * ∑ s : Fin d, (X_i * A) k s * (X_i * B) j s := by
    simp_rw [show ∀ s : Fin d, ((X_i * A) k s - (X_i * B) j s) ^ 2 =
        (X_i * A) k s ^ 2 + (X_i * B) j s ^ 2 - 2 * ((X_i * A) k s * (X_i * B) j s) from
      fun _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hr1_sq, hr2_sq]
  have hcs_ab : -∑ s : Fin d, (X_i * A) k s * (X_i * B) j s ≤ r1 * r2 :=
    (neg_le_abs _).trans ((sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      (by rw [sq_abs, mul_pow, hr1_sq, hr2_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _))
  have hr1 : r1 ≤ opNorm A * xk :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (opNorm_nonneg A) (Real.sqrt_nonneg _))).mp
      (by rw [hr1_sq, mul_pow, hxk_sq, mul_comm]; exact frobNorm_row_mul_le X_i A k)
  have hr2 : r2 ≤ opNorm B * xj :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (opNorm_nonneg B) (Real.sqrt_nonneg _))).mp
      (by rw [hr2_sq, mul_pow, hxj_sq, mul_comm]; exact frobNorm_row_mul_le X_i B j)
  calc ∑ s : Fin d, ((X_i * A) k s - (X_i * B) j s) ^ 2
      ≤ (r1 + r2) ^ 2 := by linarith [show (r1 + r2) ^ 2 = r1 ^ 2 + r2 ^ 2 + 2 * (r1 * r2) by ring]
    _ ≤ (opNorm A * xk + opNorm B * xj) ^ 2 := pow_le_pow_left₀
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add hr1 hr2) 2
    _ ≤ (opNorm A ^ 2 + opNorm B ^ 2) * (xk ^ 2 + xj ^ 2) := by
        nlinarith [sq_nonneg (opNorm A * xj - opNorm B * xk)]
    _ = _ := by rw [hxk_sq, hxj_sq]
private lemma sum_const_mul_row_sq_mul_row_sq_add_le {n D : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ k : Fin n, ∑ j : Fin n, c * ((∑ r : Fin D, X_i k r ^ 2) *
      ((∑ r : Fin D, X_i k r ^ 2) + (∑ r : Fin D, X_i j r ^ 2))) ≤
      c * (2 * (n : ℝ) * frobNorm X_i ^ 4) := by
  simp_rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let a : Fin n → ℝ := fun k ↦ ∑ r : Fin D, X_i k r ^ 2
    have hsum_a : ∑ k : Fin n, a k = frobNorm X_i ^ 2 := by rw [frobNorm_sq]
    have hsum_sq : ∑ k : Fin n, a k ^ 2 ≤ (∑ k : Fin n, a k) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change ∑ k : Fin n, a k * ∑ j : Fin n, (a k + a j) ≤ 2 * (n : ℝ) * frobNorm X_i ^ 4
    rw [show ∑ k : Fin n, a k * ∑ j : Fin n, (a k + a j) =
        (n : ℝ) * (∑ k : Fin n, a k ^ 2) + (∑ k : Fin n, a k) ^ 2 by
      simp_rw [show ∀ k : Fin n, a k * ∑ j : Fin n, (a k + a j) =
          (n : ℝ) * a k ^ 2 + a k * ∑ j : Fin n, a j from fun k ↦ by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]]
    have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn]
    calc (n : ℝ) * (∑ k : Fin n, a k ^ 2) + (∑ k : Fin n, a k) ^ 2
        ≤ ((n : ℝ) + 1) * (∑ k : Fin n, a k) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ (2 * (n : ℝ)) * frobNorm X_i ^ 4 := by
          rw [show (∑ k : Fin n, a k) ^ 2 = frobNorm X_i ^ 4 by rw [hsum_a]; ring]
          exact mul_le_mul_of_nonneg_right hn1 (pow_nonneg (frobNorm_nonneg _) 4)
private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i : ι, a i * b i ≤ Real.sqrt (∑ i : ι, a i ^ 2) * Real.sqrt (∑ i : ι, b i ^ 2) := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
private lemma abs_exp_sub_exp_le_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have h1 : ∀ a b : ℝ, a ≤ 0 → b ≤ a → Real.exp a - Real.exp b ≤ a - b := fun a b ha hba ↦ by
    have hexp_t := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hba))
    have hlin := Real.add_one_le_exp (-(a - b)); have hexp_a := Real.exp_le_one_iff.mpr ha
    rw [show Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (-(a - b))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]; nlinarith [Real.exp_pos a]
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]; exact h1 u v hu hvu
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonneg (sub_nonneg.mpr huv)]; exact h1 v u hv huv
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
private lemma sum_comm_3 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ a : α, f a b c d := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma hasGradientAt_of_hasFDerivAt_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {L : EuclideanSpace ℝ ι →L[ℝ] ℝ}
    {x g : EuclideanSpace ℝ ι} (hf : HasFDerivAt f L x)
    (hg : ∀ i : ι, L (EuclideanSpace.single i 1) = g.ofLp i) : HasGradientAt f g x := by
  have hgrad : HasGradientAt f (∇ f x) x := hf.differentiableAt.hasGradientAt
  have heq : ∇ f x = g := by
    ext i; rw [← show inner ℝ (∇ f x) (EuclideanSpace.single i 1) = (∇ f x).ofLp i by
      rw [EuclideanSpace.inner_single_right]; simp, inner_gradient_left, hf.fderiv, hg i]
  rwa [heq] at hgrad
private lemma sum_triple_proj_single_ite {α : Type*} [DecidableEq α] {H D d : ℕ}
    (emb : Fin H × Fin D × Fin d → α) (hinj : Function.Injective emb)
    (target : α) (G : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
      G h r s * (EuclideanSpace.proj (𝕜 := ℝ) (emb (h, r, s)))
        (EuclideanSpace.single target 1)) =
      if h : ∃ idx, emb idx = target then G h.choose.1 h.choose.2.1 h.choose.2.2 else 0 := by
  rw [show (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
        G h r s * (EuclideanSpace.proj (𝕜 := ℝ) (emb (h, r, s)))
          (EuclideanSpace.single target 1)) =
      ∑ idx : Fin H × Fin D × Fin d,
        G idx.1 idx.2.1 idx.2.2 * (EuclideanSpace.proj (𝕜 := ℝ) (emb idx))
          (EuclideanSpace.single target 1) by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Fintype.sum_prod_type]]
  split_ifs with hex
  · let idx₀ := hex.choose; have hidx : emb idx₀ = target := hex.choose_spec
    rw [Finset.sum_eq_single idx₀]
    · simp [idx₀, hidx]
    · intro idx _ hne; simp [show emb idx ≠ target from fun h ↦ hne (hinj (h.trans hidx.symm))]
    · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem
  · exact Finset.sum_eq_zero fun idx _ ↦ by
      simp [show emb idx ≠ target from fun h ↦ hex ⟨idx, h⟩]
private lemma hasFDerivAt_matMul_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    {M : E → Matrix (Fin D) (Fin d) ℝ} {M' : Fin D → Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (hM : ∀ r s, HasFDerivAt (fun x ↦ M x r s) (M' r s) x₀) (k : Fin n) (s : Fin d) :
    HasFDerivAt (fun x ↦ (X_i * M x) k s) (∑ r : Fin D, X_i k r • M' r s) x₀ := by
  simpa [Matrix.mul_apply] using HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
    HasFDerivAt.const_mul (hM r s) (X_i k r)
private lemma hasFDerivAt_gaussianScore_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ) {Q K : E → Matrix (Fin D) (Fin d) ℝ}
    {Q' K' : Fin D → Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (hQ : ∀ r s, HasFDerivAt (fun x ↦ Q x r s) (Q' r s) x₀)
    (hK : ∀ r s, HasFDerivAt (fun x ↦ K x r s) (K' r s) x₀) (k j : Fin n) :
    HasFDerivAt (fun x ↦ gaussianScore X_i (Q x) (K x) k j)
      (-(2 * Real.sqrt d)⁻¹ •
        ∑ s : Fin d, (2 * ((X_i * Q x₀) k s - (X_i * K x₀) j s)) •
          ((∑ r : Fin D, X_i k r • Q' r s) - (∑ r : Fin D, X_i j r • K' r s))) x₀ := by
  have hdiff : ∀ s : Fin d, HasFDerivAt (fun x ↦ (X_i * Q x) k s - (X_i * K x) j s) _ x₀ :=
    fun s ↦ HasFDerivAt.fun_sub (hasFDerivAt_matMul_entry X_i hQ k s)
      (hasFDerivAt_matMul_entry X_i hK j s)
  have hsq : ∀ s : Fin d, HasFDerivAt (fun x ↦ ((X_i * Q x) k s - (X_i * K x) j s) ^ 2)
      ((2 * ((X_i * Q x₀) k s - (X_i * K x₀) j s)) •
        ((∑ r : Fin D, X_i k r • Q' r s) - (∑ r : Fin D, X_i j r • K' r s))) x₀ := fun s ↦ by
    simpa only [sq, show ((X_i * Q x₀) k s - (X_i * K x₀) j s) •
          ((∑ r : Fin D, X_i k r • Q' r s) - (∑ r : Fin D, X_i j r • K' r s)) +
        ((X_i * Q x₀) k s - (X_i * K x₀) j s) •
          ((∑ r : Fin D, X_i k r • Q' r s) - (∑ r : Fin D, X_i j r • K' r s)) =
        (2 * ((X_i * Q x₀) k s - (X_i * K x₀) j s)) •
          ((∑ r : Fin D, X_i k r • Q' r s) - (∑ r : Fin D, X_i j r • K' r s)) by
      rw [← add_smul, two_mul]] using HasFDerivAt.fun_mul (hdiff s) (hdiff s)
  have hdiv := HasFDerivAt.mul_const (HasFDerivAt.fun_neg
    (HasFDerivAt.fun_sum (u := Finset.univ) fun s _ ↦ hsq s)) (2 * Real.sqrt d)⁻¹
  rw [show (fun x ↦ (-∑ s : Fin d, ((X_i * Q x) k s - (X_i * K x) j s) ^ 2) *
      (2 * Real.sqrt d)⁻¹) = fun x ↦ gaussianScore X_i (Q x) (K x) k j by
    ext x; rw [gaussianScore_apply, neg_div, div_eq_mul_inv, neg_mul]] at hdiv
  convert hdiv using 1; ext v; simp [mul_comm]
private lemma hasFDerivAt_gaussianKernel_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ) {Q K : E → Matrix (Fin D) (Fin d) ℝ}
    {Q' K' : Fin D → Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (hQ : ∀ r s, HasFDerivAt (fun x ↦ Q x r s) (Q' r s) x₀)
    (hK : ∀ r s, HasFDerivAt (fun x ↦ K x r s) (K' r s) x₀) (k j : Fin n) :
    HasFDerivAt (fun x ↦ gaussianKernel X_i (Q x) (K x) k j)
      (gaussianKernel X_i (Q x₀) (K x₀) k j •
        (-(2 * Real.sqrt d)⁻¹ •
          ∑ s : Fin d, (2 * ((X_i * Q x₀) k s - (X_i * K x₀) j s)) •
            ((∑ r : Fin D, X_i k r • Q' r s) - (∑ r : Fin D, X_i j r • K' r s)))) x₀ := by
  simpa [gaussianKernel_apply] using HasFDerivAt.exp (hasFDerivAt_gaussianScore_entry X_i hQ hK k j)
private lemma hasFDerivAt_mhSample_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {S : E → Fin H → Matrix (Fin n) (Fin n) ℝ} {V : E → Fin H → Matrix (Fin D) (Fin d) ℝ}
    {S' : Fin H → Fin n → Fin n → E →L[ℝ] ℝ} {V' : Fin H → Fin D → Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (hS : ∀ h k j, HasFDerivAt (fun x ↦ S x h k j) (S' h k j) x₀)
    (hV : ∀ h r s, HasFDerivAt (fun x ↦ V x h r s) (V' h r s) x₀) (k : Fin n) :
    HasFDerivAt (fun x ↦ mhSample (S x) X_i (V x) W_O k 0)
      (∑ h : Fin H, ∑ j : Fin n,
        (((X_i * V x₀ h) * headOutput W_O h) j 0 • S' h k j +
          S x₀ h k j • ∑ r : Fin D, ∑ s : Fin d, (X_i j r * headOutput W_O h s 0) • V' h r s))
      x₀ := by
  have hterm : ∀ h : Fin H, ∀ j : Fin n, HasFDerivAt
      (fun x ↦ S x h k j * ∑ r : Fin D, ∑ s : Fin d, X_i j r * V x h r s * headOutput W_O h s 0)
      (((X_i * V x₀ h) * headOutput W_O h) j 0 • S' h k j +
        S x₀ h k j • ∑ r : Fin D, ∑ s : Fin d, (X_i j r * headOutput W_O h s 0) • V' h r s)
      x₀ := fun h j ↦ by
    have hv_rs : ∀ r : Fin D, ∀ s : Fin d,
        HasFDerivAt (fun x ↦ X_i j r * V x h r s * headOutput W_O h s 0)
          ((X_i j r * headOutput W_O h s 0) • V' h r s) x₀ := fun r s ↦ by
      convert HasFDerivAt.mul_const (HasFDerivAt.const_mul (hV h r s) (X_i j r))
        (headOutput W_O h s 0) using 1; ext v; simp [mul_assoc, mul_left_comm]
    have hprod := HasFDerivAt.fun_mul (hS h k j) (HasFDerivAt.fun_sum (u := Finset.univ)
      fun r _ ↦ HasFDerivAt.fun_sum (u := Finset.univ) fun s _ ↦ hv_rs r s)
    rw [show (∑ r : Fin D, ∑ s : Fin d, X_i j r * V x₀ h r s * headOutput W_O h s 0) =
        ((X_i * V x₀ h) * headOutput W_O h) j 0 by
      rw [Finset.sum_comm, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Matrix.mul_apply, Finset.sum_mul]] at hprod
    convert hprod using 1; exact add_comm _ _
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun h : Fin H ↦ fun _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm h j
  rw [show (fun x ↦ ∑ h : Fin H, ∑ j : Fin n,
        S x h k j * ∑ r : Fin D, ∑ s : Fin d, X_i j r * V x h r s * headOutput W_O h s 0) =
      fun x ↦ mhSample (S x) X_i (V x) W_O k 0 by
    ext x; rw [mhSample_eq_sum_heads, Matrix.sum_apply]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [show (∑ j : Fin n, S x h k j * ∑ r : Fin D, ∑ s : Fin d,
          X_i j r * V x h r s * headOutput W_O h s 0) =
        ∑ s : Fin d, ∑ r : Fin D, ∑ j : Fin n,
          S x h k j * (X_i j r * V x h r s * headOutput W_O h s 0) by
      simp_rw [Finset.mul_sum, show ∀ j : Fin n, (∑ r : Fin D, ∑ s : Fin d,
            S x h k j * (X_i j r * V x h r s * headOutput W_O h s 0)) =
          ∑ s : Fin d, ∑ r : Fin D, S x h k j * (X_i j r * V x h r s * headOutput W_O h s 0)
        from fun _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum
  exact hsum
private lemma hasFDerivAt_mhLoss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {S : E → Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ} {V : E → Fin H → Matrix (Fin D) (Fin d) ℝ}
    {S' : Fin N → Fin H → Fin n → Fin n → E →L[ℝ] ℝ} {V' : Fin H → Fin D → Fin d → E →L[ℝ] ℝ}
    {x₀ : E} (hS : ∀ i h k j, HasFDerivAt (fun x ↦ S x i h k j) (S' i h k j) x₀)
    (hV : ∀ h r s, HasFDerivAt (fun x ↦ V x h r s) (V' h r s) x₀) :
    HasFDerivAt
      (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N, frobNorm (mhSample (S x i) (X i) (V x) W_O - y i) ^ 2)
      ((1 / 2 : ℝ) • ∑ i : Fin N, ∑ k : Fin n,
        (2 * (mhSample (S x₀ i) (X i) (V x₀) W_O k 0 - y i k 0)) •
          ∑ h : Fin H, ∑ j : Fin n,
            (((X i * V x₀ h) * headOutput W_O h) j 0 • S' i h k j +
              S x₀ i h k j • ∑ r : Fin D, ∑ s : Fin d,
                (X i j r * headOutput W_O h s 0) • V' h r s)) x₀ := by
  have hsq : ∀ (i : Fin N) (k : Fin n),
      HasFDerivAt (fun x ↦ (mhSample (S x i) (X i) (V x) W_O k 0 - y i k 0) ^ 2)
        ((2 * (mhSample (S x₀ i) (X i) (V x₀) W_O k 0 - y i k 0)) •
          ∑ h : Fin H, ∑ j : Fin n,
            (((X i * V x₀ h) * headOutput W_O h) j 0 • S' i h k j +
              S x₀ i h k j • ∑ r : Fin D, ∑ s : Fin d,
                (X i j r * headOutput W_O h s 0) • V' h r s)) x₀ := fun i k ↦ by
    have hd := HasFDerivAt.fun_sub (hasFDerivAt_mhSample_entry (X i) W_O (hS i) hV k)
      (hasFDerivAt_const (y i k 0) x₀)
    convert HasFDerivAt.fun_mul hd hd using 1
    · ext x; ring
    · ext v; simp [two_mul, add_mul]
  have hconst := HasFDerivAt.const_mul (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hsq i k) (1 / 2 : ℝ)
  rw [show (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ k : Fin n,
        (mhSample (S x i) (X i) (V x) W_O k 0 - y i k 0) ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N, frobNorm (mhSample (S x i) (X i) (V x) W_O - y i) ^ 2 by
    ext x; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [frobNorm_col_sq]; simp] at hconst
  exact hconst

end Helpers

/-! ### 2. Exact Gaussian Gradients and Score-Jacobian Factorization -/

section Lemma6

/-- Stacked per-head score-gradient column `vec_row(∂f(M; X)/∂C_h) ∈ ℝ^{(N × n × n) × 1}`
for Gaussian attention. -/
def gaussianScoreGradCol {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    Matrix (Fin N × Fin n × Fin n) (Fin 1) ℝ :=
  Matrix.of fun (i, (k, j)) _ ↦ gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j
/-- Definitional expansion of `gaussianScoreGradCol`. -/
theorem gaussianScoreGradCol_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    gaussianScoreGradCol X y W_Q W_K W_V W_O h =
      Matrix.of fun (i, (k, j)) _ ↦ gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j := rfl
@[simp] theorem gaussianScoreGradCol_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) (i : Fin N) (k j : Fin n) (c : Fin 1) :
    gaussianScoreGradCol X y W_Q W_K W_V W_O h (i, (k, j)) c =
      gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h k j := rfl
/-- Squared Frobenius norm of `gaussianScoreGradCol` equals the sum of sample squared norms. -/
theorem frobNorm_gaussianScoreGradCol_sq {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    frobNorm (gaussianScoreGradCol X y W_Q W_K W_V W_O h) ^ 2 =
      ∑ i : Fin N, frobNorm (gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h) ^ 2 := by
  rw [frobNorm_col_sq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [frobNorm_sq, Fintype.sum_prod_type]; simp
/-- Single-sample per-head query gradient `∂f(M; X_i)/∂W_h^Q ∈ ℝ^{D × d}` for Gaussian
attention. -/
def gaussianGradWQSample {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) : Matrix (Fin D) (Fin d) ℝ :=
  Matrix.of fun r s ↦ ∑ k : Fin n, ∑ j : Fin n,
    gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h k j *
      gaussianScoreJacWQSample X_i (W_Q h) (W_K h) (k, j) (r, s)
/-- Definitional expansion of `gaussianGradWQSample`. -/
theorem gaussianGradWQSample_def {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    gaussianGradWQSample X_i y_i W_Q W_K W_V W_O h = Matrix.of fun r s ↦ ∑ k : Fin n, ∑ j : Fin n,
      gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h k j *
        gaussianScoreJacWQSample X_i (W_Q h) (W_K h) (k, j) (r, s) := rfl
@[simp] theorem gaussianGradWQSample_apply {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) (r : Fin D) (s : Fin d) :
    gaussianGradWQSample X_i y_i W_Q W_K W_V W_O h r s = ∑ k : Fin n, ∑ j : Fin n,
      gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h k j *
        gaussianScoreJacWQSample X_i (W_Q h) (W_K h) (k, j) (r, s) := rfl
/-- Decomposition of `gaussianGradWQ` as the sum over samples of `gaussianGradWQSample`. -/
theorem gaussianGradWQ_eq_sum_sample {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    gaussianGradWQ X y W_Q W_K W_V W_O h =
      ∑ i : Fin N, gaussianGradWQSample (X i) (y i) W_Q W_K W_V W_O h := by
  ext r s; rw [gaussianGradWQ_apply, Matrix.sum_apply]; rfl
/-- Row-major vectorization of `gaussianGradWQSample` factors through
`(gaussianScoreJacWQSample ...)ᵀ`. -/
theorem vecRow_gaussianGradWQSample_eq_transpose_mul {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    vecRow (gaussianGradWQSample X_i y_i W_Q W_K W_V W_O h) =
      (gaussianScoreJacWQSample X_i (W_Q h) (W_K h))ᵀ *
        vecRow (gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h) := by
  ext ⟨r, s⟩ c; fin_cases c
  rw [vecRow_apply, gaussianGradWQSample_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_apply, vecRow_apply, mul_comm]
/-- Entrywise formula for the single-sample Gaussian score gradient
`gaussianScoreGradSample`. -/
theorem gaussianScoreGradSample_apply {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) (k j : Fin n) :
    gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h k j =
      (gaussianMH X_i W_Q W_K W_V W_O k 0 - y_i k 0) *
        ((X_i * W_V h) * headOutput W_O h) j 0 * gaussianKernel X_i (W_Q h) (W_K h) k j := by
  rw [gaussianScoreGradSample_def, Matrix.hadamard_apply]; congr 1; rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.sub_apply]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma fderiv_gaussianLoss_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {Q K V : E → Fin H → Matrix (Fin D) (Fin d) ℝ}
    {Q' K' V' : Fin H → Fin D → Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (hQ : ∀ h r s, HasFDerivAt (fun x ↦ Q x h r s) (Q' h r s) x₀)
    (hK : ∀ h r s, HasFDerivAt (fun x ↦ K x h r s) (K' h r s) x₀)
    (hV : ∀ h r s, HasFDerivAt (fun x ↦ V x h r s) (V' h r s) x₀) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun x ↦ gaussianLoss X y (Q x) (K x) (V x) W_O) L x₀ ∧
      ∀ v : E, L v =
        (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
          gaussianGradWQ X y (Q x₀) (K x₀) (V x₀) W_O h r s * Q' h r s v) +
        (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
          gaussianGradWK X y (Q x₀) (K x₀) (V x₀) W_O h r s * K' h r s v) +
        (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
          gradWVBlock (gaussianAttentionKernels X (Q x₀) (K x₀)) X y
            (V x₀) W_O h r s * V' h r s v) := by
  have hloss := hasFDerivAt_mhLoss X y W_O
    (fun i h k j ↦ hasFDerivAt_gaussianKernel_entry (X i) (hQ h) (hK h) k j) hV
  rw [show (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin N, frobNorm (mhSample (fun h ↦
        gaussianKernel (X i) (Q x h) (K x h)) (X i) (V x) W_O - y i) ^ 2) =
      fun x ↦ gaussianLoss X y (Q x) (K x) (V x) W_O by ext x; rw [gaussianLoss_def]; rfl]
    at hloss
  refine ⟨_, hloss, fun v ↦ ?_⟩
  let termQ i h r s k j := gaussianScoreGradSample (X i) (y i) (Q x₀) (K x₀) (V x₀) W_O h k j *
    gaussianScoreJacWQSample (X i) (Q x₀ h) (K x₀ h) (k, j) (r, s) * Q' h r s v
  let termK i h r s k j := gaussianScoreGradSample (X i) (y i) (Q x₀) (K x₀) (V x₀) W_O h k j *
    ((1 / Real.sqrt d) * X i j r * ((X i * Q x₀ h) k s - (X i * K x₀ h) j s)) * K' h r s v
  let termV i h r s k j := (gaussianMH (X i) (Q x₀) (K x₀) (V x₀) W_O k 0 - y i k 0) *
    gaussianKernel (X i) (Q x₀ h) (K x₀ h) k j * X i j r * headOutput W_O h s 0 * V' h r s v
  simp only [FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add, FunLike.coe_sub, Pi.smul_apply,
    Finset.sum_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    show ∀ i, mhSample (fun h ↦ gaussianKernel (X i) (Q x₀ h) (K x₀ h))
      (X i) (V x₀) W_O = gaussianMH (X i) (Q x₀) (K x₀) (V x₀) W_O from fun _ ↦ rfl]
  have hswap : ∀ f : Fin H → Fin D → Fin d → Fin n → Fin n → ℝ,
      (∑ k : Fin n, ∑ h : Fin H, ∑ j : Fin n, ∑ s : Fin d, ∑ r : Fin D, f h r s k j) =
        ∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d, ∑ k : Fin n, ∑ j : Fin n, f h r s k j := by
    intro f; rw [sum_comm_3]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp_rw [show ∀ j s, (∑ k, ∑ r, f h r s k j) = ∑ r, ∑ k, f h r s k j from
      fun _ _ ↦ Finset.sum_comm]; rw [sum_comm_3, Finset.sum_comm]
  have hsample : ∀ i : Fin N,
      (1 / 2 : ℝ) * ∑ k : Fin n,
        (2 * (gaussianMH (X i) (Q x₀) (K x₀) (V x₀) W_O k 0 - y i k 0)) *
          ∑ h : Fin H, ∑ j : Fin n,
            (((X i * V x₀ h) * headOutput W_O h) j 0 *
                (gaussianKernel (X i) (Q x₀ h) (K x₀ h) k j *
                  (-(2 * Real.sqrt d)⁻¹ *
                    ∑ s : Fin d, (2 * ((X i * Q x₀ h) k s - (X i * K x₀ h) j s)) *
                      ((∑ r : Fin D, X i k r * Q' h r s v) -
                        (∑ r : Fin D, X i j r * K' h r s v)))) +
              gaussianKernel (X i) (Q x₀ h) (K x₀ h) k j *
                ∑ r : Fin D, ∑ s : Fin d, (X i j r * headOutput W_O h s 0) * V' h r s v) =
      (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d, ∑ k : Fin n, ∑ j : Fin n, termQ i h r s k j) +
      (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d, ∑ k : Fin n, ∑ j : Fin n, termK i h r s k j) +
      (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
        ((gaussianAttentionKernels X (Q x₀) (K x₀) i h * X i)ᵀ *
          (mhSample (gaussianAttentionKernels X (Q x₀) (K x₀) i) (X i) (V x₀) W_O - y i) *
          (headOutput W_O h)ᵀ) r s * V' h r s v) := by
    intro i; rw [Finset.mul_sum, ← hswap (termQ i), ← hswap (termK i)]
    rw [show (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
          ((gaussianAttentionKernels X (Q x₀) (K x₀) i h * X i)ᵀ *
            (mhSample (gaussianAttentionKernels X (Q x₀) (K x₀) i) (X i) (V x₀) W_O - y i) *
            (headOutput W_O h)ᵀ) r s * V' h r s v) =
        ∑ k : Fin n, ∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d, ∑ j : Fin n, termV i h r s k j by
      rw [sum_comm_3]; refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ ?_
      rw [gaussianAttentionKernels_def, ← gaussianMH_def]; dsimp only [termV]
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Matrix.transpose_apply]
      simp only [Matrix.transpose_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.sub_apply]; simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ∀ Z : ℝ, (1 / 2 : ℝ) * ((2 * (gaussianMH (X i) (Q x₀) (K x₀) (V x₀) W_O k 0 -
        y i k 0)) * Z) = (gaussianMH (X i) (Q x₀) (K x₀) (V x₀) W_O k 0 - y i k 0) * Z from
      fun _ ↦ by ring, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]; simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    rw [show (∑ j : Fin n, (gaussianMH (X i) (Q x₀) (K x₀) (V x₀) W_O k 0 - y i k 0) *
          (gaussianKernel (X i) (Q x₀ h) (K x₀ h) k j *
            ∑ r : Fin D, ∑ s : Fin d, (X i j r * headOutput W_O h s 0) * V' h r s v)) =
        ∑ r : Fin D, ∑ s : Fin d, ∑ j : Fin n, termV i h r s k j by
      simp_rw [show ∀ j : Fin n, (gaussianMH (X i) (Q x₀) (K x₀) (V x₀) W_O k 0 - y i k 0) *
            (gaussianKernel (X i) (Q x₀ h) (K x₀ h) k j *
              ∑ r : Fin D, ∑ s : Fin d, (X i j r * headOutput W_O h s 0) * V' h r s v) =
          ∑ r : Fin D, ∑ s : Fin d, termV i h r s k j from fun j ↦ by
        dsimp only [termV]; rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]; congr 1
    simp_rw [show ∀ j : Fin n, (gaussianMH (X i) (Q x₀) (K x₀) (V x₀) W_O k 0 - y i k 0) *
          ((X i * V x₀ h * headOutput W_O h) j 0 * (gaussianKernel (X i) (Q x₀ h) (K x₀ h) k j *
            (-(2 * Real.sqrt d)⁻¹ * ∑ s : Fin d, 2 * ((X i * Q x₀ h) k s - (X i * K x₀ h) j s) *
              (∑ r : Fin D, X i k r * Q' h r s v - ∑ r : Fin D, X i j r * K' h r s v)))) =
        (∑ s : Fin d, ∑ r : Fin D, termQ i h r s k j) +
        (∑ s : Fin d, ∑ r : Fin D, termK i h r s k j) from fun j ↦ by
      rw [← Finset.sum_add_distrib]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show (2 * ((X i * Q x₀ h) k s - (X i * K x₀ h) j s)) *
            ((∑ r : Fin D, X i k r * Q' h r s v) - (∑ r : Fin D, X i j r * K' h r s v)) =
          ∑ r : Fin D, (2 * ((X i * Q x₀ h) k s - (X i * K x₀ h) j s)) *
            (X i k r * Q' h r s v - X i j r * K' h r s v) by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ (mul_sub _ _ _).symm,
        ← Finset.sum_add_distrib]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [termQ, termK]; rw [gaussianScoreGradSample_apply, gaussianScoreJacWQSample_apply]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have hsqrt : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
        field_simp [hsqrt]; ring]
    rw [Finset.sum_add_distrib (s := Finset.univ)]
  rw [Finset.mul_sum]; simp_rw [hsample]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · rw [sum_comm_3]; exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by
        dsimp only [termQ]; rw [gaussianGradWQ_apply]; simp_rw [Finset.sum_mul]
  · rw [sum_comm_3]; exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by
        dsimp only [termK]; rw [gaussianGradWK_apply]; simp_rw [Finset.sum_mul]
  · rw [sum_comm_3]; exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by rw [gradWVBlock_def, Matrix.sum_apply, Finset.sum_mul]
/-- Exact Fréchet gradient of `gaussianLoss` with respect to the query weight family `W^Q`. -/
theorem hasGradientAt_gaussianLoss_WQ {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    HasGradientAt (fun q ↦ gaussianLoss X y (unpackHead q) W_K W_V W_O)
      (packHead (gaussianGradWQ X y (unpackHead p) W_K W_V W_O)) p := by
  classical
  obtain ⟨L, hL, hL_apply⟩ := fderiv_gaussianLoss_apply X y W_O
    (Q := unpackHead) (K := fun _ ↦ W_K) (V := fun _ ↦ W_V)
    (Q' := fun h r s ↦ EuclideanSpace.proj (𝕜 := ℝ) (h, r, s))
    (K' := fun _ _ _ ↦ 0) (V' := fun _ _ _ ↦ 0)
    (fun h r s ↦ (EuclideanSpace.proj (𝕜 := ℝ) (h, r, s)).hasFDerivAt)
    (fun h r s ↦ hasFDerivAt_const (W_K h r s) p) (fun h r s ↦ hasFDerivAt_const (W_V h r s) p)
  refine hasGradientAt_of_hasFDerivAt_euclidean hL fun ⟨h₀, r₀, s₀⟩ ↦ ?_
  rw [hL_apply, show (packHead (gaussianGradWQ X y (unpackHead p) W_K W_V W_O)).ofLp
      (h₀, r₀, s₀) = gaussianGradWQ X y (unpackHead p) W_K W_V W_O h₀ r₀ s₀ from rfl]
  simp only [zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [sum_triple_proj_single_ite (fun idx ↦ idx) Function.injective_id (h₀, r₀, s₀) _]
  split_ifs with h
  · rw [h.choose_spec]
  · exact absurd ⟨(h₀, r₀, s₀), rfl⟩ h
/-- Differentiability of `gaussianLoss` with respect to the query weight family `W^Q`. -/
theorem differentiableAt_gaussianLoss_WQ {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    DifferentiableAt ℝ (fun q ↦ gaussianLoss X y (unpackHead q) W_K W_V W_O) p :=
  (hasGradientAt_gaussianLoss_WQ X y W_K W_V W_O p).differentiableAt
/-- Exact `gradient` of `gaussianLoss` with respect to the query weight family `W^Q`. -/
theorem gradient_gaussianLoss_WQ {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    gradient (fun q ↦ gaussianLoss X y (unpackHead q) W_K W_V W_O) p =
      packHead (gaussianGradWQ X y (unpackHead p) W_K W_V W_O) :=
  (hasGradientAt_gaussianLoss_WQ X y W_K W_V W_O p).gradient
/-- Exact joint Fréchet gradient of `gaussianLoss` with respect to `(W^Q, W^K, W^V)`. -/
theorem hasGradientAt_gaussianLoss_QKV {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (q : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    HasGradientAt (fun r ↦ gaussianLoss X y (unpackQ r) (unpackK r) (unpackV r) W_O)
      (packParam (gaussianGradWQ X y (unpackQ q) (unpackK q) (unpackV q) W_O)
        (gaussianGradWK X y (unpackQ q) (unpackK q) (unpackV q) W_O)
        (gradWVBlock (gaussianAttentionKernels X (unpackQ q) (unpackK q)) X y
          (unpackV q) W_O)) q := by
  classical
  obtain ⟨L, hL, hL_apply⟩ := fderiv_gaussianLoss_apply X y W_O
    (Q := unpackQ) (K := unpackK) (V := unpackV)
    (Q' := fun h r s ↦ EuclideanSpace.proj (𝕜 := ℝ) (0, h, r, s))
    (K' := fun h r s ↦ EuclideanSpace.proj (𝕜 := ℝ) (1, h, r, s))
    (V' := fun h r s ↦ EuclideanSpace.proj (𝕜 := ℝ) (2, h, r, s))
    (fun h r s ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0, h, r, s)).hasFDerivAt)
    (fun h r s ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1, h, r, s)).hasFDerivAt)
    (fun h r s ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2, h, r, s)).hasFDerivAt)
  refine hasGradientAt_of_hasFDerivAt_euclidean hL fun ⟨slot, h₀, r₀, s₀⟩ ↦ ?_
  rw [hL_apply]
  have hcollapse : ∀ (sl : Fin 3) (G : Fin H → Matrix (Fin D) (Fin d) ℝ),
      (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
        G h r s * (EuclideanSpace.proj (𝕜 := ℝ) (sl, h, r, s))
          (EuclideanSpace.single (slot, h₀, r₀, s₀) 1)) = if sl = slot then G h₀ r₀ s₀ else 0 := by
    intro sl G; have hinj : Function.Injective (fun idx : Fin H × Fin D × Fin d ↦ (sl, idx)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    rw [sum_triple_proj_single_ite (fun idx ↦ (sl, idx)) hinj (slot, h₀, r₀, s₀) G]
    split_ifs with hex hsl hsl
    · subst hsl; rw [hinj hex.choose_spec]
    · exact absurd (Prod.mk.inj hex.choose_spec).1 hsl
    · subst hsl; exact absurd ⟨(h₀, r₀, s₀), rfl⟩ hex
    · rfl
  rw [hcollapse 0 _, hcollapse 1 _, hcollapse 2 _]; fin_cases slot <;> simp [packParam_def]
/-- Joint differentiability of `gaussianLoss` with respect to `(W^Q, W^K, W^V)`. -/
theorem differentiableAt_gaussianLoss_QKV {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (q : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    DifferentiableAt ℝ (fun r ↦ gaussianLoss X y (unpackQ r) (unpackK r) (unpackV r) W_O) q :=
  (hasGradientAt_gaussianLoss_QKV X y W_O q).differentiableAt
/-- Exact joint `gradient` of `gaussianLoss` with respect to `(W^Q, W^K, W^V)`. -/
theorem gradient_gaussianLoss_QKV {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (q : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    gradient (fun r ↦ gaussianLoss X y (unpackQ r) (unpackK r) (unpackV r) W_O) q =
      packParam (gaussianGradWQ X y (unpackQ q) (unpackK q) (unpackV q) W_O)
        (gaussianGradWK X y (unpackQ q) (unpackK q) (unpackV q) W_O)
        (gradWVBlock (gaussianAttentionKernels X (unpackQ q) (unpackK q)) X y
          (unpackV q) W_O) := (hasGradientAt_gaussianLoss_QKV X y W_O q).gradient
/-- Row-major vectorization of `gaussianGradWQ` factors through the transpose of the stacked
score Jacobian `gaussianScoreJacWQ`. -/
theorem vecRow_gaussianGradWQ_eq_transpose_mul {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    vecRow (gaussianGradWQ X y W_Q W_K W_V W_O h) =
      (gaussianScoreJacWQ X W_Q W_K h)ᵀ * gaussianScoreGradCol X y W_Q W_K W_V W_O h := by
  ext ⟨r, s⟩ c; fin_cases c
  rw [vecRow_apply, gaussianGradWQ_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl
      fun j _ ↦ by rw [Matrix.transpose_apply, gaussianScoreJacWQ_apply,
        gaussianScoreGradCol_apply, mul_comm]
/-- Lower bound on `‖∂f/∂W_h^Q‖_F²` via the smallest row singular value of `∂C_h/∂W_h^Q`. -/
theorem minRowSingularValue_mul_scoreGrad_le_gaussianGradWQ {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    minRowSingularValue (gaussianScoreJacWQ X W_Q W_K h) ^ 2 *
      (∑ i : Fin N, frobNorm (gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h) ^ 2) ≤
      frobNorm (gaussianGradWQ X y W_Q W_K W_V W_O h) ^ 2 := by
  have hsing := minRowSingularValue_mul_frobNorm_le_transpose_mul
    (gaussianScoreJacWQ X W_Q W_K h) (gaussianScoreGradCol X y W_Q W_K W_V W_O h)
  rw [← vecRow_gaussianGradWQ_eq_transpose_mul, frobNorm_vecRow] at hsing
  have hsq := pow_le_pow_left₀
    (mul_nonneg (minRowSingularValue_nonneg _) (frobNorm_nonneg _)) hsing 2
  rwa [mul_pow, frobNorm_gaussianScoreGradCol_sq] at hsq

end Lemma6

/-! ### 3. Perturbation, Jacobian Lipschitz, PL Inequality, and Gradient Upper Bounds -/

section Lemma7

/-- Perturbation bound on the Gaussian pre-attention score matrix with respect to `W_h^Q`. -/
theorem frobNorm_gaussianScore_sub_WQ_le {n D d : ℕ} (hd : 0 < d)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_Q2 W_Kh : Matrix (Fin D) (Fin d) ℝ)
    {B_Q : ℝ} (hB : 0 ≤ B_Q) (hQ1 : opNorm W_Q1 ≤ B_Q) (hQ2 : opNorm W_Q2 ≤ B_Q) :
    frobNorm (gaussianScore X_i W_Q1 W_Kh - gaussianScore X_i W_Q2 W_Kh) ≤
      Real.sqrt (2 * n / d) * frobNorm X_i ^ 2 *
        Real.sqrt (B_Q ^ 2 + opNorm W_Kh ^ 2) * frobNorm (W_Q1 - W_Q2) := by
  let W_mid : Matrix (Fin D) (Fin d) ℝ := (1 / 2 : ℝ) • (W_Q1 + W_Q2)
  have hmid : opNorm W_mid ≤ B_Q := by
    calc opNorm W_mid = (1 / 2 : ℝ) * opNorm (W_Q1 + W_Q2) := by
          rw [opNorm_smul, abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (B_Q + B_Q) := by linarith [opNorm_add_le W_Q1 W_Q2]
      _ = B_Q := by ring
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let c : ℝ := (1 / d : ℝ) * (B_Q ^ 2 + opNorm W_Kh ^ 2) * frobNorm (W_Q1 - W_Q2) ^ 2
  have hentry : ∀ k j : Fin n, (gaussianScore X_i W_Q1 W_Kh - gaussianScore X_i W_Q2 W_Kh) k j ^ 2 ≤
      c * ((∑ r : Fin D, X_i k r ^ 2) *
        ((∑ r : Fin D, X_i k r ^ 2) + (∑ r : Fin D, X_i j r ^ 2))) := fun k j ↦ by
    have hdiff_id : (gaussianScore X_i W_Q1 W_Kh - gaussianScore X_i W_Q2 W_Kh) k j =
        -(1 / Real.sqrt d) * ∑ s : Fin d, (X_i * (W_Q1 - W_Q2)) k s *
          ((X_i * W_mid) k s - (X_i * W_Kh) j s) := by
      rw [Matrix.sub_apply, gaussianScore_apply, gaussianScore_apply,
        show -(∑ s : Fin d, ((X_i * W_Q1) k s - (X_i * W_Kh) j s) ^ 2) / (2 * Real.sqrt d) -
            (-(∑ s : Fin d, ((X_i * W_Q2) k s - (X_i * W_Kh) j s) ^ 2) / (2 * Real.sqrt d)) =
            ((∑ s : Fin d, ((X_i * W_Q2) k s - (X_i * W_Kh) j s) ^ 2) -
              (∑ s : Fin d, ((X_i * W_Q1) k s - (X_i * W_Kh) j s) ^ 2)) / (2 * Real.sqrt d) by ring,
        show (∑ s : Fin d, ((X_i * W_Q2) k s - (X_i * W_Kh) j s) ^ 2) -
            (∑ s : Fin d, ((X_i * W_Q1) k s - (X_i * W_Kh) j s) ^ 2) =
            -2 * ∑ s : Fin d, (X_i * (W_Q1 - W_Q2)) k s *
              ((X_i * W_mid) k s - (X_i * W_Kh) j s) by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [show (X_i * (W_Q1 - W_Q2)) k s = (X_i * W_Q1) k s - (X_i * W_Q2) k s by
            rw [Matrix.mul_sub, Matrix.sub_apply],
            show (X_i * W_mid) k s = (1 / 2 : ℝ) * ((X_i * W_Q1) k s + (X_i * W_Q2) k s) by
            simp only [W_mid, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_apply, Matrix.add_apply,
              smul_eq_mul]]; ring]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s : Fin d ↦ (X_i * (W_Q1 - W_Q2)) k s)
      (fun s : Fin d ↦ (X_i * W_mid) k s - (X_i * W_Kh) j s)
    have h2 : ∑ s : Fin d, ((X_i * W_mid) k s - (X_i * W_Kh) j s) ^ 2 ≤
        (B_Q ^ 2 + opNorm W_Kh ^ 2) *
          ((∑ r : Fin D, X_i k r ^ 2) + (∑ r : Fin D, X_i j r ^ 2)) :=
      (sum_sq_row_mul_sub_le X_i W_mid W_Kh k j).trans (mul_le_mul_of_nonneg_right
        (by linarith [pow_le_pow_left₀ (opNorm_nonneg _) hmid 2])
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    rw [hdiff_id, mul_pow, neg_sq, one_div, inv_pow, Real.sq_sqrt hd_pos.le]
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul
      (frobNorm_row_mul_le_frobNorm X_i (W_Q1 - W_Q2) k) h2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))))
      (by positivity)).trans_eq (by simp only [c, one_div]; ring)
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)) (frobNorm_nonneg _))).mp ?_
  rw [frobNorm_sq]
  refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hentry k j).trans
    ((sum_const_mul_row_sq_mul_row_sq_add_le X_i (mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (pow_nonneg hB 2) (sq_nonneg _))) (sq_nonneg _))).trans_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]; ring
private lemma transpose_gaussianScore {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) :
    (gaussianScore X_i W_Q W_K)ᵀ = gaussianScore X_i W_K W_Q := by
  ext k j; rw [Matrix.transpose_apply, gaussianScore_apply, gaussianScore_apply]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Perturbation bound on the Gaussian pre-attention score matrix with respect to `W_h^K`. -/
theorem frobNorm_gaussianScore_sub_WK_le {n D d : ℕ} (hd : 0 < d)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Qh W_K1 W_K2 : Matrix (Fin D) (Fin d) ℝ)
    {B_K : ℝ} (hB : 0 ≤ B_K) (hK1 : opNorm W_K1 ≤ B_K) (hK2 : opNorm W_K2 ≤ B_K) :
    frobNorm (gaussianScore X_i W_Qh W_K1 - gaussianScore X_i W_Qh W_K2) ≤
      Real.sqrt (2 * n / d) * frobNorm X_i ^ 2 *
        Real.sqrt (B_K ^ 2 + opNorm W_Qh ^ 2) * frobNorm (W_K1 - W_K2) := by
  rw [show gaussianScore X_i W_Qh W_K1 - gaussianScore X_i W_Qh W_K2 =
      (gaussianScore X_i W_K1 W_Qh - gaussianScore X_i W_K2 W_Qh)ᵀ by
    rw [Matrix.transpose_sub, transpose_gaussianScore, transpose_gaussianScore], frobNorm_transpose]
  exact frobNorm_gaussianScore_sub_WQ_le hd X_i W_K1 W_K2 W_Qh hB hK1 hK2
/-- General `1`-Lipschitz contraction from Gaussian pre-attention scores to Gaussian attention
kernels. -/
theorem frobNorm_gaussianKernel_sub_le_score_sub {n D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_K1 W_Q2 W_K2 : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (gaussianKernel X_i W_Q1 W_K1 - gaussianKernel X_i W_Q2 W_K2) ≤
      frobNorm (gaussianScore X_i W_Q1 W_K1 - gaussianScore X_i W_Q2 W_K2) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_; rw [frobNorm_sq, frobNorm_sq]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, gaussianKernel_apply, gaussianKernel_apply]
  have habs := abs_exp_sub_exp_le_of_nonpos
    (gaussianScore_nonpos X_i W_Q1 W_K1 k j) (gaussianScore_nonpos X_i W_Q2 W_K2 k j)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
/-- `1`-Lipschitz contraction from `W_h^Q` score perturbations to Gaussian attention kernels. -/
theorem frobNorm_gaussianKernel_sub_WQ_le {n D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_Q2 W_Kh : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (gaussianKernel X_i W_Q1 W_Kh - gaussianKernel X_i W_Q2 W_Kh) ≤
      frobNorm (gaussianScore X_i W_Q1 W_Kh - gaussianScore X_i W_Q2 W_Kh) :=
  frobNorm_gaussianKernel_sub_le_score_sub X_i W_Q1 W_Kh W_Q2 W_Kh
/-- Sample score-Jacobian Lipschitz bound with respect to `W_h^Q`. -/
theorem frobNorm_gaussianScoreJacWQSample_sub_le {n D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_Q2 W_Kh : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (gaussianScoreJacWQSample X_i W_Q1 W_Kh -
      gaussianScoreJacWQSample X_i W_Q2 W_Kh) ≤
      Real.sqrt (n / d) * frobNorm X_i ^ 2 * frobNorm (W_Q1 - W_Q2) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (frobNorm_nonneg _))).mp ?_
  rw [frobNorm_sq, Fintype.sum_prod_type]
  have hentry : ∀ k j : Fin n, (∑ rs : Fin D × Fin d,
        (gaussianScoreJacWQSample X_i W_Q1 W_Kh -
          gaussianScoreJacWQSample X_i W_Q2 W_Kh) (k, j) rs ^ 2) ≤
      (1 / d : ℝ) * (∑ r : Fin D, X_i k r ^ 2) ^ 2 * frobNorm (W_Q1 - W_Q2) ^ 2 := fun k j ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ r : Fin D, ∀ s : Fin d,
        (gaussianScoreJacWQSample X_i W_Q1 W_Kh -
          gaussianScoreJacWQSample X_i W_Q2 W_Kh) (k, j) (r, s) ^ 2 =
        (1 / d : ℝ) * X_i k r ^ 2 * (X_i * (W_Q1 - W_Q2)) k s ^ 2 from fun r s ↦ by
      rw [Matrix.sub_apply, gaussianScoreJacWQSample_apply, gaussianScoreJacWQSample_apply,
        show -(1 / Real.sqrt d) * X_i k r * ((X_i * W_Q1) k s - (X_i * W_Kh) j s) -
            (-(1 / Real.sqrt d) * X_i k r * ((X_i * W_Q2) k s - (X_i * W_Kh) j s)) =
            -(1 / Real.sqrt d) * X_i k r * (X_i * (W_Q1 - W_Q2)) k s by
          rw [Matrix.mul_sub, Matrix.sub_apply]; ring,
        mul_pow, mul_pow, neg_sq, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring,
      ← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (frobNorm_row_mul_le_frobNorm X_i (W_Q1 - W_Q2) k)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring)) (by positivity)
  calc ∑ k : Fin n, ∑ j : Fin n, ∑ rs : Fin D × Fin d,
          (gaussianScoreJacWQSample X_i W_Q1 W_Kh -
            gaussianScoreJacWQSample X_i W_Q2 W_Kh) (k, j) rs ^ 2
      ≤ ∑ k : Fin n, ∑ _j : Fin n, (1 / d : ℝ) * (∑ r : Fin D, X_i k r ^ 2) ^ 2 *
          frobNorm (W_Q1 - W_Q2) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hentry k j
    _ = (n / d : ℝ) * frobNorm (W_Q1 - W_Q2) ^ 2 * ∑ k : Fin n, (∑ r : Fin D, X_i k r ^ 2) ^ 2 := by
        simp_rw [show ∀ k : Fin n, (∑ _j : Fin n, (1 / d : ℝ) * (∑ r : Fin D, X_i k r ^ 2) ^ 2 *
              frobNorm (W_Q1 - W_Q2) ^ 2) =
            (n / d : ℝ) * frobNorm (W_Q1 - W_Q2) ^ 2 * (∑ r : Fin D, X_i k r ^ 2) ^ 2 from
          fun _ ↦ by simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm], ← Finset.mul_sum]
    _ ≤ (n / d : ℝ) * frobNorm (W_Q1 - W_Q2) ^ 2 * (∑ k : Fin n, ∑ r : Fin D, X_i k r ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
    _ = (Real.sqrt (n / d) * frobNorm X_i ^ 2 * frobNorm (W_Q1 - W_Q2)) ^ 2 := by
        rw [← frobNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
/-- Stacked per-head score-Jacobian Lipschitz bound with respect to `W_h^Q` for `1 ≤ d`. -/
theorem frobNorm_gaussianScoreJacWQ_sub_le {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q1 W_Q2 W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (h : Fin H) :
    frobNorm (gaussianScoreJacWQ X W_Q1 W_K h - gaussianScoreJacWQ X W_Q2 W_K h) ≤
      Real.sqrt n * frobNorm (stackX X) ^ 2 * frobNorm (W_Q1 h - W_Q2 h) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (frobNorm_nonneg _))).mp ?_
  rw [frobNorm_sq, Fintype.sum_prod_type]
  simp_rw [show ∀ i : Fin N, (∑ kj : Fin n × Fin n, ∑ rs : Fin D × Fin d,
        (gaussianScoreJacWQ X W_Q1 W_K h - gaussianScoreJacWQ X W_Q2 W_K h) (i, kj) rs ^ 2) =
      frobNorm (gaussianScoreJacWQSample (X i) (W_Q1 h) (W_K h) -
        gaussianScoreJacWQSample (X i) (W_Q2 h) (W_K h)) ^ 2 from fun _ ↦ by rw [frobNorm_sq]; rfl]
  calc ∑ i : Fin N, frobNorm (gaussianScoreJacWQSample (X i) (W_Q1 h) (W_K h) -
          gaussianScoreJacWQSample (X i) (W_Q2 h) (W_K h)) ^ 2
      ≤ ∑ i : Fin N, (Real.sqrt (n / d) * frobNorm (X i) ^ 2 * frobNorm (W_Q1 h - W_Q2 h)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _)
          (frobNorm_gaussianScoreJacWQSample_sub_le (X i) (W_Q1 h) (W_Q2 h) (W_K h)) 2
    _ = (n / d : ℝ) * frobNorm (W_Q1 h - W_Q2 h) ^ 2 * ∑ i : Fin N, frobNorm (X i) ^ 4 := by
        simp_rw [show ∀ i : Fin N, (Real.sqrt (n / d) * frobNorm (X i) ^ 2 *
            frobNorm (W_Q1 h - W_Q2 h)) ^ 2 = (n / d : ℝ) * frobNorm (W_Q1 h - W_Q2 h) ^ 2 *
              frobNorm (X i) ^ 4 from fun i ↦ by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring, ← Finset.mul_sum]
    _ ≤ (n : ℝ) * frobNorm (W_Q1 h - W_Q2 h) ^ 2 * (∑ i : Fin N, frobNorm (X i) ^ 2) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (div_le_self (Nat.cast_nonneg n) (Nat.one_le_cast.mpr hd)) (sq_nonneg _))
          (by simp_rw [show ∀ i : Fin N, frobNorm (X i) ^ 4 = (frobNorm (X i) ^ 2) ^ 2 from
                fun _ ↦ by ring]
              exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (frobNorm_nonneg _) 4) (by positivity)
    _ = (Real.sqrt n * frobNorm (stackX X) ^ 2 * frobNorm (W_Q1 h - W_Q2 h)) ^ 2 := by
        rw [← frobNorm_stackX_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
/-- Frobenius norm upper bound on the sample score Jacobian `∂C_{ih}/∂W_h^Q`. -/
theorem frobNorm_gaussianScoreJacWQSample_le {n D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Qh W_Kh : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (gaussianScoreJacWQSample X_i W_Qh W_Kh) ≤
      Real.sqrt (2 * n / d) * frobNorm X_i ^ 2 * Real.sqrt (opNorm W_Qh ^ 2 + opNorm W_Kh ^ 2) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
  rw [frobNorm_sq, Fintype.sum_prod_type]
  let c : ℝ := (1 / d : ℝ) * (opNorm W_Qh ^ 2 + opNorm W_Kh ^ 2)
  have hentry : ∀ k j : Fin n,
      (∑ rs : Fin D × Fin d, gaussianScoreJacWQSample X_i W_Qh W_Kh (k, j) rs ^ 2) ≤
      c * ((∑ r : Fin D, X_i k r ^ 2) *
        ((∑ r : Fin D, X_i k r ^ 2) + (∑ r : Fin D, X_i j r ^ 2))) := fun k j ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ r : Fin D, ∀ s : Fin d,
        gaussianScoreJacWQSample X_i W_Qh W_Kh (k, j) (r, s) ^ 2 =
        (1 / d : ℝ) * X_i k r ^ 2 * ((X_i * W_Qh) k s - (X_i * W_Kh) j s) ^ 2 from fun r s ↦ by
      rw [gaussianScoreJacWQSample_apply, mul_pow, mul_pow, neg_sq, one_div, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg d)]; ring, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_sq_row_mul_sub_le X_i W_Qh W_Kh k j)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq
      (by simp only [c]; ring)
  refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hentry k j).trans
    ((sum_const_mul_row_sq_mul_row_sq_add_le X_i (by positivity)).trans_eq ?_)
  simp only [c]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring
/-- Frobenius norm upper bound on `gaussianScoreGradSample`. -/
theorem frobNorm_gaussianScoreGradSample_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    frobNorm (gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h) ≤
      frobNorm X_i * opNorm W_O * opNorm (blockDiag W_V) *
        frobNorm (gaussianMH X_i W_Q W_K W_V W_O - y_i) := by
  rw [gaussianScoreGradSample_def]
  exact (frobNorm_hadamard_le_of_nonneg_le_one _ (gaussianKernel X_i (W_Q h) (W_K h))
    (fun k j ↦ (gaussianKernel_pos X_i (W_Q h) (W_K h) k j).le)
    (fun k j ↦ gaussianKernel_le_one X_i (W_Q h) (W_K h) k j)).trans
    ((frobNorm_err_mul_headOutput_mul_XV_le _ X_i W_V W_O h).trans_eq (by ring))
/-- Per-sample lower bound on the sum of squared score-gradient norms across all `H` heads. -/
theorem frobNorm_gaussianScoreGradSample_sq_sum_ge {n H D d : ℕ} (hH : 1 ≤ H) (hn : 1 ≤ n)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ h k j, κ ≤ gaussianKernel X_i (W_Q h) (W_K h) k j) :
    minAbsEntry (valueBlockMatrix X_i W_V * W_O) ^ 2 * κ ^ 2 *
      frobNorm (gaussianMH X_i W_Q W_K W_V W_O - y_i) ^ 2 ≤
      ∑ h : Fin H, frobNorm (gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h) ^ 2 := by
  let V_i := valueBlockMatrix X_i W_V * W_O; let e := gaussianMH X_i W_Q W_K W_V W_O - y_i
  have hentry : ∀ h : Fin H, ∀ k j : Fin n, minAbsEntry V_i ^ 2 * κ ^ 2 * e k 0 ^ 2 ≤
      gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h k j ^ 2 := fun h k j ↦ by
    rw [gaussianScoreGradSample_apply, ← valueBlockMatrix_mul_apply X_i W_V W_O h j 0]
    have hv : minAbsEntry V_i ^ 2 ≤ V_i (h, j) 0 ^ 2 := by
      have h1 := pow_le_pow_left₀ (minAbsEntry_nonneg V_i) (minAbsEntry_le V_i (h, j) 0) 2
      rwa [sq_abs] at h1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hv (pow_le_pow_left₀ hκ0 (hκ h k j) 2)
      (sq_nonneg κ) (sq_nonneg _)) (sq_nonneg _)).trans_eq
      (by dsimp only [e, V_i]; rw [Matrix.sub_apply]; ring)
  have hHn : (1 : ℝ) ≤ (H : ℝ) * (n : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ H from Nat.one_le_cast.mpr hH,
      show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn]
  calc minAbsEntry V_i ^ 2 * κ ^ 2 * frobNorm e ^ 2
      ≤ ((H : ℝ) * (n : ℝ)) * (minAbsEntry V_i ^ 2 * κ ^ 2 * ∑ k : Fin n, e k 0 ^ 2) := by
        rw [frobNorm_col_sq]; exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg (sq_nonneg _)
          (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hHn
    _ = ∑ _h : Fin H, ∑ k : Fin n, ∑ _j : Fin n, minAbsEntry V_i ^ 2 * κ ^ 2 * e k 0 ^ 2 := by
        rw [Finset.sum_comm]; simp_rw [show ∀ k : Fin n,
            (∑ _h : Fin H, ∑ _j : Fin n, minAbsEntry V_i ^ 2 * κ ^ 2 * e k 0 ^ 2) =
              (H : ℝ) * (n : ℝ) * (minAbsEntry V_i ^ 2 * κ ^ 2 * e k 0 ^ 2) from
          fun _ ↦ by simp [mul_assoc, mul_left_comm, mul_comm], ← Finset.mul_sum]
    _ ≤ ∑ h : Fin H, ∑ k : Fin n, ∑ j : Fin n,
          gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h k j ^ 2 :=
        Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun j _ ↦ hentry h k j
    _ = ∑ h : Fin H, frobNorm (gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h) ^ 2 :=
        Finset.sum_congr rfl fun h _ ↦ (frobNorm_sq _).symm
/-- Batch Polyak–Łojasiewicz (PL) lower bound for `gaussianLoss` under `W^Q` updates. -/
theorem gaussianGradWQ_pl_bound {N n H D d : ℕ} (hH : 1 ≤ H) (hn : 1 ≤ n)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ h, δ ≤ minRowSingularValue (gaussianScoreJacWQ X W_Q W_K h))
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ i h k j, κ ≤ gaussianKernel (X i) (W_Q h) (W_K h) k j) :
    2 * δ ^ 2 * κ ^ 2 * minAbsEntry (valueStackMatrix X W_V * W_O) ^ 2 *
      gaussianLoss X y W_Q W_K W_V W_O ≤
      headFrobNorm (gaussianGradWQ X y W_Q W_K W_V W_O) ^ 2 := by
  have : NeZero H := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  let V_all := valueStackMatrix X W_V * W_O
  have hmin_le : ∀ i : Fin N, minAbsEntry V_all ≤ minAbsEntry (valueBlockMatrix (X i) W_V * W_O) :=
    fun i ↦ le_minAbsEntry _ fun ⟨h, k⟩ c ↦ by
      rw [valueBlockMatrix_mul_apply, ← valueStackMatrix_mul_apply X W_V W_O i h k c]
      exact minAbsEntry_le V_all (i, h, k) c
  calc 2 * δ ^ 2 * κ ^ 2 * minAbsEntry V_all ^ 2 * gaussianLoss X y W_Q W_K W_V W_O
      = δ ^ 2 * ∑ i : Fin N, (minAbsEntry V_all ^ 2 * κ ^ 2 *
          frobNorm (gaussianMH (X i) W_Q W_K W_V W_O - y i) ^ 2) := by
        rw [gaussianLoss_def]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ δ ^ 2 * ∑ i : Fin N, (minAbsEntry (valueBlockMatrix (X i) W_V * W_O) ^ 2 * κ ^ 2 *
          frobNorm (gaussianMH (X i) W_Q W_K W_V W_O - y i) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (minAbsEntry_nonneg _) (hmin_le i) 2) (sq_nonneg κ)) (sq_nonneg _))
          (sq_nonneg δ)
    _ ≤ δ ^ 2 * ∑ i : Fin N, ∑ h : Fin H,
          frobNorm (gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          frobNorm_gaussianScoreGradSample_sq_sum_ge hH hn (X i) (y i) W_Q W_K W_V W_O hκ0
            (hκ i)) (sq_nonneg δ)
    _ = ∑ h : Fin H, δ ^ 2 *
          ∑ i : Fin N, frobNorm (gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ h : Fin H, minRowSingularValue (gaussianScoreJacWQ X W_Q W_K h) ^ 2 *
          ∑ i : Fin N, frobNorm (gaussianScoreGradSample (X i) (y i) W_Q W_K W_V W_O h) ^ 2 :=
        Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hδ0 (hδ h) 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ ∑ h : Fin H, frobNorm (gaussianGradWQ X y W_Q W_K W_V W_O h) ^ 2 :=
        Finset.sum_le_sum fun h _ ↦
          minRowSingularValue_mul_scoreGrad_le_gaussianGradWQ X y W_Q W_K W_V W_O h
    _ = headFrobNorm (gaussianGradWQ X y W_Q W_K W_V W_O) ^ 2 := (headFrobNorm_sq _).symm
/-- Per-sample Frobenius norm upper bound on `gaussianGradWQSample`. -/
theorem frobNorm_gaussianGradWQSample_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    frobNorm (gaussianGradWQSample X_i y_i W_Q W_K W_V W_O h) ≤
      Real.sqrt (2 * n / d) * frobNorm X_i ^ 3 * opNorm W_O * opNorm (blockDiag W_V) *
        Real.sqrt (opNorm (W_Q h) ^ 2 + opNorm (W_K h) ^ 2) *
        frobNorm (gaussianMH X_i W_Q W_K W_V W_O - y_i) := by
  have hvec : frobNorm (gaussianGradWQSample X_i y_i W_Q W_K W_V W_O h) ≤
      frobNorm (gaussianScoreJacWQSample X_i (W_Q h) (W_K h)) *
        frobNorm (gaussianScoreGradSample X_i y_i W_Q W_K W_V W_O h) := by
    rw [← frobNorm_vecRow, vecRow_gaussianGradWQSample_eq_transpose_mul]
    exact (frobNorm_mul_le _ _).trans_eq (by rw [frobNorm_transpose, frobNorm_vecRow])
  exact hvec.trans ((mul_le_mul (frobNorm_gaussianScoreJacWQSample_le X_i (W_Q h) (W_K h))
    (frobNorm_gaussianScoreGradSample_le X_i y_i W_Q W_K W_V W_O h) (frobNorm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _))).trans_eq
    (by ring))
/-- Batch Frobenius norm upper bound on `gaussianGradWQ`. -/
theorem frobNorm_gaussianGradWQ_le {N n H D d : ℕ} (hd : 0 < d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    frobNorm (gaussianGradWQ X y W_Q W_K W_V W_O h) ≤
      Real.sqrt (∑ i : Fin N,
        (Real.sqrt (2 * n / d) * frobNorm (X i) ^ 3 * opNorm W_O * opNorm (blockDiag W_V) *
          Real.sqrt (opNorm (W_Q h) ^ 2 + opNorm (W_K h) ^ 2)) ^ 2) *
        frobNorm (gaussianMHBatch X W_Q W_K W_V W_O - stackY y) := by
  have hd_nonneg : (0 : ℝ) ≤ d := (Nat.cast_pos.mpr hd).le
  let Q' : Fin N → ℝ := fun i ↦ Real.sqrt (2 * n / d) * frobNorm (X i) ^ 3 * opNorm W_O *
    opNorm (blockDiag W_V) * Real.sqrt (opNorm (W_Q h) ^ 2 + opNorm (W_K h) ^ 2)
  have hbatch_sq : ∑ i : Fin N, frobNorm (gaussianMH (X i) W_Q W_K W_V W_O - y i) ^ 2 =
      frobNorm (gaussianMHBatch X W_Q W_K W_V W_O - stackY y) ^ 2 := by
    linarith [gaussianLoss_def X y W_Q W_K W_V W_O,
      gaussianLoss_eq_half_frobNorm_sq X y W_Q W_K W_V W_O, hd_nonneg]
  calc frobNorm (gaussianGradWQ X y W_Q W_K W_V W_O h)
      ≤ ∑ i : Fin N, frobNorm (gaussianGradWQSample (X i) (y i) W_Q W_K W_V W_O h) := by
        rw [gaussianGradWQ_eq_sum_sample]; exact frobNorm_sum_le Finset.univ _
    _ ≤ ∑ i : Fin N, Q' i * frobNorm (gaussianMH (X i) W_Q W_K W_V W_O - y i) :=
        Finset.sum_le_sum fun i _ ↦ frobNorm_gaussianGradWQSample_le (X i) (y i) W_Q W_K W_V W_O h
    _ ≤ Real.sqrt (∑ i : Fin N, Q' i ^ 2) *
          Real.sqrt (∑ i : Fin N, frobNorm (gaussianMH (X i) W_Q W_K W_V W_O - y i) ^ 2) :=
        sum_mul_le_sqrt_mul_sqrt Q' _ (fun _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (Real.sqrt_nonneg _) (pow_nonneg (frobNorm_nonneg _) 3)) (opNorm_nonneg _))
          (opNorm_nonneg _)) (Real.sqrt_nonneg _)) (fun _ ↦ frobNorm_nonneg _)
    _ = Real.sqrt (∑ i : Fin N, Q' i ^ 2) *
          frobNorm (gaussianMHBatch X W_Q W_K W_V W_O - stackY y) := by
        rw [hbatch_sq, Real.sqrt_sq (frobNorm_nonneg _)]
/-- Uniform positive lower bound on Gaussian attention kernel entries on bounded operator-norm
balls for `1 ≤ d`. -/
theorem gaussianKernel_ge_exp_neg_frobNorm_sq {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    {B_Q B_K : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K)
    (hQ : ∀ h, opNorm (W_Q h) ≤ B_Q) (hK : ∀ h, opNorm (W_K h) ≤ B_K)
    (i : Fin N) (h : Fin H) (k j : Fin n) :
    Real.exp (-(frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2))) ≤
      gaussianKernel (X i) (W_Q h) (W_K h) k j := by
  rw [gaussianKernel_apply, gaussianScore_apply]
  refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_le_neg_iff]
  have hrow : ∀ r : Fin n, ∑ c : Fin D, X i r c ^ 2 ≤ frobNorm (stackX X) ^ 2 := fun r ↦
    (le_trans (by rw [frobNorm_sq]; exact Finset.single_le_sum (f := fun r₀ ↦ ∑ c : Fin D,
      X i r₀ c ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
      (pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_le_frobNorm_stackX X i) 2))
  have hnum : ∑ s : Fin d, ((X i * W_Q h) k s - (X i * W_K h) j s) ^ 2 ≤
      2 * (frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2)) := by
    have hsq : ∑ s : Fin d, ((X i * W_Q h) k s - (X i * W_K h) j s) ^ 2 ≤
        2 * (∑ s : Fin d, (X i * W_Q h) k s ^ 2) + 2 * (∑ s : Fin d, (X i * W_K h) j s ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ ↦ by
        nlinarith [sq_nonneg ((X i * W_Q h) k s + (X i * W_K h) j s)]
    linarith [(frobNorm_row_mul_le (X i) (W_Q h) k).trans (mul_le_mul (hrow k)
        (pow_le_pow_left₀ (opNorm_nonneg _) (hQ h) 2) (sq_nonneg _) (sq_nonneg _)),
      (frobNorm_row_mul_le (X i) (W_K h) j).trans (mul_le_mul (hrow j)
        (pow_le_pow_left₀ (opNorm_nonneg _) (hK h) 2) (sq_nonneg _) (sq_nonneg _))]
  calc (∑ s : Fin d, ((X i * W_Q h) k s - (X i * W_K h) j s) ^ 2) / (2 * Real.sqrt d)
      ≤ (2 * (frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2))) / (2 * Real.sqrt d) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2)) / Real.sqrt d := by
        rw [mul_div_mul_left _ _ two_ne_zero]
    _ ≤ frobNorm (stackX X) ^ 2 * (B_Q ^ 2 + B_K ^ 2) := div_le_self
        (mul_nonneg (sq_nonneg _) (add_nonneg (pow_nonneg hBQ 2) (pow_nonneg hBK 2)))
        (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd))

end Lemma7

end Papers.arxiv_2411_07538
