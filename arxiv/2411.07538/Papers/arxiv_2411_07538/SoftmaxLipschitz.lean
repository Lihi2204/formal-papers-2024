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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2411_07538.SoftmaxGradients
import Papers.arxiv_2411_07538.SoftmaxPerturbation

/-!
# Bounded-Ball Lipschitz Smoothness and Descent Lemma for Softmax Attention

Bounded-ball Lipschitz continuity of `softmaxMHBatch` and of the gradients of `softmaxLoss`
with respect to `(W^Q, W^K, W^V)` and `W^Q` (`\label{lemma:gap}`), together with the quadratic
upper-bound descent inequality along line segments (`\label{lemma:descent}`) (`arXiv:2411.07538v1`,
Appendix 1.2).

## Main declarations

- Bounded-ball Lipschitz continuity (`\label{lemma:gap}`): `frobNorm_softmaxMHBatch_sub_le`,
  `lipschitz_softmaxLoss_grad_QKV`, `lipschitz_softmaxLoss_grad_WQ`.
- Smooth descent lemma (`\label{lemma:descent}`): `descent_lemma_of_segment_lipschitz`.

## Source correspondence

- Appendix 1.2 (`\label{lemma:gap}`, `\label{lemma:descent}`): local Lipschitz smoothness of the
  Softmax Transformer model and gradient, and the segment descent inequality.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace Gradient

namespace Papers.arxiv_2411_07538

section Helpers

private lemma nn3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * b * c :=
  mul_nonneg (mul_nonneg ha hb) hc

private lemma nn4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b * c * d := mul_nonneg (nn3 ha hb hc) hd

private lemma nn5 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) : 0 ≤ a * b * c * d * e := mul_nonneg (nn4 ha hb hc hd) he

private lemma sq_sub_sub_le (a b c : ℝ) : (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]

private lemma frobNorm_sum_le {ι p q : Type*} [Fintype p] [Fintype q]
    (s : Finset ι) (A : ι → Matrix p q ℝ) : frobNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, frobNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [frobNorm_add_le (A a) (∑ i ∈ s, A i)]

private lemma frobNorm_mul3_frob_le {p q r s : Type*} [Fintype p] [Fintype q] [Fintype r]
    [Fintype s] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (C : Matrix r s ℝ) :
    frobNorm (A * B * C) ≤ frobNorm A * frobNorm B * frobNorm C :=
  (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le A B) (frobNorm_nonneg C))

private lemma frobNorm_mul3_op_le {p q r s : Type*} [Fintype p] [Fintype q] [Fintype r]
    [Fintype s] [DecidableEq s] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (C : Matrix r s ℝ) :
    frobNorm (A * B * C) ≤ frobNorm A * frobNorm B * opNorm C :=
  (frobNorm_mul_opNorm_le _ _).trans
    (mul_le_mul_of_nonneg_right (frobNorm_mul_le A B) (opNorm_nonneg C))

private lemma frobNorm_mul3_op2_le {p q r s : Type*} [Fintype p] [Fintype q] [Fintype r]
    [Fintype s] [DecidableEq r] [DecidableEq s] (A : Matrix p q ℝ) (B : Matrix q r ℝ)
    (C : Matrix r s ℝ) : frobNorm (A * B * C) ≤ frobNorm A * opNorm B * opNorm C :=
  (frobNorm_mul_opNorm_le _ _).trans
    (mul_le_mul_of_nonneg_right (frobNorm_mul_opNorm_le A B) (opNorm_nonneg C))

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i : ι, a i * b i ≤ Real.sqrt (∑ i : ι, a i ^ 2) * Real.sqrt (∑ i : ι, b i ^ 2) := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

private lemma sum_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    ∑ i : ι, a i ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i : ι, a i ^ 2) := by
  simpa using sum_mul_le_sqrt_mul_sqrt (fun _ ↦ (1 : ℝ)) a (fun _ ↦ zero_le_one) ha

private lemma sqrt_sum_sq_le_of_entry {ι : Type*} [Fintype ι] (f : ι → ℝ) {B : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hB : 0 ≤ B) (h : ∀ i, f i ≤ B) :
    Real.sqrt (∑ i : ι, f i ^ 2) ≤ Real.sqrt (Fintype.card ι) * B := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hf i) (h i) 2).trans_eq (by simp)

private lemma headFrobNorm_le_of_bound {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ h : Fin H, frobNorm (W h) ≤ C) :
    headFrobNorm W ≤ Real.sqrt H * C := by
  rw [headFrobNorm_def]; simpa using sqrt_sum_sq_le_of_entry (fun h ↦ frobNorm (W h))
    (fun _ ↦ frobNorm_nonneg _) hC hW

private lemma sum_opNorm_sq_le {H D d : ℕ} (W : Fin H → Matrix (Fin D) (Fin d) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hW : ∀ h : Fin H, opNorm (W h) ≤ B) :
    Real.sqrt (∑ h : Fin H, opNorm (W h) ^ 2) ≤ Real.sqrt H * B := by
  simpa using sqrt_sum_sq_le_of_entry (fun h ↦ opNorm (W h)) (fun _ ↦ opNorm_nonneg _) hB hW

private lemma norm_sub_eq_paramFrobNorm {H D d : ℕ}
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    ‖p₁ - p₂‖ = paramFrobNorm (fun h ↦ unpackQ p₁ h - unpackQ p₂ h)
      (fun h ↦ unpackK p₁ h - unpackK p₂ h) (fun h ↦ unpackV p₁ h - unpackV p₂ h) := by
  have h1 : packParam (fun h ↦ unpackQ p₁ h - unpackQ p₂ h)
      (fun h ↦ unpackK p₁ h - unpackK p₂ h) (fun h ↦ unpackV p₁ h - unpackV p₂ h) = p₁ - p₂ := by
    ext ⟨s, h, r, c⟩; fin_cases s <;> rfl
  rw [← norm_packParam, h1]

private lemma norm_sub_eq_headFrobNorm {H D d : ℕ}
    (p₁ p₂ : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    ‖p₁ - p₂‖ = headFrobNorm (fun h ↦ unpackHead p₁ h - unpackHead p₂ h) := by
  have h1 : packHead (fun h ↦ unpackHead p₁ h - unpackHead p₂ h) = p₁ - p₂ := by ext ⟨h, r, c⟩; rfl
  rw [← norm_packHead, h1]

private lemma sum_sq_mul_sub_weighted_sq_le {n : ℕ} (s u : Fin n → ℝ)
    (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1) (hsum : ∑ j : Fin n, s j ≤ 1) :
    ∑ j : Fin n, s j ^ 2 * (u j - ∑ q : Fin n, s q * u q) ^ 2 ≤ ∑ j : Fin n, u j ^ 2 := by
  set m : ℝ := ∑ q : Fin n, s q * u q
  calc ∑ j : Fin n, s j ^ 2 * (u j - m) ^ 2
      ≤ ∑ j : Fin n, s j * (u j - m) ^ 2 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (by nlinarith [hs0 j, hs1 j]) (sq_nonneg _)
    _ = (∑ j : Fin n, s j * u j ^ 2) - 2 * m ^ 2 + m ^ 2 * (∑ j : Fin n, s j) := by
        have h1 : (∑ j : Fin n, s j * (2 * u j * m)) = 2 * m * ∑ j : Fin n, s j * u j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have h2 : (∑ j : Fin n, s j * m ^ 2) = m ^ 2 * (∑ j : Fin n, s j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
        change _ - 2 * m * m + _ = _; ring
    _ ≤ ∑ j : Fin n, s j * u j ^ 2 := by nlinarith [sq_nonneg m, hsum]
    _ ≤ ∑ j : Fin n, u j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hs1 j)

end Helpers

section BoundedLipschitzAndDescent

private def softmaxJacAct {n : ℕ} (S R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ S k j * (R k j - ∑ q : Fin n, S k q * R k q)

private lemma frobNorm_softmaxJacAct_le {n : ℕ} (S R : Matrix (Fin n) (Fin n) ℝ)
    (h0 : ∀ k j, 0 ≤ S k j) (h1 : ∀ k j, S k j ≤ 1) (hsum : ∀ k, ∑ j : Fin n, S k j ≤ 1) :
    frobNorm (softmaxJacAct S R) ≤ frobNorm R := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_; rw [frobNorm_sq, frobNorm_sq]
  exact Finset.sum_le_sum fun k _ ↦ by
    simpa only [softmaxJacAct, Matrix.of_apply, mul_pow] using
      sum_sq_mul_sub_weighted_sq_le (S k) (R k) (h0 k) (h1 k) (hsum k)

private lemma frobNorm_softmaxJacAct_sub_left_le {n : ℕ} (S₁ S₂ R : Matrix (Fin n) (Fin n) ℝ)
    (h10 : ∀ k j, 0 ≤ S₁ k j) (h11 : ∀ k j, S₁ k j ≤ 1) (h1sum : ∀ k, ∑ j : Fin n, S₁ k j ≤ 1)
    (h20 : ∀ k j, 0 ≤ S₂ k j) (h21 : ∀ k j, S₂ k j ≤ 1) (h2sum : ∀ k, ∑ j : Fin n, S₂ k j ≤ 1) :
    frobNorm (softmaxJacAct S₁ R - softmaxJacAct S₂ R) ≤ 3 * frobNorm (S₁ - S₂) * frobNorm R := by
  refine (sq_le_sq₀ (frobNorm_nonneg _)
    (nn3 (by norm_num) (frobNorm_nonneg _) (frobNorm_nonneg _))).mp ?_
  rw [frobNorm_sq, mul_pow, mul_pow, frobNorm_sq, frobNorm_sq]
  have hrow_sq : ∀ S : Matrix (Fin n) (Fin n) ℝ, (∀ k j, 0 ≤ S k j) → (∀ k j, S k j ≤ 1) →
      (∀ k, ∑ j, S k j ≤ 1) → ∀ k, ∑ j, S k j ^ 2 ≤ 1 := fun S h0 h1 hs k ↦
    (Finset.sum_le_sum fun j _ ↦ by nlinarith [h0 k j, h1 k j]).trans (hs k)
  have hrow : ∀ k : Fin n, (∑ j, (softmaxJacAct S₁ R - softmaxJacAct S₂ R) k j ^ 2) ≤
      9 * (∑ j, (S₁ k j - S₂ k j) ^ 2) * (∑ j, R k j ^ 2) := fun k ↦ by
    set D := ∑ j, (S₁ k j - S₂ k j) ^ 2; set E := ∑ j, R k j ^ 2
    have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let A : Fin n → ℝ := fun j ↦ (S₁ k j - S₂ k j) * R k j
    let B : Fin n → ℝ := fun j ↦ (∑ q, S₁ k q * R k q) * (S₁ k j - S₂ k j)
    let C : Fin n → ℝ := fun j ↦ (∑ q, (S₁ k q - S₂ k q) * R k q) * S₂ k j
    have h1 : ∑ j, A j ^ 2 ≤ D * E := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun q ↦ R k q ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)
    have h2 : ∑ j, B j ^ 2 ≤ D * E := by
      simp_rw [B, mul_pow, ← Finset.mul_sum]; rw [mul_comm D E]
      exact mul_le_mul_of_nonneg_right
        ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S₁ k) (R k)).trans
          ((mul_le_mul_of_nonneg_right (hrow_sq S₁ h10 h11 h1sum k) hE).trans_eq (one_mul E))) hD
    have h3 : ∑ j, C j ^ 2 ≤ D * E := by
      simp_rw [C, mul_pow, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hrow_sq S₂ h20 h21 h2sum k) (sq_nonneg _)).trans
        ((mul_one _).trans_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ (R k)))
    have hpt : ∀ j, (softmaxJacAct S₁ R - softmaxJacAct S₂ R) k j ^ 2 ≤
        3 * (A j ^ 2 + B j ^ 2 + C j ^ 2) := fun j ↦ by
      have hid : (softmaxJacAct S₁ R - softmaxJacAct S₂ R) k j = A j - B j - C j := by
        simp only [Matrix.sub_apply, softmaxJacAct, Matrix.of_apply, A, B, C]
        have hs : (∑ q, S₂ k q * R k q) =
            (∑ q, S₁ k q * R k q) - ∑ q, (S₁ k q - S₂ k q) * R k q := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring
        rw [hs]; ring
      rw [hid]; exact sq_sub_sub_le _ _ _
    have hsum3 : (∑ j, 3 * (A j ^ 2 + B j ^ 2 + C j ^ 2)) =
        3 * ((∑ j, A j ^ 2) + (∑ j, B j ^ 2) + ∑ j, C j ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun j _ ↦ hpt j).trans (hsum3.trans_le (by linarith))
  have hsum_le : (∑ k, (∑ j, (S₁ k j - S₂ k j) ^ 2) * (∑ j, R k j ^ 2)) ≤
      (∑ k, ∑ j, (S₁ - S₂) k j ^ 2) * (∑ k, ∑ j, R k j ^ 2) := by
    simp only [Matrix.sub_apply]; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun r ↦ ∑ j, R r j ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h9 : (∑ k, 9 * (∑ j, (S₁ k j - S₂ k j) ^ 2) * (∑ j, R k j ^ 2)) =
      9 * ∑ k, (∑ j, (S₁ k j - S₂ k j) ^ 2) * (∑ j, R k j ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact ((Finset.sum_le_sum fun k _ ↦ hrow k).trans_eq h9).trans
    ((mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans_eq (by ring))

private lemma frobNorm_softmaxJacAct_sub_le {n : ℕ} (S₁ S₂ R₁ R₂ : Matrix (Fin n) (Fin n) ℝ)
    (h10 : ∀ k j, 0 ≤ S₁ k j) (h11 : ∀ k j, S₁ k j ≤ 1) (h1sum : ∀ k, ∑ j : Fin n, S₁ k j ≤ 1)
    (h20 : ∀ k j, 0 ≤ S₂ k j) (h21 : ∀ k j, S₂ k j ≤ 1) (h2sum : ∀ k, ∑ j : Fin n, S₂ k j ≤ 1) :
    frobNorm (softmaxJacAct S₁ R₁ - softmaxJacAct S₂ R₂) ≤
      frobNorm (R₁ - R₂) + 3 * frobNorm (S₁ - S₂) * frobNorm R₂ := by
  have hlin : softmaxJacAct S₁ R₁ - softmaxJacAct S₂ R₂ =
      softmaxJacAct S₁ (R₁ - R₂) + (softmaxJacAct S₁ R₂ - softmaxJacAct S₂ R₂) := by
    ext k j; simp only [Matrix.sub_apply, Matrix.add_apply, softmaxJacAct, Matrix.of_apply]
    have hsum : (∑ q, S₁ k q * (R₁ k q - R₂ k q)) =
        (∑ q, S₁ k q * R₁ k q) - ∑ q, S₁ k q * R₂ k q := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ mul_sub _ _ _
    rw [hsum]; ring
  rw [hlin]; exact (frobNorm_add_le _ _).trans
    (add_le_add (frobNorm_softmaxJacAct_le S₁ (R₁ - R₂) h10 h11 h1sum)
      (frobNorm_softmaxJacAct_sub_left_le S₁ S₂ R₂ h10 h11 h1sum h20 h21 h2sum))

private lemma sum_softmaxKernel_row_le_one {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k : Fin n) :
    ∑ j : Fin n, softmaxKernel X_i W_Q W_K k j ≤ 1 := (sum_softmaxKernel_row k.pos X_i W_Q W_K k).le

private lemma mat_mul3_sub_split {p q r s : Type*} [Fintype q] [Fintype r]
    (A₁ A₂ : Matrix p q ℝ) (B₁ B₂ : Matrix q r ℝ) (C : Matrix r s ℝ) :
    A₁ * B₁ * C - A₂ * B₂ * C = (A₁ - A₂) * B₁ * C + A₂ * (B₁ - B₂) * C := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, sub_add_sub_cancel]

private lemma mat_mul3_sub_ends {p q r s : Type*} [Fintype q] [Fintype r]
    (A₁ A₂ : Matrix p q ℝ) (B : Matrix q r ℝ) (C₁ C₂ : Matrix r s ℝ) :
    A₁ * B * C₁ - A₂ * B * C₂ = (A₁ - A₂) * B * C₁ + A₂ * B * (C₁ - C₂) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, sub_add_sub_cancel]

private lemma frobNorm_S_X_V_O_le {n H D d : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (X_i : Matrix (Fin n) (Fin D) ℝ)
    (V : Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H)
    {c_S c_V : ℝ} (hcS : 0 ≤ c_S) (hcV : 0 ≤ c_V) (hS : frobNorm S ≤ c_S) (hV : opNorm V ≤ c_V) :
    frobNorm ((S * X_i * V) * headOutput W_O h) ≤ c_S * frobNorm X_i * c_V * opNorm W_O :=
  ((frobNorm_mul_opNorm_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul3_op_le _ _ _)
    (opNorm_nonneg _))).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hS
    (frobNorm_nonneg _)) hV (opNorm_nonneg _) (mul_nonneg hcS (frobNorm_nonneg _)))
    (opNorm_headOutput_le W_O h) (opNorm_nonneg _) (nn3 hcS (frobNorm_nonneg _) hcV))

private lemma frobNorm_err_O_XV_le {n H D d : ℕ}
    (E : Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (V : Matrix (Fin D) (Fin d) ℝ)
    {c_E c_V : ℝ} (hcE : 0 ≤ c_E) (hE : frobNorm E ≤ c_E) (hV : opNorm V ≤ c_V) :
    frobNorm (E * (headOutput W_O h)ᵀ * (X_i * V)ᵀ) ≤ c_E * opNorm W_O * frobNorm X_i * c_V := by
  have h1 : frobNorm E * opNorm (headOutput W_O h)ᵀ * opNorm (X_i * V)ᵀ ≤
      c_E * opNorm W_O * (frobNorm X_i * c_V) := by
    rw [opNorm_transpose, opNorm_transpose]
    exact mul_le_mul (mul_le_mul hE (opNorm_headOutput_le W_O h) (opNorm_nonneg _) hcE)
      ((opNorm_mul_le X_i V).trans (mul_le_mul (opNorm_le_frobNorm X_i) hV (opNorm_nonneg _)
        (frobNorm_nonneg _))) (opNorm_nonneg _) (mul_nonneg hcE (opNorm_nonneg _))
  exact ((frobNorm_mul3_op2_le _ _ _).trans h1).trans_eq (by ring)

private lemma frobNorm_SX_E_O_le {n H D d : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (X_i : Matrix (Fin n) (Fin D) ℝ)
    (E : Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H)
    {c_S c_E : ℝ} (hcS : 0 ≤ c_S) (hcE : 0 ≤ c_E) (hS : frobNorm S ≤ c_S) (hE : frobNorm E ≤ c_E) :
    frobNorm ((S * X_i)ᵀ * E * (headOutput W_O h)ᵀ) ≤ c_S * frobNorm X_i * c_E * opNorm W_O := by
  refine (frobNorm_mul3_op_le _ _ _).trans ?_; rw [frobNorm_transpose, opNorm_transpose]
  exact mul_le_mul (mul_le_mul ((frobNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hS (frobNorm_nonneg _))) hE (frobNorm_nonneg _)
    (mul_nonneg hcS (frobNorm_nonneg _))) (opNorm_headOutput_le W_O h) (opNorm_nonneg _)
    (nn3 hcS (frobNorm_nonneg _) hcE)

private def ballPhi (H d : ℕ) (B_Q B_K : ℝ) {n D : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ) : ℝ :=
  Real.sqrt (((1 / Real.sqrt d) * frobNorm X_i ^ 2 * (Real.sqrt H * B_K)) ^ 2 +
    ((1 / Real.sqrt d) * frobNorm X_i ^ 2 * (Real.sqrt H * B_Q)) ^ 2)

private def ballErr {H d n D : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (B_V : ℝ)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ) : ℝ :=
  H * n * frobNorm X_i * opNorm W_O * B_V + frobNorm y_i

private lemma ballErr_nonneg {H d n D : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_V : ℝ} (hBV : 0 ≤ B_V) (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) : 0 ≤ ballErr W_O B_V X_i y_i :=
  add_nonneg (nn5 (Nat.cast_nonneg H) (Nat.cast_nonneg n) (frobNorm_nonneg _)
    (opNorm_nonneg _) hBV) (frobNorm_nonneg _)

private def ballScoreLip {H d n D : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (B_Q B_K B_V Z : ℝ) (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ) : ℝ :=
  Z * opNorm W_O * frobNorm X_i * B_V + ballErr W_O B_V X_i y_i * opNorm W_O * frobNorm X_i +
    3 * ballPhi H d B_Q B_K X_i * (ballErr W_O B_V X_i y_i * opNorm W_O * frobNorm X_i * B_V)

private lemma ballScoreLip_nonneg {H d n D : ℕ} (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q B_K B_V Z : ℝ} (hBV : 0 ≤ B_V) (hZ : 0 ≤ Z)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ) :
    0 ≤ ballScoreLip W_O B_Q B_K B_V Z X_i y_i :=
  add_nonneg (add_nonneg (nn4 hZ (opNorm_nonneg _) (frobNorm_nonneg _) hBV)
    (nn3 (ballErr_nonneg W_O hBV X_i y_i) (opNorm_nonneg _) (frobNorm_nonneg _)))
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (nn4 (ballErr_nonneg W_O hBV X_i y_i) (opNorm_nonneg _) (frobNorm_nonneg _) hBV))

private lemma ballKernel_sub_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    {B_Q B_K P : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K)
    (Q₁ K₁ Q₂ K₂ : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (hK1 : ∀ h, opNorm (K₁ h) ≤ B_K) (hQ2 : ∀ h, opNorm (Q₂ h) ≤ B_Q)
    (hdQK : Real.sqrt (headFrobNorm (fun h ↦ Q₁ h - Q₂ h) ^ 2 +
      headFrobNorm (fun h ↦ K₁ h - K₂ h) ^ 2) ≤ P) :
    Real.sqrt (∑ h : Fin H,
        frobNorm (softmaxKernel X_i (Q₁ h) (K₁ h) - softmaxKernel X_i (Q₂ h) (K₂ h)) ^ 2) ≤
      ballPhi H d B_Q B_K X_i * P := by
  have hd : 0 ≤ 1 / Real.sqrt d := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  refine (frobNorm_softmaxKernel_sub_QKV_le X_i Q₁ K₁ Q₂ K₂).trans
    (mul_le_mul ?_ hdQK (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [ballPhi]; exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (nn3 hd (sq_nonneg _) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (sum_opNorm_sq_le K₁ hBK hK1) (mul_nonneg hd (sq_nonneg _))) 2)
    (pow_le_pow_left₀ (nn3 hd (sq_nonneg _) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (sum_opNorm_sq_le Q₂ hBQ hQ2) (mul_nonneg hd (sq_nonneg _))) 2))

private lemma ballKernel_entry_sub_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    {B_Q B_K P : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K)
    (Q₁ K₁ Q₂ K₂ : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (hK1 : ∀ h, opNorm (K₁ h) ≤ B_K) (hQ2 : ∀ h, opNorm (Q₂ h) ≤ B_Q)
    (hdQK : Real.sqrt (headFrobNorm (fun h ↦ Q₁ h - Q₂ h) ^ 2 +
      headFrobNorm (fun h ↦ K₁ h - K₂ h) ^ 2) ≤ P) (h : Fin H) :
    frobNorm (softmaxKernel X_i (Q₁ h) (K₁ h) - softmaxKernel X_i (Q₂ h) (K₂ h)) ≤
      ballPhi H d B_Q B_K X_i * P := by
  refine ((sq_le_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_).trans
    (ballKernel_sub_le X_i hBQ hBK Q₁ K₁ Q₂ K₂ hK1 hQ2 hdQK)
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.single_le_sum (f := fun h' ↦ frobNorm (softmaxKernel X_i (Q₁ h') (K₁ h') -
    softmaxKernel X_i (Q₂ h') (K₂ h')) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h)

private lemma paramFrobNorm_proj_bounds {H D d : ℕ} (dQ dK dV : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    Real.sqrt (headFrobNorm dQ ^ 2 + headFrobNorm dK ^ 2) ≤ paramFrobNorm dQ dK dV ∧
      headFrobNorm dV ≤ paramFrobNorm dQ dK dV ∧
      (∀ h, frobNorm (dQ h) ≤ paramFrobNorm dQ dK dV) ∧
      (∀ h, frobNorm (dK h) ≤ paramFrobNorm dQ dK dV) ∧
      (∀ h, frobNorm (dV h) ≤ paramFrobNorm dQ dK dV) := by
  have hP := paramFrobNorm_nonneg dQ dK dV
  have hsub : ∀ A : Fin H → Matrix (Fin D) (Fin d) ℝ,
      headFrobNorm A ^ 2 ≤ paramFrobNorm dQ dK dV ^ 2 → headFrobNorm A ≤ paramFrobNorm dQ dK dV :=
    fun A hA ↦ (sq_le_sq₀ (headFrobNorm_nonneg A) hP).mp hA
  have hQ : headFrobNorm dQ ≤ paramFrobNorm dQ dK dV := hsub dQ <| by
    rw [paramFrobNorm_sq]; nlinarith [sq_nonneg (headFrobNorm dK), sq_nonneg (headFrobNorm dV)]
  have hK : headFrobNorm dK ≤ paramFrobNorm dQ dK dV := hsub dK <| by
    rw [paramFrobNorm_sq]; nlinarith [sq_nonneg (headFrobNorm dQ), sq_nonneg (headFrobNorm dV)]
  have hV : headFrobNorm dV ≤ paramFrobNorm dQ dK dV := hsub dV <| by
    rw [paramFrobNorm_sq]; nlinarith [sq_nonneg (headFrobNorm dQ), sq_nonneg (headFrobNorm dK)]
  have hQK : Real.sqrt (headFrobNorm dQ ^ 2 + headFrobNorm dK ^ 2) ≤ paramFrobNorm dQ dK dV := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) hP).mp ?_
    rw [Real.sq_sqrt (by positivity), paramFrobNorm_sq]; nlinarith [sq_nonneg (headFrobNorm dV)]
  exact ⟨hQK, hV, fun h ↦ (frobNorm_le_headFrobNorm dQ h).trans hQ,
    fun h ↦ (frobNorm_le_headFrobNorm dK h).trans hK,
    fun h ↦ (frobNorm_le_headFrobNorm dV h).trans hV⟩

private lemma frobNorm_softmaxMH_le_of_ball {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_V : ℝ} (hBV : 0 ≤ B_V) (hV : ∀ h, opNorm (W_V h) ≤ B_V) :
    frobNorm (softmaxMH X_i W_Q W_K W_V W_O) ≤ H * n * frobNorm X_i * opNorm W_O * B_V := by
  rw [softmaxMH_def, mhSample_eq_sum_heads]
  have hsum : (∑ h : Fin H,
      frobNorm (softmaxKernel X_i (W_Q h) (W_K h) * X_i * W_V h * headOutput W_O h)) ≤
      ∑ _ : Fin H, n * frobNorm X_i * opNorm W_O * B_V :=
    Finset.sum_le_sum fun h _ ↦ (frobNorm_S_X_V_O_le _ X_i (W_V h) W_O h (Nat.cast_nonneg n)
      hBV (frobNorm_softmaxKernel_le_sqrt _ _ _) (hV h)).trans_eq (by ring)
  exact ((frobNorm_sum_le Finset.univ _).trans hsum).trans_eq
    (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)

private lemma frobNorm_softmaxMH_sub_le_ballErr {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_V : ℝ} (hBV : 0 ≤ B_V) (hV : ∀ h, opNorm (W_V h) ≤ B_V) :
    frobNorm (softmaxMH X_i W_Q W_K W_V W_O - y_i) ≤ ballErr W_O B_V X_i y_i :=
  (frobNorm_sub_le _ _).trans
    (add_le_add (frobNorm_softmaxMH_le_of_ball X_i W_Q W_K W_V W_O hBV hV) le_rfl)

private lemma ballMH_sample_sub_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q B_K B_V : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V)
    (W_Q1 W_K1 W_V1 W_Q2 W_K2 W_V2 : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (hK1 : ∀ h, opNorm (W_K1 h) ≤ B_K) (hV1 : ∀ h, opNorm (W_V1 h) ≤ B_V)
    (hQ2 : ∀ h, opNorm (W_Q2 h) ≤ B_Q) :
    frobNorm (softmaxMH X_i W_Q1 W_K1 W_V1 W_O - softmaxMH X_i W_Q2 W_K2 W_V2 W_O) ≤
      (Real.sqrt H * ballPhi H d B_Q B_K X_i * frobNorm X_i * B_V * opNorm W_O +
        n * Real.sqrt H * frobNorm X_i * opNorm W_O) *
        paramFrobNorm (fun h ↦ W_Q1 h - W_Q2 h)
          (fun h ↦ W_K1 h - W_K2 h) (fun h ↦ W_V1 h - W_V2 h) := by
  let dQ := fun h ↦ W_Q1 h - W_Q2 h; let dK := fun h ↦ W_K1 h - W_K2 h
  let dV := fun h ↦ W_V1 h - W_V2 h; let P := paramFrobNorm dQ dK dV
  obtain ⟨hdQK_le, hdV_le, _, _, _⟩ := paramFrobNorm_proj_bounds dQ dK dV
  rw [softmaxMH_def, softmaxMH_def, mhSample_eq_sum_heads, mhSample_eq_sum_heads,
    ← Finset.sum_sub_distrib]
  refine (frobNorm_sum_le Finset.univ _).trans ?_
  let S1 := fun h ↦ softmaxKernel X_i (W_Q1 h) (W_K1 h)
  let S2 := fun h ↦ softmaxKernel X_i (W_Q2 h) (W_K2 h)
  have hhead : ∀ h : Fin H,
      frobNorm ((S1 h * X_i * W_V1 h) * headOutput W_O h -
        (S2 h * X_i * W_V2 h) * headOutput W_O h) ≤
        frobNorm (S1 h - S2 h) * frobNorm X_i * B_V * opNorm W_O +
          n * frobNorm X_i * frobNorm (dV h) * opNorm W_O := fun h ↦ by
    have hsplit : (S1 h * X_i * W_V1 h) * headOutput W_O h -
        (S2 h * X_i * W_V2 h) * headOutput W_O h =
        ((S1 h - S2 h) * X_i * W_V1 h) * headOutput W_O h +
          (S2 h * X_i * dV h) * headOutput W_O h := by
      simpa [dV, Matrix.sub_mul] using
        mat_mul3_sub_split (S1 h * X_i) (S2 h * X_i) (W_V1 h) (W_V2 h) (headOutput W_O h)
    rw [hsplit]; exact (frobNorm_add_le _ _).trans (add_le_add
      (frobNorm_S_X_V_O_le _ X_i (W_V1 h) W_O h (frobNorm_nonneg _) hBV le_rfl (hV1 h))
      (frobNorm_S_X_V_O_le _ X_i (dV h) W_O h (Nat.cast_nonneg n) (frobNorm_nonneg _)
        (frobNorm_softmaxKernel_le_sqrt _ _ _) (opNorm_le_frobNorm _)))
  have hS_sum : ∑ h : Fin H, frobNorm (S1 h - S2 h) ≤
      Real.sqrt H * (ballPhi H d B_Q B_K X_i * P) := by
    have hcs := sum_le_sqrt_card_mul_sqrt_sum_sq (fun h : Fin H ↦ frobNorm (S1 h - S2 h))
      (fun _ ↦ frobNorm_nonneg _)
    rw [Fintype.card_fin] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (ballKernel_sub_le X_i hBQ hBK W_Q1 W_K1 W_Q2 W_K2 hK1 hQ2 hdQK_le) (Real.sqrt_nonneg _))
  have hdV_sum : ∑ h : Fin H, frobNorm (dV h) ≤ Real.sqrt H * P := by
    have hcs := sum_le_sqrt_card_mul_sqrt_sum_sq (fun h : Fin H ↦ frobNorm (dV h))
      (fun _ ↦ frobNorm_nonneg _)
    rw [Fintype.card_fin, ← headFrobNorm_def] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hdV_le (Real.sqrt_nonneg _))
  refine (Finset.sum_le_sum fun h _ ↦ hhead h).trans ?_
  rw [Finset.sum_add_distrib]; simp only [← Finset.sum_mul, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS_sum (frobNorm_nonneg _)) hBV) (opNorm_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdV_sum
      (mul_nonneg (Nat.cast_nonneg n) (frobNorm_nonneg _))) (opNorm_nonneg _))).trans_eq (by ring)

/-- Bounded-ball Lipschitz continuity of `softmaxMHBatch` with respect to `(W^Q, W^K, W^V)`. -/
theorem frobNorm_softmaxMHBatch_sub_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q B_K B_V : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V) :
    ∃ Z > 0, ∀ (W_Q1 W_K1 W_V1 W_Q2 W_K2 W_V2 : Fin H → Matrix (Fin D) (Fin d) ℝ),
      (∀ h, opNorm (W_Q1 h) ≤ B_Q) → (∀ h, opNorm (W_K1 h) ≤ B_K) →
      (∀ h, opNorm (W_V1 h) ≤ B_V) →
      (∀ h, opNorm (W_Q2 h) ≤ B_Q) → (∀ h, opNorm (W_K2 h) ≤ B_K) →
      (∀ h, opNorm (W_V2 h) ≤ B_V) →
      frobNorm (softmaxMHBatch X W_Q1 W_K1 W_V1 W_O - softmaxMHBatch X W_Q2 W_K2 W_V2 W_O) ≤
        Z * paramFrobNorm (fun h ↦ W_Q1 h - W_Q2 h)
          (fun h ↦ W_K1 h - W_K2 h) (fun h ↦ W_V1 h - W_V2 h) := by
  let C : Fin N → ℝ := fun i ↦
    Real.sqrt H * ballPhi H d B_Q B_K (X i) * frobNorm (X i) * B_V * opNorm W_O +
      n * Real.sqrt H * frobNorm (X i) * opNorm W_O
  refine ⟨1 + Real.sqrt (∑ i : Fin N, C i ^ 2), by positivity,
    fun W_Q1 W_K1 W_V1 W_Q2 W_K2 W_V2 _ hK1 hV1 hQ2 _ _ ↦ ?_⟩
  let P := paramFrobNorm (fun h ↦ W_Q1 h - W_Q2 h)
    (fun h ↦ W_K1 h - W_K2 h) (fun h ↦ W_V1 h - W_V2 h)
  have hP := paramFrobNorm_nonneg (fun h ↦ W_Q1 h - W_Q2 h)
    (fun h ↦ W_K1 h - W_K2 h) (fun h ↦ W_V1 h - W_V2 h)
  have hbatch : frobNorm (softmaxMHBatch X W_Q1 W_K1 W_V1 W_O -
      softmaxMHBatch X W_Q2 W_K2 W_V2 W_O) ≤ Real.sqrt (∑ i : Fin N, C i ^ 2) * P := by
    refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hP)).mp ?_
    rw [frobNorm_sq, Fintype.sum_prod_type, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := pow_le_pow_left₀ (frobNorm_nonneg _)
      (ballMH_sample_sub_le (X i) W_O hBQ hBK hBV W_Q1 W_K1 W_V1 W_Q2 W_K2 W_V2 hK1 hV1 hQ2) 2
    rw [frobNorm_sq] at hi
    simpa [softmaxMHBatch_def, softmaxMH_def, softmaxAttentionKernels_def, C, P, mul_pow] using hi
  exact hbatch.trans (by nlinarith)

private lemma frobNorm_scaled_mul_sub_le {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (G₁ G₂ : Matrix (Fin n) (Fin n) ℝ) (A₁ A₂ : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm ((1 / Real.sqrt d) • (X_iᵀ * G₁ * (X_i * A₁)) -
      (1 / Real.sqrt d) • (X_iᵀ * G₂ * (X_i * A₂))) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 *
        (opNorm A₁ * frobNorm (G₁ - G₂) + frobNorm G₂ * frobNorm (A₁ - A₂)) := by
  have hd : 0 ≤ 1 / Real.sqrt d := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  rw [← smul_sub, frobNorm_smul, abs_of_nonneg hd]
  have hsplit : X_iᵀ * G₁ * (X_i * A₁) - X_iᵀ * G₂ * (X_i * A₂) =
      X_iᵀ * (G₁ - G₂) * (X_i * A₁) + X_iᵀ * G₂ * (X_i * (A₁ - A₂)) := by
    have hm := mat_mul3_sub_ends (X_iᵀ * G₁) (X_iᵀ * G₂)
      (1 : Matrix (Fin n) (Fin n) ℝ) (X_i * A₁) (X_i * A₂)
    simp only [Matrix.mul_one, ← Matrix.mul_sub] at hm; exact hm
  have h1_raw : frobNorm X_iᵀ * frobNorm (G₁ - G₂) * opNorm (X_i * A₁) ≤
      frobNorm X_i * frobNorm (G₁ - G₂) * (frobNorm X_i * opNorm A₁) := by
    rw [frobNorm_transpose]; exact mul_le_mul_of_nonneg_left
      ((opNorm_mul_le X_i A₁).trans (mul_le_mul_of_nonneg_right (opNorm_le_frobNorm X_i)
        (opNorm_nonneg _))) (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
  have h2_raw : frobNorm X_iᵀ * frobNorm G₂ * frobNorm (X_i * (A₁ - A₂)) ≤
      frobNorm X_i * frobNorm G₂ * (frobNorm X_i * frobNorm (A₁ - A₂)) := by
    rw [frobNorm_transpose]; exact mul_le_mul_of_nonneg_left
      (frobNorm_mul_le X_i (A₁ - A₂)) (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
  have h1 : frobNorm (X_iᵀ * (G₁ - G₂) * (X_i * A₁)) ≤
      frobNorm X_i ^ 2 * (opNorm A₁ * frobNorm (G₁ - G₂)) :=
    ((frobNorm_mul3_op_le _ _ _).trans h1_raw).trans_eq (by ring)
  have h2 : frobNorm (X_iᵀ * G₂ * (X_i * (A₁ - A₂))) ≤
      frobNorm X_i ^ 2 * (frobNorm G₂ * frobNorm (A₁ - A₂)) :=
    ((frobNorm_mul3_frob_le _ _ _).trans h2_raw).trans_eq (by ring)
  rw [hsplit]
  exact (mul_le_mul_of_nonneg_left ((frobNorm_add_le _ _).trans (add_le_add h1 h2)) hd).trans_eq
    (by ring)

private lemma scoreGrad_ball_lipschitz {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q B_K B_V Z P : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V) (hP : 0 ≤ P)
    (Q₁ K₁ V₁ Q₂ K₂ V₂ : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (hK1 : ∀ h, opNorm (K₁ h) ≤ B_K) (hV1 : ∀ h, opNorm (V₁ h) ≤ B_V)
    (hQ2 : ∀ h, opNorm (Q₂ h) ≤ B_Q) (hV2 : ∀ h, opNorm (V₂ h) ≤ B_V)
    (hdQK : Real.sqrt (headFrobNorm (fun h ↦ Q₁ h - Q₂ h) ^ 2 +
      headFrobNorm (fun h ↦ K₁ h - K₂ h) ^ 2) ≤ P)
    (hdV : ∀ h, frobNorm (V₁ h - V₂ h) ≤ P)
    (herr : frobNorm ((softmaxMH X_i Q₁ K₁ V₁ W_O - y_i) -
      (softmaxMH X_i Q₂ K₂ V₂ W_O - y_i)) ≤ Z * P) (h : Fin H) :
    frobNorm (softmaxScoreGradSample X_i y_i Q₁ K₁ V₁ W_O h -
        softmaxScoreGradSample X_i y_i Q₂ K₂ V₂ W_O h) ≤
      ballScoreLip W_O B_Q B_K B_V Z X_i y_i * P ∧
    frobNorm (softmaxScoreGradSample X_i y_i Q₂ K₂ V₂ W_O h) ≤
      ballErr W_O B_V X_i y_i * opNorm W_O * frobNorm X_i * B_V := by
  have hS := ballKernel_entry_sub_le X_i hBQ hBK Q₁ K₁ Q₂ K₂ hK1 hQ2 hdQK h
  have hE := ballErr_nonneg W_O hBV X_i y_i
  have he₂ := frobNorm_softmaxMH_sub_le_ballErr X_i y_i Q₂ K₂ V₂ W_O hBV hV2
  have hZ_nonneg : 0 ≤ Z * P := (frobNorm_nonneg _).trans herr
  let S₁ := softmaxKernel X_i (Q₁ h) (K₁ h); let S₂ := softmaxKernel X_i (Q₂ h) (K₂ h)
  let e₁ := softmaxMH X_i Q₁ K₁ V₁ W_O - y_i; let e₂ := softmaxMH X_i Q₂ K₂ V₂ W_O - y_i
  let R₁ := e₁ * (headOutput W_O h)ᵀ * (X_i * V₁ h)ᵀ
  let R₂ := e₂ * (headOutput W_O h)ᵀ * (X_i * V₂ h)ᵀ
  have hR₂ := frobNorm_err_O_XV_le e₂ W_O h X_i (V₂ h) hE he₂ (hV2 h)
  have hR_sub : frobNorm (R₁ - R₂) ≤ (Z * opNorm W_O * frobNorm X_i * B_V +
      ballErr W_O B_V X_i y_i * opNorm W_O * frobNorm X_i) * P := by
    have hsplit : R₁ - R₂ = (e₁ - e₂) * (headOutput W_O h)ᵀ * (X_i * V₁ h)ᵀ +
        e₂ * (headOutput W_O h)ᵀ * (X_i * (V₁ h - V₂ h))ᵀ := by
      have hm := mat_mul3_sub_ends e₁ e₂ (headOutput W_O h)ᵀ (X_i * V₁ h)ᵀ (X_i * V₂ h)ᵀ
      rw [← Matrix.transpose_sub, ← Matrix.mul_sub] at hm; exact hm
    rw [hsplit]; exact (frobNorm_add_le _ _).trans ((add_le_add
      (frobNorm_err_O_XV_le (e₁ - e₂) W_O h X_i (V₁ h) hZ_nonneg herr (hV1 h))
      (frobNorm_err_O_XV_le e₂ W_O h X_i (V₁ h - V₂ h) hE he₂
        ((opNorm_le_frobNorm _).trans (hdV h)))).trans_eq (by ring))
  have heq₁ : softmaxScoreGradSample X_i y_i Q₁ K₁ V₁ W_O h = softmaxJacAct S₁ R₁ := by
    ext k j; rw [softmaxScoreGradSample_apply]; rfl
  have heq₂ : softmaxScoreGradSample X_i y_i Q₂ K₂ V₂ W_O h = softmaxJacAct S₂ R₂ := by
    ext k j; rw [softmaxScoreGradSample_apply]; rfl
  rw [heq₁, heq₂]
  refine ⟨(frobNorm_softmaxJacAct_sub_le S₁ S₂ R₁ R₂ (softmaxKernel_nonneg _ _ _)
    (softmaxKernel_le_one _ _ _) (sum_softmaxKernel_row_le_one _ _ _) (softmaxKernel_nonneg _ _ _)
    (softmaxKernel_le_one _ _ _) (sum_softmaxKernel_row_le_one _ _ _)).trans
    ((add_le_add hR_sub (mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hR₂
      (frobNorm_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg (Real.sqrt_nonneg _) hP)))).trans_eq
      (by dsimp only [ballScoreLip, ballPhi]; ring)),
    (frobNorm_softmaxJacAct_le S₂ R₂ (softmaxKernel_nonneg _ _ _) (softmaxKernel_le_one _ _ _)
      (sum_softmaxKernel_row_le_one _ _ _)).trans hR₂⟩

private lemma headFrobNorm_sum_scaled_mul_sub_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (G₁ G₂ : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (A₁ A₂ : Fin H → Matrix (Fin D) (Fin d) ℝ) (c L M : Fin N → ℝ) (B P : ℝ)
    (hB : 0 ≤ B) (hL : ∀ i, 0 ≤ L i) (hM : ∀ i, 0 ≤ M i) (hP : 0 ≤ P)
    (hc : ∀ i, c i = (1 / Real.sqrt d) * frobNorm (X i) ^ 2 * (B * L i + M i))
    (hA₁ : ∀ h, opNorm (A₁ h) ≤ B) (hG_sub : ∀ i h, frobNorm (G₁ i h - G₂ i h) ≤ L i * P)
    (hG₂ : ∀ i h, frobNorm (G₂ i h) ≤ M i) (hA_sub : ∀ h, frobNorm (A₁ h - A₂ h) ≤ P) :
    headFrobNorm (fun h ↦ (∑ i : Fin N, (1 / Real.sqrt d) • ((X i)ᵀ * G₁ i h * (X i * A₁ h))) -
      (∑ i : Fin N, (1 / Real.sqrt d) • ((X i)ᵀ * G₂ i h * (X i * A₂ h)))) ≤
      Real.sqrt H * ((∑ i : Fin N, c i) * P) := by
  have hd : 0 ≤ 1 / Real.sqrt d := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have hcnn : 0 ≤ ∑ i : Fin N, c i := Finset.sum_nonneg fun i _ ↦ by
    rw [hc i]; exact nn3 hd (sq_nonneg _) (add_nonneg (mul_nonneg hB (hL i)) (hM i))
  refine headFrobNorm_le_of_bound _ (mul_nonneg hcnn hP) fun h ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine (frobNorm_sum_le Finset.univ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦
    (frobNorm_scaled_mul_sub_le (X i) (G₁ i h) (G₂ i h) (A₁ h) (A₂ h)).trans ?_
  rw [hc i]; exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (hA₁ h) (hG_sub i h) (frobNorm_nonneg _) hB)
    (mul_le_mul (hG₂ i h) (hA_sub h) (frobNorm_nonneg _) (hM i)))
    (mul_nonneg hd (sq_nonneg _))).trans_eq (by ring)

/-- Joint bounded-ball Lipschitz continuity of `gradient (softmaxLoss X y · · · W_O)` with
respect to `(W^Q, W^K, W^V)`. -/
theorem lipschitz_softmaxLoss_grad_QKV {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q B_K B_V : ℝ} (hBQ : 0 ≤ B_Q) (hBK : 0 ≤ B_K) (hBV : 0 ≤ B_V) :
    ∃ G > 0, ∀ (q₁ q₂ : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)),
      (∀ h, opNorm (unpackQ q₁ h) ≤ B_Q) → (∀ h, opNorm (unpackK q₁ h) ≤ B_K) →
      (∀ h, opNorm (unpackV q₁ h) ≤ B_V) →
      (∀ h, opNorm (unpackQ q₂ h) ≤ B_Q) → (∀ h, opNorm (unpackK q₂ h) ≤ B_K) →
      (∀ h, opNorm (unpackV q₂ h) ≤ B_V) →
      ‖gradient (fun q ↦ softmaxLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) q₁ -
        gradient (fun q ↦ softmaxLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) q₂‖ ≤
        G * ‖q₁ - q₂‖ := by
  obtain ⟨Z, hZ, hmh⟩ := frobNorm_softmaxMHBatch_sub_le X W_O hBQ hBK hBV
  let L : Fin N → ℝ := fun i ↦ ballScoreLip W_O B_Q B_K B_V Z (X i) (y i)
  let M : Fin N → ℝ := fun i ↦ ballErr W_O B_V (X i) (y i) * opNorm W_O * frobNorm (X i) * B_V
  let cQ : Fin N → ℝ := fun i ↦ (1 / Real.sqrt d) * frobNorm (X i) ^ 2 * (B_K * L i + M i)
  let cK : Fin N → ℝ := fun i ↦ (1 / Real.sqrt d) * frobNorm (X i) ^ 2 * (B_Q * L i + M i)
  let cV : Fin N → ℝ := fun i ↦
    ballPhi H d B_Q B_K (X i) * frobNorm (X i) * ballErr W_O B_V (X i) (y i) * opNorm W_O +
      n * frobNorm (X i) * Z * opNorm W_O
  let C_Q := ∑ i, cQ i; let C_K := ∑ i, cK i; let C_V := ∑ i, cV i
  refine ⟨1 + Real.sqrt H * Real.sqrt (C_Q ^ 2 + C_K ^ 2 + C_V ^ 2), by positivity,
    fun q₁ q₂ hQ1 hK1 hV1 hQ2 hK2 hV2 ↦ ?_⟩
  let Q₁ := unpackQ q₁; let K₁ := unpackK q₁; let V₁ := unpackV q₁
  let Q₂ := unpackQ q₂; let K₂ := unpackK q₂; let V₂ := unpackV q₂
  let P := paramFrobNorm (fun h ↦ Q₁ h - Q₂ h) (fun h ↦ K₁ h - K₂ h) (fun h ↦ V₁ h - V₂ h)
  have hP_nn : 0 ≤ P := paramFrobNorm_nonneg _ _ _
  obtain ⟨hdQK, _, hdQ_h, hdK_h, hdV_h⟩ :=
    paramFrobNorm_proj_bounds (fun h ↦ Q₁ h - Q₂ h) (fun h ↦ K₁ h - K₂ h) (fun h ↦ V₁ h - V₂ h)
  have herr_diff : ∀ i : Fin N, frobNorm ((softmaxMH (X i) Q₁ K₁ V₁ W_O - y i) -
      (softmaxMH (X i) Q₂ K₂ V₂ W_O - y i)) ≤ Z * P := fun i ↦ by
    rw [sub_sub_sub_cancel_right]; refine ((sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp
      ?_).trans (hmh Q₁ K₁ V₁ Q₂ K₂ V₂ hQ1 hK1 hV1 hQ2 hK2 hV2)
    rw [frobNorm_sq, frobNorm_sq, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun j : Fin N ↦ ∑ k : Fin n, ∑ c : Fin 1,
      (softmaxMHBatch X Q₁ K₁ V₁ W_O - softmaxMHBatch X Q₂ K₂ V₂ W_O) (j, k) c ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hL_nn : ∀ i, 0 ≤ L i := fun i ↦ ballScoreLip_nonneg W_O hBV hZ.le (X i) (y i)
  have hM_nn : ∀ i, 0 ≤ M i :=
    fun i ↦ nn4 (ballErr_nonneg W_O hBV (X i) (y i)) (opNorm_nonneg _) (frobNorm_nonneg _) hBV
  have hsg := fun i h ↦ scoreGrad_ball_lipschitz (X i) (y i) W_O hBQ hBK hBV hP_nn
    Q₁ K₁ V₁ Q₂ K₂ V₂ hK1 hV1 hQ2 hV2 hdQK hdV_h (herr_diff i) h
  have hQ_bound : headFrobNorm (fun h ↦
      softmaxGradWQ X y Q₁ K₁ V₁ W_O h - softmaxGradWQ X y Q₂ K₂ V₂ W_O h) ≤
      Real.sqrt H * (C_Q * P) := by
    simpa only [softmaxGradWQ_def] using headFrobNorm_sum_scaled_mul_sub_le X
      (fun i h ↦ softmaxScoreGradSample (X i) (y i) Q₁ K₁ V₁ W_O h)
      (fun i h ↦ softmaxScoreGradSample (X i) (y i) Q₂ K₂ V₂ W_O h) K₁ K₂ cQ L M B_K P
      hBK hL_nn hM_nn hP_nn (fun _ ↦ rfl) hK1 (fun i h ↦ (hsg i h).1) (fun i h ↦ (hsg i h).2) hdK_h
  have hK_bound : headFrobNorm (fun h ↦
      softmaxGradWK X y Q₁ K₁ V₁ W_O h - softmaxGradWK X y Q₂ K₂ V₂ W_O h) ≤
      Real.sqrt H * (C_K * P) := by
    simpa only [softmaxGradWK_def] using headFrobNorm_sum_scaled_mul_sub_le X
      (fun i h ↦ (softmaxScoreGradSample (X i) (y i) Q₁ K₁ V₁ W_O h)ᵀ)
      (fun i h ↦ (softmaxScoreGradSample (X i) (y i) Q₂ K₂ V₂ W_O h)ᵀ) Q₁ Q₂ cK L M B_Q P
      hBQ hL_nn hM_nn hP_nn (fun _ ↦ rfl) hQ1
      (fun i h ↦ by rw [← Matrix.transpose_sub, frobNorm_transpose]; exact (hsg i h).1)
      (fun i h ↦ by rw [frobNorm_transpose]; exact (hsg i h).2) hdQ_h
  have hcV_nn : 0 ≤ C_V := Finset.sum_nonneg fun i _ ↦ add_nonneg
    (nn4 (Real.sqrt_nonneg _) (frobNorm_nonneg _) (ballErr_nonneg W_O hBV _ _) (opNorm_nonneg _))
    (nn4 (Nat.cast_nonneg n) (frobNorm_nonneg _) hZ.le (opNorm_nonneg _))
  have hV_bound : headFrobNorm (fun h ↦ gradWVBlock (softmaxAttentionKernels X Q₁ K₁) X y V₁ W_O h -
      gradWVBlock (softmaxAttentionKernels X Q₂ K₂) X y V₂ W_O h) ≤ Real.sqrt H * (C_V * P) := by
    refine headFrobNorm_le_of_bound _ (mul_nonneg hcV_nn hP_nn) fun h ↦ ?_
    rw [gradWVBlock_def, gradWVBlock_def, ← Finset.sum_sub_distrib]
    refine (frobNorm_sum_le Finset.univ _).trans ?_
    change ∑ i : Fin N, _ ≤ (∑ i : Fin N, cV i) * P; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have he₁ : frobNorm (mhSample (softmaxAttentionKernels X Q₁ K₁ i) (X i) V₁ W_O - y i) ≤
        ballErr W_O B_V (X i) (y i) := by
      rw [softmaxAttentionKernels_def, ← softmaxMH_def]
      exact frobNorm_softmaxMH_sub_le_ballErr (X i) (y i) Q₁ K₁ V₁ W_O hBV hV1
    rw [mat_mul3_sub_split, ← Matrix.transpose_sub, ← Matrix.sub_mul,
      softmaxAttentionKernels_def, softmaxAttentionKernels_def]
    refine (frobNorm_add_le _ _).trans ((add_le_add
      (frobNorm_SX_E_O_le _ (X i) _ W_O h (mul_nonneg (Real.sqrt_nonneg _) hP_nn)
        (ballErr_nonneg W_O hBV _ _)
        (ballKernel_entry_sub_le (X i) hBQ hBK Q₁ K₁ Q₂ K₂ hK1 hQ2 hdQK h)
        (by simpa only [softmaxAttentionKernels_def] using he₁))
      (frobNorm_SX_E_O_le _ (X i) _ W_O h (Nat.cast_nonneg n) (mul_nonneg hZ.le hP_nn)
        (frobNorm_softmaxKernel_le_sqrt _ _ _) (by simpa only [← softmaxMH_def] using herr_diff i))
      ).trans_eq (by dsimp only [cV, ballPhi]; ring))
  rw [gradient_softmaxLoss_QKV, gradient_softmaxLoss_QKV, ← packParam_sub, norm_packParam,
    norm_sub_eq_paramFrobNorm q₁ q₂]
  refine (sq_le_sq₀ (paramFrobNorm_nonneg _ _ _) (mul_nonneg (add_nonneg zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hP_nn)).mp ?_; rw [paramFrobNorm_sq]
  have hsum_sq : (Real.sqrt H * (C_Q * P)) ^ 2 + (Real.sqrt H * (C_K * P)) ^ 2 +
      (Real.sqrt H * (C_V * P)) ^ 2 = ((Real.sqrt H * Real.sqrt (C_Q ^ 2 + C_K ^ 2 + C_V ^ 2)) *
        P) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg H),
      Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]; ring
  have hfinal : Real.sqrt H * Real.sqrt (C_Q ^ 2 + C_K ^ 2 + C_V ^ 2) * P ≤
      (1 + Real.sqrt H * Real.sqrt (C_Q ^ 2 + C_K ^ 2 + C_V ^ 2)) * P := by
    nlinarith [nn3 (Real.sqrt_nonneg H) (Real.sqrt_nonneg (C_Q ^ 2 + C_K ^ 2 + C_V ^ 2)) hP_nn]
  exact (add_le_add (add_le_add (pow_le_pow_left₀ (headFrobNorm_nonneg _) hQ_bound 2)
    (pow_le_pow_left₀ (headFrobNorm_nonneg _) hK_bound 2))
    (pow_le_pow_left₀ (headFrobNorm_nonneg _) hV_bound 2)).trans (hsum_sq.trans_le
    (pow_le_pow_left₀ (nn3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hP_nn) hfinal 2))

/-- Bounded-ball Lipschitz continuity of `gradient (softmaxLoss X y · W_K W_V W_O)` with
respect to `W^Q`. -/
theorem lipschitz_softmaxLoss_grad_WQ {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {B_Q : ℝ} (hBQ : 0 ≤ B_Q) :
    ∃ G > 0, ∀ (p₁ p₂ : EuclideanSpace ℝ (Fin H × Fin D × Fin d)),
      (∀ h, opNorm (unpackHead p₁ h) ≤ B_Q) → (∀ h, opNorm (unpackHead p₂ h) ≤ B_Q) →
      ‖gradient (fun p ↦ softmaxLoss X y (unpackHead p) W_K W_V W_O) p₁ -
        gradient (fun p ↦ softmaxLoss X y (unpackHead p) W_K W_V W_O) p₂‖ ≤ G * ‖p₁ - p₂‖ := by
  let B_K := ∑ h : Fin H, opNorm (W_K h); let B_V := ∑ h : Fin H, opNorm (W_V h)
  have hBK : ∀ h, opNorm (W_K h) ≤ B_K := fun h ↦ Finset.single_le_sum
    (f := fun j ↦ opNorm (W_K j)) (fun j _ ↦ opNorm_nonneg _) (Finset.mem_univ h)
  have hBV : ∀ h, opNorm (W_V h) ≤ B_V := fun h ↦ Finset.single_le_sum
    (f := fun j ↦ opNorm (W_V j)) (fun j _ ↦ opNorm_nonneg _) (Finset.mem_univ h)
  obtain ⟨G, hG, hlip⟩ := lipschitz_softmaxLoss_grad_QKV X y W_O hBQ
    (Finset.sum_nonneg fun (h : Fin H) _ ↦ opNorm_nonneg (W_K h))
    (Finset.sum_nonneg fun (h : Fin H) _ ↦ opNorm_nonneg (W_V h))
  refine ⟨G, hG, fun p₁ p₂ hp1 hp2 ↦ ?_⟩
  let q₁ := packParam (unpackHead p₁) W_K W_V; let q₂ := packParam (unpackHead p₂) W_K W_V
  have hq_norm : ‖q₁ - q₂‖ = ‖p₁ - p₂‖ := by
    rw [norm_sub_eq_paramFrobNorm, norm_sub_eq_headFrobNorm]
    refine (sq_eq_sq₀ (paramFrobNorm_nonneg _ _ _) (headFrobNorm_nonneg _)).mp ?_
    rw [paramFrobNorm_sq]
    simp only [q₁, q₂, unpackQ_packParam, unpackK_packParam, unpackV_packParam]
    have h0 : headFrobNorm (fun h : Fin H ↦ W_K h - W_K h) ^ 2 +
        headFrobNorm (fun h : Fin H ↦ W_V h - W_V h) ^ 2 = 0 := by
      rw [headFrobNorm_sq, headFrobNorm_sq]; simp
    linarith [h0]
  have hgrad_le : ‖gradient (fun p ↦ softmaxLoss X y (unpackHead p) W_K W_V W_O) p₁ -
      gradient (fun p ↦ softmaxLoss X y (unpackHead p) W_K W_V W_O) p₂‖ ≤
      ‖gradient (fun q ↦ softmaxLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) q₁ -
        gradient (fun q ↦ softmaxLoss X y (unpackQ q) (unpackK q) (unpackV q) W_O) q₂‖ := by
    rw [gradient_softmaxLoss_WQ, gradient_softmaxLoss_WQ, gradient_softmaxLoss_QKV,
      gradient_softmaxLoss_QKV, ← packHead_sub, ← packParam_sub, norm_packHead, norm_packParam]
    refine (sq_le_sq₀ (headFrobNorm_nonneg _) (paramFrobNorm_nonneg _ _ _)).mp ?_
    rw [paramFrobNorm_sq]
    simp only [q₁, q₂, unpackQ_packParam, unpackK_packParam, unpackV_packParam]
    linarith [sq_nonneg (headFrobNorm (fun h ↦
        softmaxGradWK X y (unpackHead p₁) W_K W_V W_O h -
          softmaxGradWK X y (unpackHead p₂) W_K W_V W_O h)),
      sq_nonneg (headFrobNorm (fun h ↦
        gradWVBlock (softmaxAttentionKernels X (unpackHead p₁) W_K) X y W_V W_O h -
          gradWVBlock (softmaxAttentionKernels X (unpackHead p₂) W_K) X y W_V W_O h))]
  have h1 := hlip q₁ q₂ (fun h ↦ by rw [unpackQ_packParam]; exact hp1 h)
    (fun h ↦ by rw [unpackK_packParam]; exact hBK h)
    (fun h ↦ by rw [unpackV_packParam]; exact hBV h)
    (fun h ↦ by rw [unpackQ_packParam]; exact hp2 h)
    (fun h ↦ by rw [unpackK_packParam]; exact hBK h)
    (fun h ↦ by rw [unpackV_packParam]; exact hBV h)
  rw [hq_norm] at h1; exact hgrad_le.trans h1

/-- Quadratic upper-bound descent lemma on a line segment with gradient Lipschitz constant `C`
anchored at `x`. -/
theorem descent_lemma_of_segment_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x y : E} {C : ℝ}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • (y - x)))
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient f (x + t • (y - x)) - gradient f x‖ ≤ C * ‖(x + t • (y - x)) - x‖) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hf := (hdiff t ht).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ
    rwa [InnerProductSpace.toDual_apply_apply] at hf
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪gradient f x, y - x⟫_ℝ + (C / 2) * t ^ 2 * ‖y - x‖ ^ 2
  let B' : ℝ → ℝ := fun t ↦ ⟪gradient f x, y - x⟫_ℝ + C * t * ‖y - x‖ ^ 2
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have h12 := (((hasDerivAt_id t).mul_const (⟪gradient f x, y - x⟫_ℝ)).const_add (f x)).add
      (((hasDerivAt_pow 2 t).const_mul (C / 2)).mul_const (‖y - x‖ ^ 2))
    have hfun : ((fun s : ℝ ↦ f x + id s * ⟪gradient f x, y - x⟫_ℝ) +
        (fun s : ℝ ↦ (C / 2) * s ^ 2 * ‖y - x‖ ^ 2)) = B := by ext s; simp [B]
    have hder : (1 * ⟪gradient f x, y - x⟫_ℝ + (C / 2) * ((2 : ℕ) * t ^ (2 - 1)) * ‖y - x‖ ^ 2) =
        B' t := by
      have hp : (2 : ℕ) - 1 = 1 := rfl; rw [hp, pow_one]; simp only [B', Nat.cast_ofNat]; ring
    rw [hfun, hder] at h12; exact h12
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, g' t ≤ B' t := fun t ht ↦ by
    have hsub : g' t - B' t =
        ⟪gradient f (x + t • (y - x)) - gradient f x, y - x⟫_ℝ - C * t * ‖y - x‖ ^ 2 := by
      simp only [g', B', inner_sub_left]; ring
    have hinner : ⟪gradient f (x + t • (y - x)) - gradient f x, y - x⟫_ℝ ≤ C * t * ‖y - x‖ ^ 2 :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        (hlip t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _)).trans_eq
        (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring))
    linarith
  simpa [g, B] using image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [g, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (Set.right_mem_Icc.mpr zero_le_one)

end BoundedLipschitzAndDescent

end Papers.arxiv_2411_07538
