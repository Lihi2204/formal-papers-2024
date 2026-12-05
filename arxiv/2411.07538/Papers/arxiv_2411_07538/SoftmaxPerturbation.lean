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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Softmax Attention Kernel Perturbation and Score-Gradient Bounds

Row-wise `1`-Lipschitz continuity of `softmaxMatrix`, pre-attention score and Softmax kernel
perturbation bounds under `W^Q`, `W^K`, and joint `(W^Q, W^K)` perturbations, and Frobenius upper
bounds on `softmaxScoreGradSample`, `softmaxGradWQ`, and `softmaxGradWK` (`arXiv:2411.07538v1`,
Appendix 1.2, `\label{lemma:attention}`).

## Main declarations

- Row-wise Softmax & score/kernel perturbations (`\label{lemma:attention}`(1)–(3)):
  `frobNorm_softmaxMatrix_sub_le`, `frobNorm_softmaxMatrix_sub_le_mul_card`,
  `frobNorm_softmaxScore_sub_{WQ,WK}_le`, `frobNorm_softmaxKernel_sub_{WQ,WK,QKV}_le`,
  `frobNorm_softmaxAttentionKernels_sub_{WQ,WK}_le`.
- Score-gradient and `W^Q`/`W^K` gradient upper bounds (`\label{lemma:attention}`(4)–(5)):
  `frobNorm_softmaxScoreGradSample_le`, `frobNorm_softmaxGrad{WQ,WK}_sample_le`,
  `frobNorm_softmaxGrad{WQ,WK}_le`, `frobNorm_softmaxGrad{WQ,WK}_le_of_pos`.

## Source correspondence

- Appendix 1.2 (`\label{lemma:attention}`): Softmax kernel perturbation bounds and query/key
  gradient norm bounds.

## Formalization notes

None in this module; row-wise Softmax has Lipschitz constant `1` uniformly in `n`, and the
`n`-scaled version `frobNorm_softmaxMatrix_sub_le_mul_card` is also provided for `1 ≤ n`.
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2411_07538

section Helpers

private lemma nn3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * b * c :=
  mul_nonneg (mul_nonneg ha hb) hc

private lemma nn4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b * c * d := mul_nonneg (nn3 ha hb hc) hd

private lemma nn5 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) : 0 ≤ a * b * c * d * e := mul_nonneg (nn4 ha hb hc hd) he

private lemma frobNorm_sum_le {ι p q : Type*} [Fintype p] [Fintype q]
    (s : Finset ι) (A : ι → Matrix p q ℝ) : frobNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, frobNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [frobNorm_add_le (A a) (∑ i ∈ s, A i)]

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

end Helpers

section SoftmaxPerturbation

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

private def rowSoftmax (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ Finset.univ.softmax x.ofLp j)

private lemma rowSoftmax_lipschitz (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖rowSoftmax n y - rowSoftmax n x‖ ≤ ‖y - x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : rowSoftmax 0 y = rowSoftmax 0 x := by ext j; exact Fin.elim0 j
    simp [heq]
  · let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
    let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ rowSoftmax n (γ t)
    let u : EuclideanSpace ℝ (Fin n) := y - x
    let S_t : ℝ → Fin n → ℝ := fun s j ↦ Finset.univ.softmax (γ s).ofLp j
    let φ' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
      WithLp.toLp 2 (fun j : Fin n ↦ S_t t j * (u.ofLp j - ∑ p : Fin n, S_t t p * u.ofLp p))
    have hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
      have hcoord : ∀ j : Fin n, HasDerivAt (fun s ↦ S_t s j) ((φ' t).ofLp j) t := fun j ↦ by
        have hf : ∀ p : Fin n, HasDerivAt (fun s ↦ (γ s).ofLp p) (u.ofLp p) t := fun p ↦ by
          convert ((hasDerivAt_id t).mul_const (u.ofLp p)).const_add (x.ofLp p) using 1 <;>
            [ext s; skip] <;> simp [γ, u]
        have hZ : 0 < ∑ p : Fin n, Real.exp ((γ t).ofLp p) :=
          Finset.sum_exp_pos ⟨j, Finset.mem_univ j⟩ _
        convert ((hf j).exp).div (HasDerivAt.fun_sum (u := Finset.univ)
          fun (p : Fin n) _ ↦ (hf p).exp) hZ.ne' using 1
        · ext s; simp [S_t, Finset.softmax_apply]
        · have hne := hZ.ne'; simp only [φ', S_t, Finset.softmax_apply]
          have hsum_div : (∑ p : Fin n, (Real.exp ((γ t).ofLp p) /
              ∑ q, Real.exp ((γ t).ofLp q)) * u.ofLp p) =
              (∑ p : Fin n, Real.exp ((γ t).ofLp p) * u.ofLp p) / ∑ q, Real.exp ((γ t).ofLp q) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun p _ ↦ by ring
          rw [hsum_div]; field_simp [hne]
      have hbasis : ∀ v : EuclideanSpace ℝ (Fin n),
          (∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ)) = v := fun v ↦ by
        ext j; simp [WithLp.ofLp_sum, PiLp.ofLp_single, Pi.single_apply]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin n) _ ↦
        (hcoord j).smul_const (EuclideanSpace.single j (1 : ℝ))
      have hfun : (fun s ↦ ∑ j : Fin n, S_t s j • EuclideanSpace.single j (1 : ℝ)) = φ := by
        ext s i; exact congr_arg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) (hbasis (φ s))
      rw [hfun, hbasis (φ' t)] at hsum; exact hsum
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ ‖y - x‖ := fun t _ ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa only [φ', S_t, u, Real.norm_eq_abs, sq_abs, mul_pow] using
        sum_sq_mul_sub_weighted_sq_le (S_t t) u.ofLp (fun j ↦ Finset.softmax_nonneg _ _ j)
          (fun j ↦ Finset.softmax_le_one _ (Finset.mem_univ j))
          (Finset.sum_softmax ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _).le
    simpa [φ, γ] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound

/-- Row-wise `softmaxMatrix` is `1`-Lipschitz in Frobenius norm. -/
theorem frobNorm_softmaxMatrix_sub_le {m n : ℕ} (Z₁ Z₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm (softmaxMatrix Z₁ - softmaxMatrix Z₂) ≤ frobNorm (Z₁ - Z₂) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_; rw [frobNorm_sq, frobNorm_sq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hrow := pow_le_pow_left₀ (norm_nonneg _)
    (rowSoftmax_lipschitz n (WithLp.toLp 2 (Z₂ k)) (WithLp.toLp 2 (Z₁ k))) 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hrow
  simpa only [Matrix.sub_apply, softmaxMatrix_apply, Finset.softmax_apply, rowSoftmax,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hrow

/-- Row-wise `softmaxMatrix` perturbation bound scaled by token count `n` when `1 ≤ n`. -/
theorem frobNorm_softmaxMatrix_sub_le_mul_card {m n : ℕ} (hn : 1 ≤ n)
    (Z₁ Z₂ : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm (softmaxMatrix Z₁ - softmaxMatrix Z₂) ≤ n * frobNorm (Z₁ - Z₂) :=
  ((frobNorm_softmaxMatrix_sub_le Z₁ Z₂).trans_eq (one_mul _).symm).trans
    (mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hn) (frobNorm_nonneg _))

/-- Pre-attention Softmax score perturbation bound with respect to query matrix `W^Q`. -/
theorem frobNorm_softmaxScore_sub_WQ_le {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q1 W_Q2 W_K : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (softmaxScore X_i W_Q1 W_K - softmaxScore X_i W_Q2 W_K) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 * opNorm W_K * frobNorm (W_Q1 - W_Q2) := by
  rw [softmaxScore_def, softmaxScore_def, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
    frobNorm_smul, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  have h1 : frobNorm (X_i * (W_Q1 - W_Q2)) * opNorm (X_i * W_K)ᵀ ≤
      frobNorm X_i ^ 2 * opNorm W_K * frobNorm (W_Q1 - W_Q2) := by
    rw [opNorm_transpose]
    exact (mul_le_mul (frobNorm_mul_le _ _) ((opNorm_mul_le X_i W_K).trans
      (mul_le_mul_of_nonneg_right (opNorm_le_frobNorm X_i) (opNorm_nonneg _)))
      (opNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ((frobNorm_mul_opNorm_le _ _).trans h1)
    (one_div_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Pre-attention Softmax score perturbation bound with respect to key matrix `W^K`. -/
theorem frobNorm_softmaxScore_sub_WK_le {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K1 W_K2 : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (softmaxScore X_i W_Q W_K1 - softmaxScore X_i W_Q W_K2) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 * opNorm W_Q * frobNorm (W_K1 - W_K2) := by
  have htr : ∀ A B : Matrix (Fin D) (Fin d) ℝ, (softmaxScore X_i A B)ᵀ = softmaxScore X_i B A := by
    intro A B; ext k j
    simp only [Matrix.transpose_apply, softmaxScore_apply, Matrix.mul_apply, mul_comm]
  rw [← frobNorm_transpose, Matrix.transpose_sub, htr, htr]
  exact frobNorm_softmaxScore_sub_WQ_le X_i W_K1 W_K2 W_Q

/-- Per-head Softmax attention kernel perturbation bound with respect to `W^Q`. -/
theorem frobNorm_softmaxKernel_sub_WQ_le {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q1 W_Q2 W_Kh : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (softmaxKernel X_i W_Q1 W_Kh - softmaxKernel X_i W_Q2 W_Kh) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 * opNorm W_Kh * frobNorm (W_Q1 - W_Q2) :=
  (frobNorm_softmaxMatrix_sub_le _ _).trans (frobNorm_softmaxScore_sub_WQ_le X_i W_Q1 W_Q2 W_Kh)

/-- Per-head Softmax attention kernel perturbation bound with respect to `W^K`. -/
theorem frobNorm_softmaxKernel_sub_WK_le {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Qh W_K1 W_K2 : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (softmaxKernel X_i W_Qh W_K1 - softmaxKernel X_i W_Qh W_K2) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 * opNorm W_Qh * frobNorm (W_K1 - W_K2) :=
  (frobNorm_softmaxMatrix_sub_le _ _).trans (frobNorm_softmaxScore_sub_WK_le X_i W_Qh W_K1 W_K2)

private lemma frobNorm_softmaxAttentionKernels_sub_slot_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (K₁ K₂ : Fin H → Matrix (Fin n) (Fin n) ℝ)
    (A D_W : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (hstep : ∀ h, frobNorm (K₁ h - K₂ h) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 * opNorm (A h) * frobNorm (D_W h)) :
    Real.sqrt (∑ h : Fin H, frobNorm (K₁ h - K₂ h) ^ 2) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 * Real.sqrt (∑ h : Fin H, opNorm (A h) ^ 2) *
        headFrobNorm D_W := by
  rw [headFrobNorm_def]; set c := (1 / Real.sqrt d) * frobNorm X_i ^ 2
  have hc : 0 ≤ c := mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (nn3 hc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ∑ h : Fin H, frobNorm (K₁ h - K₂ h) ^ 2
      ≤ ∑ h : Fin H, (c * opNorm (A h) * frobNorm (D_W h)) ^ 2 :=
        Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (frobNorm_nonneg _) (hstep h) 2
    _ = c ^ 2 * ∑ h : Fin H, opNorm (A h) ^ 2 * frobNorm (D_W h) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
    _ ≤ c ^ 2 * ((∑ h : Fin H, opNorm (A h) ^ 2) * ∑ h : Fin H, frobNorm (D_W h) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c); rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun h' ↦ frobNorm (D_W h') ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h))
          (sq_nonneg _)
    _ = c ^ 2 * (∑ h : Fin H, opNorm (A h) ^ 2) * ∑ h : Fin H, frobNorm (D_W h) ^ 2 := by ring

/-- Multi-head Softmax attention kernel perturbation bound with respect to `W^Q`. -/
theorem frobNorm_softmaxAttentionKernels_sub_WQ_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_Q2 W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    Real.sqrt (∑ h : Fin H,
        frobNorm (softmaxKernel X_i (W_Q1 h) (W_K h) - softmaxKernel X_i (W_Q2 h) (W_K h)) ^ 2) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 * Real.sqrt (∑ h : Fin H, opNorm (W_K h) ^ 2) *
        headFrobNorm (fun h ↦ W_Q1 h - W_Q2 h) :=
  frobNorm_softmaxAttentionKernels_sub_slot_le X_i _ _ W_K _
    fun h ↦ frobNorm_softmaxKernel_sub_WQ_le X_i (W_Q1 h) (W_Q2 h) (W_K h)

/-- Multi-head Softmax attention kernel perturbation bound with respect to `W^K`. -/
theorem frobNorm_softmaxAttentionKernels_sub_WK_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q W_K1 W_K2 : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    Real.sqrt (∑ h : Fin H,
        frobNorm (softmaxKernel X_i (W_Q h) (W_K1 h) - softmaxKernel X_i (W_Q h) (W_K2 h)) ^ 2) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 2 * Real.sqrt (∑ h : Fin H, opNorm (W_Q h) ^ 2) *
        headFrobNorm (fun h ↦ W_K1 h - W_K2 h) :=
  frobNorm_softmaxAttentionKernels_sub_slot_le X_i _ _ W_Q _
    fun h ↦ frobNorm_softmaxKernel_sub_WK_le X_i (W_Q h) (W_K1 h) (W_K2 h)

/-- Joint multi-head Softmax attention kernel perturbation bound with respect to `(W^Q, W^K)`. -/
theorem frobNorm_softmaxKernel_sub_QKV_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Q1 W_K1 W_Q2 W_K2 : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    Real.sqrt (∑ h : Fin H,
        frobNorm (softmaxKernel X_i (W_Q1 h) (W_K1 h) - softmaxKernel X_i (W_Q2 h) (W_K2 h)) ^ 2) ≤
      Real.sqrt (((1 / Real.sqrt d) * frobNorm X_i ^ 2 *
          Real.sqrt (∑ h : Fin H, opNorm (W_K1 h) ^ 2)) ^ 2 +
        ((1 / Real.sqrt d) * frobNorm X_i ^ 2 *
          Real.sqrt (∑ h : Fin H, opNorm (W_Q2 h) ^ 2)) ^ 2) *
        Real.sqrt (headFrobNorm (fun h ↦ W_Q1 h - W_Q2 h) ^ 2 +
          headFrobNorm (fun h ↦ W_K1 h - W_K2 h) ^ 2) := by
  let K₁ := fun h ↦ softmaxKernel X_i (W_Q1 h) (W_K1 h)
  let Km := fun h ↦ softmaxKernel X_i (W_Q2 h) (W_K1 h)
  let K₂ := fun h ↦ softmaxKernel X_i (W_Q2 h) (W_K2 h)
  let a : Fin H → ℝ := fun h ↦ frobNorm (K₁ h - Km h)
  let b : Fin H → ℝ := fun h ↦ frobNorm (Km h - K₂ h)
  have htri : Real.sqrt (∑ h : Fin H, frobNorm (K₁ h - K₂ h) ^ 2) ≤
      Real.sqrt (∑ h : Fin H, a h ^ 2) + Real.sqrt (∑ h : Fin H, b h ^ 2) := by
    have hnorm := norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    have hle : Real.sqrt (∑ h : Fin H, frobNorm (K₁ h - K₂ h) ^ 2) ≤
        ‖WithLp.toLp 2 a + WithLp.toLp 2 b‖ := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have hab : frobNorm (K₁ h - K₂ h) ≤ a h + b h := by
        simpa [a, b, sub_add_sub_cancel] using frobNorm_add_le (K₁ h - Km h) (Km h - K₂ h)
      simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (frobNorm_nonneg _) hab 2
    refine hle.trans (hnorm.trans_eq ?_)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  set φ := (1 / Real.sqrt d) * frobNorm X_i ^ 2 * Real.sqrt (∑ h : Fin H, opNorm (W_K1 h) ^ 2)
  set ψ := (1 / Real.sqrt d) * frobNorm X_i ^ 2 * Real.sqrt (∑ h : Fin H, opNorm (W_Q2 h) ^ 2)
  set dQ := headFrobNorm (fun h ↦ W_Q1 h - W_Q2 h); set dK := headFrobNorm (fun h ↦ W_K1 h - W_K2 h)
  have hcs : φ * dQ + ψ * dK ≤ Real.sqrt (φ ^ 2 + ψ ^ 2) * Real.sqrt (dQ ^ 2 + dK ^ 2) := by
    refine (sq_le_sq₀ (add_nonneg (mul_nonneg (by positivity) (headFrobNorm_nonneg _))
      (mul_nonneg (by positivity) (headFrobNorm_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (φ * dK - ψ * dQ)]
  exact htri.trans ((add_le_add (frobNorm_softmaxAttentionKernels_sub_WQ_le X_i W_Q1 W_Q2 W_K1)
    (frobNorm_softmaxAttentionKernels_sub_WK_le X_i W_Q2 W_K1 W_K2)).trans hcs)

private lemma sum_softmaxKernel_row_le_one {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k : Fin n) :
    ∑ j : Fin n, softmaxKernel X_i W_Q W_K k j ≤ 1 := (sum_softmaxKernel_row k.pos X_i W_Q W_K k).le

/-- Frobenius bound on the sample score gradient `softmaxScoreGradSample`. -/
theorem frobNorm_softmaxScoreGradSample_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    frobNorm (softmaxScoreGradSample X_i y_i W_Q W_K W_V W_O h) ≤
      frobNorm X_i * opNorm W_O * opNorm (W_V h) *
        frobNorm (softmaxMH X_i W_Q W_K W_V W_O - y_i) := by
  let S_ih := softmaxKernel X_i (W_Q h) (W_K h)
  let R_ih := (softmaxMH X_i W_Q W_K W_V W_O - y_i) * (headOutput W_O h)ᵀ * (X_i * W_V h)ᵀ
  have hjac : frobNorm (softmaxScoreGradSample X_i y_i W_Q W_K W_V W_O h) ≤ frobNorm R_ih := by
    refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_; rw [frobNorm_sq, frobNorm_sq]
    exact Finset.sum_le_sum fun k _ ↦ by
      simpa only [softmaxScoreGradSample_apply, S_ih, R_ih, mul_pow] using
        sum_sq_mul_sub_weighted_sq_le (S_ih k) (R_ih k)
          (softmaxKernel_nonneg X_i (W_Q h) (W_K h) k)
          (softmaxKernel_le_one X_i (W_Q h) (W_K h) k)
          (sum_softmaxKernel_row_le_one X_i (W_Q h) (W_K h) k)
  refine hjac.trans ((frobNorm_mul3_op2_le _ _ _).trans ?_)
  rw [opNorm_transpose, opNorm_transpose]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (opNorm_headOutput_le W_O h) (frobNorm_nonneg _))
    ((opNorm_mul_le X_i (W_V h)).trans (mul_le_mul_of_nonneg_right (opNorm_le_frobNorm X_i)
      (opNorm_nonneg _))) (opNorm_nonneg _)
    (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _))).trans_eq (by ring)

private lemma frobNorm_scaled_scoreGrad_mul_le {n H D d : ℕ}
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (G : Fin H → Matrix (Fin n) (Fin n) ℝ) (A : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (hG : ∀ h, frobNorm (G h) ≤ frobNorm (softmaxScoreGradSample X_i y_i W_Q W_K W_V W_O h)) :
    headFrobNorm (fun h ↦ (1 / Real.sqrt d) • (X_iᵀ * G h * (X_i * A h))) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 3 * opNorm W_O *
        Real.sqrt (∑ h : Fin H, opNorm (A h) ^ 2) * opNorm (blockDiag W_V) *
        frobNorm (softmaxMH X_i W_Q W_K W_V W_O - y_i) := by
  let C := (1 / Real.sqrt d) * frobNorm X_i ^ 3 * opNorm W_O * opNorm (blockDiag W_V) *
    frobNorm (softmaxMH X_i W_Q W_K W_V W_O - y_i)
  have hC : 0 ≤ C := nn5 (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    (pow_nonneg (frobNorm_nonneg _) 3) (opNorm_nonneg _) (opNorm_nonneg _) (frobNorm_nonneg _)
  have hhead : ∀ h : Fin H,
      frobNorm ((1 / Real.sqrt d) • (X_iᵀ * G h * (X_i * A h))) ≤ C * opNorm (A h) := fun h ↦ by
    rw [frobNorm_smul, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
    have h1 : frobNorm (X_iᵀ * G h * (X_i * A h)) ≤
        frobNorm X_i * frobNorm (G h) * (frobNorm X_i * opNorm (A h)) :=
      (frobNorm_mul3_op_le _ _ _).trans (by
        rw [frobNorm_transpose]; exact mul_le_mul_of_nonneg_left ((opNorm_mul_le X_i (A h)).trans
          (mul_le_mul_of_nonneg_right (opNorm_le_frobNorm X_i) (opNorm_nonneg _)))
          (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)))
    have h2 : frobNorm (G h) ≤ frobNorm X_i * opNorm W_O * opNorm (blockDiag W_V) *
        frobNorm (softmaxMH X_i W_Q W_K W_V W_O - y_i) :=
      (hG h).trans ((frobNorm_softmaxScoreGradSample_le X_i y_i W_Q W_K W_V W_O h).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (opNorm_le_opNorm_blockDiag W_V h)
          (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _))) (frobNorm_nonneg _)))
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (frobNorm_nonneg _))
      (mul_nonneg (frobNorm_nonneg _) (opNorm_nonneg _))))
      (one_div_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by simp only [C]; ring)
  have hsq : Real.sqrt (∑ h : Fin H,
      frobNorm ((1 / Real.sqrt d) • (X_iᵀ * G h * (X_i * A h))) ^ 2) ≤
      C * Real.sqrt (∑ h : Fin H, opNorm (A h) ^ 2) := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ ↦ (pow_le_pow_left₀ (frobNorm_nonneg _) (hhead h) 2).trans_eq
      (by ring)
  rw [headFrobNorm_def]; exact hsq.trans_eq (by simp only [C]; ring)

/-- Single-sample multi-head Frobenius bound on the `W^Q` gradient contribution. -/
theorem frobNorm_softmaxGradWQ_sample_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    headFrobNorm (fun h ↦ (1 / Real.sqrt d) •
        (X_iᵀ * softmaxScoreGradSample X_i y_i W_Q W_K W_V W_O h * (X_i * W_K h))) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 3 * opNorm W_O *
        Real.sqrt (∑ h : Fin H, opNorm (W_K h) ^ 2) * opNorm (blockDiag W_V) *
        frobNorm (softmaxMH X_i W_Q W_K W_V W_O - y_i) :=
  frobNorm_scaled_scoreGrad_mul_le X_i y_i W_Q W_K W_V W_O _ W_K (fun _ ↦ le_rfl)

/-- Single-sample multi-head Frobenius bound on the `W^K` gradient contribution. -/
theorem frobNorm_softmaxGradWK_sample_le {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (y_i : Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    headFrobNorm (fun h ↦ (1 / Real.sqrt d) •
        (X_iᵀ * (softmaxScoreGradSample X_i y_i W_Q W_K W_V W_O h)ᵀ * (X_i * W_Q h))) ≤
      (1 / Real.sqrt d) * frobNorm X_i ^ 3 * opNorm W_O *
        Real.sqrt (∑ h : Fin H, opNorm (W_Q h) ^ 2) * opNorm (blockDiag W_V) *
        frobNorm (softmaxMH X_i W_Q W_K W_V W_O - y_i) :=
  frobNorm_scaled_scoreGrad_mul_le X_i y_i W_Q W_K W_V W_O _ W_Q (fun _ ↦ (frobNorm_transpose _).le)

private lemma headFrobNorm_sum_sample_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (G : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ) (A : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (hG : ∀ i h,
      frobNorm (G i h) ≤ frobNorm (softmaxScoreGradSample (X i) (y i) W_Q W_K W_V W_O h)) :
    headFrobNorm (fun h ↦ ∑ i : Fin N, (1 / Real.sqrt d) • ((X i)ᵀ * G i h * (X i * A h))) ≤
      (1 / Real.sqrt d) * Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * opNorm W_O *
        Real.sqrt (∑ h : Fin H, opNorm (A h) ^ 2) * opNorm (blockDiag W_V) *
        frobNorm (softmaxMHBatch X W_Q W_K W_V W_O - stackY y) := by
  let C := (1 / Real.sqrt d) * opNorm W_O * Real.sqrt (∑ h : Fin H, opNorm (A h) ^ 2) *
    opNorm (blockDiag W_V)
  have hC : 0 ≤ C := nn4 (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (opNorm_nonneg _)
    (Real.sqrt_nonneg _) (opNorm_nonneg _)
  have htri : headFrobNorm (fun h ↦ ∑ i, (1 / Real.sqrt d) • ((X i)ᵀ * G i h * (X i * A h))) ≤
      ∑ i, headFrobNorm (fun h ↦ (1 / Real.sqrt d) • ((X i)ᵀ * G i h * (X i * A h))) := by
    have heq : packHead (fun h ↦ ∑ i, (1 / Real.sqrt d) • ((X i)ᵀ * G i h * (X i * A h))) =
        ∑ i, packHead (fun h ↦ (1 / Real.sqrt d) • ((X i)ᵀ * G i h * (X i * A h))) := by
      ext ⟨h, r, s⟩; simp [packHead_def, Matrix.sum_apply, WithLp.ofLp_sum]
    simpa only [← norm_packHead, heq] using norm_sum_le Finset.univ _
  have hcs := sum_mul_le_sqrt_mul_sqrt (fun i : Fin N ↦ frobNorm (X i) ^ 3)
    (fun i : Fin N ↦ frobNorm (softmaxMH (X i) W_Q W_K W_V W_O - y i))
    (fun _ ↦ pow_nonneg (frobNorm_nonneg _) 3) (fun _ ↦ frobNorm_nonneg _)
  have hpow6 : (∑ i, (frobNorm (X i) ^ 3) ^ 2) = ∑ i, frobNorm (X i) ^ 6 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hres : (∑ i, frobNorm (softmaxMH (X i) W_Q W_K W_V W_O - y i) ^ 2) =
      frobNorm (softmaxMHBatch X W_Q W_K W_V W_O - stackY y) ^ 2 := by
    have h := softmaxLoss_eq_half_frobNorm_sq X y W_Q W_K W_V W_O
    rw [softmaxLoss_def] at h; linarith
  rw [hpow6, hres, Real.sqrt_sq (frobNorm_nonneg _)] at hcs
  exact ((htri.trans (Finset.sum_le_sum fun i _ ↦
    ((frobNorm_scaled_scoreGrad_mul_le (X i) (y i) W_Q W_K W_V W_O (G i) A (hG i)).trans_eq
      (by simp only [C]; ring)))).trans_eq (Finset.mul_sum ..).symm).trans
    ((mul_le_mul_of_nonneg_left hcs hC).trans_eq (by simp only [C]; ring))

/-- Full-dataset `headFrobNorm` bound on `softmaxGradWQ` in terms of the batch residual. -/
theorem frobNorm_softmaxGradWQ_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    headFrobNorm (softmaxGradWQ X y W_Q W_K W_V W_O) ≤
      (1 / Real.sqrt d) * Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * opNorm W_O *
        Real.sqrt (∑ h : Fin H, opNorm (W_K h) ^ 2) * opNorm (blockDiag W_V) *
        frobNorm (softmaxMHBatch X W_Q W_K W_V W_O - stackY y) := by
  have heq : softmaxGradWQ X y W_Q W_K W_V W_O = fun h ↦ ∑ i : Fin N, (1 / Real.sqrt d) •
      ((X i)ᵀ * softmaxScoreGradSample (X i) (y i) W_Q W_K W_V W_O h * (X i * W_K h)) := by
    ext h r s; rw [softmaxGradWQ_def]
  rw [heq]; exact headFrobNorm_sum_sample_le X y W_Q W_K W_V W_O _ W_K (fun _ _ ↦ le_rfl)

/-- Full-dataset `headFrobNorm` bound on `softmaxGradWK` in terms of the batch residual. -/
theorem frobNorm_softmaxGradWK_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    headFrobNorm (softmaxGradWK X y W_Q W_K W_V W_O) ≤
      (1 / Real.sqrt d) * Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * opNorm W_O *
        Real.sqrt (∑ h : Fin H, opNorm (W_Q h) ^ 2) * opNorm (blockDiag W_V) *
        frobNorm (softmaxMHBatch X W_Q W_K W_V W_O - stackY y) := by
  have heq : softmaxGradWK X y W_Q W_K W_V W_O = fun h ↦ ∑ i : Fin N, (1 / Real.sqrt d) •
      ((X i)ᵀ * (softmaxScoreGradSample (X i) (y i) W_Q W_K W_V W_O h)ᵀ * (X i * W_Q h)) := by
    ext h r s; rw [softmaxGradWK_def]
  rw [heq]
  exact headFrobNorm_sum_sample_le X y W_Q W_K W_V W_O _ W_Q (fun _ _ ↦ (frobNorm_transpose _).le)

private lemma mul_div_sqrt_le_of_pos {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hb : 0 ≤ b)
    (h : a ≤ (1 / Real.sqrt d) * b) : a ≤ b := by
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd)
  exact h.trans ((mul_le_mul_of_nonneg_right
    (div_le_one_of_le₀ hd1 (Real.sqrt_nonneg _)) hb).trans_eq (one_mul b))

/-- `1 ≤ d` form of `frobNorm_softmaxGradWQ_le`, dropping `1 / √d ≤ 1`. -/
theorem frobNorm_softmaxGradWQ_le_of_pos {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    headFrobNorm (softmaxGradWQ X y W_Q W_K W_V W_O) ≤
      Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * opNorm W_O *
        Real.sqrt (∑ h : Fin H, opNorm (W_K h) ^ 2) * opNorm (blockDiag W_V) *
        frobNorm (softmaxMHBatch X W_Q W_K W_V W_O - stackY y) :=
  mul_div_sqrt_le_of_pos hd (nn5 (Real.sqrt_nonneg _) (opNorm_nonneg _) (Real.sqrt_nonneg _)
    (opNorm_nonneg _) (frobNorm_nonneg _))
    ((frobNorm_softmaxGradWQ_le X y W_Q W_K W_V W_O).trans_eq (by ring))

/-- `1 ≤ d` form of `frobNorm_softmaxGradWK_le`, dropping `1 / √d ≤ 1`. -/
theorem frobNorm_softmaxGradWK_le_of_pos {N n H D d : ℕ} (hd : 1 ≤ d)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    headFrobNorm (softmaxGradWK X y W_Q W_K W_V W_O) ≤
      Real.sqrt (∑ i : Fin N, frobNorm (X i) ^ 6) * opNorm W_O *
        Real.sqrt (∑ h : Fin H, opNorm (W_Q h) ^ 2) * opNorm (blockDiag W_V) *
        frobNorm (softmaxMHBatch X W_Q W_K W_V W_O - stackY y) :=
  mul_div_sqrt_le_of_pos hd (nn5 (Real.sqrt_nonneg _) (opNorm_nonneg _) (Real.sqrt_nonneg _)
    (opNorm_nonneg _) (frobNorm_nonneg _))
    ((frobNorm_softmaxGradWK_le X y W_Q W_K W_V W_O).trans_eq (by ring))

end SoftmaxPerturbation

end Papers.arxiv_2411_07538
