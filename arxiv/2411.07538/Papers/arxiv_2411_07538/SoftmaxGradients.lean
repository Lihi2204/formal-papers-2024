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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Vectorization Identities, Exact Gradients, and Value-Gradient Bounds for Softmax Attention

Vectorization identities (`\label{lemma:vectorization}`), exact differentiability and Fréchet
gradients of `softmaxLoss` with respect to `W^V`, `W^Q`, `W^K`, and `(W^Q, W^K, W^V)`
(`\label{thm:softlemma}`), and Frobenius upper and Polyak–Łojasiewicz lower bounds on the value
gradient `gradWVBlock` (`arXiv:2411.07538v1`, Appendix 1.2).

## Main declarations

- Vectorization (`\label{lemma:vectorization}`, `\label{thm:softlemma}`): `vecCol_mul_eq_left`,
  `vecCol_mul_eq_right`, `vecCol_mul_mul_eq_left`, `vecCol_mul_mul_eq_right`,
  `vecCol_hadamard_eq`, `vecCol_mul_mul_mid`, `vecCol_gradWVBlock_sample`, `vecCol_gradWVBlock`,
  `vecCol_gradWVDense`, `vecCol_gradWVDense_factored`, `vecCol_gradWVBlock_eq_of_one`.
- Exact gradients (`\label{thm:softlemma}`): `hasGradientAt_softmaxLoss_{V,WQ,WK,QKV}`,
  `differentiableAt_softmaxLoss_{V,WQ,WK,QKV}`, `gradient_softmaxLoss_{V,WQ,WK,QKV}`.
- Value-gradient norm and PL bounds: `frobNorm_gradWVBlock_le`,
  `frobNorm_gradWVBlock_le_of_kernel_bound`, `frobNorm_gradWVBlock_softmax_le`,
  `minRowSingularValue_mul_norm_le_gradWVBlock`.

## Source correspondence

- Appendix 1.2 (`\label{lemma:vectorization}`, `\label{thm:softlemma}`): Kronecker vectorization
  identities and exact closed-form gradients for `softmaxLoss`.
- Section 3.1 (`\label{thm:wv}`, `\label{thm:qkv}`): PL lower bound
  `minRowSingularValue_mul_norm_le_gradWVBlock` and upper bound `frobNorm_gradWVBlock_softmax_le`.

## Formalization notes

None in this module; `minRowSingularValue_mul_norm_le_gradWVBlock` uses the exact multi-head
minimum head output norm `minHeadOutputNorm W_O` (which coincides with `opNorm W_O` when `H = 1`).
-/

public section

noncomputable section

open scoped Matrix Kronecker InnerProductSpace Gradient

namespace Papers.arxiv_2411_07538

section Helpers

private lemma nn3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ a * b * c :=
  mul_nonneg (mul_nonneg ha hb) hc

private lemma frobNorm_mul3_op_le {p q r s : Type*} [Fintype p] [Fintype q] [Fintype r]
    [Fintype s] [DecidableEq s] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (C : Matrix r s ℝ) :
    frobNorm (A * B * C) ≤ frobNorm A * frobNorm B * opNorm C :=
  (frobNorm_mul_opNorm_le _ _).trans
    (mul_le_mul_of_nonneg_right (frobNorm_mul_le A B) (opNorm_nonneg C))

end Helpers

section Vectorization

/-- Column-major vectorization of a left-multiplied matrix product `A * B`. -/
theorem vecCol_mul_eq_left {k l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (A : Matrix k l ℝ) (B : Matrix l m ℝ) :
    vecCol (A * B) = ((1 : Matrix m m ℝ) ⊗ₖ A) * vecCol B := by
  classical
  simpa only [Matrix.mul_one] using vecCol_mul_mul_right A (1 : Matrix l l ℝ) B

/-- Column-major vectorization of a right-multiplied matrix product `A * B`. -/
theorem vecCol_mul_eq_right {k l m : Type*} [Fintype k] [Fintype l] [DecidableEq k]
    (A : Matrix k l ℝ) (B : Matrix l m ℝ) :
    vecCol (A * B) = (Bᵀ ⊗ₖ (1 : Matrix k k ℝ)) * vecCol A := by
  classical
  simpa only [Matrix.mul_one, Matrix.transpose_one] using vecCol_mul_mul A (1 : Matrix l l ℝ) B

/-- Column-major vectorization of a triple product `A * B * C` isolating `vecCol C`. -/
theorem vecCol_mul_mul_eq_left {k l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix k l ℝ) (B : Matrix l m ℝ) (C : Matrix m n ℝ) :
    vecCol (A * B * C) = ((1 : Matrix n n ℝ) ⊗ₖ (A * B)) * vecCol C := vecCol_mul_mul_right A B C

/-- Column-major vectorization of a triple product `A * B * C` isolating `vecCol A`. -/
theorem vecCol_mul_mul_eq_right {k l m n : Type*} [Fintype k] [Fintype l] [Fintype m]
    [DecidableEq k] (A : Matrix k l ℝ) (B : Matrix l m ℝ) (C : Matrix m n ℝ) :
    vecCol (A * B * C) = ((Cᵀ * Bᵀ) ⊗ₖ (1 : Matrix k k ℝ)) * vecCol A := vecCol_mul_mul A B C

/-- Column-major vectorization distributes over the Hadamard product `A ⊙ B`. -/
theorem vecCol_hadamard_eq {p q : Type*} (A B : Matrix p q ℝ) :
    vecCol (A ⊙ B) = vecCol A ⊙ vecCol B := vecCol_hadamard A B

/-- Column-major vectorization of a triple product `A * B * C` isolating `vecCol B`. -/
theorem vecCol_mul_mul_mid {k l m n : Type*} [Fintype l] [Fintype m]
    (A : Matrix k l ℝ) (B : Matrix l m ℝ) (C : Matrix m n ℝ) :
    vecCol (A * B * C) = (Cᵀ ⊗ₖ A) * vecCol B := by
  ext ⟨c, a⟩ z; fin_cases z
  simp only [vecCol_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ by ring

/-- Vectorized per-sample value gradient contribution for head `h`. -/
theorem vecCol_gradWVBlock_sample {n H D d : ℕ} (S_i : Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    vecCol ((S_i h * X_i)ᵀ * (mhSample S_i X_i W_V W_O - y_i) * (headOutput W_O h)ᵀ) =
      (headOutput W_O h ⊗ₖ (S_i h * X_i)ᵀ) * vecCol (mhSample S_i X_i W_V W_O - y_i) := by
  rw [vecCol_mul_mul_mid, Matrix.transpose_transpose]

/-- Vectorized per-head value gradient `vecCol (gradWVBlock S X y W_V W_O h)` over samples. -/
theorem vecCol_gradWVBlock {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (h : Fin H) :
    vecCol (gradWVBlock S X y W_V W_O h) = ∑ i : Fin N,
      (headOutput W_O h ⊗ₖ (S i h * X i)ᵀ) * vecCol (mhSample (S i) (X i) W_V W_O - y i) := by
  ext ⟨s, r⟩ z; rw [vecCol_apply, gradWVBlock_def, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← vecCol_gradWVBlock_sample (S i) (X i) (y i) W_V W_O h, vecCol_apply]

/-- Vectorized dense value gradient `vecCol (gradWVDense S X y W_V W_O)` in Kronecker form. -/
theorem vecCol_gradWVDense {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    vecCol (gradWVDense S X y W_V W_O) =
      (W_O ⊗ₖ (featureMatrix S X)ᵀ) * vecCol (mhBatch S X W_V W_O - stackY y) := by
  rw [gradWVDense_def, vecCol_mul_mul_mid, Matrix.transpose_transpose]

/-- Factored Kronecker form of `vecCol (gradWVDense S X y W_V W_O)`. -/
theorem vecCol_gradWVDense_factored {N n H D d : ℕ}
    (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    vecCol (gradWVDense S X y W_V W_O) =
      (((1 : Matrix (Fin H × Fin d) (Fin H × Fin d) ℝ) ⊗ₖ (featureMatrix S X)ᵀ) *
        (W_O ⊗ₖ (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ))) *
        vecCol (mhBatch S X W_V W_O - stackY y) := by
  rw [vecCol_gradWVDense, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Single-head (`H = 1`) vectorized value gradient identity. -/
theorem vecCol_gradWVBlock_eq_of_one {N n D d : ℕ}
    (S : Fin N → Fin 1 → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin 1 → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin 1 × Fin d) (Fin 1) ℝ) :
    vecCol (blockDiag (gradWVBlock S X y W_V W_O)) =
      (W_O ⊗ₖ (featureMatrix S X)ᵀ) * vecCol (mhBatch S X W_V W_O - stackY y) := by
  rw [blockDiag_gradWVBlock_eq_of_one, vecCol_gradWVDense]

end Vectorization

section ExactGradients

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

private lemma hasFDerivAt_sum_fintype {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {f : ι → E → ℝ} {df : ι → E →L[ℝ] ℝ} {x₀ : E}
    (hf : ∀ i, HasFDerivAt (f i) (df i) x₀) :
    HasFDerivAt (fun x ↦ ∑ i, f i x) (∑ i, df i) x₀ := HasFDerivAt.fun_sum fun i _ ↦ hf i

private lemma hasFDerivAt_softmaxScore_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    {W_Q W_K : E → Fin H → Matrix (Fin D) (Fin d) ℝ}
    {dQ dK : Fin H → Fin D → Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (hQ : ∀ h r s, HasFDerivAt (fun x ↦ W_Q x h r s) (dQ h r s) x₀)
    (hK : ∀ h r s, HasFDerivAt (fun x ↦ W_K x h r s) (dK h r s) x₀) (h : Fin H) (k j : Fin n) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun x ↦ softmaxScore X_i (W_Q x h) (W_K x h) k j) L x₀ ∧
      ∀ v, L v = ∑ r : Fin D, ∑ s : Fin d,
        (((1 / Real.sqrt d) * X_i k r * (X_i * W_K x₀ h) j s) * dQ h r s v +
         ((1 / Real.sqrt d) * (X_i * W_Q x₀ h) k s * X_i j r) * dK h r s v) := by
  have hq : ∀ s, HasFDerivAt (fun x ↦ (X_i * W_Q x h) k s) (∑ r, X_i k r • dQ h r s) x₀ :=
    fun s ↦ by simpa only [Matrix.mul_apply] using
      hasFDerivAt_sum_fintype fun r ↦ (hQ h r s).const_mul (X_i k r)
  have hk : ∀ s, HasFDerivAt (fun x ↦ (X_i * W_K x h) j s) (∑ r, X_i j r • dK h r s) x₀ :=
    fun s ↦ by simpa only [Matrix.mul_apply] using
      hasFDerivAt_sum_fintype fun r ↦ (hK h r s).const_mul (X_i j r)
  have hprod := (hasFDerivAt_sum_fintype fun s ↦ (hq s).mul (hk s)).const_mul (1 / Real.sqrt d)
  have hfun : (fun y ↦ (1 / Real.sqrt d) * ∑ s : Fin d,
      ((fun x ↦ (X_i * W_Q x h) k s) * (fun x ↦ (X_i * W_K x h) j s)) y) =
      (fun x ↦ softmaxScore X_i (W_Q x h) (W_K x h) k j) := by
    ext x; simp only [softmaxScore_apply, Matrix.mul_apply, Matrix.transpose_apply, Pi.mul_apply]
  rw [hfun] at hprod; refine ⟨_, hprod, fun v ↦ ?_⟩
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma hasFDerivAt_softmax_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : Fin n → E → ℝ} {df : Fin n → E →L[ℝ] ℝ} {x₀ : E}
    (hf : ∀ p : Fin n, HasFDerivAt (f p) (df p) x₀) (j : Fin n) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun x ↦ Finset.univ.softmax (fun p ↦ f p x) j) L x₀ ∧
      ∀ v, L v = ∑ p : Fin n, (Finset.univ.softmax (fun q ↦ f q x₀) j *
        ((if p = j then (1 : ℝ) else 0) - Finset.univ.softmax (fun q ↦ f q x₀) p)) * df p v := by
  let Z : E → ℝ := fun x ↦ ∑ q : Fin n, Real.exp (f q x)
  have hZ : Z x₀ ≠ 0 := (Finset.sum_exp_pos ⟨j, Finset.mem_univ j⟩ (fun q ↦ f q x₀)).ne'
  have hexp : ∀ p, HasFDerivAt (fun x ↦ Real.exp (f p x)) (Real.exp (f p x₀) • df p) x₀ :=
    fun p ↦ (hf p).exp
  have hprod := (hexp j).mul ((hasFDerivAt_inv hZ).comp x₀ (hasFDerivAt_sum_fintype hexp))
  have hfun : ((fun x ↦ Real.exp (f j x)) * (Inv.inv ∘ Z)) =
      (fun x ↦ Finset.univ.softmax (fun p ↦ f p x) j) := by
    ext x; simp [Finset.softmax_apply, div_eq_mul_inv, Z]
  rw [hfun] at hprod; refine ⟨_, hprod, fun v ↦ ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    Finset.softmax_apply]
  have hsplit : (∑ p : Fin n, (Real.exp (f j x₀) / Z x₀) *
        ((if p = j then 1 else 0) - Real.exp (f p x₀) / Z x₀) * df p v) =
      (∑ p : Fin n, if p = j then (Real.exp (f j x₀) / Z x₀) * df p v else 0) -
        ∑ p : Fin n, (Real.exp (f j x₀) / Z x₀) * (Real.exp (f p x₀) / Z x₀) * df p v := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp <;> [subst hp; skip] <;> ring
  change Real.exp (f j x₀) * ((∑ p, Real.exp (f p x₀) * df p v) * -(Z x₀ ^ 2)⁻¹) +
    (Z x₀)⁻¹ * (Real.exp (f j x₀) * df j v) = _
  rw [hsplit, Finset.sum_ite_eq' Finset.univ j]; simp only [Finset.mem_univ, ↓reduceIte]
  have hsum : (∑ p : Fin n, (Real.exp (f j x₀) / Z x₀) * (Real.exp (f p x₀) / Z x₀) * df p v) =
      (Real.exp (f j x₀) / Z x₀ ^ 2) * ∑ p : Fin n, Real.exp (f p x₀) * df p v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]; field_simp [hZ]; ring

private lemma softmax_jac_bilinear {n : ℕ} (S : Fin n → ℝ) (e : ℝ) (u g : Fin n → ℝ) :
    e * (∑ j : Fin n, u j * (∑ p : Fin n, S j * ((if p = j then 1 else 0) - S p) * g p)) =
      ∑ p : Fin n, (S p * (e * u p - ∑ j : Fin n, S j * (e * u j))) * g p := by
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsplit : (∑ j : Fin n, e * (u j * (S j * ((if p = j then 1 else 0) - S p) * g p))) =
      ((∑ j : Fin n, if j = p then S p * (e * u j) else 0) -
        ∑ j : Fin n, S p * (S j * (e * u j))) * g p := by
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjp : j = p
    · subst hjp; simp; ring
    · have hpj : p ≠ j := Ne.symm hjp; simp [hjp, hpj]; ring
  rw [hsplit, Finset.sum_ite_eq' Finset.univ p]; simp [← Finset.mul_sum, mul_sub]

private lemma sum3_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

private lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ sum3_swap _

private lemma hasFDerivAt_softmaxLoss_sample {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ) (y_i : Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {W_Q W_K W_V : E → Fin H → Matrix (Fin D) (Fin d) ℝ}
    {dQ dK dV : Fin H → Fin D → Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (hQ : ∀ h r s, HasFDerivAt (fun x ↦ W_Q x h r s) (dQ h r s) x₀)
    (hK : ∀ h r s, HasFDerivAt (fun x ↦ W_K x h r s) (dK h r s) x₀)
    (hV : ∀ h r s, HasFDerivAt (fun x ↦ W_V x h r s) (dV h r s) x₀) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt
        (fun x ↦ (1 / 2 : ℝ) * frobNorm (softmaxMH X_i (W_Q x) (W_K x) (W_V x) W_O - y_i) ^ 2)
        L x₀ ∧
      ∀ v, L v = ∑ k : Fin n, ∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
        (((1 / Real.sqrt d) * X_i k r * (∑ p : Fin n,
            softmaxScoreGradSample X_i y_i (W_Q x₀) (W_K x₀) (W_V x₀) W_O h k p *
              (X_i * W_K x₀ h) p s)) * dQ h r s v +
         ((1 / Real.sqrt d) * (∑ p : Fin n,
            softmaxScoreGradSample X_i y_i (W_Q x₀) (W_K x₀) (W_V x₀) W_O h k p *
              (X_i * W_Q x₀ h) k s * X_i p r)) * dK h r s v +
         ((∑ j : Fin n, softmaxKernel X_i (W_Q x₀ h) (W_K x₀ h) k j * X_i j r) *
            (softmaxMH X_i (W_Q x₀) (W_K x₀) (W_V x₀) W_O k 0 - y_i k 0) *
            headOutput W_O h s 0) * dV h r s v) := by
  let S := fun h k j ↦ softmaxKernel X_i (W_Q x₀ h) (W_K x₀ h) k j
  let g := softmaxScoreGradSample X_i y_i (W_Q x₀) (W_K x₀) (W_V x₀) W_O
  let hsc := fun h k p ↦ hasFDerivAt_softmaxScore_entry X_i hQ hK h k p
  let hsm := fun h k j ↦ hasFDerivAt_softmax_entry (fun p ↦ (hsc h k p).choose_spec.1) j
  have hu : ∀ h j, ∃ L_u : E →L[ℝ] ℝ,
      HasFDerivAt (fun x ↦ ((X_i * W_V x h) * headOutput W_O h) j 0) L_u x₀ ∧
      ∀ v, L_u v = ∑ r : Fin D, ∑ s : Fin d, (X_i j r * headOutput W_O h s 0) * dV h r s v := by
    intro h j
    have hd := hasFDerivAt_sum_fintype fun r ↦
      hasFDerivAt_sum_fintype fun s ↦ (hV h r s).const_mul (X_i j r * headOutput W_O h s 0)
    have hfun : (fun x ↦ ∑ r, ∑ s, (X_i j r * headOutput W_O h s 0) * W_V x h r s) =
        (fun x ↦ ((X_i * W_V x h) * headOutput W_O h) j 0) := by
      ext x; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hfun] at hd
    exact ⟨_, hd, fun v ↦ by simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]⟩
  have hMH : ∀ k : Fin n, ∃ L_m : E →L[ℝ] ℝ,
      HasFDerivAt (fun x ↦ softmaxMH X_i (W_Q x) (W_K x) (W_V x) W_O k 0) L_m x₀ ∧
      ∀ v, L_m v = ∑ h : Fin H, ∑ j : Fin n,
        (((X_i * W_V x₀ h) * headOutput W_O h) j 0 * (hsm h k j).choose v +
          S h k j * (hu h j).choose v) := fun k ↦ by
    have hd := hasFDerivAt_sum_fintype fun h ↦
      hasFDerivAt_sum_fintype fun j ↦ ((hsm h k j).choose_spec.1).mul (hu h j).choose_spec.1
    have hfun : (fun x ↦ ∑ i, ∑ j,
        ((fun x ↦ Finset.univ.softmax (fun p ↦ softmaxScore X_i (W_Q x i) (W_K x i) k p) j) *
          fun x ↦ (X_i * W_V x i * headOutput W_O i) j 0) x) =
        (fun x ↦ softmaxMH X_i (W_Q x) (W_K x) (W_V x) W_O k 0) := by
      ext x; rw [softmaxMH_def, mhSample_eq_sum_heads, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hassoc : ((softmaxKernel X_i (W_Q x h) (W_K x h) * X_i * W_V x h) *
          headOutput W_O h) =
          softmaxKernel X_i (W_Q x h) (W_K x h) * (X_i * W_V x h * headOutput W_O h) := by
        rw [Matrix.mul_assoc (softmaxKernel _ _ _), Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]; rfl
    rw [hfun] at hd; refine ⟨_, hd, fun v ↦ ?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply]
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦ add_comm _ _
  have hraw := (hasFDerivAt_sum_fintype fun k ↦
    (((hMH k).choose_spec.1).sub_const (y_i k 0)).pow 2).const_mul (1 / 2 : ℝ)
  have hfun : (fun x ↦ (1 / 2 : ℝ) * ∑ k : Fin n,
      (softmaxMH X_i (W_Q x) (W_K x) (W_V x) W_O k 0 - y_i k 0) ^ 2) =
      (fun x ↦ (1 / 2 : ℝ) * frobNorm (softmaxMH X_i (W_Q x) (W_K x) (W_V x) W_O - y_i) ^ 2) := by
    ext x; rw [frobNorm_sq]; simp only [Fin.sum_univ_one, Matrix.sub_apply]
  rw [hfun] at hraw; refine ⟨_, hraw, fun v ↦ ?_⟩
  have hpow : (2 : ℕ) - 1 = 1 := rfl
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, hpow, pow_one,
    nsmul_eq_mul, (hMH _).choose_spec.2 v, (hsm _ _ _).choose_spec.2 v,
    (hsc _ _ _).choose_spec.2 v, (hu _ _).choose_spec.2 v]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  let e := softmaxMH X_i (W_Q x₀) (W_K x₀) (W_V x₀) W_O k 0 - y_i k 0
  let u : Fin n → ℝ := fun j ↦ ((X_i * W_V x₀ h) * headOutput W_O h) j 0
  let dQK_v : Fin n → ℝ := fun p ↦ ∑ r, ∑ s,
    (((1 / Real.sqrt d) * X_i k r * (X_i * W_K x₀ h) p s) * dQ h r s v +
      ((1 / Real.sqrt d) * (X_i * W_Q x₀ h) k s * X_i p r) * dK h r s v)
  let dV_v : Fin n → ℝ := fun j ↦ ∑ r, ∑ s, (X_i j r * headOutput W_O h s 0) * dV h r s v
  have hsg : ∀ p : Fin n, S h k p * (e * u p - ∑ j : Fin n, S h k j * (e * u j)) = g h k p := by
    intro p
    have hR : ∀ q : Fin n, ((softmaxMH X_i (W_Q x₀) (W_K x₀) (W_V x₀) W_O - y_i) *
        (headOutput W_O h)ᵀ * (X_i * W_V x₀ h)ᵀ) k q = e * u q := fun q ↦ by
      simp only [e, u, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Fin.sum_univ_one, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [S, g]; rw [softmaxScoreGradSample_apply]; dsimp only; simp_rw [hR]
  have hpull : (∑ j : Fin n, (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * e *
        (u j * (∑ p : Fin n, (S h k j * ((if p = j then 1 else 0) - S h k p)) * dQK_v p) +
         S h k j * dV_v j))) =
      e * (∑ j : Fin n,
        (u j * (∑ p : Fin n, (S h k j * ((if p = j then 1 else 0) - S h k p)) * dQK_v p) +
         S h k j * dV_v j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.cast_ofNat]; ring
  have hq := softmax_jac_bilinear (S h k) e u dQK_v; simp_rw [hsg] at hq
  have hsplit : e * (∑ j : Fin n,
        (u j * (∑ p : Fin n, (S h k j * ((if p = j then 1 else 0) - S h k p)) * dQK_v p) +
         S h k j * dV_v j)) = (∑ p : Fin n, g h k p * dQK_v p) +
      e * (∑ j : Fin n, S h k j * dV_v j) := by
    rw [Finset.sum_add_distrib, mul_add, hq]
  have hq_swap : (∑ p : Fin n, g h k p * dQK_v p) = ∑ r : Fin D, ∑ s : Fin d,
        (((1 / Real.sqrt d) * X_i k r * (∑ p : Fin n, g h k p * (X_i * W_K x₀ h) p s)) *
          dQ h r s v + ((1 / Real.sqrt d) *
          (∑ p : Fin n, g h k p * (X_i * W_Q x₀ h) k s * X_i p r)) * dK h r s v) := by
    dsimp only [dQK_v]; simp_rw [Finset.mul_sum]; rw [sum3_swap]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [mul_add]; rw [Finset.sum_add_distrib]; simp only [Finset.sum_mul]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ by ring)
      (Finset.sum_congr rfl fun p _ ↦ by ring)
  have hv_swap : e * (∑ j : Fin n, S h k j * dV_v j) = ∑ r : Fin D, ∑ s : Fin d,
      ((∑ j : Fin n, S h k j * X_i j r) * e * headOutput W_O h s 0) * dV h r s v := by
    dsimp only [dV_v]; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [sum3_swap]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hgoal : (∑ j : Fin n, (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * e *
        (u j * (∑ p : Fin n, (S h k j * ((if p = j then 1 else 0) - S h k p)) * dQK_v p) +
         S h k j * dV_v j))) =
      ∑ r : Fin D, ∑ s : Fin d,
        (((1 / Real.sqrt d) * X_i k r * (∑ p : Fin n, g h k p * (X_i * W_K x₀ h) p s)) *
          dQ h r s v + ((1 / Real.sqrt d) *
          (∑ p : Fin n, g h k p * (X_i * W_Q x₀ h) k s * X_i p r)) * dK h r s v +
         ((∑ j : Fin n, S h k j * X_i j r) * e * headOutput W_O h s 0) * dV h r s v) := by
    rw [hpull, hsplit, hq_swap, hv_swap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_add_distrib ..).symm
  have hsk : ∀ q, Finset.univ.softmax (fun p ↦ softmaxScore X_i (W_Q x₀ h) (W_K x₀ h) k p) q =
      S h k q := fun q ↦ by
    dsimp only [S]; rw [softmaxKernel_apply, softmaxMatrix_apply, Finset.softmax_apply]
  rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hgoal
  simp only [hsk]; exact mul_assoc _ _ _

private lemma hasFDerivAt_softmaxLoss_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    {W_Q W_K W_V : E → Fin H → Matrix (Fin D) (Fin d) ℝ}
    {dQ dK dV : Fin H → Fin D → Fin d → E →L[ℝ] ℝ} {x₀ : E}
    (hQ : ∀ h r s, HasFDerivAt (fun x ↦ W_Q x h r s) (dQ h r s) x₀)
    (hK : ∀ h r s, HasFDerivAt (fun x ↦ W_K x h r s) (dK h r s) x₀)
    (hV : ∀ h r s, HasFDerivAt (fun x ↦ W_V x h r s) (dV h r s) x₀) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun x ↦ softmaxLoss X y (W_Q x) (W_K x) (W_V x) W_O) L x₀ ∧
      ∀ v, L v = ∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
        (softmaxGradWQ X y (W_Q x₀) (W_K x₀) (W_V x₀) W_O h r s * dQ h r s v +
         softmaxGradWK X y (W_Q x₀) (W_K x₀) (W_V x₀) W_O h r s * dK h r s v +
         gradWVBlock (softmaxAttentionKernels X (W_Q x₀) (W_K x₀)) X y
           (W_V x₀) W_O h r s * dV h r s v) := by
  let hs := fun i ↦ hasFDerivAt_softmaxLoss_sample (X i) (y i) W_O hQ hK hV
  have hraw := hasFDerivAt_sum_fintype fun i ↦ (hs i).choose_spec.1
  have hfun : (fun x ↦ ∑ i : Fin N,
      (1 / 2 : ℝ) * frobNorm (softmaxMH (X i) (W_Q x) (W_K x) (W_V x) W_O - y i) ^ 2) =
      (fun x ↦ softmaxLoss X y (W_Q x) (W_K x) (W_V x) W_O) := by
    ext x; rw [softmaxLoss_def, Finset.mul_sum]
  rw [hfun] at hraw; refine ⟨_, hraw, fun v ↦ ?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, (hs _).choose_spec.2 v]
  have hcomm : ∀ f : Fin N → Fin n → Fin H → Fin D → Fin d → ℝ,
      (∑ i, ∑ k, ∑ h, ∑ r, ∑ s, f i k h r s) = ∑ h, ∑ r, ∑ s, ∑ i, ∑ k, f i k h r s := fun f ↦ by
    simp_rw [sum4_swap (f _)]; exact sum4_swap _
  rw [hcomm]; refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· * _) ?_) (congrArg (· * _) ?_))
    (congrArg (· * _) ?_)
  · simp only [softmaxGradWQ_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ (sum3_swap _).trans
      (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring)
  · simp only [softmaxGradWK_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun q _ ↦ by ring
  · simp only [gradWVBlock_def, softmaxAttentionKernels_def, softmaxMH_def, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Fin.sum_univ_one, Finset.sum_mul]

private lemma hasGradientAt_softmaxLoss_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (W_Q W_K W_V : EuclideanSpace ℝ ι → Fin H → Matrix (Fin D) (Fin d) ℝ)
    (dQ dK dV : Fin H → Fin D → Fin d → EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (p g : EuclideanSpace ℝ ι)
    (hQ : ∀ h r s, HasFDerivAt (fun p' ↦ W_Q p' h r s) (dQ h r s) p)
    (hK : ∀ h r s, HasFDerivAt (fun p' ↦ W_K p' h r s) (dK h r s) p)
    (hV : ∀ h r s, HasFDerivAt (fun p' ↦ W_V p' h r s) (dV h r s) p)
    (hg : ∀ i : ι, (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
      (softmaxGradWQ X y (W_Q p) (W_K p) (W_V p) W_O h r s *
          dQ h r s (EuclideanSpace.single i 1) +
        softmaxGradWK X y (W_Q p) (W_K p) (W_V p) W_O h r s *
          dK h r s (EuclideanSpace.single i 1) +
        gradWVBlock (softmaxAttentionKernels X (W_Q p) (W_K p)) X y (W_V p) W_O h r s *
          dV h r s (EuclideanSpace.single i 1))) = g.ofLp i) :
    HasGradientAt (fun p' ↦ softmaxLoss X y (W_Q p') (W_K p') (W_V p') W_O) g p := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_softmaxLoss_comp X y W_O hQ hK hV
  exact hasGradientAt_of_hasFDerivAt_euclidean hL fun i ↦ (hLv _).trans (hg i)

private lemma sum3_proj_single {H D d : ℕ} (G : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (h' : Fin H) (r' : Fin D) (s' : Fin d) :
    (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
      G h r s * PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin H × Fin D × Fin d ↦ ℝ) (h, r, s)
        (EuclideanSpace.single (h', r', s') (1 : ℝ))) = (packHead G).ofLp (h', r', s') := by
  classical
  have hsum : (∑ h : Fin H, ∑ r : Fin D, ∑ s : Fin d,
      G h r s * PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin H × Fin D × Fin d ↦ ℝ) (h, r, s)
        (EuclideanSpace.single (h', r', s') (1 : ℝ))) =
      ∑ hrs : Fin H × Fin D × Fin d, G hrs.1 hrs.2.1 hrs.2.2 *
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin H × Fin D × Fin d ↦ ℝ) hrs
          (EuclideanSpace.single (h', r', s') (1 : ℝ)) := by simp only [Fintype.sum_prod_type]
  rw [hsum, packHead_def, Finset.sum_eq_single (h', r', s')]
  · simp
  · intro hrs _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma hasGradientAt_softmaxLoss_single {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (slot : Fin 3)
    (W₁ W₂ : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    HasGradientAt (fun p' ↦ softmaxLoss X y
        (if slot = 0 then unpackHead p' else W₁)
        (if slot = 1 then unpackHead p' else if slot = 0 then W₁ else W₂)
        (if slot = 2 then unpackHead p' else W₂) W_O)
      (packHead (if slot = 0 then softmaxGradWQ X y (unpackHead p) W₁ W₂ W_O
        else if slot = 1 then softmaxGradWK X y W₁ (unpackHead p) W₂ W_O
        else gradWVBlock (softmaxAttentionKernels X W₁ W₂) X y (unpackHead p) W_O)) p := by
  classical
  let E := EuclideanSpace ℝ (Fin H × Fin D × Fin d)
  let pr : Fin H → Fin D → Fin d → E →L[ℝ] ℝ :=
    fun h r s ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin H × Fin D × Fin d ↦ ℝ) (h, r, s)
  have h0 : ∀ (W : Fin H → Matrix (Fin D) (Fin d) ℝ) h r s,
      HasFDerivAt (fun _ : E ↦ W h r s) (0 : E →L[ℝ] ℝ) p := fun _ _ _ _ ↦ hasFDerivAt_const _ p
  fin_cases slot <;> dsimp only
  · refine hasGradientAt_softmaxLoss_euclidean X y W_O unpackHead (fun _ ↦ W₁) (fun _ ↦ W₂)
      pr (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) p _ (fun h r s ↦ (pr h r s).hasFDerivAt) (h0 W₁) (h0 W₂)
      fun ⟨h', r', s'⟩ ↦ ?_
    simp only [zero_apply, mul_zero, add_zero]; exact sum3_proj_single _ h' r' s'
  · refine hasGradientAt_softmaxLoss_euclidean X y W_O (fun _ ↦ W₁) unpackHead (fun _ ↦ W₂)
      (fun _ _ _ ↦ 0) pr (fun _ _ _ ↦ 0) p _ (h0 W₁) (fun h r s ↦ (pr h r s).hasFDerivAt) (h0 W₂)
      fun ⟨h', r', s'⟩ ↦ ?_
    simp only [zero_apply, mul_zero, zero_add, add_zero]; exact sum3_proj_single _ h' r' s'
  · refine hasGradientAt_softmaxLoss_euclidean X y W_O (fun _ ↦ W₁) (fun _ ↦ W₂) unpackHead
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) pr p _ (h0 W₁) (h0 W₂) (fun h r s ↦ (pr h r s).hasFDerivAt)
      fun ⟨h', r', s'⟩ ↦ ?_
    simp only [zero_apply, mul_zero, zero_add]; exact sum3_proj_single _ h' r' s'

/-- Exact gradient of `softmaxLoss` with respect to value weights `W^V`. -/
theorem hasGradientAt_softmaxLoss_V {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    HasGradientAt (fun p' ↦ softmaxLoss X y W_Q W_K (unpackHead p') W_O)
      (packHead (gradWVBlock (softmaxAttentionKernels X W_Q W_K) X y (unpackHead p) W_O)) p := by
  simpa using hasGradientAt_softmaxLoss_single X y W_O 2 W_Q W_K p

/-- Differentiability of `softmaxLoss` with respect to value weights `W^V`. -/
theorem differentiableAt_softmaxLoss_V {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    DifferentiableAt ℝ (fun p' ↦ softmaxLoss X y W_Q W_K (unpackHead p') W_O) p :=
  (hasGradientAt_softmaxLoss_V X y W_Q W_K W_O p).differentiableAt

/-- Exact `gradient` evaluation of `softmaxLoss` with respect to value weights `W^V`. -/
theorem gradient_softmaxLoss_V {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    gradient (fun p' ↦ softmaxLoss X y W_Q W_K (unpackHead p') W_O) p =
      packHead (gradWVBlock (softmaxAttentionKernels X W_Q W_K) X y (unpackHead p) W_O) :=
  (hasGradientAt_softmaxLoss_V X y W_Q W_K W_O p).gradient

/-- Exact gradient of `softmaxLoss` with respect to query weights `W^Q`. -/
theorem hasGradientAt_softmaxLoss_WQ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    HasGradientAt (fun p' ↦ softmaxLoss X y (unpackHead p') W_K W_V W_O)
      (packHead (softmaxGradWQ X y (unpackHead p) W_K W_V W_O)) p := by
  simpa using hasGradientAt_softmaxLoss_single X y W_O 0 W_K W_V p

/-- Differentiability of `softmaxLoss` with respect to query weights `W^Q`. -/
theorem differentiableAt_softmaxLoss_WQ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    DifferentiableAt ℝ (fun p' ↦ softmaxLoss X y (unpackHead p') W_K W_V W_O) p :=
  (hasGradientAt_softmaxLoss_WQ X y W_K W_V W_O p).differentiableAt

/-- Exact `gradient` evaluation of `softmaxLoss` with respect to query weights `W^Q`. -/
theorem gradient_softmaxLoss_WQ {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    gradient (fun p' ↦ softmaxLoss X y (unpackHead p') W_K W_V W_O) p =
      packHead (softmaxGradWQ X y (unpackHead p) W_K W_V W_O) :=
  (hasGradientAt_softmaxLoss_WQ X y W_K W_V W_O p).gradient

/-- Exact gradient of `softmaxLoss` with respect to key weights `W^K`. -/
theorem hasGradientAt_softmaxLoss_WK {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    HasGradientAt (fun p' ↦ softmaxLoss X y W_Q (unpackHead p') W_V W_O)
      (packHead (softmaxGradWK X y W_Q (unpackHead p) W_V W_O)) p := by
  simpa using hasGradientAt_softmaxLoss_single X y W_O 1 W_Q W_V p

/-- Differentiability of `softmaxLoss` with respect to key weights `W^K`. -/
theorem differentiableAt_softmaxLoss_WK {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    DifferentiableAt ℝ (fun p' ↦ softmaxLoss X y W_Q (unpackHead p') W_V W_O) p :=
  (hasGradientAt_softmaxLoss_WK X y W_Q W_V W_O p).differentiableAt

/-- Exact `gradient` evaluation of `softmaxLoss` with respect to key weights `W^K`. -/
theorem gradient_softmaxLoss_WK {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_Q W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (p : EuclideanSpace ℝ (Fin H × Fin D × Fin d)) :
    gradient (fun p' ↦ softmaxLoss X y W_Q (unpackHead p') W_V W_O) p =
      packHead (softmaxGradWK X y W_Q (unpackHead p) W_V W_O) :=
  (hasGradientAt_softmaxLoss_WK X y W_Q W_V W_O p).gradient

/-- Exact joint gradient of `softmaxLoss` with respect to `(W^Q, W^K, W^V)`. -/
theorem hasGradientAt_softmaxLoss_QKV {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (q : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    HasGradientAt (fun q' ↦ softmaxLoss X y (unpackQ q') (unpackK q') (unpackV q') W_O)
      (packParam (softmaxGradWQ X y (unpackQ q) (unpackK q) (unpackV q) W_O)
        (softmaxGradWK X y (unpackQ q) (unpackK q) (unpackV q) W_O)
        (gradWVBlock (softmaxAttentionKernels X (unpackQ q) (unpackK q)) X y (unpackV q) W_O))
      q := by
  classical
  let proj3 : Fin 3 × Fin H × Fin D × Fin d →
      EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d) →L[ℝ] ℝ :=
    fun idx ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 × Fin H × Fin D × Fin d ↦ ℝ) idx
  refine hasGradientAt_softmaxLoss_euclidean X y W_O unpackQ unpackK unpackV
    (fun h r s ↦ proj3 ((0 : Fin 3), h, r, s)) (fun h r s ↦ proj3 ((1 : Fin 3), h, r, s))
    (fun h r s ↦ proj3 ((2 : Fin 3), h, r, s)) q _
    (fun h r s ↦ (proj3 ((0 : Fin 3), h, r, s)).hasFDerivAt)
    (fun h r s ↦ (proj3 ((1 : Fin 3), h, r, s)).hasFDerivAt)
    (fun h r s ↦ (proj3 ((2 : Fin 3), h, r, s)).hasFDerivAt) fun ⟨slot, h', r', s'⟩ ↦ ?_
  have hprod : ∀ f : Fin H → Fin D → Fin d → ℝ, (∑ h, ∑ r, ∑ s, f h r s) =
      ∑ hrs : Fin H × Fin D × Fin d, f hrs.1 hrs.2.1 hrs.2.2 :=
    fun _ ↦ by simp only [Fintype.sum_prod_type]
  rw [hprod, packParam_def]
  fin_cases slot <;> simp [proj3]

/-- Joint differentiability of `softmaxLoss` with respect to `(W^Q, W^K, W^V)`. -/
theorem differentiableAt_softmaxLoss_QKV {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (q : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    DifferentiableAt ℝ (fun q' ↦ softmaxLoss X y (unpackQ q') (unpackK q') (unpackV q') W_O) q :=
  (hasGradientAt_softmaxLoss_QKV X y W_O q).differentiableAt

/-- Exact joint `gradient` evaluation of `softmaxLoss` with respect to `(W^Q, W^K, W^V)`. -/
theorem gradient_softmaxLoss_QKV {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (q : EuclideanSpace ℝ (Fin 3 × Fin H × Fin D × Fin d)) :
    gradient (fun q' ↦ softmaxLoss X y (unpackQ q') (unpackK q') (unpackV q') W_O) q =
      packParam (softmaxGradWQ X y (unpackQ q) (unpackK q) (unpackV q) W_O)
        (softmaxGradWK X y (unpackQ q) (unpackK q) (unpackV q) W_O)
        (gradWVBlock (softmaxAttentionKernels X (unpackQ q) (unpackK q)) X y (unpackV q) W_O) :=
  (hasGradientAt_softmaxLoss_QKV X y W_O q).gradient

/-- Frobenius upper bound on `gradWVBlock` in terms of `featureMatrix S X`, `opNorm W_O`, and the
stacked residual `mhBatch S X W_V W_O - stackY y`. -/
theorem frobNorm_gradWVBlock_le {N n H D d : ℕ}
    (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    headFrobNorm (gradWVBlock S X y W_V W_O) ≤
      frobNorm (featureMatrix S X) * opNorm W_O * frobNorm (mhBatch S X W_V W_O - stackY y) := by
  have hdiag : headFrobNorm (gradWVBlock S X y W_V W_O) ≤ frobNorm (gradWVDense S X y W_V W_O) := by
    rw [headFrobNorm_blockDiag]; refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
    rw [frobNorm_sq, frobNorm_sq]
    refine Finset.sum_le_sum fun ⟨h₁, r⟩ _ ↦ Finset.sum_le_sum fun ⟨h₂, s⟩ _ ↦ ?_
    by_cases hh : h₁ = h₂
    · subst hh; rw [blockDiag_apply_same, gradWVDense_diag_block_eq]
    · rw [blockDiag_apply_of_ne _ hh]; simp [sq_nonneg]
  refine hdiag.trans ?_; rw [gradWVDense_def]
  refine (frobNorm_mul3_op_le _ _ _).trans_eq ?_; rw [frobNorm_transpose, opNorm_transpose]; ring

/-- Frobenius upper bound on `gradWVBlock` under a per-kernel bound `frobNorm (S i h) ≤ n`. -/
theorem frobNorm_gradWVBlock_le_of_kernel_bound {N n H D d : ℕ}
    (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (hS : ∀ i h, frobNorm (S i h) ≤ n) :
    headFrobNorm (gradWVBlock S X y W_V W_O) ≤
      n * Real.sqrt H * frobNorm (stackX X) * opNorm W_O *
        frobNorm (mhBatch S X W_V W_O - stackY y) :=
  (frobNorm_gradWVBlock_le S X y W_V W_O).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (frobNorm_featureMatrix_le S X hS) (opNorm_nonneg _))
    (frobNorm_nonneg _)).trans_eq (by ring))

/-- Frobenius upper bound on the Softmax value gradient `gradWVBlock`. -/
theorem frobNorm_gradWVBlock_softmax_le {N n H D d : ℕ}
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    headFrobNorm (gradWVBlock (softmaxAttentionKernels X W_Q W_K) X y W_V W_O) ≤
      n * Real.sqrt H * frobNorm (stackX X) * opNorm W_O *
        frobNorm (softmaxMHBatch X W_Q W_K W_V W_O - stackY y) := by
  rw [softmaxMHBatch_def]; exact frobNorm_gradWVBlock_le_of_kernel_bound _ X y W_V W_O
    fun i h ↦ frobNorm_softmaxKernel_le_sqrt (X i) (W_Q h) (W_K h)

/-- Polyak–Łojasiewicz lower bound on `headFrobNorm (gradWVBlock S X y W_V W_O)` in terms of
`minHeadOutputNorm W_O` and `minRowSingularValue (featureMatrix S X)`. -/
theorem minRowSingularValue_mul_norm_le_gradWVBlock {N n H D d : ℕ}
    (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    minHeadOutputNorm W_O * minRowSingularValue (featureMatrix S X) *
        frobNorm (mhBatch S X W_V W_O - stackY y) ≤
      headFrobNorm (gradWVBlock S X y W_V W_O) := by
  let r : Matrix (Fin N × Fin n) (Fin 1) ℝ := mhBatch S X W_V W_O - stackY y
  refine (sq_le_sq₀ (nn3 (minHeadOutputNorm_nonneg W_O)
    (minRowSingularValue_nonneg _) (frobNorm_nonneg r)) (headFrobNorm_nonneg _)).mp ?_
  have hentry : ∀ (h : Fin H) (j : Fin D) (s : Fin d), gradWVBlock S X y W_V W_O h j s =
      ((featureMatrix S X)ᵀ * r) (h, j) 0 * headOutput W_O h s 0 := fun h j s ↦ by
    rw [gradWVBlock_def]; simp only [r, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, mhBatch_apply, stackY_apply, featureMatrix_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, Finset.sum_mul]
  have hhead : ∀ h : Fin H,
      minHeadOutputNorm W_O ^ 2 * (∑ j : Fin D, ((featureMatrix S X)ᵀ * r) (h, j) 0 ^ 2) ≤
        frobNorm (gradWVBlock S X y W_V W_O h) ^ 2 := fun h ↦ by
    rw [frobNorm_sq]
    have hfact : (∑ j : Fin D, ∑ s : Fin d, gradWVBlock S X y W_V W_O h j s ^ 2) =
        (∑ j : Fin D, ((featureMatrix S X)ᵀ * r) (h, j) 0 ^ 2) * opNorm (headOutput W_O h) ^ 2 := by
      rw [opNorm_col_eq_frobNorm, frobNorm_sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [hentry h j s, Fin.sum_univ_one]; ring
    rw [hfact, mul_comm]; exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (minHeadOutputNorm_nonneg W_O) (minHeadOutputNorm_le W_O h) 2)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum : minHeadOutputNorm W_O ^ 2 * frobNorm ((featureMatrix S X)ᵀ * r) ^ 2 ≤
      headFrobNorm (gradWVBlock S X y W_V W_O) ^ 2 := by
    rw [headFrobNorm_sq, frobNorm_sq, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ ↦ by simpa only [Fin.sum_univ_one] using hhead h
  have hsv : minRowSingularValue (featureMatrix S X) ^ 2 * frobNorm r ^ 2 ≤
      frobNorm ((featureMatrix S X)ᵀ * r) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀
      (mul_nonneg (minRowSingularValue_nonneg _) (frobNorm_nonneg r))
      (minRowSingularValue_mul_frobNorm_le_transpose_mul (featureMatrix S X) r) 2
  exact ((mul_le_mul_of_nonneg_left hsv (sq_nonneg _)).trans hsum).trans_eq' (by ring)

end ExactGradients

end Papers.arxiv_2411_07538
