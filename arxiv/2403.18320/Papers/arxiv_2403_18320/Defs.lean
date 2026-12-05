/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenting Luan, Defeng Sun, Haoning Wang,
   Liping Zhang, "Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor
   Tucker Decomposition", arXiv:2403.18320, https://arxiv.org/abs/2403.18320. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.StiefelTangentNormal
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.Rank

/-!
# Core Definitions and Multilinear Tensor Identities for TOPA (`arXiv:2403.18320`)

This module formalizes Section 2 and the Stage I / Stage II
objectives of Sections 3.1–3.2 from
Zhenting Luan, Defeng Sun, Haoning Wang, and Liping Zhang, *Efficient Online Prediction for
High-Dimensional Time Series via Joint Tensor Tucker Decomposition* (`arXiv:2403.18320`):

* Complex order-$M$ tensors `Tensor M I` and time series `TensorSeries L M I`.
* Complex Frobenius inner product `tensorInner`, squared Frobenius norm `tensorNormSq`,
  Frobenius norm `tensorNorm`, and tuple Frobenius norm `tupleNormSq`.
* Mode-$m$ product `modeProdCast` (wrapping `Matrix.modeProd`), all-mode Tucker contraction
  `tuckerContract` (wrapping `Matrix.multilinearContract`), mode-$m$ unfolding `Matrix.modeUnfold`,
  and Stiefel constraints `IsAllStiefelFactors`.
* Multilinear Frobenius identities: mode-unfolding commutation `modeUnfold_modeProdCast_self`,
  unfolding isometry `tensorInner_eq_frobenius_inner_modeUnfold`, Stiefel isometric invariance
  `tensorNormSq_tuckerContract_eq_of_mem_semiUnitarySet`, and leave-one-out Tucker factorization
  `tuckerContract_leaveOneOut`.
* Autoregressive core predictor `arPredict`, inverse-Tucker data predictor `predictTensor`,
  Stage I objective `stageOneObj` ($F_{T_0}$), Stage II objective `stageTwoObj` ($F_{T+1}$), and
  the noisy synthetic TTS model `syntheticNoisyTTS`.
-/

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix

public section

namespace Papers.arxiv_2403_18320

/-! ### 1. Complex Tensor Space, Frobenius Inner Product, and Tucker Operators -/

/-- Order-$M$ complex tensor $\mathcal{X} \in \mathbb{C}^{I_1 \times \cdots \times I_M}$. -/
abbrev Tensor (M : ℕ) (I : Fin M → ℕ) : Type :=
  ((m : Fin M) → Fin (I m)) → ℂ

/-- Discrete-time complex tensor time series
$\mathscr{X}_{[L]} = \{\mathcal{X}_1,\dots,\mathcal{X}_L\}$. -/
abbrev TensorSeries (L M : ℕ) (I : Fin M → ℕ) : Type :=
  Fin L → Tensor M I

/-- Complex Frobenius inner product $\langle \mathcal{A}, \mathcal{B} \rangle =
\sum_{i_1,\dots,i_M} \overline{\mathcal{A}_{i_1\cdots i_M}} \mathcal{B}_{i_1\cdots i_M}$. -/
@[expose] def tensorInner {M : ℕ} {I : Fin M → ℕ} (A B : Tensor M I) : ℂ :=
  ∑ idx : (m : Fin M) → Fin (I m), starRingEnd ℂ (A idx) * B idx

/-- Definitional expansion of `tensorInner`. -/
theorem tensorInner_def {M : ℕ} {I : Fin M → ℕ} (A B : Tensor M I) :
    tensorInner A B = ∑ idx : (m : Fin M) → Fin (I m), starRingEnd ℂ (A idx) * B idx := rfl

/-- Squared Frobenius norm
$\|\mathcal{A}\|_F^2 = \sum_{i_1,\dots,i_M} |\mathcal{A}_{i_1\cdots i_M}|^2$. -/
@[expose] def tensorNormSq {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) : ℝ :=
  ∑ idx : (m : Fin M) → Fin (I m), Complex.normSq (A idx)

/-- Definitional expansion of `tensorNormSq`. -/
theorem tensorNormSq_def {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) :
    tensorNormSq A = ∑ idx : (m : Fin M) → Fin (I m), Complex.normSq (A idx) := rfl

/-- Frobenius norm $\|\mathcal{A}\|_F = \sqrt{\|\mathcal{A}\|_F^2}$ (Section 2.1). -/
@[expose] noncomputable def tensorNorm {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) : ℝ :=
  Real.sqrt (tensorNormSq A)

/-- Definitional expansion of `tensorNorm`. -/
theorem tensorNorm_def {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) :
    tensorNorm A = Real.sqrt (tensorNormSq A) := rfl

@[simp]
theorem tensorNormSq_nonneg {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) :
    0 ≤ tensorNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

@[simp]
theorem tensorNorm_nonneg {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) :
    0 ≤ tensorNorm A :=
  Real.sqrt_nonneg _

@[simp]
theorem tensorNorm_sq {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) :
    tensorNorm A ^ 2 = tensorNormSq A :=
  Real.sq_sqrt (tensorNormSq_nonneg A)

@[simp]
theorem tensorNormSq_zero {M : ℕ} {I : Fin M → ℕ} :
    tensorNormSq (0 : Tensor M I) = 0 := by
  simp [tensorNormSq]

@[simp]
theorem tensorNorm_zero {M : ℕ} {I : Fin M → ℕ} :
    tensorNorm (0 : Tensor M I) = 0 := by
  simp [tensorNorm]

@[simp]
theorem tensorNormSq_eq_zero_iff {M : ℕ} {I : Fin M → ℕ} {A : Tensor M I} :
    tensorNormSq A = 0 ↔ A = 0 := by
  rw [tensorNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)]
  simp [funext_iff]

@[simp]
theorem tensorNorm_eq_zero_iff {M : ℕ} {I : Fin M → ℕ} {A : Tensor M I} :
    tensorNorm A = 0 ↔ A = 0 := by
  rw [tensorNorm_def, Real.sqrt_eq_zero (tensorNormSq_nonneg A), tensorNormSq_eq_zero_iff]

theorem tensorInner_self_eq_tensorNormSq {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) :
    tensorInner A A = (tensorNormSq A : ℂ) := by
  rw [tensorInner_def, tensorNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [mul_comm, Complex.mul_conj]

theorem re_tensorInner_self_eq_tensorNormSq {M : ℕ} {I : Fin M → ℕ} (A : Tensor M I) :
    RCLike.re (tensorInner A A) = tensorNormSq A := by
  rw [tensorInner_self_eq_tensorNormSq]
  exact Complex.ofReal_re (tensorNormSq A)

theorem tensorInner_conj_symm {M : ℕ} {I : Fin M → ℕ} (A B : Tensor M I) :
    starRingEnd ℂ (tensorInner B A) = tensorInner A B := by
  simp only [tensorInner_def, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

theorem tensorInner_add_left {M : ℕ} {I : Fin M → ℕ} (A B C : Tensor M I) :
    tensorInner (A + B) C = tensorInner A C + tensorInner B C := by
  simp [tensorInner_def, add_mul, Finset.sum_add_distrib]

theorem tensorInner_add_right {M : ℕ} {I : Fin M → ℕ} (A B C : Tensor M I) :
    tensorInner A (B + C) = tensorInner A B + tensorInner A C := by
  simp [tensorInner_def, mul_add, Finset.sum_add_distrib]

theorem tensorInner_smul_left {M : ℕ} {I : Fin M → ℕ} (c : ℂ) (A B : Tensor M I) :
    tensorInner (c • A) B = starRingEnd ℂ c * tensorInner A B := by
  simp [tensorInner_def, Finset.mul_sum, mul_assoc]

theorem tensorInner_smul_right {M : ℕ} {I : Fin M → ℕ} (c : ℂ) (A B : Tensor M I) :
    tensorInner A (c • B) = c * tensorInner A B := by
  simp only [tensorInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ by ring

theorem tensorNormSq_sub {M : ℕ} {I : Fin M → ℕ} (A B : Tensor M I) :
    tensorNormSq (A - B) = tensorNormSq A - 2 * RCLike.re (tensorInner A B) + tensorNormSq B := by
  rw [← re_tensorInner_self_eq_tensorNormSq (A - B), ← re_tensorInner_self_eq_tensorNormSq A,
    ← re_tensorInner_self_eq_tensorNormSq B]
  have hexp : tensorInner (A - B) (A - B) =
      tensorInner A A - tensorInner A B - tensorInner B A + tensorInner B B := by
    simp only [sub_eq_add_neg, tensorInner_add_left, tensorInner_add_right]
    simp only [tensorInner_def, Pi.neg_apply, map_neg, neg_mul, mul_neg, Finset.sum_neg_distrib]
    ring
  have hconj : RCLike.re (tensorInner B A) = RCLike.re (tensorInner A B) := by
    have hre := Complex.conj_re (tensorInner B A)
    rw [tensorInner_conj_symm] at hre
    exact hre.symm
  rw [hexp, map_add, map_sub, map_sub, hconj]
  ring

theorem tensorNormSq_add_le_two_mul {M : ℕ} {I : Fin M → ℕ} (A B : Tensor M I) :
    tensorNormSq (A + B) ≤ 2 * tensorNormSq A + 2 * tensorNormSq B := by
  rw [tensorNormSq_def, tensorNormSq_def, tensorNormSq_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  have h1 : ‖A idx + B idx‖ ^ 2 ≤ (‖A idx‖ + ‖B idx‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : (‖A idx‖ + ‖B idx‖) ^ 2 ≤ 2 * ‖A idx‖ ^ 2 + 2 * ‖B idx‖ ^ 2 := by
    nlinarith [sq_nonneg (‖A idx‖ - ‖B idx‖)]
  simpa only [Pi.add_apply, Complex.normSq_eq_norm_sq] using h1.trans h2

/-- Squared Frobenius norm of a finite indexed tuple of tensors
$\|\mathcal{X}\|_F^2 = \sum_{i} \|\mathcal{X}_i\|_F^2$ (Section 2.1). -/
@[expose] def tupleNormSq {ι : Type*} [Fintype ι] {M : ℕ} {I : Fin M → ℕ}
    (X : ι → Tensor M I) : ℝ :=
  ∑ i : ι, tensorNormSq (X i)

/-- Tuple Frobenius norm
$\|\mathcal{X}\|_F = \sqrt{\sum_{i} \|\mathcal{X}_i\|_F^2}$ (Section 2.1). -/
@[expose] noncomputable def tupleNorm {ι : Type*} [Fintype ι] {M : ℕ} {I : Fin M → ℕ}
    (X : ι → Tensor M I) : ℝ :=
  Real.sqrt (tupleNormSq X)

/-! ### 2. Mode Products, Mode Unfolding, and Isometric Tucker Identities -/

/-- All-mode Tucker contraction $\mathcal{G} \prod_{m=1}^M \times_m U_m$ (eq. `(2)`). -/
@[expose] def tuckerContract {M : ℕ} {I R : Fin M → ℕ}
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (G : Tensor M R) : Tensor M I :=
  Matrix.multilinearContract U G

/-- Definitional expansion of `tuckerContract`. -/
theorem tuckerContract_def {M : ℕ} {I R : Fin M → ℕ}
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (G : Tensor M R) :
    tuckerContract U G = Matrix.multilinearContract U G := rfl

@[simp]
theorem tuckerContract_apply {M : ℕ} {I R : Fin M → ℕ}
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) (G : Tensor M R)
    (idx : (m : Fin M) → Fin (I m)) :
    tuckerContract U G idx =
      ∑ r : (m : Fin M) → Fin (R m), (∏ m : Fin M, U m (idx m) (r m)) * G r := by
  simp [tuckerContract_def]

/-- Dimension-cast single-mode product $\mathcal{H} \times_m A \in \mathbb{C}^{n_2}$ transporting
mode $m$ from $n_1(m)$ to $n_2(m)$ while matching $n_1(j) = n_2(j)$ for $j \ne m$. -/
@[expose] def modeProdCast {M : ℕ} {n₁ n₂ : Fin M → ℕ} (m : Fin M) (hn : ∀ j ≠ m, n₁ j = n₂ j)
    (A : Matrix (Fin (n₂ m)) (Fin (n₁ m)) ℂ) (H : Tensor M n₁) : Tensor M n₂ :=
  fun idx ↦ ∑ s : Fin (n₁ m), A (idx m) s *
    H fun j ↦ if h : j = m then h ▸ s else Fin.cast (hn j h).symm (idx j)

@[simp]
theorem modeProdCast_apply {M : ℕ} {n₁ n₂ : Fin M → ℕ} (m : Fin M) (hn : ∀ j ≠ m, n₁ j = n₂ j)
    (A : Matrix (Fin (n₂ m)) (Fin (n₁ m)) ℂ) (H : Tensor M n₁)
    (idx : (j : Fin M) → Fin (n₂ j)) :
    modeProdCast m hn A H idx =
      ∑ s : Fin (n₁ m), A (idx m) s *
        H fun j ↦ if h : j = m then h ▸ s else Fin.cast (hn j h).symm (idx j) := rfl

/-- Stiefel constraint $U_m \in \mathbb{U}^{I_m \times R_m}$ for all modes $m \in [M]$. -/
def IsAllStiefelFactors {M : ℕ} {I R : Fin M → ℕ}
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) : Prop :=
  ∀ m : Fin M, U m ∈ semiUnitarySet (Fin (I m)) (Fin (R m))

/-- Mode-$m$ unfolding of `modeProdCast m hn A H`:
$(\mathcal{H} \times_m A)_{(m)} = A \cdot \mathcal{H}_{(m)}$ (up to mode-$j$ dimension casts). -/
theorem modeUnfold_modeProdCast_self {M : ℕ} {n₁ n₂ : Fin M → ℕ} (m : Fin M)
    (hn : ∀ j ≠ m, n₁ j = n₂ j) (A : Matrix (Fin (n₂ m)) (Fin (n₁ m)) ℂ) (H : Tensor M n₁) :
    modeUnfold m (modeProdCast m hn A H) =
      (A * modeUnfold m H).submatrix id fun rest j ↦ Fin.cast (hn j.1 j.2).symm (rest j) := by
  ext j rest
  simp only [modeUnfold_apply, modeProdCast_apply, Matrix.submatrix_apply, id_eq,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (A j s * ·) (congrArg H (funext fun d ↦ ?_))
  by_cases hdm : d = m
  · subst hdm; simp
  · simp [hdm]

private def modeUnfoldEquiv {M : ℕ} (I : Fin M → ℕ) (m : Fin M) :
    (Fin (I m) × ((j : {j : Fin M // j ≠ m}) → Fin (I j))) ≃ ((j : Fin M) → Fin (I j)) where
  toFun p j := if h : j = m then h ▸ p.1 else p.2 ⟨j, h⟩
  invFun idx := (idx m, fun j ↦ idx j.1)
  left_inv p := by
    rcases p with ⟨i, rest⟩
    ext x
    · simp
    · simp [x.2]
  right_inv idx := by
    ext j
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm]

/-- Complex Frobenius inner product of tensors equals Frobenius inner product of mode-$m$
unfoldings: $\langle \mathcal{A}, \mathcal{B} \rangle =
\langle \mathcal{A}_{(m)}, \mathcal{B}_{(m)} \rangle$. -/
theorem tensorInner_eq_frobenius_inner_modeUnfold {M : ℕ} {I : Fin M → ℕ} (m : Fin M)
    (A B : Tensor M I) :
    tensorInner A B = @inner ℂ _ _ (modeUnfold m A) (modeUnfold m B) := by
  rw [frobenius_inner_eq_sum_conj_mul, tensorInner_def]
  have hprod : (∑ p : Fin (I m) × ((j : {j : Fin M // j ≠ m}) → Fin (I j)),
      starRingEnd ℂ (A (modeUnfoldEquiv I m p)) * B (modeUnfoldEquiv I m p)) =
      ∑ idx : (m : Fin M) → Fin (I m), starRingEnd ℂ (A idx) * B idx :=
    Equiv.sum_comp (modeUnfoldEquiv I m) fun idx ↦ starRingEnd ℂ (A idx) * B idx
  rw [← hprod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun rest _ ↦ ?_
  simp [modeUnfoldEquiv, modeUnfold_apply]

/-- Squared Frobenius norm of a tensor equals squared Frobenius norm of its mode-$m$ unfolding. -/
theorem tensorNormSq_eq_frobenius_norm_sq_modeUnfold {M : ℕ} {I : Fin M → ℕ} (m : Fin M)
    (A : Tensor M I) :
    tensorNormSq A = ‖modeUnfold m A‖ ^ 2 := by
  have h1 : RCLike.re (tensorInner A A) = tensorNormSq A := re_tensorInner_self_eq_tensorNormSq A
  rw [tensorInner_eq_frobenius_inner_modeUnfold m A A, frobenius_inner_eq_sum_conj_mul,
    map_sum] at h1
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  change (starRingEnd ℂ (modeUnfold m A i rest) * modeUnfold m A i rest).re = _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- Adjointness of single-mode product:
$\langle \mathcal{G} \times_m A, \mathcal{H} \rangle =
\langle \mathcal{G}, \mathcal{H} \times_m A^H \rangle$. -/
theorem tensorInner_modeProdCast_left {M : ℕ} {n₁ n₂ : Fin M → ℕ} (m : Fin M)
    (hn : ∀ j ≠ m, n₁ j = n₂ j) (A : Matrix (Fin (n₂ m)) (Fin (n₁ m)) ℂ)
    (G : Tensor M n₁) (H : Tensor M n₂) :
    tensorInner (modeProdCast m hn A G) H =
      tensorInner G (modeProdCast m (fun j hj ↦ (hn j hj).symm) Aᴴ H) := by
  have hleft : modeUnfold m (modeProdCast m hn A G) =
      (A * modeUnfold m G).submatrix id fun rest j ↦ Fin.cast (hn j.1 j.2).symm (rest j) :=
    modeUnfold_modeProdCast_self m hn A G
  have hright : modeUnfold m (modeProdCast m (fun j hj ↦ (hn j hj).symm) Aᴴ H) =
      (Aᴴ * modeUnfold m H).submatrix id fun rest j ↦ Fin.cast (hn j.1 j.2) (rest j) :=
    modeUnfold_modeProdCast_self m (fun j hj ↦ (hn j hj).symm) Aᴴ H
  rw [tensorInner_eq_frobenius_inner_modeUnfold m, tensorInner_eq_frobenius_inner_modeUnfold m,
    hleft, hright, frobenius_inner_eq_sum_conj_mul, frobenius_inner_eq_sum_conj_mul]
  simp only [Matrix.submatrix_apply, id_eq]
  let e : ((j : {j : Fin M // j ≠ m}) → Fin (n₂ j)) ≃ ((j : {j : Fin M // j ≠ m}) → Fin (n₁ j)) :=
    Equiv.piCongrRight fun j ↦ finCongr (hn j.1 j.2).symm
  have he : ∀ x : (j : {j : Fin M // j ≠ m}) → Fin (n₂ j),
      (fun j ↦ Fin.cast (hn j.1 j.2).symm (x j)) = e x := fun x ↦ by
    ext j; simp [e, finCongr]
  simp_rw [he]
  rw [Finset.sum_comm]
  have hrew : ∑ x : (j : {j : Fin M // j ≠ m}) → Fin (n₂ j), ∑ i : Fin (n₂ m),
      starRingEnd ℂ ((A * modeUnfold m G) i (e x)) * modeUnfold m H i x =
      ∑ y : (j : {j : Fin M // j ≠ m}) → Fin (n₁ j), ∑ i : Fin (n₂ m),
      starRingEnd ℂ ((A * modeUnfold m G) i y) * modeUnfold m H i (e.symm y) :=
    Equiv.sum_comp e fun y ↦ ∑ i : Fin (n₂ m),
      starRingEnd ℂ ((A * modeUnfold m G) i y) * modeUnfold m H i (e.symm y)
  rw [hrew]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have hsc₁ : ∀ f : ((j : {j : Fin M // j ≠ m}) → Fin (n₁ j)) → Fin (n₁ m) → ℂ,
      ∑ y, ∑ s, f y s = ∑ s, ∑ y, f y s := fun _ ↦ Finset.sum_comm
  have hsc₂ : ∀ f : ((j : {j : Fin M // j ≠ m}) → Fin (n₁ j)) → Fin (n₂ m) → Fin (n₁ m) → ℂ,
      ∑ y, ∑ i, ∑ s, f y i s = ∑ y, ∑ s, ∑ i, f y i s :=
    fun f ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
  refine (hsc₂ _).trans ((hsc₁ _).trans
    (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_))
  have hesymm : (fun j : {j : Fin M // j ≠ m} ↦ Fin.cast (hn j.1 j.2) (y j)) = e.symm y := by
    ext j; simp [e, finCongr]
  rw [hesymm]
  change (starRingEnd ℂ) (A i s) * (starRingEnd ℂ) (modeUnfold m G s y) *
    modeUnfold m H i (e.symm y) =
    (starRingEnd ℂ) (modeUnfold m G s y) *
      ((starRingEnd ℂ) (A i s) * modeUnfold m H i (e.symm y))
  ring

/-- Conjugate-transpose projection $U^H$ ($U \in \mathrm{St}(I_m, R_m; \mathbb{C})$) does not
increase Frobenius norm: $\|\mathcal{H} \times_m U^H\|_F^2 \le \|\mathcal{H}\|_F^2$. -/
theorem tensorNormSq_modeProdCast_conjTranspose_le {M : ℕ} {I R : Fin M → ℕ} (m : Fin M)
    {U : Matrix (Fin (I m)) (Fin (R m)) ℂ} (hU : U ∈ semiUnitarySet (Fin (I m)) (Fin (R m)))
    (H : Tensor M I) :
    tensorNormSq (modeProdCast (n₁ := I) (n₂ := Function.update I m (R m)) m
      (fun _ hj ↦ (Function.update_of_ne hj (R m) I).symm)
      (Uᴴ.submatrix (Fin.cast (Function.update_self m (R m) I)) id) H) ≤
      tensorNormSq H := by
  rw [tensorNormSq_eq_frobenius_norm_sq_modeUnfold m,
    tensorNormSq_eq_frobenius_norm_sq_modeUnfold m, modeUnfold_modeProdCast_self]
  let U' : Matrix (Fin (Function.update I m (R m) m)) (Fin (I m)) ℂ :=
    Uᴴ.submatrix (Fin.cast (Function.update_self m (R m) I)) id
  let e : (∀ a : {x : Fin M // x ≠ m}, Fin (Function.update I m (R m) a)) ≃
      (∀ a : {x : Fin M // x ≠ m}, Fin (I a)) :=
    Equiv.piCongrRight fun a ↦ finCongr (Function.update_of_ne a.2 (R m) I)
  have heq : (U' * modeUnfold m H).submatrix id
      (fun rest a ↦ Fin.cast (Function.update_of_ne a.2 (R m) I) (rest a)) =
      (U' * modeUnfold m H).submatrix id e := by
    ext i rest; congr 1
  have hsub : ‖(U' * modeUnfold m H).submatrix id e‖ = ‖U' * modeUnfold m H‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Matrix.submatrix_apply, id_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Equiv.sum_comp e fun rest ↦ Complex.normSq ((U' * modeUnfold m H) i rest)
  have hrow : ‖U' * modeUnfold m H‖ = ‖Uᴴ * modeUnfold m H‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    let e₀ : Fin (Function.update I m (R m) m) ≃ Fin (R m) :=
      finCongr (Function.update_self m (R m) I)
    refine Equiv.sum_comp e₀ fun r ↦ ∑ rest, Complex.normSq ((Uᴴ * modeUnfold m H) r rest)
  rw [show (U' * modeUnfold m H).submatrix id
    (fun rest a ↦ Fin.cast (Function.update_of_ne a.2 (R m) I) (rest a)) =
    (U' * modeUnfold m H).submatrix id e from heq, hsub, hrow]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (Matrix.norm_conjTranspose_mul_le hU _)

/-- Adjointness of all-mode Tucker contraction:
$\langle \mathcal{G} \prod_{m=1}^M \times_m U_m, \mathcal{H} \rangle =
\langle \mathcal{G}, \mathcal{H} \prod_{m=1}^M \times_m U_m^H \rangle$. -/
theorem tensorInner_tuckerContract_left {M : ℕ} {I R : Fin M → ℕ}
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (A : Tensor M R) (B : Tensor M I) :
    tensorInner (tuckerContract U A) B =
      tensorInner A (tuckerContract (fun m ↦ (U m)ᴴ) B) := by
  simp only [tensorInner_def, tuckerContract_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, map_prod]
  change (∏ x, starRingEnd ℂ (U x (idx x) (r x))) * starRingEnd ℂ (A r) * B idx =
    starRingEnd ℂ (A r) * ((∏ x, starRingEnd ℂ (U x (idx x) (r x))) * B idx)
  ring

/-- Full Tucker contraction with Stiefel factor matrices $U_m \in \mathrm{St}(I_m, R_m; \mathbb{C})$
preserves the Frobenius norm: $\|\mathcal{G} \prod_{m=1}^M \times_m U_m\|_F = \|\mathcal{G}\|_F$
(used in Section 5.1, eq. `(42)`). -/
theorem tensorNormSq_tuckerContract_eq_of_mem_semiUnitarySet {M : ℕ} {I R : Fin M → ℕ}
    {U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ} (hU : IsAllStiefelFactors U)
    (G : Tensor M R) :
    tensorNormSq (tuckerContract U G) = tensorNormSq G := by
  rw [← re_tensorInner_self_eq_tensorNormSq, ← re_tensorInner_self_eq_tensorNormSq,
    tensorInner_tuckerContract_left]
  have hcomp : tuckerContract (fun m ↦ (U m)ᴴ) (tuckerContract U G) = G := by
    simp only [tuckerContract_def, Matrix.multilinearContract_multilinearContract,
      show (fun m ↦ (U m)ᴴ * U m) = fun _ ↦ 1 from
        funext fun m ↦ mem_semiUnitarySet_iff.mp (hU m),
      Matrix.multilinearContract_one]
  rw [hcomp]

/-- Leave-one-out factor family for eqs. `(11)` and `(17)`: identity on mode $m$ and $U_j^H$ on
all other modes $j \ne m$. -/
@[expose] def leaveOneOutConjFactors {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M)
    (j : Fin M) : Matrix (Fin (Function.update R m (I m) j)) (Fin (I j)) ℂ :=
  if h : j = m then
    Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 0
  else
    (U j)ᴴ.submatrix (Fin.cast (Function.update_of_ne h (I m) R)) id

/-- Leave-one-out Tucker factorization (eq. `(11)`):
$\mathcal{X} \prod_{j=1}^M \times_j U_j^H =
(\mathcal{X} \prod_{j \ne m} \times_j U_j^H) \times_m U_m^H$. -/
theorem tuckerContract_leaveOneOut {M : ℕ} {I R : Fin M → ℕ}
    (U : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ) (m : Fin M) (X : Tensor M I) :
    tuckerContract (fun j ↦ (U j)ᴴ) X =
      modeProdCast (n₁ := Function.update R m (I m)) (n₂ := R) m
        (fun _ hj ↦ Function.update_of_ne hj (I m) R)
        ((U m)ᴴ.submatrix id (Fin.cast (Function.update_self m (I m) R)))
        (tuckerContract (I := Function.update R m (I m)) (leaveOneOutConjFactors U m) X) := by
  ext r
  simp only [tuckerContract_apply, modeProdCast_apply, Matrix.submatrix_apply, id_eq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  let s₀ : Fin (Function.update R m (I m) m) :=
    Fin.cast (Function.update_self m (I m) R).symm (idx m)
  refine Eq.trans ?_ (Finset.sum_eq_single s₀
    (fun s _ hs ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))).symm
  swap
  · have hne : s.1 ≠ (idx m).1 := fun h ↦ hs (Fin.ext h)
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ m) ?_) _)
    simp [leaveOneOutConjFactors, Matrix.of_apply, hne]
  have hs₀val : Fin.cast (Function.update_self m (I m) R) s₀ = idx m := by simp [s₀]
  rw [hs₀val, ← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (U j)ᴴ (r j) (idx j)) (Finset.mem_univ m)]
  conv_rhs =>
    congr
    · skip
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  have hm1 : leaveOneOutConjFactors U m m
      (if h : m = m then h ▸ s₀ else Fin.cast (Function.update_of_ne h (I m) R).symm (r m))
      (idx m) = 1 := by
    simp [leaveOneOutConjFactors, s₀]
  rw [hm1, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjm : j ≠ m := Finset.ne_of_mem_erase hj
  simp [leaveOneOutConjFactors, hjm]

/-! ### 3. Autoregressive Core Predictor, Stage I & II Objectives, and Synthetic TTS -/

/-- Order-$p$ autoregressive core tensor predictor
$f_{\bm{\alpha}}(\mathcal{G}_{[t-1]}) = \sum_{i=1}^p \alpha_i \mathcal{G}_{t-i}$
(eqs. `(3)–(4)`, `(7)–(8)`). Here `t` is the 0-based index of the target step ($t \ge p$). -/
@[expose] def arPredict {p M : ℕ} {R : Fin M → ℕ} (alpha : Fin p → ℂ)
    (G_hist : ℕ → Tensor M R) (t : ℕ) : Tensor M R :=
  ∑ i : Fin p, alpha i • G_hist (t - (i.1 + 1))

/-- Definitional expansion of `arPredict`. -/
theorem arPredict_def {p M : ℕ} {R : Fin M → ℕ} (alpha : Fin p → ℂ)
    (G_hist : ℕ → Tensor M R) (t : ℕ) :
    arPredict alpha G_hist t = ∑ i : Fin p, alpha i • G_hist (t - (i.1 + 1)) := rfl

/-- Inverse-Tucker tensor prediction $\hat{\mathcal{X}}_{T+1} =
\hat{\mathcal{G}}_{T+1} \prod_{m=1}^M \times_m U_m$ (eqs. `(5)`, `(8)`, `(22)`). -/
@[expose] def predictTensor {p M : ℕ} {I R : Fin M → ℕ}
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_hist : ℕ → Tensor M R) (T : ℕ) : Tensor M I :=
  tuckerContract U (arPredict alpha G_hist T)

/-- Definitional expansion of `predictTensor`. -/
theorem predictTensor_def {p M : ℕ} {I R : Fin M → ℕ}
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_hist : ℕ → Tensor M R) (T : ℕ) :
    predictTensor alpha U G_hist T = tuckerContract U (arPredict alpha G_hist T) := rfl

/-- Auxiliary sequence extension of a `TensorSeries L M R` by `0` outside `Fin L`. -/
@[expose] def extendSeries {L M : ℕ} {R : Fin M → ℕ} (G : TensorSeries L M R) (s : ℕ) :
    Tensor M R :=
  if hs : s < L then G ⟨s, hs⟩ else 0

@[simp]
theorem extendSeries_of_lt {L M : ℕ} {R : Fin M → ℕ} (G : TensorSeries L M R) {s : ℕ}
    (hs : s < L) : extendSeries G s = G ⟨s, hs⟩ := by
  simp [extendSeries, hs]

/-- Stage I regularized joint Tucker-AR objective
$F_{T_0}(\mathscr{G}_{[T_0]}, \bm{\alpha}, \mathscr{U})$ (eq. `(9)`):
$$F_{T_0} = \sum_{t=p}^{T_0-1} \|\mathcal{G}_t - f_{\bm{\alpha}}(\mathcal{G}_{[t-1]})\|_F^2 +
\varphi \sum_{t=0}^{T_0-1} \|\mathcal{G}_t - \mathcal{X}_t \prod_{m=1}^M \times_m U_m^H\|_F^2.$$ -/
@[expose] def stageOneObj {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) : ℝ :=
  (Finset.sum (Finset.Ico p T₀).attach fun t ↦
    tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
      arPredict alpha (extendSeries G) t.1)) +
  phi * ∑ t : Fin T₀,
    tensorNormSq (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t))

/-- Definitional expansion of `stageOneObj`. -/
theorem stageOneObj_def {T₀ p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    stageOneObj phi X G alpha U =
      (Finset.sum (Finset.Ico p T₀).attach fun t ↦
        tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
          arPredict alpha (extendSeries G) t.1)) +
      phi * ∑ t : Fin T₀,
        tensorNormSq (G t - tuckerContract (fun m ↦ (U m)ᴴ) (X t)) := rfl

theorem stageOneObj_nonneg {T₀ p M : ℕ} {I R : Fin M → ℕ} {phi : ℝ} (hphi : 0 ≤ phi)
    (X : TensorSeries T₀ M I) (G : TensorSeries T₀ M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    0 ≤ stageOneObj phi X G alpha U := by
  unfold stageOneObj
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _) ?_
  exact mul_nonneg hphi (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _)

/-- Stage II online regularized objective $F_{T+1}(\mathscr{G}_{[T+1]}, \bm{\alpha}, \mathscr{U})$
(eq. `(21)`), coinciding with `stageOneObj` at horizon $T+1$. -/
@[expose] def stageTwoObj {T p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries (T + 1) M I) (G : TensorSeries (T + 1) M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) : ℝ :=
  stageOneObj phi X G alpha U

/-- Definitional expansion of `stageTwoObj`. -/
theorem stageTwoObj_def {T p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    (X : TensorSeries (T + 1) M I) (G : TensorSeries (T + 1) M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    stageTwoObj phi X G alpha U = stageOneObj phi X G alpha U := rfl

/-- Synthetic noisy low-rank TTS model (Section 5.1, eq. `(42)`):
$\mathcal{X}_t = \mathcal{G}_t \prod_{m=1}^M \times_m U_m + \rho \|\mathcal{G}_t\|_F \mathcal{E}_t$.
-/
@[expose] noncomputable def syntheticNoisyTTS {M : ℕ} {I R : Fin M → ℕ}
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G : Tensor M R) (rho : ℝ) (E : Tensor M I) : Tensor M I :=
  tuckerContract U G + (rho * tensorNorm G : ℂ) • E

/-- Definitional expansion of `syntheticNoisyTTS`. -/
theorem syntheticNoisyTTS_def {M : ℕ} {I R : Fin M → ℕ}
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G : Tensor M R) (rho : ℝ) (E : Tensor M I) :
    syntheticNoisyTTS U G rho E = tuckerContract U G + (rho * tensorNorm G : ℂ) • E := rfl

/-- Signal-norm invariance in the synthetic TTS model (Section 5.1, line 665):
when $U_m \in \mathbb{U}^{I_m \times R_m}$ for all $m \in [M]$, the noiseless component satisfies
$\|\mathcal{G}_t \prod_{m=1}^M \times_m U_m\|_F = \|\mathcal{G}_t\|_F$. -/
theorem syntheticNoisyTTS_signal_norm_eq {M : ℕ} {I R : Fin M → ℕ}
    {U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ} (hU : IsAllStiefelFactors U)
    (G : Tensor M R) :
    tensorNorm (tuckerContract U G) = tensorNorm G := by
  rw [tensorNorm_def, tensorNorm_def, tensorNormSq_tuckerContract_eq_of_mem_semiUnitarySet hU G]

end Papers.arxiv_2403_18320
