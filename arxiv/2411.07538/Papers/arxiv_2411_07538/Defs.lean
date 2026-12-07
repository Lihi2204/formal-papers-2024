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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2411_07538.MatrixNorms

/-!
# Attention Kernels, Multi-Head Transformer Models, and Empirical Objectives

This module defines the Softmax and Gaussian attention kernels, multi-head Transformer outputs,
batched feature and value matrices, and empirical `ℓ²` objectives studied in Song et al.
(`arXiv:2411.07538v1`), building on `Papers.arxiv_2411_07538.MatrixNorms`.

## Main declarations

- Attention kernels: `softmaxMatrix`, `softmaxScore`, `softmaxKernel`, `gaussianScore`,
  `gaussianKernel`, `softmaxAttentionKernels`, `gaussianAttentionKernels`.
- Multi-head models and batch matrices: `attentionHead`, `mhSample`, `featureMatrix`, `stackX`,
  `stackY`, `mhBatch`, `softmaxMH`, `softmaxMHBatch`, `gaussianMH`, `gaussianMHBatch`,
  `valueBlockMatrix`, `valueStackMatrix`.
- Empirical objectives: `softmaxLoss`, `gaussianLoss`.

## Source correspondence

- Section 3 (Eqs. (1)–(4), Eqs. (7)–(8)): `attentionHead`, `mhSample`, `softmaxScore`,
  `softmaxKernel`, `featureMatrix`, `mhBatch`, `softmaxLoss`.
- Section 4.2 (Eq. (13), Theorem 3): `gaussianScore`, `gaussianKernel`, `gaussianLoss`.
- Appendix 1.1: `valueBlockMatrix`, `valueStackMatrix`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2411_07538

/-! ### Attention Kernels, Multi-Head Transformer Models, and Empirical Objectives -/

section Models

/-- Row-wise Softmax activation `Softmax(Z)` on an `m × n` real matrix `Z`. -/
@[expose] def softmaxMatrix {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k j ↦ Finset.univ.softmax (Z k) j

/-- Definitional expansion of `softmaxMatrix`. -/
theorem softmaxMatrix_def {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) :
    softmaxMatrix Z = Matrix.of fun k j ↦ Finset.univ.softmax (Z k) j := by
  rfl

@[simp]
theorem softmaxMatrix_apply {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) (j : Fin n) :
    softmaxMatrix Z k j = Real.exp (Z k j) / ∑ p : Fin n, Real.exp (Z k p) := by
  rfl

/-- Entrywise non-negativity of `softmaxMatrix`. -/
theorem softmaxMatrix_nonneg {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) (j : Fin n) :
    0 ≤ softmaxMatrix Z k j :=
  Finset.softmax_nonneg Finset.univ (Z k) j

/-- Strict entrywise positivity of `softmaxMatrix` when the column dimension `n` is positive. -/
theorem softmaxMatrix_pos {m n : ℕ} (hn : 0 < n) (Z : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin m) (j : Fin n) : 0 < softmaxMatrix Z k j := by
  have : NeZero n := ⟨hn.ne'⟩
  exact Finset.softmax_pos Finset.univ_nonempty (Z k) j

/-- Entrywise upper bound `softmaxMatrix Z k j ≤ 1`. -/
theorem softmaxMatrix_le_one {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) (j : Fin n) :
    softmaxMatrix Z k j ≤ 1 :=
  Finset.softmax_le_one (Z k) (Finset.mem_univ j)

/-- Each row of `softmaxMatrix Z` sums to `1` when `0 < n`. -/
theorem sum_softmaxMatrix_row {m n : ℕ} (hn : 0 < n) (Z : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    ∑ j : Fin n, softmaxMatrix Z k j = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  exact Finset.sum_softmax Finset.univ_nonempty (Z k)

/-- Frobenius norm bound `‖softmaxMatrix Z‖_F ≤ √(m * n)`. -/
theorem frobNorm_softmaxMatrix_le_sqrt {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm (softmaxMatrix Z) ≤ Real.sqrt (m * n) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [frobNorm_sq, Real.sq_sqrt (by positivity)]
  calc ∑ k : Fin m, ∑ j : Fin n, softmaxMatrix Z k j ^ 2
      ≤ ∑ _k : Fin m, ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have h0 := softmaxMatrix_nonneg Z k j
        have h1 := softmaxMatrix_le_one Z k j
        nlinarith
    _ = (m : ℝ) * (n : ℝ) := by simp

/-- Softmax pre-attention score matrix `C_{ih} = (1 / √d) X_i W_h^Q (X_i W_h^K)ᵀ`. -/
def softmaxScore {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt d) • ((X_i * W_Q) * (X_i * W_K)ᵀ)

/-- Definitional expansion of `softmaxScore`. -/
theorem softmaxScore_def {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) :
    softmaxScore X_i W_Q W_K = (1 / Real.sqrt d) • ((X_i * W_Q) * (X_i * W_K)ᵀ) := by
  rfl

@[simp]
theorem softmaxScore_apply {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    softmaxScore X_i W_Q W_K k j =
      (1 / Real.sqrt d) * ((X_i * W_Q) * (X_i * W_K)ᵀ) k j := by
  rfl

/-- Softmax attention kernel `S_{ih} = Softmax((1 / √d) X_i W_h^Q (X_i W_h^K)ᵀ)`. -/
@[expose] def softmaxKernel {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  softmaxMatrix (softmaxScore X_i W_Q W_K)

/-- Definitional expansion of `softmaxKernel`. -/
theorem softmaxKernel_def {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) :
    softmaxKernel X_i W_Q W_K = softmaxMatrix (softmaxScore X_i W_Q W_K) := by
  rfl

@[simp]
theorem softmaxKernel_apply {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    softmaxKernel X_i W_Q W_K k j = softmaxMatrix (softmaxScore X_i W_Q W_K) k j := by
  rfl

/-- Entrywise non-negativity of `softmaxKernel`. -/
theorem softmaxKernel_nonneg {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    0 ≤ softmaxKernel X_i W_Q W_K k j :=
  softmaxMatrix_nonneg _ k j

/-- Strict entrywise positivity of `softmaxKernel` when `0 < n`. -/
theorem softmaxKernel_pos {n D d : ℕ} (hn : 0 < n) (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    0 < softmaxKernel X_i W_Q W_K k j :=
  softmaxMatrix_pos hn _ k j

/-- Entrywise upper bound `softmaxKernel X_i W_Q W_K k j ≤ 1`. -/
theorem softmaxKernel_le_one {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    softmaxKernel X_i W_Q W_K k j ≤ 1 :=
  softmaxMatrix_le_one _ k j

/-- Each row of `softmaxKernel` sums to `1` when `0 < n`. -/
theorem sum_softmaxKernel_row {n D d : ℕ} (hn : 0 < n) (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k : Fin n) :
    ∑ j : Fin n, softmaxKernel X_i W_Q W_K k j = 1 :=
  sum_softmaxMatrix_row hn _ k

/-- Frobenius norm bound `‖softmaxKernel X_i W_Q W_K‖_F ≤ n`. -/
theorem frobNorm_softmaxKernel_le_sqrt {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (softmaxKernel X_i W_Q W_K) ≤ n := by
  rw [softmaxKernel_def]
  simpa [Real.sqrt_sq (Nat.cast_nonneg n)] using
    frobNorm_softmaxMatrix_le_sqrt (softmaxScore X_i W_Q W_K)

/-- Gaussian pre-attention score matrix
`(C_{ih})_{kj} = -‖X_{ik·} W_h^Q - X_{ij·} W_h^K‖₂² / (2 √d)`. -/
def gaussianScore {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ -(∑ s : Fin d, ((X_i * W_Q) k s - (X_i * W_K) j s) ^ 2) / (2 * Real.sqrt d)

/-- Definitional expansion of `gaussianScore`. -/
theorem gaussianScore_def {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) :
    gaussianScore X_i W_Q W_K =
      Matrix.of fun k j ↦
        -(∑ s : Fin d, ((X_i * W_Q) k s - (X_i * W_K) j s) ^ 2) / (2 * Real.sqrt d) := by
  rfl

@[simp]
theorem gaussianScore_apply {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    gaussianScore X_i W_Q W_K k j =
      -(∑ s : Fin d, ((X_i * W_Q) k s - (X_i * W_K) j s) ^ 2) / (2 * Real.sqrt d) := by
  rfl

/-- Every entry of the Gaussian pre-attention score matrix `gaussianScore` is non-positive. -/
theorem gaussianScore_nonpos {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    gaussianScore X_i W_Q W_K k j ≤ 0 := by
  rw [gaussianScore_apply, neg_div]
  refine neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_)
  positivity

/-- Gaussian attention kernel `(S_{ih})_{kj} = exp((C_{ih})_{kj})`. -/
@[expose] def gaussianKernel {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ Real.exp (gaussianScore X_i W_Q W_K k j)

/-- Definitional expansion of `gaussianKernel`. -/
theorem gaussianKernel_def {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) :
    gaussianKernel X_i W_Q W_K = Matrix.of fun k j ↦ Real.exp (gaussianScore X_i W_Q W_K k j) := by
  rfl

@[simp]
theorem gaussianKernel_apply {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    gaussianKernel X_i W_Q W_K k j = Real.exp (gaussianScore X_i W_Q W_K k j) := by
  rfl

/-- Strict entrywise positivity of `gaussianKernel`. -/
theorem gaussianKernel_pos {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    0 < gaussianKernel X_i W_Q W_K k j :=
  Real.exp_pos _

/-- Entrywise upper bound `gaussianKernel X_i W_Q W_K k j ≤ 1`. -/
theorem gaussianKernel_le_one {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) (k j : Fin n) :
    gaussianKernel X_i W_Q W_K k j ≤ 1 :=
  Real.exp_le_one_iff.mpr (gaussianScore_nonpos X_i W_Q W_K k j)

/-- Frobenius norm bound `‖gaussianKernel X_i W_Q W_K‖_F ≤ n`. -/
theorem frobNorm_gaussianKernel_le_sqrt {n D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Matrix (Fin D) (Fin d) ℝ) :
    frobNorm (gaussianKernel X_i W_Q W_K) ≤ n := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (Nat.cast_nonneg n)).mp ?_
  rw [frobNorm_sq]
  calc ∑ k : Fin n, ∑ j : Fin n, gaussianKernel X_i W_Q W_K k j ^ 2
      ≤ ∑ _k : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have h0 := (gaussianKernel_pos X_i W_Q W_K k j).le
        have h1 := gaussianKernel_le_one X_i W_Q W_K k j
        nlinarith
    _ = (n : ℝ) ^ 2 := by simp [sq]

/-- Single attention head `Attention(S_{ih}, W_h^V; X_i) = S_{ih} X_i W_h^V ∈ ℝ^{n × d}`. -/
def attentionHead {n D d : ℕ} (S_ih : Matrix (Fin n) (Fin n) ℝ)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Vh : Matrix (Fin D) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ :=
  S_ih * X_i * W_Vh

/-- Definitional expansion of `attentionHead`. -/
theorem attentionHead_def {n D d : ℕ} (S_ih : Matrix (Fin n) (Fin n) ℝ)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_Vh : Matrix (Fin D) (Fin d) ℝ) :
    attentionHead S_ih X_i W_Vh = S_ih * X_i * W_Vh := by
  rfl

/-- Multi-head attention output `MH(M; X_i) = Concat(head_1, ..., head_H) W^O ∈ ℝ^{n × 1}`. -/
@[expose] def mhSample {n H D d : ℕ} (S_i : Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  (Matrix.of fun k (hs : Fin H × Fin d) ↦ attentionHead (S_i hs.1) X_i (W_V hs.1) k hs.2) * W_O

/-- Definitional expansion of `mhSample`. -/
theorem mhSample_def {n H D d : ℕ} (S_i : Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    mhSample S_i X_i W_V W_O =
      (Matrix.of fun k (hs : Fin H × Fin d) ↦
        attentionHead (S_i hs.1) X_i (W_V hs.1) k hs.2) * W_O := by
  rfl

/-- Decomposition of the multi-head concatenation `mhSample` as the sum over heads
`∑_h (S_{ih} X_i W_h^V) W_h^O`. -/
theorem mhSample_eq_sum_heads {n H D d : ℕ} (S_i : Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X_i : Matrix (Fin n) (Fin D) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    mhSample S_i X_i W_V W_O =
      ∑ h : Fin H, (S_i h * X_i * W_V h) * headOutput W_O h := by
  ext k c
  rw [mhSample_def, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [attentionHead_def, headOutput_apply]

/-- Stacked attention-feature matrix `B ∈ ℝ^{(N × n) × (H × D)}` with `(i, h)` block
`S_{ih} X_i`. -/
def featureMatrix {N n H D : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) :
    Matrix (Fin N × Fin n) (Fin H × Fin D) ℝ :=
  Matrix.of fun (i, k) (h, r) ↦ (S i h * X i) k r

/-- Definitional expansion of `featureMatrix`. -/
theorem featureMatrix_def {N n H D : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) :
    featureMatrix S X = Matrix.of fun (i, k) (h, r) ↦ (S i h * X i) k r := by
  rfl

@[simp]
theorem featureMatrix_apply {N n H D : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (i : Fin N) (k : Fin n) (h : Fin H) (r : Fin D) :
    featureMatrix S X (i, k) (h, r) = (S i h * X i) k r := by
  rfl

/-- Squared Frobenius norm of `featureMatrix S X` decomposes across samples and heads. -/
theorem frobNorm_featureMatrix_sq {N n H D : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) :
    frobNorm (featureMatrix S X) ^ 2 = ∑ i : Fin N, ∑ h : Fin H, frobNorm (S i h * X i) ^ 2 := by
  rw [frobNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun k h ↦ ∑ r : Fin D, featureMatrix S X (i, k) (h, r) ^ 2)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [frobNorm_sq]
  simp [featureMatrix_apply]

/-- Column-stacked input data matrix `X ∈ ℝ^{(N × n) × D}`. -/
def stackX {N n D : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ) :
    Matrix (Fin N × Fin n) (Fin D) ℝ :=
  Matrix.of fun (i, k) r ↦ X i k r

/-- Definitional expansion of `stackX`. -/
theorem stackX_def {N n D : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ) :
    stackX X = Matrix.of fun (i, k) r ↦ X i k r := by
  rfl

@[simp]
theorem stackX_apply {N n D : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (i : Fin N) (k : Fin n) (r : Fin D) :
    stackX X (i, k) r = X i k r := by
  rfl

/-- Squared Frobenius norm of `stackX X` equals the sum of sample squared Frobenius norms. -/
theorem frobNorm_stackX_sq {N n D : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ) :
    frobNorm (stackX X) ^ 2 = ∑ i : Fin N, frobNorm (X i) ^ 2 := by
  rw [frobNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobNorm_sq]
  simp [stackX_apply]

/-- Frobenius norm of each input sample `X i` is bounded by `frobNorm (stackX X)`. -/
theorem frobNorm_le_frobNorm_stackX {N n D : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (i : Fin N) : frobNorm (X i) ≤ frobNorm (stackX X) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_stackX_sq]
  exact Finset.single_le_sum (f := fun j ↦ frobNorm (X j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Frobenius norm bound `‖B‖_F ≤ n √H ‖X‖_F` whenever each attention kernel has
`‖S_{ih}‖_F ≤ n`. -/
theorem frobNorm_featureMatrix_le {N n H D : ℕ}
    (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (hS : ∀ i h, frobNorm (S i h) ≤ n) :
    frobNorm (featureMatrix S X) ≤ n * Real.sqrt H * frobNorm (stackX X) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg H))
      (frobNorm_nonneg (stackX X)))).mp ?_
  rw [frobNorm_featureMatrix_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg H),
    frobNorm_stackX_sq]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ h : Fin H, frobNorm (S i h * X i) ^ 2
      ≤ ∑ h : Fin H, (frobNorm (S i h) * frobNorm (X i)) ^ 2 := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2
    _ ≤ ∑ _h : Fin H, ((n : ℝ) * frobNorm (X i)) ^ 2 := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        refine pow_le_pow_left₀ (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) ?_ 2
        exact mul_le_mul_of_nonneg_right (hS i h) (frobNorm_nonneg _)
    _ = (n : ℝ) ^ 2 * (H : ℝ) * frobNorm (X i) ^ 2 := by
        simp [mul_pow, mul_assoc, mul_comm]

/-- Column-stacked target label vector `y ∈ ℝ^{(N × n) × 1}`. -/
def stackY {N n : ℕ} (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) :
    Matrix (Fin N × Fin n) (Fin 1) ℝ :=
  Matrix.of fun (i, k) c ↦ y i k c

/-- Definitional expansion of `stackY`. -/
theorem stackY_def {N n : ℕ} (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) :
    stackY y = Matrix.of fun (i, k) c ↦ y i k c := by
  rfl

@[simp]
theorem stackY_apply {N n : ℕ} (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (i : Fin N) (k : Fin n) (c : Fin 1) :
    stackY y (i, k) c = y i k c := by
  rfl

/-- Squared Frobenius norm of `stackY y` equals the sum of sample target squared norms. -/
theorem frobNorm_stackY_sq {N n : ℕ} (y : Fin N → Matrix (Fin n) (Fin 1) ℝ) :
    frobNorm (stackY y) ^ 2 = ∑ i : Fin N, frobNorm (y i) ^ 2 := by
  rw [frobNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobNorm_sq]
  simp [stackY_apply]

/-- Frobenius norm of each target vector `y i` is bounded by `frobNorm (stackY y)`. -/
theorem frobNorm_le_frobNorm_stackY {N n : ℕ} (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (i : Fin N) : frobNorm (y i) ≤ frobNorm (stackY y) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_stackY_sq]
  exact Finset.single_le_sum (f := fun j ↦ frobNorm (y j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Stacked multi-head output `MH(M; X) ∈ ℝ^{(N × n) × 1}` across all `N` samples. -/
@[expose] def mhBatch {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : Matrix (Fin N × Fin n) (Fin 1) ℝ :=
  Matrix.of fun (i, k) c ↦ mhSample (S i) (X i) W_V W_O k c

/-- Definitional expansion of `mhBatch`. -/
theorem mhBatch_def {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    mhBatch S X W_V W_O = Matrix.of fun (i, k) c ↦ mhSample (S i) (X i) W_V W_O k c := by
  rfl

@[simp]
theorem mhBatch_apply {N n H D d : ℕ} (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) (i : Fin N) (k : Fin n) (c : Fin 1) :
    mhBatch S X W_V W_O (i, k) c = mhSample (S i) (X i) W_V W_O k c := by
  rfl

/-- Batch factorization identity `MH(M; X) = B · diag(W_1^V, ..., W_H^V) · W^O`. -/
theorem mhBatch_eq_featureMatrix_mul_blockDiag_mul {N n H D d : ℕ}
    (S : Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin N → Matrix (Fin n) (Fin D) ℝ) (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    mhBatch S X W_V W_O = featureMatrix S X * blockDiag W_V * W_O := by
  ext ⟨i, k⟩ c
  rw [mhBatch_apply, mhSample_eq_sum_heads, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single h]
  · simp [headOutput_apply, featureMatrix_apply, Matrix.mul_apply, Finset.sum_mul]
  · intro h' _ hne
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ h) hmem

/-- Family of Softmax attention kernels `S_{ih}` across samples and heads. -/
@[expose] def softmaxAttentionKernels {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ :=
  fun i h ↦ softmaxKernel (X i) (W_Q h) (W_K h)

/-- Definitional expansion of `softmaxAttentionKernels`. -/
theorem softmaxAttentionKernels_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    softmaxAttentionKernels X W_Q W_K = fun i h ↦ softmaxKernel (X i) (W_Q h) (W_K h) := by
  rfl

@[simp]
theorem softmaxAttentionKernels_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (i : Fin N) (h : Fin H) :
    softmaxAttentionKernels X W_Q W_K i h = softmaxKernel (X i) (W_Q h) (W_K h) := by
  rfl

/-- Family of Gaussian attention kernels `S_{ih}` across samples and heads. -/
@[expose] def gaussianAttentionKernels {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    Fin N → Fin H → Matrix (Fin n) (Fin n) ℝ :=
  fun i h ↦ gaussianKernel (X i) (W_Q h) (W_K h)

/-- Definitional expansion of `gaussianAttentionKernels`. -/
theorem gaussianAttentionKernels_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    gaussianAttentionKernels X W_Q W_K = fun i h ↦ gaussianKernel (X i) (W_Q h) (W_K h) := by
  rfl

@[simp]
theorem gaussianAttentionKernels_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K : Fin H → Matrix (Fin D) (Fin d) ℝ) (i : Fin N) (h : Fin H) :
    gaussianAttentionKernels X W_Q W_K i h = gaussianKernel (X i) (W_Q h) (W_K h) := by
  rfl

/-- Single-sample Softmax Transformer output `MH(M; X_i)`. -/
@[expose] def softmaxMH {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  mhSample (fun h ↦ softmaxKernel X_i (W_Q h) (W_K h)) X_i W_V W_O

/-- Definitional expansion of `softmaxMH`. -/
theorem softmaxMH_def {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    softmaxMH X_i W_Q W_K W_V W_O =
      mhSample (fun h ↦ softmaxKernel X_i (W_Q h) (W_K h)) X_i W_V W_O := by
  rfl

/-- Batch Softmax Transformer output `MH(M; X)`. -/
@[expose] def softmaxMHBatch {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : Matrix (Fin N × Fin n) (Fin 1) ℝ :=
  mhBatch (softmaxAttentionKernels X W_Q W_K) X W_V W_O

/-- Definitional expansion of `softmaxMHBatch`. -/
theorem softmaxMHBatch_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    softmaxMHBatch X W_Q W_K W_V W_O =
      mhBatch (softmaxAttentionKernels X W_Q W_K) X W_V W_O := by
  rfl

/-- Empirical `ℓ²` objective `f(M; X) = (1/2) ∑_i ‖MH(M; X_i) - y_i‖₂²` for Softmax attention. -/
def softmaxLoss {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin N, frobNorm (softmaxMH (X i) W_Q W_K W_V W_O - y i) ^ 2

/-- Definitional expansion of `softmaxLoss`. -/
theorem softmaxLoss_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    softmaxLoss X y W_Q W_K W_V W_O =
      (1 / 2) * ∑ i : Fin N, frobNorm (softmaxMH (X i) W_Q W_K W_V W_O - y i) ^ 2 := by
  rfl

/-- Non-negativity of `softmaxLoss`. -/
theorem softmaxLoss_nonneg {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    0 ≤ softmaxLoss X y W_Q W_K W_V W_O := by
  rw [softmaxLoss_def]
  positivity

/-- Batch reformulation `softmaxLoss ... = (1/2) ‖softmaxMHBatch ... - stackY y‖_F²`. -/
theorem softmaxLoss_eq_half_frobNorm_sq {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    softmaxLoss X y W_Q W_K W_V W_O =
      (1 / 2) * frobNorm (softmaxMHBatch X W_Q W_K W_V W_O - stackY y) ^ 2 := by
  rw [softmaxLoss_def, frobNorm_sq, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobNorm_sq]
  simp [softmaxMHBatch_def, softmaxMH_def, softmaxAttentionKernels_def]

/-- Single-sample Gaussian Transformer output `MH(M; X_i)`. -/
@[expose] def gaussianMH {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  mhSample (fun h ↦ gaussianKernel X_i (W_Q h) (W_K h)) X_i W_V W_O

/-- Definitional expansion of `gaussianMH`. -/
theorem gaussianMH_def {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    gaussianMH X_i W_Q W_K W_V W_O =
      mhSample (fun h ↦ gaussianKernel X_i (W_Q h) (W_K h)) X_i W_V W_O := by
  rfl

/-- Batch Gaussian Transformer output `MH(M; X)`. -/
@[expose] def gaussianMHBatch {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : Matrix (Fin N × Fin n) (Fin 1) ℝ :=
  mhBatch (gaussianAttentionKernels X W_Q W_K) X W_V W_O

/-- Definitional expansion of `gaussianMHBatch`. -/
theorem gaussianMHBatch_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    gaussianMHBatch X W_Q W_K W_V W_O =
      mhBatch (gaussianAttentionKernels X W_Q W_K) X W_V W_O := by
  rfl

/-- Empirical `ℓ²` objective `f(M; X) = (1/2) ∑_i ‖MH(M; X_i) - y_i‖₂²` for Gaussian attention. -/
def gaussianLoss {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin N, frobNorm (gaussianMH (X i) W_Q W_K W_V W_O - y i) ^ 2

/-- Definitional expansion of `gaussianLoss`. -/
theorem gaussianLoss_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    gaussianLoss X y W_Q W_K W_V W_O =
      (1 / 2) * ∑ i : Fin N, frobNorm (gaussianMH (X i) W_Q W_K W_V W_O - y i) ^ 2 := by
  rfl

/-- Non-negativity of `gaussianLoss`. -/
theorem gaussianLoss_nonneg {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    0 ≤ gaussianLoss X y W_Q W_K W_V W_O := by
  rw [gaussianLoss_def]
  positivity

/-- Batch reformulation `gaussianLoss ... = (1/2) ‖gaussianMHBatch ... - stackY y‖_F²`. -/
theorem gaussianLoss_eq_half_frobNorm_sq {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (y : Fin N → Matrix (Fin n) (Fin 1) ℝ)
    (W_Q W_K W_V : Fin H → Matrix (Fin D) (Fin d) ℝ)
    (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ) :
    gaussianLoss X y W_Q W_K W_V W_O =
      (1 / 2) * frobNorm (gaussianMHBatch X W_Q W_K W_V W_O - stackY y) ^ 2 := by
  rw [gaussianLoss_def, frobNorm_sq, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobNorm_sq]
  simp [gaussianMHBatch_def, gaussianMH_def, gaussianAttentionKernels_def]

/-- Sample value block matrix `V'_i = diag(X_i W_1^V, ..., X_i W_H^V) ∈ ℝ^{(H × n) × (H × d)}`. -/
def valueBlockMatrix {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    Matrix (Fin H × Fin n) (Fin H × Fin d) ℝ :=
  blockDiag (fun h ↦ X_i * W_V h)

/-- Definitional expansion of `valueBlockMatrix`. -/
theorem valueBlockMatrix_def {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    valueBlockMatrix X_i W_V = blockDiag (fun h ↦ X_i * W_V h) := by
  rfl

/-- Head-wise action of `valueBlockMatrix X_i W_V * W_O` equals
`(X_i * W_V h) * headOutput W_O h`. -/
theorem valueBlockMatrix_mul_apply {n H D d : ℕ} (X_i : Matrix (Fin n) (Fin D) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (h : Fin H) (k : Fin n) (c : Fin 1) :
    (valueBlockMatrix X_i W_V * W_O) (h, k) c = ((X_i * W_V h) * headOutput W_O h) k c := by
  rw [valueBlockMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h]
  · simp [Matrix.mul_apply, headOutput_apply]
  · intro h' _ hne
    simp [hne.symm]
  · intro hmem
    exact absurd (Finset.mem_univ h) hmem

/-- Stacked value matrix `V' ∈ ℝ^{(N × H × n) × (H × d)}` across all `N` samples. -/
def valueStackMatrix {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    Matrix (Fin N × Fin H × Fin n) (Fin H × Fin d) ℝ :=
  Matrix.of fun (i, hn) hd ↦ valueBlockMatrix (X i) W_V hn hd

/-- Definitional expansion of `valueStackMatrix`. -/
theorem valueStackMatrix_def {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) :
    valueStackMatrix X W_V = Matrix.of fun (i, hn) hd ↦ valueBlockMatrix (X i) W_V hn hd := by
  rfl

@[simp]
theorem valueStackMatrix_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (i : Fin N) (hn : Fin H × Fin n)
    (hd : Fin H × Fin d) :
    valueStackMatrix X W_V (i, hn) hd = valueBlockMatrix (X i) W_V hn hd := by
  rfl

/-- Sample- and head-wise action of `valueStackMatrix X W_V * W_O`. -/
theorem valueStackMatrix_mul_apply {N n H D d : ℕ} (X : Fin N → Matrix (Fin n) (Fin D) ℝ)
    (W_V : Fin H → Matrix (Fin D) (Fin d) ℝ) (W_O : Matrix (Fin H × Fin d) (Fin 1) ℝ)
    (i : Fin N) (h : Fin H) (k : Fin n) (c : Fin 1) :
    (valueStackMatrix X W_V * W_O) (i, h, k) c =
      ((X i * W_V h) * headOutput W_O h) k c := by
  rw [← valueBlockMatrix_mul_apply (X i) W_V W_O h k c, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun hd _ ↦ ?_
  rw [valueStackMatrix_apply]

end Models

end Papers.arxiv_2411_07538
