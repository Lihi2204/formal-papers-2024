module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Keegan, Elizabeth Newman,
   "Projected tensor-tensor products for efficient computation of optimal multiway data
   representations", arXiv:2409.19402, https://arxiv.org/abs/2409.19402, DOI:
   https://doi.org/10.1016/j.laa.2025.09.018. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19402.HOSVD

/-!
# Mode-3 Transform-Slice Singular-Value Energy and Joint Complex Benchmark

Formalization of the mode-`3` SVD transform-slice structure and Frobenius energy identity of
Sections 4.0 and 5.2 (`04_eckart_young.tex:126–152`, `05_02_hyperspectral.tex:31–55`) together with
the joint complex intended-domain benchmark for Keegan–Newman (`arXiv:2409.19402`), proved under
standard Lean axioms:
1. **Mode-`3` transform-slice formula and Frobenius energy**:
   `frontalSlice_mode3Prod_mode3SVD_of_lt`, `frontalSlice_mode3Prod_mode3SVD_of_le`, and
   `matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD`.
2. **Vertical slice unfolding, full-dimension matrix-SVD dominance, and storage costs
   (Section 5.0–5.1)**: `verticalUnfold`, `verticalFold`, `matrixFrobNorm_verticalUnfold`,
   `projRank_verticalFold_le`, `projTruncatedSVD_self_le_of_verticalUnfold_rank_le`,
   `projTruncatedSVD_self_le_verticalUnfold_svd`, `projSVDStorageCost`,
   `projSVDIIStorageCost`, `hosvdStorageCost`, `matrixSVDStorageCost`, and
   `projSVDIIStorageCost_le_projSVDStorageCost`.
3. **Complex intended-domain joint benchmark**: `hosvdBenchmarkTensor` and
   `exists_complex_benchmark_projSVD_lt_truncatedHOSVD`, exhibiting a genuinely complex
   `2 × 2 × 3` tensor on which all three mode-SVD hypotheses, `IsOrderedProjSVD`, and
   `mode3Prod A Qᴴ ≠ 0` hold jointly with `p = 2 < n₃ = 3` and strict approximation chain
   `0 < √5 < √10 < √14` across `⋆_{Q^H}'`-SVDII, `⋆_{Q^H}'`-SVD, and truncated HOSVD.

## Main declarations

- `Papers.arxiv_2409_19402.frontalSlice_mode3Prod_mode3SVD_of_lt`,
  `Papers.arxiv_2409_19402.frontalSlice_mode3Prod_mode3SVD_of_le`,
  `Papers.arxiv_2409_19402.matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD`.
- `Papers.arxiv_2409_19402.verticalUnfold`, `Papers.arxiv_2409_19402.verticalFold`,
  `Papers.arxiv_2409_19402.matrixFrobNorm_verticalUnfold`,
  `Papers.arxiv_2409_19402.projRank_verticalFold_le`,
  `Papers.arxiv_2409_19402.projTruncatedSVD_self_le_of_verticalUnfold_rank_le`,
  `Papers.arxiv_2409_19402.projTruncatedSVD_self_le_verticalUnfold_svd`,
  `Papers.arxiv_2409_19402.projSVDStorageCost`,
  `Papers.arxiv_2409_19402.projSVDIIStorageCost`,
  `Papers.arxiv_2409_19402.hosvdStorageCost`,
  `Papers.arxiv_2409_19402.matrixSVDStorageCost`,
  `Papers.arxiv_2409_19402.projSVDIIStorageCost_le_projSVDStorageCost`.
- `Papers.arxiv_2409_19402.hosvdBenchmarkTensor`,
  `Papers.arxiv_2409_19402.exists_complex_benchmark_projSVD_lt_truncatedHOSVD`.

## Source correspondence

- `04_eckart_young.tex`, `\label{fig:mode3svd}` and proof of
  `\label{cor:projEckartYoungZ}` (`04_eckart_young.tex:126–152`):
  `frontalSlice_mode3Prod_mode3SVD_of_lt`, `frontalSlice_mode3Prod_mode3SVD_of_le`,
  `matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD`.
- `05_numerical_experiments.tex`
  (`05_numerical_experiments.tex:26–44`)
  and `05_01_video.tex` (`05_01_video.tex:22`):
  `verticalUnfold`, `verticalFold`, `matrixFrobNorm_verticalUnfold`,
  `projTruncatedSVD_self_le_of_verticalUnfold_rank_le`,
  `projTruncatedSVD_self_le_verticalUnfold_svd`, `projSVDStorageCost`, `projSVDIIStorageCost`,
  `hosvdStorageCost`, `matrixSVDStorageCost`, `projSVDIIStorageCost_le_projSVDStorageCost`.
- `05_02_hyperspectral.tex`, `\label{sec:hyperspectral}`
  (`\label{fig:hyperspectral_frobenius}`, `05_02_hyperspectral.tex:31–55`):
  `matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD`.
- `04_02_hosvd.tex`, `\label{thm:projhosvd}`
  (`04_02_hosvd.tex:15–36`): `hosvdBenchmarkTensor`,
  `exists_complex_benchmark_projSVD_lt_truncatedHOSVD`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix

/-! ### 1. Mode-3 Transform-Slice Singular-Value Structure and Frobenius Energy -/

section Mode3SliceEnergy

variable {n₁ n₂ n₃ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- When `U₃` comes from an SVD `mode3Unfold A = U₃ * S₃ * V₃ᴴ` and `i.1 < n₁ * n₂`, the `i`-th
transform-domain frontal slice `(A ×₃ U₃(:, 1:p)ᴴ)_{:,:,i}` equals `σ_i(A_{(3)})` times the reshaped
conjugated `i`-th right singular vector of `V₃`. -/
theorem frontalSlice_mode3Prod_mode3SVD_of_lt {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} {S₃ : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜}
    {V₃ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) 𝕜}
    (hSVD₃ : IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃) (hp : p ≤ n₃)
    (i : Fin p) (hi : i.1 < n₁ * n₂) :
    frontalSlice (mode3Prod A (takeColsMat U₃ hp)ᴴ) i =
      ((toEuclideanLin (mode3Unfold A)).singularValues i.1 : 𝕜) •
        Matrix.of fun a b ↦ star (V₃ (mode3ColEquiv n₁ n₂ (a, b)) ⟨i.1, hi⟩) := by
  obtain ⟨hU₃, _, hA₃, hS₃⟩ := isMatrixSVD_iff.mp hSVD₃
  have hQU (k : Fin n₃) : ((takeColsMat U₃ hp)ᴴ * U₃) i k =
      if Fin.castLE hp i = k then 1 else 0 := by
    have h1 := congrArg (fun X ↦ X (Fin.castLE hp i) k) (mem_stiefelSet_iff.mp hU₃)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hB_unfold : mode3Unfold (mode3Prod A (takeColsMat U₃ hp)ᴴ) =
      ((takeColsMat U₃ hp)ᴴ * U₃ * S₃) * V₃ᴴ := by
    rw [mode3Unfold_mode3Prod, hA₃, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  ext a b
  have hentry : frontalSlice (mode3Prod A (takeColsMat U₃ hp)ᴴ) i a b =
      mode3Unfold (mode3Prod A (takeColsMat U₃ hp)ᴴ) i (mode3ColEquiv n₁ n₂ (a, b)) := by
    rw [mode3Unfold_apply, Equiv.symm_apply_apply, frontalSlice_apply]
  rw [hentry, hB_unfold, Matrix.mul_apply, Finset.sum_eq_single ⟨i.1, hi⟩]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hp i)]
    · rw [hQU, hS₃]; simp [smul_eq_mul]
    · intro k _ hk; rw [hQU]; simp [hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro c _ hc
    have h0 : ((takeColsMat U₃ hp)ᴴ * U₃ * S₃) i c = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hp i)]
      · rw [hQU, hS₃]; simp [show i.1 ≠ c.1 from fun hval ↦ hc (Fin.ext hval.symm)]
      · intro k _ hk; rw [hQU]; simp [hk.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h0, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- When `U₃` comes from an SVD `mode3Unfold A = U₃ * S₃ * V₃ᴴ` and `n₁ * n₂ ≤ i.1`, the `i`-th
transform-domain frontal slice `(A ×₃ U₃(:, 1:p)ᴴ)_{:,:,i}` vanishes identically. -/
theorem frontalSlice_mode3Prod_mode3SVD_of_le {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} {S₃ : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜}
    {V₃ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) 𝕜}
    (hSVD₃ : IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃) (hp : p ≤ n₃)
    (i : Fin p) (hi : n₁ * n₂ ≤ i.1) :
    frontalSlice (mode3Prod A (takeColsMat U₃ hp)ᴴ) i = 0 := by
  obtain ⟨hU₃, _, hA₃, hS₃⟩ := isMatrixSVD_iff.mp hSVD₃
  have hQU (k : Fin n₃) : ((takeColsMat U₃ hp)ᴴ * U₃) i k =
      if Fin.castLE hp i = k then 1 else 0 := by
    have h1 := congrArg (fun X ↦ X (Fin.castLE hp i) k) (mem_stiefelSet_iff.mp hU₃)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hB_unfold : mode3Unfold (mode3Prod A (takeColsMat U₃ hp)ᴴ) =
      ((takeColsMat U₃ hp)ᴴ * U₃ * S₃) * V₃ᴴ := by
    rw [mode3Unfold_mode3Prod, hA₃, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  ext a b
  have hentry : frontalSlice (mode3Prod A (takeColsMat U₃ hp)ᴴ) i a b =
      mode3Unfold (mode3Prod A (takeColsMat U₃ hp)ᴴ) i (mode3ColEquiv n₁ n₂ (a, b)) := by
    rw [mode3Unfold_apply, Equiv.symm_apply_apply, frontalSlice_apply]
  rw [hentry, hB_unfold, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have h0 : ((takeColsMat U₃ hp)ᴴ * U₃ * S₃) i c = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hp i)]
    · rw [hQU, hS₃]; simp [show i.1 ≠ c.1 from fun hval ↦ absurd (hval ▸ c.2) (not_lt.mpr hi)]
    · intro k _ hk; rw [hQU]; simp [hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h0, zero_mul]

/-- **Mode-`3` Transform-Slice Frobenius Energy**: when `U₃` comes from an SVD of `mode3Unfold A`,
the Frobenius norm of the `i`-th transform-domain frontal slice `(A ×₃ U₃(:, 1:p)ᴴ)_{:,:,i}` equals
the `i`-th singular value of `mode3Unfold A`. -/
theorem matrixFrobNorm_frontalSlice_mode3Prod_mode3SVD {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} {S₃ : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜}
    {V₃ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) 𝕜}
    (hSVD₃ : IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃) (hp : p ≤ n₃) (i : Fin p) :
    matrixFrobNorm (frontalSlice (mode3Prod A (takeColsMat U₃ hp)ᴴ) i) =
      (toEuclideanLin (mode3Unfold A)).singularValues i.1 := by
  obtain ⟨hU₃, hV₃, hA₃, hS₃⟩ := isMatrixSVD_iff.mp hSVD₃
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _)
    ((toEuclideanLin (mode3Unfold A)).singularValues_nonneg i.1)).mp ?_
  let B := mode3Prod A (takeColsMat U₃ hp)ᴴ
  have hslice_row : matrixFrobNorm (frontalSlice B i) ^ 2 =
      matrixFrobNorm (Matrix.of fun (_ : Fin 1) q ↦ mode3Unfold B i q) ^ 2 := by
    rw [matrixFrobNorm_sq, matrixFrobNorm_sq, Fin.sum_univ_one]; simp_rw [Matrix.of_apply]
    rw [← (mode3ColEquiv n₁ n₂).sum_comp, Fintype.sum_prod_type]
    simp_rw [mode3Unfold_apply, Equiv.symm_apply_apply, frontalSlice_apply]
  have hQU (k : Fin n₃) : ((takeColsMat U₃ hp)ᴴ * U₃) i k =
      if Fin.castLE hp i = k then 1 else 0 := by
    have h1 := congrArg (fun X ↦ X (Fin.castLE hp i) k) (mem_stiefelSet_iff.mp hU₃)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hrow_eq : (Matrix.of fun (_ : Fin 1) q ↦ mode3Unfold B i q) =
      (Matrix.of fun (_ : Fin 1) q ↦ S₃ (Fin.castLE hp i) q) * V₃ᴴ := by
    have hB_unfold : mode3Unfold B = ((takeColsMat U₃ hp)ᴴ * U₃ * S₃) * V₃ᴴ := by
      dsimp [B]; rw [mode3Unfold_mode3Prod, hA₃, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    ext u q; rw [Matrix.of_apply, hB_unfold, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hp i)]
    · rw [hQU]; simp
    · intro k _ hk; rw [hQU]; simp [hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hslice_row, hrow_eq, matrixFrobNorm_mul_conjTranspose_right_of_mem_stiefelSet hV₃,
    matrixFrobNorm_sq, Fin.sum_univ_one, hS₃]
  by_cases hi : i.1 < n₁ * n₂
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp [abs_of_nonneg ((toEuclideanLin (mode3Unfold A)).singularValues_nonneg i.1)]
    · intro q _ hq; simp [show i.1 ≠ q.1 from fun hval ↦ hq (Fin.ext hval.symm)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hge : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin (n₁ * n₂))) ≤ i.1 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]; exact not_lt.mp hi
    rw [(toEuclideanLin (mode3Unfold A)).singularValues_of_finrank_le hge, zero_pow two_ne_zero]
    exact Finset.sum_eq_zero fun q _ ↦ by simp [show i.1 ≠ q.1 from fun hval ↦ hi (hval ▸ q.2)]

end Mode3SliceEnergy

/-! ### 2. Vertical Slice Unfolding, Full-Dimension Matrix-SVD Dominance, and Storage Costs -/

section VerticalUnfoldingAndStorage

/-- Vertical frontal-slice unfolding `\mathrm{unfold}[A] = [A(:,:,1)ᴴ \dots A(:,:,n₃)ᴴ]ᴴ` of size
`(n₁ * n₃) × n₂`, stacking the `n₃` frontal slices vertically
(`05_numerical_experiments.tex:41`). -/
def verticalUnfold {n₁ n₂ n₃ : ℕ} {R : Type*} (A : Tensor3 n₁ n₂ n₃ R) :
    Matrix (Fin (n₁ * n₃)) (Fin n₂) R :=
  (mode2Unfold A)ᵀ

theorem verticalUnfold_def {n₁ n₂ n₃ : ℕ} {R : Type*} (A : Tensor3 n₁ n₂ n₃ R) :
    verticalUnfold A = (mode2Unfold A)ᵀ := by rfl

/-- Inverse of `verticalUnfold`, folding an `(n₁ * n₃) × n₂` matrix into `Tensor3 n₁ n₂ n₃ R`. -/
def verticalFold {n₁ n₂ n₃ : ℕ} {R : Type*} (M : Matrix (Fin (n₁ * n₃)) (Fin n₂) R) :
    Tensor3 n₁ n₂ n₃ R :=
  mode2Fold Mᵀ

theorem verticalFold_def {n₁ n₂ n₃ : ℕ} {R : Type*} (M : Matrix (Fin (n₁ * n₃)) (Fin n₂) R) :
    verticalFold M = mode2Fold Mᵀ := by rfl

/-- Row `mode2ColEquiv n₁ n₃ (i, l)` of `verticalUnfold A` equals row `i` of the `l`-th frontal
slice `frontalSlice A l`. -/
@[simp, grind =] theorem verticalUnfold_mode2ColEquiv {n₁ n₂ n₃ : ℕ} {R : Type*}
    (A : Tensor3 n₁ n₂ n₃ R) (i : Fin n₁) (l : Fin n₃) (j : Fin n₂) :
    verticalUnfold A (mode2ColEquiv n₁ n₃ (i, l)) j = frontalSlice A l i j := by
  simp [verticalUnfold_def]

@[simp, grind =] theorem verticalFold_verticalUnfold {n₁ n₂ n₃ : ℕ} {R : Type*}
    (A : Tensor3 n₁ n₂ n₃ R) : verticalFold (verticalUnfold A) = A := by
  simp [verticalFold_def, verticalUnfold_def]

@[simp, grind =] theorem verticalUnfold_verticalFold {n₁ n₂ n₃ : ℕ} {R : Type*}
    (M : Matrix (Fin (n₁ * n₃)) (Fin n₂) R) : verticalUnfold (verticalFold M) = M := by
  simp [verticalFold_def, verticalUnfold_def]

/-- `verticalUnfold` preserves the Frobenius norm: `‖\mathrm{unfold}[A]‖_F = ‖A‖_F`. -/
theorem matrixFrobNorm_verticalUnfold {n₁ n₂ n₃ : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    matrixFrobNorm (verticalUnfold A) = tensorFrobNorm A := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)).mp ?_
  rw [← matrixFrobNorm_mode2Unfold A, matrixFrobNorm_sq, matrixFrobNorm_sq]
  simpa [verticalUnfold_def] using Finset.sum_comm

/-- Folding any `(n₁ * n₃) × n₂` matrix `M` of rank at most `k` yields an order-`3` tensor whose
`⋆_{Q^H}'`-rank with respect to any `Q : Matrix (Fin n₃) (Fin p) 𝕜` is at most `k`. -/
theorem projRank_verticalFold_le {n₁ n₂ n₃ p k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin n₃) (Fin p) 𝕜) {M : Matrix (Fin (n₁ * n₃)) (Fin n₂) 𝕜}
    (hM : M.rank ≤ k) :
    projRank Q (verticalFold M) ≤ k := by
  obtain ⟨X_mat, Y_mat, rfl⟩ := exists_factor_mul_conjTranspose_of_rank_le hM
  rw [projRank_def]
  refine Finset.sup_le fun l _ ↦ ?_
  have hslice : frontalSlice (mode3Prod (verticalFold (X_mat * Y_matᴴ)) Qᴴ) l =
      frontalSlice (mode3Prod (verticalFold X_mat) Qᴴ) l * Y_matᴴ := by
    ext i j
    simp only [frontalSlice_apply, mode3Prod_apply, verticalFold_def, mode2Fold_apply,
      transpose_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  rw [hslice]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- **Full-Dimension `⋆_{Q^H}'`-SVD vs. Low-Rank Vertical Unfolding (`p = n₃`)**: for any unitary
`Q ∈ stiefelSet n₃ n₃ 𝕜`, ordered `⋆_{Q^H}'`-SVD `IsOrderedProjSVD Q A U S V`, `hk : k ≤ min n₁ n₂`,
and `(n₁ * n₃) × n₂` matrix `M` of rank at most `k`, the rank-`k` truncated `⋆_{Q^H}'`-SVD achieves
Frobenius error at most `matrixFrobNorm (verticalUnfold A - M)` (`05_01_video.tex:22`). -/
theorem projTruncatedSVD_self_le_of_verticalUnfold_rank_le
    {n₁ n₂ n₃ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Q : Matrix (Fin n₃) (Fin n₃) 𝕜} (hQ : Q ∈ stiefelSet n₃ n₃ 𝕜)
    {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (hk : k ≤ min n₁ n₂)
    {M : Matrix (Fin (n₁ * n₃)) (Fin n₂) 𝕜} (hM : M.rank ≤ k) :
    tensorFrobNorm (A - projTruncatedSVD Q U S V hk) ≤
      matrixFrobNorm (verticalUnfold A - M) := by
  have horth : mode3Prod (verticalFold M) (1 - Q * Qᴴ) = 0 := by
    rw [mul_conjTranspose_self_of_mem_stiefelSet_self hQ, sub_self, mode3Prod_zero_right]
  have hle := projTruncatedSVD_le_of_projRank_le hQ hSVD hk horth (projRank_verticalFold_le Q hM)
  have hsub : verticalUnfold (A - verticalFold M) = verticalUnfold A - M := by
    ext q j
    simp [verticalUnfold_def, verticalFold_def]
  rw [← matrixFrobNorm_verticalUnfold (A - verticalFold M), hsub] at hle
  exact hle

/-- **Full-Dimension `⋆_{Q^H}'`-SVD vs. Truncated Matrix SVD (`p = n₃`)**: for unitary
`Q ∈ stiefelSet n₃ n₃ 𝕜`, `IsOrderedProjSVD Q A U S V`, and
`IsMatrixSVD (verticalUnfold A) U_m S_m V_m`, the rank-`k` truncated `⋆_{Q^H}'`-SVD has Frobenius
error at most that of the rank-`k` truncated matrix SVD of `verticalUnfold A`, whose squared error
equals the tail sum of squared singular values of `verticalUnfold A` (`05_01_video.tex:22`). -/
theorem projTruncatedSVD_self_le_verticalUnfold_svd
    {n₁ n₂ n₃ k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Q : Matrix (Fin n₃) (Fin n₃) 𝕜} (hQ : Q ∈ stiefelSet n₃ n₃ 𝕜)
    {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (hk : k ≤ min n₁ n₂)
    (hk_mat : k ≤ min (n₁ * n₃) n₂)
    {U_m : Matrix (Fin (n₁ * n₃)) (Fin (n₁ * n₃)) 𝕜}
    {S_m : Matrix (Fin (n₁ * n₃)) (Fin n₂) 𝕜}
    {V_m : Matrix (Fin n₂) (Fin n₂) 𝕜}
    (hSVD_m : IsMatrixSVD (verticalUnfold A) U_m S_m V_m) :
    let M_k :=
      takeColsMat U_m (hk_mat.trans (min_le_left (n₁ * n₃) n₂)) *
        takeTopLeftMat S_m (hk_mat.trans (min_le_left (n₁ * n₃) n₂))
          (hk_mat.trans (min_le_right (n₁ * n₃) n₂)) *
        (takeColsMat V_m (hk_mat.trans (min_le_right (n₁ * n₃) n₂)))ᴴ
    tensorFrobNorm (A - projTruncatedSVD Q U S V hk) ≤
        matrixFrobNorm (verticalUnfold A - M_k) ∧
      matrixFrobNorm (verticalUnfold A - M_k) ^ 2 =
        ∑ j : Fin (min (n₁ * n₃) n₂) with k ≤ j.1,
          ((toEuclideanLin (verticalUnfold A)).singularValues j.1) ^ 2 := by
  intro M_k
  have hrank : M_k.rank ≤ k :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  exact ⟨projTruncatedSVD_self_le_of_verticalUnfold_rank_le hQ hSVD hk hrank,
    matrixFrobNorm_sub_takeCols_svd_sq hSVD_m hk_mat⟩

/-- Transform-domain factor storage cost `n₁ k p + k n₂ p` of the rank-`k` truncated
`⋆_{Q^H}'`-SVD (`05_numerical_experiments.tex:28`). -/
def projSVDStorageCost (n₁ n₂ k p : ℕ) : ℕ := n₁ * k * p + k * n₂ * p

theorem projSVDStorageCost_def (n₁ n₂ k p : ℕ) :
    projSVDStorageCost n₁ n₂ k p = n₁ * k * p + k * n₂ * p := by rfl

/-- Transform-domain factor storage cost `κ (n₁ + n₂)` of the implicit-rank-`κ`
`⋆_{Q^H}'`-SVDII (`05_numerical_experiments.tex:32`). -/
def projSVDIIStorageCost (n₁ n₂ κ : ℕ) : ℕ := κ * (n₁ + n₂)

theorem projSVDIIStorageCost_def (n₁ n₂ κ : ℕ) :
    projSVDIIStorageCost n₁ n₂ κ = κ * (n₁ + n₂) := by rfl

/-- Factor and core storage cost `k₁ k₂ k₃ + n₁ k₁ + n₂ k₂ + n₃ k₃` of the `(k₁, k₂, k₃)`-truncated
HOSVD (`05_numerical_experiments.tex:38`). -/
def hosvdStorageCost (n₁ n₂ n₃ k₁ k₂ k₃ : ℕ) : ℕ :=
  k₁ * k₂ * k₃ + n₁ * k₁ + n₂ * k₂ + n₃ * k₃

theorem hosvdStorageCost_def (n₁ n₂ n₃ k₁ k₂ k₃ : ℕ) :
    hosvdStorageCost n₁ n₂ n₃ k₁ k₂ k₃ = k₁ * k₂ * k₃ + n₁ * k₁ + n₂ * k₂ + n₃ * k₃ := by rfl

/-- Factor storage cost `n₁ n₃ k + k n₂` of the rank-`k` truncated matrix SVD of
`verticalUnfold A` (`05_numerical_experiments.tex:43`). -/
def matrixSVDStorageCost (n₁ n₂ n₃ k : ℕ) : ℕ := n₁ * n₃ * k + k * n₂

theorem matrixSVDStorageCost_def (n₁ n₂ n₃ k : ℕ) :
    matrixSVDStorageCost n₁ n₂ n₃ k = n₁ * n₃ * k + k * n₂ := by rfl

/-- Whenever `κ ≤ k * p` (as guaranteed for energy-matched `⋆_{Q^H}'`-SVDII by
`projMultiTruncatedSVD_energy_le_projTruncatedSVD`), `projSVDIIStorageCost n₁ n₂ κ` never exceeds
`projSVDStorageCost n₁ n₂ k p` (`04_01_tsvdqII.tex:109`, `05_numerical_experiments.tex:28–33`). -/
theorem projSVDIIStorageCost_le_projSVDStorageCost (n₁ n₂ : ℕ) {κ k p : ℕ} (hκ : κ ≤ k * p) :
    projSVDIIStorageCost n₁ n₂ κ ≤ projSVDStorageCost n₁ n₂ k p := by
  rw [projSVDIIStorageCost_def, projSVDStorageCost_def]
  calc κ * (n₁ + n₂) ≤ (k * p) * (n₁ + n₂) := Nat.mul_le_mul_right (n₁ + n₂) hκ
    _ = n₁ * k * p + k * n₂ * p := by ring

end VerticalUnfoldingAndStorage

/-! ### 3. Concrete Complex Intended-Domain Non-Vacuity Benchmark -/

section ComplexBenchmark

/-- Explicit complex `2 × 2 × 3` benchmark tensor with entries `4i` at `(0, 0, 0)`, `3` at
`(1, 1, 0)`, `2` at `(0, 1, 1)`, `1` at `(1, 0, 2)`, and `0` elsewhere, witnessing strict
inequalities between truncated `⋆_{Q^H}'`-SVDII, `⋆_{Q^H}'`-SVD, and HOSVD over `ℂ`. -/
noncomputable def hosvdBenchmarkTensor : Tensor3 2 2 3 ℂ :=
  fun i j l ↦
    if i = 0 ∧ j = 0 ∧ l = 0 then 4 * Complex.I
    else if i = 1 ∧ j = 1 ∧ l = 0 then 3
    else if i = 0 ∧ j = 1 ∧ l = 1 then 2
    else if i = 1 ∧ j = 0 ∧ l = 2 then 1
    else 0
theorem hosvdBenchmarkTensor_def :
    hosvdBenchmarkTensor =
      fun i j l ↦
        if i = 0 ∧ j = 0 ∧ l = 0 then 4 * Complex.I
        else if i = 1 ∧ j = 1 ∧ l = 0 then 3
        else if i = 0 ∧ j = 1 ∧ l = 1 then 2
        else if i = 1 ∧ j = 0 ∧ l = 2 then 1
        else 0 := by rfl
@[simp, grind =] theorem hosvdBenchmarkTensor_apply (i j : Fin 2) (l : Fin 3) :
    hosvdBenchmarkTensor i j l =
      if i = 0 ∧ j = 0 ∧ l = 0 then 4 * Complex.I
      else if i = 1 ∧ j = 1 ∧ l = 0 then 3
      else if i = 0 ∧ j = 1 ∧ l = 1 then 2
      else if i = 1 ∧ j = 0 ∧ l = 2 then 1
      else 0 := by rfl

private lemma isMatrixSVD_two_by_six_of_equiv (M : Matrix (Fin 2) (Fin 6) ℂ)
    (e : Fin 6 ≃ Fin 6) (a₀ b₀ a₁ b₁ r₀ r₁ : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hsq₀ : a₀ ^ 2 + b₀ ^ 2 = r₀ ^ 2) (hsq₁ : a₁ ^ 2 + b₁ ^ 2 = r₁ ^ 2)
    (hle : r₁ ≤ r₀)
    (hM : ∀ (i : Fin 2) (k : Fin 6), M i (e k) =
      if i = 0 then (if k = 0 then (a₀ : ℂ) * Complex.I else if k = 1 then (b₀ : ℂ) else 0)
      else (if k = 2 then (a₁ : ℂ) else if k = 3 then (b₁ : ℂ) else 0)) :
    ∃ (S : Matrix (Fin 2) (Fin 6) ℂ) (V : Matrix (Fin 6) (Fin 6) ℂ),
      IsMatrixSVD M 1 S V := by
  let S : Matrix (Fin 2) (Fin 6) ℂ := Matrix.of fun i q ↦
    if i = 0 ∧ q = 0 then (r₀ : ℂ) else if i = 1 ∧ q = 1 then (r₁ : ℂ) else 0
  let W₀ : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun k c ↦
    if c = 0 then (if k = 0 then -((a₀ : ℂ) / (r₀ : ℂ)) * Complex.I
      else if k = 1 then (b₀ : ℂ) / (r₀ : ℂ) else 0)
    else if c = 1 then (if k = 2 then (a₁ : ℂ) / (r₁ : ℂ)
      else if k = 3 then (b₁ : ℂ) / (r₁ : ℂ) else 0)
    else if c = 2 then (if k = 0 then (b₀ : ℂ) / (r₀ : ℂ)
      else if k = 1 then -((a₀ : ℂ) / (r₀ : ℂ)) * Complex.I else 0)
    else if c = 3 then (if k = 2 then (b₁ : ℂ) / (r₁ : ℂ)
      else if k = 3 then -((a₁ : ℂ) / (r₁ : ℂ)) else 0)
    else if c = 4 then (if k = 4 then 1 else 0) else (if k = 5 then 1 else 0)
  let V : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun q c ↦ W₀ (e.symm q) c
  have hnorm₀ : ((a₀ : ℂ) / (r₀ : ℂ)) ^ 2 + ((b₀ : ℂ) / (r₀ : ℂ)) ^ 2 = 1 := by
    have hr : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
    field_simp [hr]; norm_cast
  have hnorm₁ : ((a₁ : ℂ) / (r₁ : ℂ)) ^ 2 + ((b₁ : ℂ) / (r₁ : ℂ)) ^ 2 = 1 := by
    have hr : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    field_simp [hr]; norm_cast
  have hI_sq : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hV : V ∈ stiefelSet 6 6 ℂ := by
    rw [mem_stiefelSet_iff]; ext c₁ c₂; rw [Matrix.mul_apply]
    simp_rw [conjTranspose_apply, V, Matrix.of_apply]
    rw [← e.sum_comp]; simp_rw [Equiv.symm_apply_apply, Fin.sum_univ_six]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [W₀]
    · linear_combination hnorm₀ - ((a₀ : ℂ) / (r₀ : ℂ)) ^ 2 * hI_sq
    · ring
    · linear_combination hnorm₁
    · ring
    · ring
    · linear_combination hnorm₀ - ((a₀ : ℂ) / (r₀ : ℂ)) ^ 2 * hI_sq
    · ring
    · linear_combination hnorm₁
  have hM_eq : M = (1 : Matrix (Fin 2) (Fin 2) ℂ) * S * Vᴴ := by
    have hmul₀ (x : ℂ) : (r₀ : ℂ) * (x / (r₀ : ℂ)) = x :=
      mul_div_cancel₀ x (Complex.ofReal_ne_zero.mpr hr₀.ne')
    have hmul₁ (x : ℂ) : (r₁ : ℂ) * (x / (r₁ : ℂ)) = x :=
      mul_div_cancel₀ x (Complex.ofReal_ne_zero.mpr hr₁.ne')
    rw [Matrix.one_mul]; ext i q; obtain ⟨k, rfl⟩ := e.surjective q
    rw [hM i k, Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> fin_cases k <;> simp [S, V, W₀, ← mul_assoc, hmul₀, hmul₁]
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  refine ⟨S, V, isMatrixSVD_of_stiefel_diag hI2 hV hM_eq
    (fun i q hiq ↦ by fin_cases i <;> fin_cases q <;> simp_all [S])
    (d := fun j : Fin (min 2 6) ↦ if j.1 = 0 then r₀ else r₁)
    (fun j ↦ by fin_cases j <;> dsimp only <;> simp [hr₀.le, hr₁.le])
    (fun j₁ j₂ hj₁₂ ↦ by
      have hval := Fin.val_le_of_le hj₁₂
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at * <;>
        first | omega | exact le_rfl | (simp only [↓reduceIte, one_ne_zero]; exact hle))
    (fun j ↦ by
      fin_cases j
      · change S 0 0 = (r₀ : ℂ); simp [S]
      · change S 1 1 = (r₁ : ℂ); simp [S])⟩

private lemma exists_modeSVDs_hosvdBenchmarkTensor :
    ∃ (S₁ : Matrix (Fin 2) (Fin 6) ℂ) (V₁ : Matrix (Fin 6) (Fin 6) ℂ)
      (S₂ : Matrix (Fin 2) (Fin 6) ℂ) (V₂ : Matrix (Fin 6) (Fin 6) ℂ)
      (S₃ : Matrix (Fin 3) (Fin 4) ℂ) (V₃ : Matrix (Fin 4) (Fin 4) ℂ),
      IsMatrixSVD (mode1Unfold hosvdBenchmarkTensor) 1 S₁ V₁ ∧
        IsMatrixSVD (mode2Unfold hosvdBenchmarkTensor) 1 S₂ V₂ ∧
        IsMatrixSVD (mode3Unfold hosvdBenchmarkTensor) 1 S₃ V₃ := by
  have hUnfold₁ : mode1Unfold hosvdBenchmarkTensor = Matrix.of fun (i : Fin 2) (q : Fin 6) ↦
      if i = 0 then (if q = 0 then 4 * Complex.I else if q = 3 then 2 else 0)
      else (if q = 1 then 3 else if q = 4 then 1 else 0) := by
    ext i q; obtain ⟨⟨j, l⟩, rfl⟩ := (mode1ColEquiv 2 3).surjective q
    rw [mode1Unfold_apply, Equiv.symm_apply_apply]; fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp only [hosvdBenchmarkTensor_apply, Matrix.of_apply, Fin.ext_iff, val_mode1ColEquiv] <;>
      norm_num
  let e₁ : Fin 6 ≃ Fin 6 :=
    { toFun := ![0, 3, 1, 4, 2, 5], invFun := ![0, 2, 4, 1, 3, 5],
      left_inv := fun x ↦ by fin_cases x <;> rfl, right_inv := fun x ↦ by fin_cases x <;> rfl }
  obtain ⟨S₁, V₁, hSVD₁⟩ := isMatrixSVD_two_by_six_of_equiv
    (mode1Unfold hosvdBenchmarkTensor) e₁ 4 2 3 1 (Real.sqrt 20) (Real.sqrt 10)
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (Real.sqrt_le_sqrt (by norm_num))
    (fun i k ↦ by rw [hUnfold₁]; fin_cases i <;> fin_cases k <;> simp [e₁])
  have hUnfold₂ : mode2Unfold hosvdBenchmarkTensor = Matrix.of fun (j : Fin 2) (q : Fin 6) ↦
      if j = 0 then (if q = 0 then 4 * Complex.I else if q = 5 then 1 else 0)
      else (if q = 1 then 3 else if q = 2 then 2 else 0) := by
    ext j q; obtain ⟨⟨i, l⟩, rfl⟩ := (mode2ColEquiv 2 3).surjective q
    rw [mode2Unfold_apply, Equiv.symm_apply_apply]; fin_cases j <;> fin_cases i <;> fin_cases l <;>
      simp only [hosvdBenchmarkTensor_apply, Matrix.of_apply, Fin.ext_iff, val_mode2ColEquiv] <;>
      norm_num
  let e₂ : Fin 6 ≃ Fin 6 :=
    { toFun := ![0, 5, 1, 2, 3, 4], invFun := ![0, 2, 3, 4, 5, 1],
      left_inv := fun x ↦ by fin_cases x <;> rfl, right_inv := fun x ↦ by fin_cases x <;> rfl }
  obtain ⟨S₂, V₂, hSVD₂⟩ := isMatrixSVD_two_by_six_of_equiv
    (mode2Unfold hosvdBenchmarkTensor) e₂ 4 1 3 2 (Real.sqrt 17) (Real.sqrt 13)
    (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (Real.sqrt_le_sqrt (by norm_num))
    (fun j k ↦ by rw [hUnfold₂]; fin_cases j <;> fin_cases k <;> simp [e₂])
  have hUnfold₃ : mode3Unfold hosvdBenchmarkTensor = Matrix.of fun (l : Fin 3) (q : Fin 4) ↦
      if l = 0 then (if q = 0 then 4 * Complex.I else if q = 3 then 3 else 0)
      else if l = 1 then (if q = 2 then 2 else 0) else (if q = 1 then 1 else 0) := by
    ext l q; obtain ⟨⟨i, j⟩, rfl⟩ := (mode3ColEquiv 2 2).surjective q
    rw [mode3Unfold_apply, Equiv.symm_apply_apply]; fin_cases l <;> fin_cases i <;> fin_cases j <;>
      simp only [hosvdBenchmarkTensor_apply, Matrix.of_apply, Fin.ext_iff, val_mode3ColEquiv] <;>
      norm_num
  let S₃ : Matrix (Fin 3) (Fin 4) ℂ := Matrix.of fun l q ↦
    if l = 0 ∧ q = 0 then 5 else if l = 1 ∧ q = 1 then 2 else if l = 2 ∧ q = 2 then 1 else 0
  let V₃ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun q c ↦
    if c = 0 then (if q = 0 then -(4 / 5 : ℂ) * Complex.I else if q = 3 then (3 / 5 : ℂ) else 0)
    else if c = 1 then (if q = 2 then 1 else 0) else if c = 2 then (if q = 1 then 1 else 0)
    else (if q = 0 then (3 / 5 : ℂ) else if q = 3 then -(4 / 5 : ℂ) * Complex.I else 0)
  have hI3 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ stiefelSet 3 3 ℂ := by simp [mem_stiefelSet_iff]
  have hV₃ : V₃ ∈ stiefelSet 4 4 ℂ := by
    have hI_sq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [mem_stiefelSet_iff]; ext c₁ c₂; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [V₃]
    · linear_combination -(16 / 25 : ℂ) * hI_sq
    · ring
    · ring
    · linear_combination -(16 / 25 : ℂ) * hI_sq
  have hA₃_eq : mode3Unfold hosvdBenchmarkTensor = (1 : Matrix (Fin 3) (Fin 3) ℂ) * S₃ * V₃ᴴ := by
    rw [Matrix.one_mul, hUnfold₃]; ext l q; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases l <;> fin_cases q <;> simp [S₃, V₃] <;> ring
  refine ⟨S₁, V₁, S₂, V₂, S₃, V₃, hSVD₁, hSVD₂, isMatrixSVD_of_stiefel_diag hI3 hV₃ hA₃_eq
    (fun l q hlq ↦ by fin_cases l <;> fin_cases q <;> simp_all [S₃])
    (d := fun j : Fin (min 3 4) ↦ if j.1 = 0 then 5 else if j.1 = 1 then 2 else 1)
    (fun j ↦ by fin_cases j <;> dsimp only <;> norm_num)
    (fun j₁ j₂ hj₁₂ ↦ by
      have hle := Fin.val_le_of_le hj₁₂
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at * <;> first | omega | norm_num)
    (fun j ↦ by
      fin_cases j
      · change S₃ 0 0 = 5; simp [S₃]
      · change S₃ 1 1 = 2; simp [S₃]
      · change S₃ 2 2 = 1; simp [S₃])⟩

private lemma exists_orderedProjSVD_hosvdBenchmarkTensor :
    let hp : 2 ≤ 3 := by decide
    let Q := takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp
    ∃ (U S V : Tensor3 2 2 3 ℂ),
      IsOrderedProjSVD Q hosvdBenchmarkTensor U S V ∧
        tensorFrobNorm (tubeFiber S 0 0) ^ 2 = 20 ∧
        tensorFrobNorm (tubeFiber S 1 1) ^ 2 = 9 ∧
        ∀ i j r : Fin 2, mode3Prod S Qᴴ i j r =
          if r = 0 then (if i = 0 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 3 else 0)
          else (if i = 0 ∧ j = 0 then 2 else 0) := by
  have hp : 2 ≤ 3 := by decide
  let Q : Matrix (Fin 3) (Fin 2) ℂ := takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp
  have hQ_apply (a : Fin 3) (b : Fin 2) : Q a b = if a.1 = b.1 then 1 else 0 := by
    dsimp [Q]; rw [takeColsMat_apply, Matrix.one_apply]; simp only [Fin.ext_iff, Fin.val_castLE]
  have hI3 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ stiefelSet 3 3 ℂ := by simp [mem_stiefelSet_iff]
  have hQ : Q ∈ stiefelSet 3 2 ℂ := takeColsMat_mem_stiefelSet hI3 hp
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Complex.I else if i = 1 ∧ j = 1 then 1 else 0
  let S₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 3 else 0
  let S₁_sl : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
  let V₁_sl : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then 1 else 0
  have hU₀ : U₀ ∈ stiefelSet 2 2 ℂ := by
    rw [mem_stiefelSet_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [U₀]
  have hV₁_sl : V₁_sl ∈ stiefelSet 2 2 ℂ := by
    rw [mem_stiefelSet_iff]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [V₁_sl]
  have hSVD₀ : IsMatrixSVD (frontalSlice (mode3Prod hosvdBenchmarkTensor Qᴴ) 0) U₀ S₀ 1 := by
    have hslice0 : frontalSlice (mode3Prod hosvdBenchmarkTensor Qᴴ) 0 =
        U₀ * S₀ * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      ext i j; rw [frontalSlice_apply, mode3Prod_apply, Fin.sum_univ_three,
        conjTranspose_one, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hQ_apply, U₀, S₀]; ring
    exact isMatrixSVD_of_stiefel_diag hU₀ hI2 hslice0
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [S₀])
      (d := fun j : Fin (min 2 2) ↦ if j.1 = 0 then 4 else 3)
      (fun j ↦ by fin_cases j <;> dsimp only <;> norm_num)
      (fun j₁ j₂ hj₁₂ ↦ by
        have hle := Fin.val_le_of_le hj₁₂
        fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at * <;> first | omega | norm_num)
      (fun j ↦ by
        fin_cases j
        · change S₀ 0 0 = 4; simp [S₀]
        · change S₀ 1 1 = 3; simp [S₀])
  have hSVD₁ : IsMatrixSVD (frontalSlice (mode3Prod hosvdBenchmarkTensor Qᴴ) 1) 1 S₁_sl V₁_sl := by
    have hslice1 : frontalSlice (mode3Prod hosvdBenchmarkTensor Qᴴ) 1 =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) * S₁_sl * V₁_slᴴ := by
      rw [Matrix.one_mul]; ext i j
      rw [frontalSlice_apply, mode3Prod_apply, Fin.sum_univ_three, Matrix.mul_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hQ_apply, S₁_sl, V₁_sl]
    exact isMatrixSVD_of_stiefel_diag hI2 hV₁_sl hslice1
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [S₁_sl])
      (d := fun j : Fin (min 2 2) ↦ if j.1 = 0 then 2 else 0)
      (fun j ↦ by fin_cases j <;> dsimp only <;> norm_num)
      (fun j₁ j₂ hj₁₂ ↦ by
        have hle := Fin.val_le_of_le hj₁₂
        fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at * <;> first | omega | norm_num)
      (fun j ↦ by
        fin_cases j
        · change S₁_sl 0 0 = 2; simp [S₁_sl]
        · change S₁_sl 1 1 = 0; simp [S₁_sl])
  let U : Tensor3 2 2 3 ℂ := mode3Prod (ofFrontalSlices fun r : Fin 2 ↦ if r = 0 then U₀ else 1) Q
  let S : Tensor3 2 2 3 ℂ :=
    mode3Prod (ofFrontalSlices fun r : Fin 2 ↦ if r = 0 then S₀ else S₁_sl) Q
  let V : Tensor3 2 2 3 ℂ :=
    mode3Prod (ofFrontalSlices fun r : Fin 2 ↦ if r = 0 then 1 else V₁_sl) Q
  have hUQ : mode3Prod U Qᴴ = ofFrontalSlices fun r : Fin 2 ↦ if r = 0 then U₀ else 1 := by
    dsimp [U]; rw [mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
  have hSQ : mode3Prod S Qᴴ = ofFrontalSlices fun r : Fin 2 ↦ if r = 0 then S₀ else S₁_sl := by
    dsimp [S]; rw [mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
  have hVQ : mode3Prod V Qᴴ = ofFrontalSlices fun r : Fin 2 ↦ if r = 0 then 1 else V₁_sl := by
    dsimp [V]; rw [mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
  have hSVD : IsOrderedProjSVD Q hosvdBenchmarkTensor U S V := by
    rw [isOrderedProjSVD_iff_slicewise_isMatrixSVD hQ]
    refine ⟨by rw [← mode3Prod_conjTranspose_mode3Prod, hSQ], fun r ↦ ?_⟩
    fin_cases r
    · change IsMatrixSVD (frontalSlice (mode3Prod hosvdBenchmarkTensor Qᴴ) 0)
        (frontalSlice (mode3Prod U Qᴴ) 0) (frontalSlice (mode3Prod S Qᴴ) 0)
        (frontalSlice (mode3Prod V Qᴴ) 0)
      rw [hUQ, hSQ, hVQ, frontalSlice_ofFrontalSlices, frontalSlice_ofFrontalSlices,
        frontalSlice_ofFrontalSlices]
      simpa only [↓reduceIte] using hSVD₀
    · change IsMatrixSVD (frontalSlice (mode3Prod hosvdBenchmarkTensor Qᴴ) 1)
        (frontalSlice (mode3Prod U Qᴴ) 1) (frontalSlice (mode3Prod S Qᴴ) 1)
        (frontalSlice (mode3Prod V Qᴴ) 1)
      rw [hUQ, hSQ, hVQ, frontalSlice_ofFrontalSlices, frontalSlice_ofFrontalSlices,
        frontalSlice_ofFrontalSlices]
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      simpa only [h10, ↓reduceIte] using hSVD₁
  have htube0_sq : tensorFrobNorm (tubeFiber S 0 0) ^ 2 = 20 := by
    rw [tensorFrobNorm_tubeFiber_sq, Fin.sum_univ_three]; dsimp [S]
    simp [mode3Prod_apply, Fin.sum_univ_two, hQ_apply, S₀, S₁_sl]; norm_num
  have htube1_sq : tensorFrobNorm (tubeFiber S 1 1) ^ 2 = 9 := by
    rw [tensorFrobNorm_tubeFiber_sq, Fin.sum_univ_three]; dsimp [S]
    simp [mode3Prod_apply, Fin.sum_univ_two, hQ_apply, S₀, S₁_sl]; norm_num
  refine ⟨U, S, V, hSVD, htube0_sq, htube1_sq, fun i j r ↦ ?_⟩
  rw [hSQ]; fin_cases i <;> fin_cases j <;> fin_cases r <;> simp [S₀, S₁_sl]

private lemma svdii_hosvdBenchmarkTensor {U S V : Tensor3 2 2 3 ℂ}
    {hp : 2 ≤ 3} {hk₁ hk₂ : 1 ≤ 2}
    (hSVD : IsOrderedProjSVD (takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp)
      hosvdBenchmarkTensor U S V)
    (hSQ_val : ∀ i j r : Fin 2,
      mode3Prod S (takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp)ᴴ i j r =
        if r = 0 then (if i = 0 ∧ j = 0 then 4 else if i = 1 ∧ j = 1 then 3 else 0)
        else (if i = 0 ∧ j = 0 then 2 else 0))
    (hrank : projRank (takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp) hosvdBenchmarkTensor = 2)
    (horth_sq : tensorFrobNorm (mode3Prod hosvdBenchmarkTensor
      (1 - takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp *
        (takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp)ᴴ)) ^ 2 = 1) :
    let A := hosvdBenchmarkTensor
    let Q := takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp
    let γ := tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)) Qᴴ) ^ 2 /
      tensorFrobNorm (mode3Prod A Qᴴ) ^ 2
    let K := projEnergyCutoff Q A γ; let κ := projGlobalSliceRanks Q A K
    mode3Prod A Qᴴ ≠ 0 ∧ γ = 20 / 29 ∧ K = 2 ∧
      tensorFrobNorm
          (A - projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ^
        2 = 5 := by
  intro A Q γ K κ; let hk := min_le_min hk₁ hk₂
  have hI3 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ stiefelSet 3 3 ℂ := by simp [mem_stiefelSet_iff]
  have hQ : Q ∈ stiefelSet 3 2 ℂ := takeColsMat_mem_stiefelSet hI3 hp
  have hA_sq : tensorFrobNorm A ^ 2 = 30 := by
    rw [tensorFrobNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]; simp [A]; norm_num
  have hAQ_sq : tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 = 29 := by
    linarith [tensorFrobNorm_sq_eq_proj_add_orth hQ A]
  have hAQ_ne : mode3Prod A Qᴴ ≠ 0 := fun h0 ↦ by
    rw [h0, tensorFrobNorm_zero] at hAQ_sq; norm_num at hAQ_sq
  have hTruncQ_sq : tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V hk) Qᴴ) ^ 2 = 20 := by
    rw [tensorFrobNorm_sq_eq_sum_frontalSlice, Fin.sum_univ_two]
    have hslice (r : Fin 2) :
        matrixFrobNorm (frontalSlice (mode3Prod (projTruncatedSVD Q U S V hk) Qᴴ) r) ^ 2 =
          if r = 0 then 16 else 4 := by
      have hM := isMatrixSVD_iff.mp (hSVD.isMatrixSVD_frontalSlice hQ r)
      have hU_st := takeColsMat_mem_stiefelSet hM.1 (hk.trans (min_le_left 2 2))
      have hV_st := takeColsMat_mem_stiefelSet hM.2.1 (hk.trans (min_le_right 2 2))
      rw [frontalSlice_mode3Prod_projTruncatedSVD hQ,
        matrixFrobNorm_mul_conjTranspose_right_of_mem_stiefelSet hV_st,
        matrixFrobNorm_mul_left_of_mem_stiefelSet hU_st, matrixFrobNorm_sq]
      change (∑ a : Fin 1, ∑ b : Fin 1, ‖takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) r)
        (hk.trans (min_le_left 2 2)) (hk.trans (min_le_right 2 2)) a b‖ ^ 2) =
          if r = 0 then 16 else 4
      rw [Fin.sum_univ_one, Fin.sum_univ_one, takeTopLeftMat_apply, frontalSlice_apply]
      have hc0 : Fin.castLE (hk.trans (min_le_left 2 2)) (0 : Fin 1) = 0 := rfl
      rw [hc0, hSQ_val]; fin_cases r <;> norm_num
    rw [hslice 0, hslice 1]; norm_num
  have hγ_eq : γ = 20 / 29 := by dsimp [γ]; rw [hTruncQ_sq, hAQ_sq]
  obtain ⟨⟨_, hγ1⟩, hK_le, _, _⟩ :=
    projMultiTruncatedSVD_energy_le_truncatedHOSVD A 1 1 hI3 hk₁ hk₂ hp hSVD
      (by change min 1 1 ≤ projRank Q A; rw [hrank]; decide) hAQ_ne
  let e_rk : Fin 2 ≃ Fin (projRank Q A) := (finCongr hrank).symm
  let j₀ : Fin (projRank Q A) := e_rk 0; let j₁ : Fin (projRank Q A) := e_rk 1
  have hj₀_val : j₀.1 = 0 := by simp [j₀, e_rk]
  have hj₁_val : j₁.1 = 1 := by simp [j₁, e_rk]
  have hj₀_cast (h : projRank Q A ≤ 2) : Fin.castLE h j₀ = 0 := Fin.ext hj₀_val
  have hj₁_cast (h : projRank Q A ≤ 2) : Fin.castLE h j₁ = 1 := Fin.ext hj₁_val
  let e := projSingularValueEquiv Q A; let s := projSortedSingularValues Q A
  have hs00 : s (e (j₀, 0)) = 4 := by
    dsimp [s, e]; rw [projSortedSingularValues_equiv_eq_re hQ hSVD, hj₀_cast, hSQ_val]; norm_num
  have hs10 : s (e (j₁, 0)) = 3 := by
    dsimp [s, e]; rw [projSortedSingularValues_equiv_eq_re hQ hSVD, hj₁_cast, hSQ_val]; norm_num
  have hs01 : s (e (j₀, 1)) = 2 := by
    dsimp [s, e]; rw [projSortedSingularValues_equiv_eq_re hQ hSVD, hj₀_cast, hSQ_val]; norm_num
  have hs11 : s (e (j₁, 1)) = 0 := by
    dsimp [s, e]; rw [projSortedSingularValues_equiv_eq_re hQ hSVD, hj₁_cast, hSQ_val]; norm_num
  have hlt_of_gt {x y : Fin (projRank Q A * 2)} (hxy : s y < s x) : x.1 < y.1 := by
    by_contra hnot
    linarith [projSortedSingularValues_antitone Q A (Fin.le_iff_val_le_val.mpr (not_lt.mp hnot))]
  have hlt01 : (e (j₀, 0)).1 < (e (j₁, 0)).1 := hlt_of_gt (by linarith)
  have hlt12 : (e (j₁, 0)).1 < (e (j₀, 1)).1 := hlt_of_gt (by linarith)
  have hlt23 : (e (j₀, 1)).1 < (e (j₁, 1)).1 := hlt_of_gt (by linarith)
  have hlt34 : (e (j₁, 1)).1 < 4 := by
    have hb : (e (j₁, 1)).1 < projRank Q A * 2 := (e (j₁, 1)).2
    have hrank' : projRank Q A = 2 := hrank
    omega
  have he00 : (e (j₀, 0)).1 = 0 := by omega
  have he10 : (e (j₁, 0)).1 = 1 := by omega
  have he01 : (e (j₀, 1)).1 = 2 := by omega
  have he11 : (e (j₁, 1)).1 = 3 := by omega
  have hK_eq : K = 2 := by
    have hspec := projEnergyCutoff_spec Q A hγ1
    change γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
      ∑ ℓ : Fin (projRank Q A * 2) with ℓ.1 < K, s ℓ ^ 2 at hspec
    rw [hγ_eq, hAQ_sq, Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type,
      ← e_rk.sum_comp, Fin.sum_univ_two] at hspec
    simp only [Fin.sum_univ_two] at hspec
    change (20 / 29 : ℝ) * 29 ≤
      ((if (e (j₀, 0)).1 < K then s (e (j₀, 0)) ^ 2 else 0) +
        (if (e (j₀, 1)).1 < K then s (e (j₀, 1)) ^ 2 else 0)) +
      ((if (e (j₁, 0)).1 < K then s (e (j₁, 0)) ^ 2 else 0) +
        (if (e (j₁, 1)).1 < K then s (e (j₁, 1)) ^ 2 else 0)) at hspec
    rw [he00, he01, he10, he11, hs00, hs01, hs10, hs11] at hspec
    have hK_le2 : K ≤ 2 := hK_le
    rcases (by omega : K = 0 ∨ K = 1 ∨ K = 2) with h0 | h1 | h2
    · rw [h0] at hspec; norm_num at hspec
    · rw [h1] at hspec; norm_num at hspec
    · exact h2
  have hκ0 : κ 0 = 2 := by
    have hκ0_le : κ 0 ≤ 2 := (projGlobalSliceRanks_le_projRank Q A K 0).trans_eq hrank
    have h1_lt : j₁.1 < κ 0 := (projSingularValueEquiv_lt_iff_lt_projGlobalSliceRanks Q A K j₁
      0).mp (by change (e (j₁, 0)).1 < K; omega)
    omega
  have hκ1 : κ 1 = 0 := by
    have h0_not : ¬ (j₀.1 < κ 1) := mt (projSingularValueEquiv_lt_iff_lt_projGlobalSliceRanks Q A K
      j₀ 1).mpr (by change ¬ ((e (j₀, 1)).1 < K); omega)
    omega
  have herr_svdii : tensorFrobNorm
      (A - projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ^
        2 = 5 := by
    rw [tensorFrobNorm_sub_projMultiTruncatedSVD_sq hQ hSVD κ
      (fun i ↦ projGlobalSliceRanks_le_min Q A K i), horth_sq]
    simp_rw [← projSortedSingularValues_equiv_eq_re hQ hSVD]
    rw [Fin.sum_univ_two]; simp only [Finset.sum_filter]
    rw [← e_rk.sum_comp, ← e_rk.sum_comp, Fin.sum_univ_two, Fin.sum_univ_two]
    change ((if κ 0 ≤ j₀.1 then s (e (j₀, 0)) ^ 2 else 0) +
        (if κ 0 ≤ j₁.1 then s (e (j₁, 0)) ^ 2 else 0)) +
      ((if κ 1 ≤ j₀.1 then s (e (j₀, 1)) ^ 2 else 0) +
        (if κ 1 ≤ j₁.1 then s (e (j₁, 1)) ^ 2 else 0)) + 1 = 5
    rw [hκ0, hκ1, hj₀_val, hj₁_val, hs00, hs10, hs01, hs11]; norm_num
  exact ⟨hAQ_ne, hγ_eq, hK_eq, herr_svdii⟩

/-- **Complex Intended-Domain Non-Vacuity & Strict Improvement Chain**: on
`A = hosvdBenchmarkTensor`, `U₁ = 1`, `U₂ = 1`, and `U₃ = 1` simultaneously realize exact SVDs of
all three mode unfoldings, `Q = takeColsMat U₃ (by decide : 2 ≤ 3)` satisfies `mode3Prod A Qᴴ ≠ 0`,
positive mode-`3` residual (`1`), and `projRank Q A = 2`, and at `(k₁, k₂, p) = (1, 1, 2)` the
energy-matched `⋆_{Q^H}'`-SVDII (`γ = 20 / 29`, `K = 2`), rank-`1` `⋆_{Q^H}'`-SVD, and
`(1, 1, 2)`-truncated HOSVD achieve the strict Frobenius error chain `0 < √5 < √10 < √14`. -/
theorem exists_complex_benchmark_projSVD_lt_truncatedHOSVD :
    ∃ (S₁ : Matrix (Fin 2) (Fin 6) ℂ) (V₁ : Matrix (Fin 6) (Fin 6) ℂ)
      (S₂ : Matrix (Fin 2) (Fin 6) ℂ) (V₂ : Matrix (Fin 6) (Fin 6) ℂ)
      (S₃ : Matrix (Fin 3) (Fin 4) ℂ) (V₃ : Matrix (Fin 4) (Fin 4) ℂ)
      (U S V : Tensor3 2 2 3 ℂ),
      let A := hosvdBenchmarkTensor
      let U₁ : Matrix (Fin 2) (Fin 2) ℂ := 1; let U₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
      let U₃ : Matrix (Fin 3) (Fin 3) ℂ := 1
      let hk₁ : 1 ≤ 2 := (by decide); let hk₂ : 1 ≤ 2 := (by decide); let hp : 2 ≤ 3 := (by decide)
      let Q := takeColsMat U₃ hp
      let γ := tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)) Qᴴ) ^ 2 /
        tensorFrobNorm (mode3Prod A Qᴴ) ^ 2
      let K := projEnergyCutoff Q A γ; let κ := projGlobalSliceRanks Q A K
      let A_svdii := projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)
      let A_svd := projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)
      let A_hosvd := truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp
      (A 0 0 0).im ≠ 0 ∧ IsMatrixSVD (mode1Unfold A) U₁ S₁ V₁ ∧
        IsMatrixSVD (mode2Unfold A) U₂ S₂ V₂ ∧ IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃ ∧
        IsOrderedProjSVD Q A U S V ∧ projRank Q A = 2 ∧ mode3Prod A Qᴴ ≠ 0 ∧ γ = 20 / 29 ∧
        K = 2 ∧ tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) ^ 2 = 1 ∧
        tensorFrobNorm (A - A_svdii) ^ 2 = 5 ∧ tensorFrobNorm (A - A_svd) ^ 2 = 10 ∧
        tensorFrobNorm (A - A_hosvd) ^ 2 = 14 ∧ 0 < tensorFrobNorm (A - A_svdii) ∧
        tensorFrobNorm (A - A_svdii) < tensorFrobNorm (A - A_svd) ∧
        tensorFrobNorm (A - A_svd) < tensorFrobNorm (A - A_hosvd) := by
  let hk₁ : 1 ≤ 2 := (by decide); let hk₂ : 1 ≤ 2 := (by decide); let hp : 2 ≤ 3 := (by decide)
  let Q : Matrix (Fin 3) (Fin 2) ℂ := takeColsMat (1 : Matrix (Fin 3) (Fin 3) ℂ) hp
  have hI3 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ stiefelSet 3 3 ℂ := by simp [mem_stiefelSet_iff]
  have hQ : Q ∈ stiefelSet 3 2 ℂ := takeColsMat_mem_stiefelSet hI3 hp
  obtain ⟨S₁, V₁, S₂, V₂, S₃, V₃, hSVD₁, hSVD₂, hSVD₃⟩ := exists_modeSVDs_hosvdBenchmarkTensor
  obtain ⟨U, S, V, hSVD, htube0_sq, htube1_sq, hSQ_val⟩ :=
    exists_orderedProjSVD_hosvdBenchmarkTensor
  have hrank : projRank Q hosvdBenchmarkTensor = 2 := by
    rw [← svdTubeRank_eq_projRank hQ hSVD, svdTubeRank_def]
    have hfilt : (Finset.univ.filter fun j : Fin (min 2 2) ↦
        0 < tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left 2 2) j)
          (Fin.castLE (min_le_right 2 2) j))) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; fin_cases j
      · change 0 < tensorFrobNorm (tubeFiber S 0 0)
        exact lt_of_le_of_ne (tensorFrobNorm_nonneg _)
          (Ne.symm fun h0 ↦ by rw [h0] at htube0_sq; norm_num at htube0_sq)
      · change 0 < tensorFrobNorm (tubeFiber S 1 1)
        exact lt_of_le_of_ne (tensorFrobNorm_nonneg _)
          (Ne.symm fun h0 ↦ by rw [h0] at htube1_sq; norm_num at htube1_sq)
    rw [hfilt]; decide
  have horth_sq : tensorFrobNorm (mode3Prod hosvdBenchmarkTensor (1 - Q * Qᴴ)) ^ 2 = 1 := by
    have horth_eq : mode3Prod hosvdBenchmarkTensor (1 - Q * Qᴴ) =
        fun i j l ↦ if i = 1 ∧ j = 0 ∧ l = 2 then 1 else 0 := by
      funext i j l; rw [mode3Prod_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    rw [horth_eq, tensorFrobNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  obtain ⟨hAQ_ne, hγ_eq, hK_eq, herr_svdii⟩ :=
    svdii_hosvdBenchmarkTensor (hk₁ := hk₁) (hk₂ := hk₂) hSVD hSQ_val hrank horth_sq
  have herr_proj :
      tensorFrobNorm (hosvdBenchmarkTensor -
        projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)) ^ 2 = 10 := by
    rw [tensorFrobNorm_sub_projTruncatedSVD_sq_min hQ hSVD (min_le_min hk₁ hk₂), horth_sq,
      Finset.sum_filter]
    change (∑ a : Fin 2, if 1 ≤ a.1 then tensorFrobNorm (tubeFiber S a a) ^ 2 else 0) + 1 = 10
    rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]; rw [htube1_sq]; norm_num
  have herr_hosvd :
      tensorFrobNorm (hosvdBenchmarkTensor -
        truncatedHOSVD hosvdBenchmarkTensor 1 1 1 hk₁ hk₂ hp) ^ 2 = 14 := by
    have hhosvd_eq : truncatedHOSVD hosvdBenchmarkTensor 1 1 1 hk₁ hk₂ hp =
        fun i j l ↦ if i = 0 ∧ j = 0 ∧ l = 0 then 4 * Complex.I else 0 := by
      rw [truncatedHOSVD_eq_mode_proj]; funext i j l; rw [mode3Prod_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [mode2Prod_apply, mode1Prod_apply, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.one_apply]
    rw [hhosvd_eq, tensorFrobNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Pi.sub_apply]; simp; norm_num
  let γ := tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)) Qᴴ) ^ 2 /
    tensorFrobNorm (mode3Prod hosvdBenchmarkTensor Qᴴ) ^ 2
  let K := projEnergyCutoff Q hosvdBenchmarkTensor γ
  let κ := projGlobalSliceRanks Q hosvdBenchmarkTensor K
  let A_svdii := projMultiTruncatedSVD Q U S V κ
    (fun i ↦ projGlobalSliceRanks_le_min Q hosvdBenchmarkTensor K i)
  have hpos_svdii : 0 < tensorFrobNorm (hosvdBenchmarkTensor - A_svdii) :=
    lt_of_le_of_ne (tensorFrobNorm_nonneg _)
      (Ne.symm fun h0 ↦ by rw [h0] at herr_svdii; norm_num at herr_svdii)
  have hlt_svdii : tensorFrobNorm (hosvdBenchmarkTensor - A_svdii) <
      tensorFrobNorm (hosvdBenchmarkTensor - projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)) :=
    (pow_lt_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _) two_ne_zero).mp
      (by linarith)
  have hlt_svd :
      tensorFrobNorm (hosvdBenchmarkTensor - projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)) <
        tensorFrobNorm (hosvdBenchmarkTensor -
          truncatedHOSVD hosvdBenchmarkTensor 1 1 1 hk₁ hk₂ hp) :=
    (pow_lt_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _) two_ne_zero).mp
      (by linarith)
  exact ⟨S₁, V₁, S₂, V₂, S₃, V₃, U, S, V, by simp, hSVD₁, hSVD₂, hSVD₃, hSVD, hrank, hAQ_ne,
    hγ_eq, hK_eq, horth_sq, herr_svdii, herr_proj, herr_hosvd, hpos_svdii, hlt_svdii, hlt_svd⟩

end ComplexBenchmark

end Papers.arxiv_2409_19402
