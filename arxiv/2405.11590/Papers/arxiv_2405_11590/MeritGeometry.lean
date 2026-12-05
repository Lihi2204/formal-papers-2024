module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v1), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Papers.arxiv_2405_11590.Defs

import PaperLib.LinearAlgebra.Matrix.Substochastic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Safety-Region Geometry, Polar Projection, and Spectral Radius Bounds (`arXiv:2405.11590v1`)

This module establishes the geometric, spectral, and metric-projection foundations on the Stiefel
$\epsilon$-safety neighborhood $\mathrm{St}(d,r)^\epsilon$ together with the nonnegative matrix
spectral-radius comparison criteria from the Appendix of `arXiv:2405.11590v1` (`appendix.tex`,
lines 4–49):

## Main declarations

* Topology and boundedness of `safetyRegion`: `nonneg_of_mem_safetyRegion`,
  `frobenius_norm_sq_le_of_mem_safetyRegion`, `safetyRegion_subset_closedBall`,
  `isClosed_safetyRegion`, `isCompact_safetyRegion`.
* Full rank, singular values, spectral norm, and Frobenius stretch bounds:
  `rank_eq_and_le_of_mem_safetyRegion`, `singularValue_mem_Icc_of_mem_safetyRegion`,
  `spectralNorm_le_sqrt_of_mem_safetyRegion`, `spectralNorm_le_one_add_of_mem_safetyRegion`,
  `sqrt_le_spectralNorm_of_mem_safetyRegion`, `one_sub_le_spectralNorm_of_mem_safetyRegion`,
  `mul_frobenius_norm_ge_sqrt_of_mem_safetyRegion`,
  `mul_frobenius_norm_ge_one_sub_of_mem_safetyRegion`,
  `mul_frobenius_norm_le_sqrt_of_mem_safetyRegion`,
  `mul_frobenius_norm_le_one_add_of_mem_safetyRegion`.
* Polar projection `projStiefel`, Gram-defect comparisons, and Procrustes contraction:
  `projStiefel_eq_self_of_mem_stiefel`,
  `metricProjSet_eq_singleton_projStiefel_of_mem_safetyRegion`,
  `projStiefel_mem_stiefel_of_mem_safetyRegion`, `norm_sub_projStiefel_le_of_mem_stiefel`,
  `exists_thinSVD_and_projStiefel_of_mem_safetyRegion`,
  `mul_norm_sub_projStiefel_le_norm_gram_sub_one`, `norm_sub_projStiefel_le_norm_gram_sub_one`,
  `norm_gram_sub_one_le_mul_norm_sub_projStiefel`, `frobenius_dist_sq_ge_projStiefel_add`,
  `norm_projStiefel_sub_le_sqrt_two`.
* Nonnegative matrix Perron-root bounds: `perronRoot_le_of_pos_mulVec_le`,
  `perronRoot_lt_one_of_pos_mulVec_lt`.

## Source correspondence

* Safety-region singular values and spectral-norm bounds (`appendix.tex:4-7`):
  `rank_eq_and_le_of_mem_safetyRegion`, `singularValue_mem_Icc_of_mem_safetyRegion`,
  `spectralNorm_le_sqrt_of_mem_safetyRegion`, `spectralNorm_le_one_add_of_mem_safetyRegion`,
  `one_sub_le_spectralNorm_of_mem_safetyRegion`, `mul_frobenius_norm_ge_sqrt_of_mem_safetyRegion`,
  `mul_frobenius_norm_ge_one_sub_of_mem_safetyRegion`.
* Polar projection distance vs. orthogonality residual (`appendix.tex:36-41`):
  `norm_sub_projStiefel_le_norm_gram_sub_one`, `mul_norm_sub_projStiefel_le_norm_gram_sub_one`,
  `norm_gram_sub_one_le_mul_norm_sub_projStiefel`, `frobenius_dist_sq_ge_projStiefel_add`,
  `norm_projStiefel_sub_le_sqrt_two`.
* Nonnegative matrix spectral radius bounds (`appendix.tex:47-49`):
  `perronRoot_lt_one_of_pos_mulVec_lt`, `perronRoot_le_of_pos_mulVec_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Boundedness, Closedness, and Compactness of the Safety Region -/

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]

private lemma abs_entry_le_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, frobenius_norm_sq_eq_sum_sq]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))
      (Finset.mem_univ i))

/-- Any safety margin $\epsilon$ admitting a matrix $x \in \mathrm{St}(d,r)^\epsilon$ is
nonnegative. -/
theorem nonneg_of_mem_safetyRegion {d r : ℕ} {ε : ℝ} {x : Matrix (Fin d) (Fin r) ℝ}
    (hx : x ∈ safetyRegion d r ε) : 0 ≤ ε := by
  exact (norm_nonneg _).trans (mem_safetyRegion_iff.mp hx)

/-- Every matrix $x \in \mathrm{St}(d,r)^\epsilon$ satisfies
$\|x\|_{\mathrm{F}}^2 \le r(1 + \epsilon)$. -/
theorem frobenius_norm_sq_le_of_mem_safetyRegion {d r : ℕ} {ε : ℝ}
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖x‖ ^ 2 ≤ (r : ℝ) * (1 + ε) := by
  rw [mem_safetyRegion_iff] at hx
  set D : Matrix (Fin r) (Fin r) ℝ := xᵀ * x - 1
  rw [frobenius_norm_sq_eq_trace, Matrix.trace]
  calc ∑ j : Fin r, (xᵀ * x).diag j
      = ∑ j : Fin r, (1 + D j j) := Finset.sum_congr rfl fun j _ ↦ by simp [D]
    _ ≤ ∑ _ : Fin r, (1 + ε) := Finset.sum_le_sum fun j _ ↦ by
        have h := (le_abs_self (D j j)).trans ((abs_entry_le_frobenius_norm D j j).trans hx)
        linarith
    _ = (r : ℝ) * (1 + ε) := by simp; ring

/-- The safety region $\mathrm{St}(d,r)^\epsilon$ is contained in the closed Frobenius ball of
radius $\sqrt{r(1 + \max(\epsilon, 0))}$ around $0$. -/
theorem safetyRegion_subset_closedBall (d r : ℕ) (ε : ℝ) :
    safetyRegion d r ε ⊆ Metric.closedBall 0 (Real.sqrt (r * (1 + max ε 0))) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ((frobenius_norm_sq_le_of_mem_safetyRegion hx).trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith [le_max_left ε 0]) (Nat.cast_nonneg r)

/-- The safety region $\mathrm{St}(d,r)^\epsilon$ is closed in $\mathbb{R}^{d \times r}$. -/
theorem isClosed_safetyRegion (d r : ℕ) (ε : ℝ) : IsClosed (safetyRegion d r ε) := by
  rw [safetyRegion_def]
  exact isClosed_le
    ((continuous_id.matrix_transpose.matrix_mul continuous_id).sub continuous_const).norm
    continuous_const

/-- The safety region $\mathrm{St}(d,r)^\epsilon$ is compact in $\mathbb{R}^{d \times r}$. -/
theorem isCompact_safetyRegion (d r : ℕ) (ε : ℝ) : IsCompact (safetyRegion d r ε) := by
  exact (isCompact_closedBall (0 : Matrix (Fin d) (Fin r) ℝ)
    (Real.sqrt (r * (1 + max ε 0)))).of_isClosed_subset
    (isClosed_safetyRegion d r ε) (safetyRegion_subset_closedBall d r ε)

/-! ### 2. Full Rank, Thin SVD, and Singular Value Bounds on the Safety Region -/

/-- Whenever $\epsilon < 1$, every $x \in \mathrm{St}(d,r)^\epsilon$ has full column rank
$\mathrm{rank}(x) = r$ and therefore $r \le d$. -/
theorem rank_eq_and_le_of_mem_safetyRegion {d r : ℕ} {ε : ℝ} (hε : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    x.rank = r ∧ r ≤ d := by
  rw [mem_safetyRegion_iff] at hx
  have hrank : x.rank = r := by
    rw [show (x.rank = r) ↔ x.rank = Fintype.card (Fin r) by rw [Fintype.card_fin],
      Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot]
    by_contra hker
    obtain ⟨v, hv_ker, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hker
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hxv : x *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv_ker)
    have hgram_v : (xᵀ * x - 1).toEuclideanLin v = -v := by
      ext j
      change ((xᵀ * x - 1) *ᵥ v.ofLp) j = -v.ofLp j
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hxv, Matrix.mulVec_zero, Matrix.one_mulVec,
        zero_sub, Pi.neg_apply]
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm (xᵀ * x - 1) v
    rw [hgram_v, norm_neg] at h1
    have h2 : Matrix.spectralNorm (xᵀ * x - 1) ≤ ε :=
      (Matrix.spectralNorm_le_frobenius_norm (xᵀ * x - 1)).trans hx
    have h3 : ‖v‖ ≤ ε * ‖v‖ := h1.trans (mul_le_mul_of_nonneg_right h2 hv_pos.le)
    have h4 : ε * ‖v‖ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hε hv_pos
    linarith
  refine ⟨hrank, ?_⟩
  have hle := x.rank_le_card_height
  rwa [hrank, Fintype.card_fin] at hle

private lemma exists_thinSVD_fin_of_le {d r : ℕ} (hrd : r ≤ d) (x : Matrix (Fin d) (Fin r) ℝ) :
    ∃ (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧
      x = U * Matrix.diagonal (fun k : Fin r ↦ x.singularValue k) * Vᵀ := by
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin d) := by simpa using hrd
  obtain ⟨U₀, V₀, hU₀, hV₀, hV₀Vt, hx₀, _⟩ := Matrix.exists_thinSVD_of_card_le hcard x
  let e : Fin (Fintype.card (Fin r)) ≃ Fin r := finCongr (Fintype.card_fin r)
  let U : Matrix (Fin d) (Fin r) ℝ := U₀.submatrix id e.symm
  let V : Matrix (Fin r) (Fin r) ℝ := V₀.submatrix id e.symm
  have hU : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| Matrix.ext fun k₁ k₂ ↦ by
    have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU₀) (e.symm k₁)) (e.symm k₂)
    simpa [U, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
  have hV : V.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| Matrix.ext fun k₁ k₂ ↦ by
    have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hV₀) (e.symm k₁)) (e.symm k₂)
    simpa [V, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
  have hVVt : V * Vᵀ = 1 := Matrix.ext fun j₁ j₂ ↦ by
    have h := congr_fun (congr_fun hV₀Vt j₁) j₂
    rw [Matrix.mul_apply] at h ⊢; rw [← h]
    exact e.symm.sum_comp fun k ↦ V₀ j₁ k * V₀ j₂ k
  have hx : x = U * Matrix.diagonal (fun k : Fin r ↦ x.singularValue k) * Vᵀ := by
    conv_lhs => rw [hx₀]
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, U, V, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.singularValue_def]
    exact (e.symm.sum_comp fun k ↦
      U₀ i k * x.toEuclideanLin.singularValues k * V₀ j k).symm
  exact ⟨U, V, hU, hV, hVVt, hx⟩

private lemma frobenius_norm_sq_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ k : n, d k ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ (sq (d k)).symm

private lemma gram_sub_one_eq_of_thinSVD {d r : ℕ} {x : Matrix (Fin d) (Fin r) ℝ}
    {U : Matrix (Fin d) (Fin r) ℝ} {V : Matrix (Fin r) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hVVt : V * Vᵀ = 1) (hx : x = U * Matrix.diagonal σ * Vᵀ) :
    xᵀ * x - 1 = V * Matrix.diagonal (fun k : Fin r ↦ σ k ^ 2 - 1) * Vᵀ := by
  have hxt_x : xᵀ * x = V * Matrix.diagonal (fun k : Fin r ↦ σ k ^ 2) * Vᵀ := by
    rw [hx, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.diagonal_transpose]
    calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ)
        = V * (Matrix.diagonal σ * ((Uᵀ * U) * Matrix.diagonal σ)) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
          rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]
      _ = V * Matrix.diagonal (fun k : Fin r ↦ σ k ^ 2) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal,
            show (fun i ↦ σ i * σ i) = fun k ↦ σ k ^ 2 from funext fun k ↦ (sq (σ k)).symm]
  have hone : (1 : Matrix (Fin r) (Fin r) ℝ) =
      V * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) * Vᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hVVt]
  rw [hxt_x, hone, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

private lemma norm_sq_gram_sub_one_of_thinSVD {d r : ℕ} {x : Matrix (Fin d) (Fin r) ℝ}
    {U : Matrix (Fin d) (Fin r) ℝ} {V : Matrix (Fin r) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hVVt : V * Vᵀ = 1)
    (hx : x = U * Matrix.diagonal σ * Vᵀ) :
    ‖xᵀ * x - 1‖ ^ 2 = ∑ k : Fin r, (σ k ^ 2 - 1) ^ 2 := by
  rw [gram_sub_one_eq_of_thinSVD hU hVVt hx, hV.frobenius_norm_mul_transpose_right,
    hV.frobenius_norm_mul_left_eq, frobenius_norm_sq_diagonal]

private lemma sqrt_one_add_le {ε : ℝ} (hε0 : 0 ≤ ε) : Real.sqrt (1 + ε) ≤ 1 + ε := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp ?_
  rw [Real.sq_sqrt (by linarith)]; nlinarith

private lemma one_sub_le_sqrt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 - ε ≤ Real.sqrt (1 - ε) := by
  refine (sq_le_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by linarith)]; nlinarith

/-- For $\epsilon < 1$ and $x \in \mathrm{St}(d,r)^\epsilon$, every singular value $\sigma_k(x)$
($k \in \mathrm{Fin}\,r$) lies in $[\sqrt{1 - \epsilon}, \sqrt{1 + \epsilon}]$
(Appendix Lemma 6.1, `appendix.tex:4-6`). -/
theorem singularValue_mem_Icc_of_mem_safetyRegion {d r : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) (k : Fin r) :
    Real.sqrt (1 - ε) ≤ x.singularValue k ∧ x.singularValue k ≤ Real.sqrt (1 + ε) := by
  obtain ⟨U, V, hU, hV, hVVt, hx_svd⟩ :=
    exists_thinSVD_fin_of_le (rank_eq_and_le_of_mem_safetyRegion hε1 hx).2 x
  have hgram_sq := norm_sq_gram_sub_one_of_thinSVD hU hV hVVt hx_svd
  have hk_sq : (x.singularValue k ^ 2 - 1) ^ 2 ≤ ε ^ 2 := by
    have hle : (x.singularValue k ^ 2 - 1) ^ 2 ≤ ‖xᵀ * x - 1‖ ^ 2 := by
      rw [hgram_sq]
      exact Finset.single_le_sum (f := fun j : Fin r ↦ (x.singularValue j ^ 2 - 1) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    exact hle.trans (pow_le_pow_left₀ (norm_nonneg _) (mem_safetyRegion_iff.mp hx) 2)
  have habs : |x.singularValue k ^ 2 - 1| ≤ ε :=
    (sq_le_sq₀ (abs_nonneg _) (nonneg_of_mem_safetyRegion hx)).mp (by rwa [sq_abs])
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  have hσ_nn : 0 ≤ x.singularValue k := x.singularValue_nonneg k
  exact ⟨by rw [← Real.sqrt_sq hσ_nn]; exact Real.sqrt_le_sqrt (by linarith),
    by rw [← Real.sqrt_sq hσ_nn]; exact Real.sqrt_le_sqrt (by linarith)⟩

/-- For $\epsilon < 1$ and $x \in \mathrm{St}(d,r)^\epsilon$, the spectral norm satisfies
$\|x\|_2 \le \sqrt{1 + \epsilon}$. -/
theorem spectralNorm_le_sqrt_of_mem_safetyRegion {d r : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    Matrix.spectralNorm x ≤ Real.sqrt (1 + ε) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [show x = 0 from Matrix.ext fun _ j ↦ Fin.elim0 j, Matrix.spectralNorm_zero]
    exact Real.sqrt_nonneg _
  · rw [← Matrix.singularValue_zero_eq_spectralNorm]
    exact (singularValue_mem_Icc_of_mem_safetyRegion hε1 hx ⟨0, hr⟩).2

/-- For $\epsilon < 1$ and $x \in \mathrm{St}(d,r)^\epsilon$, the spectral norm satisfies the
linearized upper bound $\|x\|_2 \le 1 + \epsilon$. -/
theorem spectralNorm_le_one_add_of_mem_safetyRegion {d r : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    Matrix.spectralNorm x ≤ 1 + ε := by
  exact (spectralNorm_le_sqrt_of_mem_safetyRegion hε1 hx).trans
    (sqrt_one_add_le (nonneg_of_mem_safetyRegion hx))

/-- When $1 \le r$ and $\epsilon < 1$, every $x \in \mathrm{St}(d,r)^\epsilon$ satisfies
$\sqrt{1 - \epsilon} \le \|x\|_2$. -/
theorem sqrt_le_spectralNorm_of_mem_safetyRegion {d r : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    Real.sqrt (1 - ε) ≤ Matrix.spectralNorm x := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm]
  exact (singularValue_mem_Icc_of_mem_safetyRegion hε1 hx ⟨0, hr⟩).1

/-- When $1 \le r$ and $\epsilon < 1$, every $x \in \mathrm{St}(d,r)^\epsilon$ satisfies the
linearized lower bound $1 - \epsilon \le \|x\|_2$. -/
theorem one_sub_le_spectralNorm_of_mem_safetyRegion {d r : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    1 - ε ≤ Matrix.spectralNorm x := by
  exact (one_sub_le_sqrt (nonneg_of_mem_safetyRegion hx) hε1).trans
    (sqrt_le_spectralNorm_of_mem_safetyRegion hr hε1 hx)

/-- Left multiplication by $x \in \mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$) expands Frobenius
norms by at least $\sqrt{1 - \epsilon}$:
$\sqrt{1 - \epsilon}\,\|M\|_{\mathrm{F}} \le \|x M\|_{\mathrm{F}}$. -/
theorem mul_frobenius_norm_ge_sqrt_of_mem_safetyRegion {d r p : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) (M : Matrix (Fin r) (Fin p) ℝ) :
    Real.sqrt (1 - ε) * ‖M‖ ≤ ‖x * M‖ := by
  obtain ⟨U, V, hU, hV, hVVt, hx_svd⟩ :=
    exists_thinSVD_fin_of_le (rank_eq_and_le_of_mem_safetyRegion hε1 hx).2 x
  set σ : Fin r → ℝ := fun k ↦ x.singularValue k
  set N : Matrix (Fin r) (Fin p) ℝ := Vᵀ * M
  have hM_norm : ‖M‖ = ‖N‖ := by
    have hVN : V * N = M := by rw [← Matrix.mul_assoc, hVVt, Matrix.one_mul]
    rw [← hVN, hV.frobenius_norm_mul_left_eq]
  have hxM_norm : ‖x * M‖ = ‖Matrix.diagonal σ * N‖ := by
    rw [show x * M = U * (Matrix.diagonal σ * N) by simp only [hx_svd, N, Matrix.mul_assoc],
      hU.frobenius_norm_mul_left_eq]
  rw [hM_norm, hxM_norm]
  refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - ε), frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.diagonal_mul, mul_pow]
  have hσk : 1 - ε ≤ σ k ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (singularValue_mem_Icc_of_mem_safetyRegion hε1 hx k).1 2
    rwa [Real.sq_sqrt (by linarith : 0 ≤ 1 - ε)] at hsq
  exact mul_le_mul_of_nonneg_right hσk (sq_nonneg _)

/-- Linearized lower Frobenius stretch bound on $\mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$):
$(1 - \epsilon)\|M\|_{\mathrm{F}} \le \|x M\|_{\mathrm{F}}$. -/
theorem mul_frobenius_norm_ge_one_sub_of_mem_safetyRegion {d r p : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) (M : Matrix (Fin r) (Fin p) ℝ) :
    (1 - ε) * ‖M‖ ≤ ‖x * M‖ := by
  exact (mul_le_mul_of_nonneg_right
    (one_sub_le_sqrt (nonneg_of_mem_safetyRegion hx) hε1) (norm_nonneg M)).trans
    (mul_frobenius_norm_ge_sqrt_of_mem_safetyRegion hε1 hx M)

/-- Upper Frobenius stretch bound on $\mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$):
$\|x M\|_{\mathrm{F}} \le \sqrt{1 + \epsilon}\,\|M\|_{\mathrm{F}}$. -/
theorem mul_frobenius_norm_le_sqrt_of_mem_safetyRegion {d r p : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) (M : Matrix (Fin r) (Fin p) ℝ) :
    ‖x * M‖ ≤ Real.sqrt (1 + ε) * ‖M‖ := by
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul x M).trans
    (mul_le_mul_of_nonneg_right (spectralNorm_le_sqrt_of_mem_safetyRegion hε1 hx) (norm_nonneg M))

/-- Linearized upper Frobenius stretch bound on $\mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$):
$\|x M\|_{\mathrm{F}} \le (1 + \epsilon)\|M\|_{\mathrm{F}}$. -/
theorem mul_frobenius_norm_le_one_add_of_mem_safetyRegion {d r p : ℕ} {ε : ℝ} (hε1 : ε < 1)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) (M : Matrix (Fin r) (Fin p) ℝ) :
    ‖x * M‖ ≤ (1 + ε) * ‖M‖ := by
  exact (Matrix.frobenius_norm_mul_le_spectralNorm_mul x M).trans
    (mul_le_mul_of_nonneg_right
      (spectralNorm_le_one_add_of_mem_safetyRegion hε1 hx) (norm_nonneg M))

/-! ### 3. Polar Projection `projStiefel`, Gram Defect Bounds, and Procrustes Contraction -/

/-- The polar Stiefel projection fixes every point of `Matrix.stiefelMatrixSet (Fin d) (Fin r)`. -/
theorem projStiefel_eq_self_of_mem_stiefel {d r : ℕ} {x : Matrix (Fin d) (Fin r) ℝ}
    (hx : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) : projStiefel x = x := by
  have hrank : x.rank = Fintype.card (Fin r) := (Matrix.mem_stiefelMatrixSet_iff.mp hx).rank_eq_card
  have hmem : x ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin r)) x :=
    NormedSpace.self_mem_metricProjSet hx
  rw [Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank, ← projStiefel_def,
    Set.mem_singleton_iff] at hmem
  exact hmem.symm

/-- For $\epsilon < 1$ and $x \in \mathrm{St}(d,r)^\epsilon$, the Frobenius metric projection set of
$x$ onto `Matrix.stiefelMatrixSet (Fin d) (Fin r)` is the singleton `{projStiefel x}`. -/
theorem metricProjSet_eq_singleton_projStiefel_of_mem_safetyRegion {d r : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin r)) x = {projStiefel x} := by
  have hrank : x.rank = Fintype.card (Fin r) :=
    (Fintype.card_fin r).symm ▸ (rank_eq_and_le_of_mem_safetyRegion hε1 hx).1
  rw [projStiefel_def, Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank]

/-- For $\epsilon < 1$ and $x \in \mathrm{St}(d,r)^\epsilon$, `projStiefel x` belongs to
`Matrix.stiefelMatrixSet (Fin d) (Fin r)`. -/
theorem projStiefel_mem_stiefel_of_mem_safetyRegion {d r : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    projStiefel x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) := by
  refine NormedSpace.metricProjSet_subset _ x ?_
  rw [metricProjSet_eq_singleton_projStiefel_of_mem_safetyRegion hε1 hx]
  exact Set.mem_singleton _

/-- For $\epsilon < 1$ and $x \in \mathrm{St}(d,r)^\epsilon$, `projStiefel x` minimizes Frobenius
distance to $x$ over all $y \in \mathrm{St}(d,r)$. -/
theorem norm_sub_projStiefel_le_of_mem_stiefel {d r : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε)
    {y : Matrix (Fin d) (Fin r) ℝ} (hy : y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    ‖x - projStiefel x‖ ≤ ‖x - y‖ := by
  have hmem :
      projStiefel x ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin r)) x := by
    rw [metricProjSet_eq_singleton_projStiefel_of_mem_safetyRegion hε1 hx]
    exact Set.mem_singleton _
  simpa only [dist_eq_norm] using
    ((NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨y, hy⟩).mp hmem).2 y hy

/-- Joint thin-SVD and polar-factor decomposition on $\mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$):
there exist $U \in \mathrm{St}(d,r)$ and orthogonal $V \in \mathbb{R}^{r \times r}$ with
$\sigma_k(x) > 0$, $x = U\,\mathrm{diag}(\sigma(x))\,V^\top$, and
$\mathrm{Proj}_{\mathrm{St}}(x) = U V^\top$. -/
theorem exists_thinSVD_and_projStiefel_of_mem_safetyRegion {d r : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ∃ (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin r) ℝ),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧
      (∀ k : Fin r, 0 < x.singularValue k) ∧
      x = U * Matrix.diagonal (fun k : Fin r ↦ x.singularValue k) * Vᵀ ∧
      projStiefel x = U * Vᵀ := by
  obtain ⟨hrank, hrd⟩ := rank_eq_and_le_of_mem_safetyRegion hε1 hx
  obtain ⟨U, V, hU, hV, hVVt, hx_svd⟩ := exists_thinSVD_fin_of_le hrd x
  have hpos : ∀ k : Fin r, 0 < x.singularValue k := fun k ↦
    Matrix.singularValue_pos_of_lt_rank (by omega)
  have hUV_mem := Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt
    (fun k ↦ (hpos k).le) hx_svd
  rw [metricProjSet_eq_singleton_projStiefel_of_mem_safetyRegion hε1 hx,
    Set.mem_singleton_iff] at hUV_mem
  exact ⟨U, V, hU, hV, hVVt, hpos, hx_svd, hUV_mem.symm⟩

private lemma norm_sq_sub_mul_transpose_of_thinSVD {d r : ℕ} {x : Matrix (Fin d) (Fin r) ℝ}
    {U : Matrix (Fin d) (Fin r) ℝ} {V : Matrix (Fin r) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hx : x = U * Matrix.diagonal σ * Vᵀ) :
    ‖x - U * Vᵀ‖ ^ 2 = ∑ k : Fin r, (σ k - 1) ^ 2 := by
  have hdiff : x - U * Vᵀ = U * Matrix.diagonal (fun k : Fin r ↦ σ k - 1) * Vᵀ := by
    have hUV : U * Vᵀ = U * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) * Vᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one]
    rw [hx, hUV, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hdiff, hV.frobenius_norm_mul_transpose_right, hU.frobenius_norm_mul_left_eq,
    frobenius_norm_sq_diagonal]

/-- Strengthened lower comparison on $\mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$):
$(2 - \epsilon)\|x - \mathrm{Proj}_{\mathrm{St}}(x)\|_{\mathrm{F}} \le
\|x^\top x - I_r\|_{\mathrm{F}}$. -/
theorem mul_norm_sub_projStiefel_le_norm_gram_sub_one {d r : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    (2 - ε) * ‖x - projStiefel x‖ ≤ ‖xᵀ * x - 1‖ := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx
  obtain ⟨U, V, hU, hV, hVVt, _, hx_svd, hproj⟩ :=
    exists_thinSVD_and_projStiefel_of_mem_safetyRegion hε1 hx
  refine (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mp ?_
  rw [mul_pow, hproj, norm_sq_sub_mul_transpose_of_thinSVD hU hV hx_svd,
    norm_sq_gram_sub_one_of_thinSVD hU hV hVVt hx_svd, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hσ_ge : 1 - ε ≤ x.singularValue k :=
    (one_sub_le_sqrt hε0 hε1).trans (singularValue_mem_Icc_of_mem_safetyRegion hε1 hx k).1
  calc (2 - ε) ^ 2 * (x.singularValue k - 1) ^ 2
      ≤ (x.singularValue k + 1) ^ 2 * (x.singularValue k - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
    _ = (x.singularValue k ^ 2 - 1) ^ 2 := by ring

/-- For $\epsilon < 1$ and $x \in \mathrm{St}(d,r)^\epsilon$, the Frobenius distance to the Stiefel
manifold is bounded by the orthogonality residual:
$\|x - \mathrm{Proj}_{\mathrm{St}}(x)\|_{\mathrm{F}} \le \|x^\top x - I_r\|_{\mathrm{F}}$
(`lemma:proj_dist`, `\eqref{ineq:two_distances}`, Appendix Lemma 6.4, `appendix.tex:36-41`). -/
theorem norm_sub_projStiefel_le_norm_gram_sub_one {d r : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖x - projStiefel x‖ ≤ ‖xᵀ * x - 1‖ := by
  have h := mul_norm_sub_projStiefel_le_norm_gram_sub_one hε1 hx
  nlinarith [norm_nonneg (x - projStiefel x)]

/-- Converse upper comparison on $\mathrm{St}(d,r)^\epsilon$ ($\epsilon < 1$):
$\|x^\top x - I_r\|_{\mathrm{F}} \le
(2 + \epsilon)\|x - \mathrm{Proj}_{\mathrm{St}}(x)\|_{\mathrm{F}}$. -/
theorem norm_gram_sub_one_le_mul_norm_sub_projStiefel {d r : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε) :
    ‖xᵀ * x - 1‖ ≤ (2 + ε) * ‖x - projStiefel x‖ := by
  have hε0 : 0 ≤ ε := nonneg_of_mem_safetyRegion hx
  obtain ⟨U, V, hU, hV, hVVt, _, hx_svd, hproj⟩ :=
    exists_thinSVD_and_projStiefel_of_mem_safetyRegion hε1 hx
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp ?_
  rw [mul_pow, hproj, norm_sq_sub_mul_transpose_of_thinSVD hU hV hx_svd,
    norm_sq_gram_sub_one_of_thinSVD hU hV hVVt hx_svd, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hσ_le : x.singularValue k ≤ 1 + ε :=
    (singularValue_mem_Icc_of_mem_safetyRegion hε1 hx k).2.trans (sqrt_one_add_le hε0)
  have hσ_nn : 0 ≤ x.singularValue k := x.singularValue_nonneg k
  calc (x.singularValue k ^ 2 - 1) ^ 2
      = (x.singularValue k + 1) ^ 2 * (x.singularValue k - 1) ^ 2 := by ring
    _ ≤ (2 + ε) ^ 2 * (x.singularValue k - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)

/-- Quantitative Pythagorean-Procrustes distance decomposition on $\mathrm{St}(d,r)^\epsilon$
($\epsilon < 1$): for every $y \in \mathrm{St}(d,r)$,
$\|x - \mathrm{Proj}_{\mathrm{St}}(x)\|_{\mathrm{F}}^2 +
\sqrt{1 - \epsilon}\,\|\mathrm{Proj}_{\mathrm{St}}(x) - y\|_{\mathrm{F}}^2 \le
\|x - y\|_{\mathrm{F}}^2$. -/
theorem frobenius_dist_sq_ge_projStiefel_add {d r : ℕ} {ε : ℝ}
    (hε1 : ε < 1) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε)
    {y : Matrix (Fin d) (Fin r) ℝ} (hy : y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    ‖x - projStiefel x‖ ^ 2 + Real.sqrt (1 - ε) * ‖projStiefel x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  obtain ⟨U, V, hU, hV, hVVt, _, hx_svd, hproj⟩ :=
    exists_thinSVD_and_projStiefel_of_mem_safetyRegion hε1 hx
  have hgap := Matrix.frobenius_dist_sq_sub_mul_transpose_eq hU hV hVVt hx_svd hy
  have hUV_col : ∀ k : Fin r, (U * Vᵀ) *ᵥ V.col k = U.col k := fun k ↦ by
    have hVtk : Vᵀ *ᵥ V.col k = Pi.single k 1 := funext fun l ↦ by
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hV) l) k
    rw [← Matrix.mulVec_mulVec, hVtk]; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum_col :
      ∑ k : Fin r, ‖(WithLp.toLp 2 (y *ᵥ V.col k) : EuclideanSpace ℝ (Fin d)) -
        (WithLp.toLp 2 (U.col k) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖projStiefel x - y‖ ^ 2 := by
    have hVt_orth : Vᵀ.IsOrthonormalCols :=
      Matrix.isOrthonormalCols_iff.mpr (by rw [Matrix.transpose_transpose]; exact hVVt)
    have hnorm_V : ‖(y - U * Vᵀ) * V‖ = ‖projStiefel x - y‖ := by
      have h1 : ‖(y - U * Vᵀ) * V‖ = ‖y - U * Vᵀ‖ := by
        simpa using hVt_orth.frobenius_norm_mul_transpose_right (y - U * Vᵀ)
      rw [h1, hproj, norm_sub_rev]
    rw [← hnorm_V, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hUV_col k, ← WithLp.toLp_sub, ← Matrix.sub_mulVec, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hlow : Real.sqrt (1 - ε) * ‖projStiefel x - y‖ ^ 2 ≤
      ∑ k : Fin r, x.singularValue k * ‖(WithLp.toLp 2 (y *ᵥ V.col k) : EuclideanSpace ℝ (Fin d)) -
        (WithLp.toLp 2 (U.col k) : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    rw [← hsum_col, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (singularValue_mem_Icc_of_mem_safetyRegion hε1 hx k).1 (sq_nonneg _)
  rw [hproj] at hlow ⊢
  linarith

/-- For $\epsilon \le \frac{3}{4}$, $x \in \mathrm{St}(d,r)^\epsilon$, and $y \in \mathrm{St}(d,r)$,
the polar projection satisfies
$\|\mathrm{Proj}_{\mathrm{St}}(x) - y\|_{\mathrm{F}} \le \sqrt{2}\,\|x - y\|_{\mathrm{F}}$. -/
theorem norm_projStiefel_sub_le_sqrt_two {d r : ℕ} {ε : ℝ}
    (hε : ε ≤ 3 / 4) {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ safetyRegion d r ε)
    {y : Matrix (Fin d) (Fin r) ℝ} (hy : y ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    ‖projStiefel x - y‖ ≤ Real.sqrt 2 * ‖x - y‖ := by
  have hpyth := frobenius_dist_sq_ge_projStiefel_add (by linarith) hx hy
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ε) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hhalf := mul_le_mul_of_nonneg_right hsqrt_ge (sq_nonneg ‖projStiefel x - y‖)
  have hsq : ‖projStiefel x - y‖ ^ 2 ≤ (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith [sq_nonneg ‖x - projStiefel x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### 4. Nonnegative Matrix Spectral Radius Bounds -/

/-- If $X \in \mathbb{R}^{m \times m}$ ($m \ge 1$) is entrywise nonnegative and $v \in \mathbb{R}^m$
is strictly positive with $(X v)_i \le z v_i$ for every $i$, then $\rho(X) \le z$
(`lem:spectral_rad`, Appendix Lemma 6.5, `appendix.tex:47-49`). -/
theorem perronRoot_le_of_pos_mulVec_le {m : ℕ} [NeZero m] {X : Matrix (Fin m) (Fin m) ℝ}
    {v : Fin m → ℝ} {z : ℝ} (hX : X.IsEntrywiseNonneg) (hv : ∀ i, 0 < v i)
    (hle : ∀ i, (X *ᵥ v) i ≤ z * v i) :
    Matrix.perronRoot X ≤ z := by
  have hXv : X *ᵥ v ≤ z • v := hle
  obtain ⟨r, hr0, hspec, u, hu0, hune, hXu⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hX i j)
  rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  exact Matrix.le_of_smul_le_mulVec (fun i j ↦ hX i j) hv hXv hu0 hune hXu.ge

/-- If $X \in \mathbb{R}^{m \times m}$ is entrywise nonnegative and $v \in \mathbb{R}^m$ is strictly
positive with $(X v)_i < v_i$ for every $i$, then $\rho(X) < 1$
(`lem:spectral_rad`, Appendix Lemma 6.5, `appendix.tex:47-49`). -/
theorem perronRoot_lt_one_of_pos_mulVec_lt {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {v : Fin m → ℝ} (hX : X.IsEntrywiseNonneg) (hv : ∀ i, 0 < v i)
    (hlt : ∀ i, (X *ᵥ v) i < v i) :
    Matrix.perronRoot X < 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  · have : NeZero m := ⟨hm.ne'⟩
    set c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (X *ᵥ v) i / v i)
    have hc_lt : c < 1 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
        (div_lt_iff₀ (hv i)).mpr (by simpa only [one_mul] using hlt i)
    have hle : ∀ i, (X *ᵥ v) i ≤ c * v i := fun i ↦
      (div_le_iff₀ (hv i)).mp
        (Finset.le_sup' (f := fun j ↦ (X *ᵥ v) j / v j) (Finset.mem_univ i))
    exact (perronRoot_le_of_pos_mulVec_le hX hv hle).trans_lt hc_lt

end Papers.arxiv_2405_11590

end

end
