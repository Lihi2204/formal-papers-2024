module

/- Source paper attribution (adapted work):
Title: Adaptive Voronoi-based Column Selection Methods for Interpretable
Dimensionality Reduction
Authors: Maria Emelianenko, Guy B. Oldaker IV
Source: arXiv:2402.07325 (publication date 2024-02-11), https://arxiv.org/abs/2402.07325
Copyright: Copyright (c) 2024 Maria Emelianenko, Guy B. Oldaker IV
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2402_07325.PartitionedDeim

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Worst-Case Frobenius Error Bounds for Partitioned CSSP and CUR Decomposition

Formalization of Section 7 (`\label{lemma2}` and the unnumbered CUR `theorem*`, `main.tex` lines
558–612) of Emelianenko and Oldaker IV, *Adaptive Voronoi-based Column Selection Methods for
Interpretable Dimensionality Reduction* (`arXiv:2402.07325`, 2024-02-11), covering:

1. Range monotonicity of orthogonal projectors (`frobenius_norm_sub_proj_sq_le_of_range_le`,
   `frobenius_norm_sub_mul_pinv_sq_le_of_range_le`) and cluster decomposition of the Frobenius
   projection residual (`frobenius_norm_sub_mul_pinv_sq_eq_sum_clusters`).
2. Cluster-wise worst-case column and row residuals (`clusterColResidual`, `clusterRowResidual`,
   `maxClusterColResidualOn`, `maxClusterRowResidualOn`).
3. Unconditional and truncated-SVD-scaled Frobenius error bounds for partitioned column selection
   (`lemma2_frobenius_residual_le_uncond`, `lemma2_frobenius_residual_le`,
   `partitionedDeim_lemma2_error_le`, `adaptivePartitionedDeim_lemma2_error_le`), together with an
   explicit counterexample (`lemma2_counterexample_small_residual`) showing that the regime
   `1 ≤ ‖A - A_r‖_F` used in `main.tex` line 589 is necessary for the `√(2 k̃ γ_C) ‖A - A_r‖_F`
   bound.
4. Worst-case Frobenius error bounds for the CUR decomposition `A ≈ C (C⁺ A R⁺) R`
   (`cur_frobenius_residual_le_uncond`, `cur_frobenius_residual_le`, `partitionedDeim_cur_error_le`,
   `adaptivePartitionedDeim_cur_error_le`).

## Main declarations

* `frobenius_norm_sub_proj_sq_le_of_range_le`, `frobenius_norm_sub_mul_pinv_sq_le_of_range_le`,
  `frobenius_norm_sub_mul_pinv_sq_eq_sum_clusters`.
* `clusterColResidual`, `maxClusterColResidualOn`, `rowClusterMatrix`, `clusterRowResidual`,
  `maxClusterRowResidualOn`.
* `lemma2_frobenius_residual_le_uncond`, `lemma2_frobenius_residual_le`,
  `partitionedDeim_lemma2_error_le`, `adaptivePartitionedDeim_lemma2_error_le`,
  `lemma2_counterexample_small_residual`.
* `cur_frobenius_residual_le_uncond`, `cur_frobenius_residual_le`,
  `partitionedDeim_cur_error_le`, `adaptivePartitionedDeim_cur_error_le`.

## Source correspondence

* Section 7, `\label{lemma2}` (`main.tex` lines 574–592): `lemma2_frobenius_residual_le_uncond`,
  `lemma2_frobenius_residual_le`, `partitionedDeim_lemma2_error_le`,
  `adaptivePartitionedDeim_lemma2_error_le`.
* Section 7, unnumbered CUR `theorem*` (`main.tex` lines 596–612):
  `cur_frobenius_residual_le_uncond`, `cur_frobenius_residual_le`, `partitionedDeim_cur_error_le`,
  `adaptivePartitionedDeim_cur_error_le`.

## Formalization Notes

* `\label{lemma2}` (`main.tex` lines 574–592) and Section 7 CUR `theorem*` (`main.tex` lines
  596–612): see `lemma2_counterexample_small_residual` and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2402_07325

/-! ### 1. Orthogonal Projector Range Monotonicity and Cluster Residual Splitting -/

section ProjectorMonotonicity

open scoped Matrix.Norms.Frobenius

private lemma sum_col_euclidean_sq_eq_frobenius_sq {m c : Type*} [Fintype m] [Fintype c]
    (M : Matrix m c ℝ) :
    (∑ j : c, ‖WithLp.toLp 2 (fun row ↦ M row j)‖ ^ 2) = ‖M‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  simp [sq]

private lemma euclidean_norm_sq_one_sub_orthProj_le {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hP : IsOrthProj P) (u : m → ℝ) :
    ‖WithLp.toLp 2 ((1 - P) *ᵥ u)‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := by
  let Pu : EuclideanSpace ℝ m := WithLp.toLp 2 (P *ᵥ u)
  let Qu : EuclideanSpace ℝ m := WithLp.toLp 2 ((1 - P) *ᵥ u)
  have hsum : Pu + Qu = WithLp.toLp 2 u := by
    ext i
    simp [Pu, Qu, Matrix.sub_mulVec]
  have horth : ⟪Pu, Qu⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Pu, Qu, star_trivial]
    have hmul : ((1 - P) *ᵥ u) ᵥ* P = 0 := by
      rw [Matrix.vecMul_mulVec, Matrix.transpose_sub, Matrix.transpose_one, hP.1,
        Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self, Matrix.vecMul_zero]
    rw [Matrix.dotProduct_mulVec, hmul, zero_dotProduct]
  have hpyth := norm_add_sq_real Pu Qu
  rw [hsum, horth] at hpyth
  linarith [sq_nonneg ‖Pu‖]

/-- **Orthogonal projector range monotonicity**: if `P` and `Pᵢ` are orthogonal projectors with
`range Pᵢ ≤ range P`, then for any matrix `Vᵢ` the complementary projection residual satisfies
`‖(1 - P) * Vᵢ‖_F² ≤ ‖(1 - Pᵢ) * Vᵢ‖_F²` (`main.tex` line 587). -/
theorem frobenius_norm_sub_proj_sq_le_of_range_le {m c : Type*} [Fintype m] [Fintype c]
    [DecidableEq m] {P Pᵢ : Matrix m m ℝ} (hP : IsOrthProj P)
    (hrange : LinearMap.range Pᵢ.mulVecLin ≤ LinearMap.range P.mulVecLin)
    (Vᵢ : Matrix m c ℝ) :
    ‖(1 - P) * Vᵢ‖ ^ 2 ≤ ‖(1 - Pᵢ) * Vᵢ‖ ^ 2 := by
  let Q : Matrix m m ℝ := 1 - P
  let Qᵢ : Matrix m m ℝ := 1 - Pᵢ
  change ‖Q * Vᵢ‖ ^ 2 ≤ ‖Qᵢ * Vᵢ‖ ^ 2
  rw [← sum_col_euclidean_sq_eq_frobenius_sq (Q * Vᵢ),
    ← sum_col_euclidean_sq_eq_frobenius_sq (Qᵢ * Vᵢ)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : m → ℝ := fun row ↦ Vᵢ row j
  have hcol_P : (fun row ↦ (Q * Vᵢ) row j) = (1 - P) *ᵥ v := by
    ext row; simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
  have hcol_Pi : (fun row ↦ (Qᵢ * Vᵢ) row j) = (1 - Pᵢ) *ᵥ v := by
    ext row; simp [Qᵢ, Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
  rw [hcol_P, hcol_Pi]
  have hPPi : P *ᵥ (Pᵢ *ᵥ v) = Pᵢ *ᵥ v := by
    obtain ⟨w, hw⟩ := hrange ⟨v, rfl⟩
    simp only [Matrix.mulVecLin_apply] at hw
    rw [← hw, Matrix.mulVec_mulVec, hP.2]
  have habsorb : (1 - P) *ᵥ ((1 - Pᵢ) *ᵥ v) = (1 - P) *ᵥ v := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [Matrix.mulVec_sub, hPPi]
    abel
  rw [← habsorb]
  exact euclidean_norm_sq_one_sub_orthProj_le hP ((1 - Pᵢ) *ᵥ v)

/-- Range equality `range (M * M.pinv) = range M` for real matrices. -/
theorem range_mul_pinv_eq {m c : Type*} [Fintype m] [Fintype c] (M : Matrix m c ℝ) :
    LinearMap.range (M * M.pinv).mulVecLin = LinearMap.range M.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨M.pinv *ᵥ x, by simp [Matrix.mulVec_mulVec]⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨M *ᵥ x, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- Corollary of projector range monotonicity for range projectors `C * C⁺` and `Cᵢ * Cᵢ⁺`:
if `range Cᵢ ≤ range C`, then `‖(1 - C * C⁺) * Vᵢ‖_F² ≤ ‖(1 - Cᵢ * Cᵢ⁺) * Vᵢ‖_F²`. -/
theorem frobenius_norm_sub_mul_pinv_sq_le_of_range_le {m c d dᵢ : Type*}
    [Fintype m] [Fintype c] [Fintype d] [Fintype dᵢ] [DecidableEq m]
    (C : Matrix m d ℝ) (Cᵢ : Matrix m dᵢ ℝ)
    (hrange : LinearMap.range Cᵢ.mulVecLin ≤ LinearMap.range C.mulVecLin)
    (Vᵢ : Matrix m c ℝ) :
    ‖(1 - C * C.pinv) * Vᵢ‖ ^ 2 ≤ ‖(1 - Cᵢ * Cᵢ.pinv) * Vᵢ‖ ^ 2 := by
  refine frobenius_norm_sub_proj_sq_le_of_range_le (isOrthProj_mul_pinv C) ?_ Vᵢ
  rwa [range_mul_pinv_eq, range_mul_pinv_eq]

/-- Cluster decomposition of the squared Frobenius residual (`main.tex` line 583):
`‖(1 - C * C⁺) * A‖_F² = ∑ i, ‖(1 - C * C⁺) * Vᵢ‖_F²`. -/
theorem frobenius_norm_sub_mul_pinv_sq_eq_sum_clusters {m n k d : Type*}
    [Fintype m] [Fintype n] [Fintype k] [Fintype d] [DecidableEq m] [DecidableEq k]
    (A : Matrix m n ℝ) (part : n → k) (C : Matrix m d ℝ) :
    ‖(1 - C * C.pinv) * A‖ ^ 2 =
      ∑ i : k, ‖(1 - C * C.pinv) * clusterMatrix A part i‖ ^ 2 := by
  let M : Matrix m n ℝ := (1 - C * C.pinv) * A
  change ‖M‖ ^ 2 = _
  rw [← cvodEnergy_eq_sum_frobenius_sq A part (fun _ ↦ C * C.pinv), cvodEnergy_def,
    ← sum_col_euclidean_sq_eq_frobenius_sq M]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1

/-- For an orthogonal projector `P` (`Pᵀ = P`, `P * P = P`), left multiplication does not increase
the Frobenius norm: `‖P * M‖_F ≤ ‖M‖_F` (`main.tex` line 609). -/
theorem frobenius_norm_orthProj_mul_le {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℝ} (hP : IsOrthProj P) (M : Matrix m n ℝ) :
    ‖P * M‖ ≤ ‖M‖ := by
  classical
  have hsq : ‖P * M‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [← sum_col_euclidean_sq_eq_frobenius_sq (P * M),
      ← sum_col_euclidean_sq_eq_frobenius_sq M]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let u : m → ℝ := fun row ↦ M row j
    have hcol : (fun row ↦ (P * M) row j) = P *ᵥ u := by
      ext row; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, u]
    rw [hcol]
    have h1P : IsOrthProj (1 - P) := by
      refine ⟨by rw [Matrix.transpose_sub, Matrix.transpose_one, hP.1], ?_⟩
      calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hP.2]; abel
    have hP_eq : 1 - (1 - P) = P := sub_sub_cancel 1 P
    simpa only [hP_eq] using euclidean_norm_sq_one_sub_orthProj_le h1P u
  nlinarith [norm_nonneg (P * M), norm_nonneg M]

end ProjectorMonotonicity

/-! ### 2. Cluster-Wise Residuals and Lemma 2 -/

section Lemma2

open scoped Matrix.Norms.Frobenius

/-- Local squared Frobenius residual `‖(1 - Cᵢ * Cᵢ⁺) * Vᵢ‖_F²` on a single column cluster `Vᵢ`. -/
noncomputable def clusterColResidual {m c d : Type*} [Fintype m] [Fintype c] [Fintype d]
    [DecidableEq m] (Vᵢ : Matrix m c ℝ) (Cᵢ : Matrix m d ℝ) : ℝ :=
  ‖(1 - Cᵢ * Cᵢ.pinv) * Vᵢ‖ ^ 2

/-- Definitional formula for `clusterColResidual`. -/
theorem clusterColResidual_def {m c d : Type*} [Fintype m] [Fintype c] [Fintype d]
    [DecidableEq m] (Vᵢ : Matrix m c ℝ) (Cᵢ : Matrix m d ℝ) :
    clusterColResidual Vᵢ Cᵢ = ‖(1 - Cᵢ * Cᵢ.pinv) * Vᵢ‖ ^ 2 := rfl

/-- Nonnegativity of `clusterColResidual`. -/
theorem clusterColResidual_nonneg {m c d : Type*} [Fintype m] [Fintype c] [Fintype d]
    [DecidableEq m] (Vᵢ : Matrix m c ℝ) (Cᵢ : Matrix m d ℝ) :
    0 ≤ clusterColResidual Vᵢ Cᵢ :=
  sq_nonneg _

/-- Worst-case local column residual `γ_C = max_{i ∈ S} ‖(1 - Cᵢ * Cᵢ⁺) * Vᵢ‖_F²` over a subset
`S : Finset k` of active clusters (`main.tex` line 578). -/
noncomputable def maxClusterColResidualOn {m n k : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq k] [∀ i, Fintype (d i)]
    (S : Finset k) (A : Matrix m n ℝ) (part : n → k)
    (Cᵢ : ∀ i : k, Matrix m (d i) ℝ) : ℝ :=
  if hS : S.Nonempty then
    S.sup' hS fun i ↦ clusterColResidual (clusterMatrix A part i) (Cᵢ i)
  else
    0

/-- Definitional formula for `maxClusterColResidualOn`. -/
theorem maxClusterColResidualOn_def {m n k : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq k] [∀ i, Fintype (d i)]
    (S : Finset k) (A : Matrix m n ℝ) (part : n → k)
    (Cᵢ : ∀ i : k, Matrix m (d i) ℝ) :
    maxClusterColResidualOn S A part Cᵢ =
      if hS : S.Nonempty then
        S.sup' hS fun i ↦ clusterColResidual (clusterMatrix A part i) (Cᵢ i)
      else 0 := rfl

/-- Nonnegativity of `maxClusterColResidualOn`. -/
theorem maxClusterColResidualOn_nonneg {m n k : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq k] [∀ i, Fintype (d i)]
    (S : Finset k) (A : Matrix m n ℝ) (part : n → k)
    (Cᵢ : ∀ i : k, Matrix m (d i) ℝ) :
    0 ≤ maxClusterColResidualOn S A part Cᵢ := by
  rw [maxClusterColResidualOn_def]
  split_ifs with hS
  · obtain ⟨i₀, hi₀⟩ := hS
    exact le_trans (clusterColResidual_nonneg (clusterMatrix A part i₀) (Cᵢ i₀))
      (Finset.le_sup' (fun i ↦ clusterColResidual (clusterMatrix A part i) (Cᵢ i)) hi₀)
  · exact le_rfl

/-- Each active cluster's local residual is bounded above by `maxClusterColResidualOn`. -/
theorem clusterColResidual_le_maxClusterColResidualOn {m n k : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq k] [∀ i, Fintype (d i)]
    (S : Finset k) (A : Matrix m n ℝ) (part : n → k)
    (Cᵢ : ∀ i : k, Matrix m (d i) ℝ) {i : k} (hi : i ∈ S) :
    clusterColResidual (clusterMatrix A part i) (Cᵢ i) ≤
      maxClusterColResidualOn S A part Cᵢ := by
  have hS : S.Nonempty := ⟨i, hi⟩
  simp only [maxClusterColResidualOn_def, hS, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ clusterColResidual (clusterMatrix A part j) (Cᵢ j)) hi

/-- **Tight unconditional bound in `\label{lemma2}` (`main.tex` line 584)**:
if `S : Finset k` covers all nonempty clusters (so `i ∉ S → IsEmpty {j // part j = i}`) and
each `Cᵢ i` has column space contained in that of `C`, then
`‖(1 - C * C⁺) * A‖_F² ≤ |S| * γ_C`. -/
theorem lemma2_frobenius_residual_sq_le {m n k c : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [Finite k] [Fintype c] [DecidableEq m] [DecidableEq k]
    [∀ i, Fintype (d i)]
    (A : Matrix m n ℝ) (part : n → k) (S : Finset k)
    (hcover : ∀ i : k, i ∉ S → IsEmpty {j : n // part j = i})
    (C : Matrix m c ℝ) (Cᵢ : ∀ i : k, Matrix m (d i) ℝ)
    (hsub : ∀ i ∈ S, LinearMap.range (Cᵢ i).mulVecLin ≤ LinearMap.range C.mulVecLin) :
    ‖(1 - C * C.pinv) * A‖ ^ 2 ≤
      (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ := by
  let _ : Fintype k := Fintype.ofFinite k
  rw [frobenius_norm_sub_mul_pinv_sq_eq_sum_clusters A part C]
  have hsum_S :
      (∑ i : k, ‖(1 - C * C.pinv) * clusterMatrix A part i‖ ^ 2) =
        ∑ i ∈ S, ‖(1 - C * C.pinv) * clusterMatrix A part i‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hemp : IsEmpty {j : n // part j = i} := hcover i hi
    have hV0 : clusterMatrix A part i = 0 := by
      ext _ j; exact hemp.elim j
    simp [hV0]
  rw [hsum_S]
  calc ∑ i ∈ S, ‖(1 - C * C.pinv) * clusterMatrix A part i‖ ^ 2
      ≤ ∑ i ∈ S, clusterColResidual (clusterMatrix A part i) (Cᵢ i) :=
        Finset.sum_le_sum fun i hi ↦
          frobenius_norm_sub_mul_pinv_sq_le_of_range_le C (Cᵢ i) (hsub i hi) _
    _ ≤ ∑ _i ∈ S, maxClusterColResidualOn S A part Cᵢ :=
        Finset.sum_le_sum fun i hi ↦ clusterColResidual_le_maxClusterColResidualOn S A part Cᵢ hi
    _ = (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Square-root unconditional form of `\label{lemma2}`**:
`‖(1 - C * C⁺) * A‖_F ≤ √(|S| * γ_C)`. -/
theorem lemma2_frobenius_residual_le_uncond {m n k c : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [Finite k] [Fintype c] [DecidableEq m] [DecidableEq k]
    [∀ i, Fintype (d i)]
    (A : Matrix m n ℝ) (part : n → k) (S : Finset k)
    (hcover : ∀ i : k, i ∉ S → IsEmpty {j : n // part j = i})
    (C : Matrix m c ℝ) (Cᵢ : ∀ i : k, Matrix m (d i) ℝ)
    (hsub : ∀ i ∈ S, LinearMap.range (Cᵢ i).mulVecLin ≤ LinearMap.range C.mulVecLin) :
    ‖(1 - C * C.pinv) * A‖ ≤
      Real.sqrt ((S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ) := by
  refine Real.le_sqrt_of_sq_le ?_
  exact lemma2_frobenius_residual_sq_le A part S hcover C Cᵢ hsub

/-- **Intermediate line (`main.tex` line 585) of `\label{lemma2}`**:
`‖(1 - C * C⁺) * A‖_F² ≤ |S| * γ_C * (1 + ‖A - A_r‖_F²)`. -/
theorem lemma2_frobenius_residual_sq_le_one_add {m n k c : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [Finite k] [Fintype c] [DecidableEq m] [DecidableEq n] [DecidableEq k]
    [∀ i, Fintype (d i)]
    (A : Matrix m n ℝ) (r : ℕ) (part : n → k) (S : Finset k)
    (hcover : ∀ i : k, i ∉ S → IsEmpty {j : n // part j = i})
    (C : Matrix m c ℝ) (Cᵢ : ∀ i : k, Matrix m (d i) ℝ)
    (hsub : ∀ i ∈ S, LinearMap.range (Cᵢ i).mulVecLin ≤ LinearMap.range C.mulVecLin) :
    ‖(1 - C * C.pinv) * A‖ ^ 2 ≤
      (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ *
        (1 + ‖A - A.truncatedSVD r‖ ^ 2) := by
  have h1 := lemma2_frobenius_residual_sq_le A part S hcover C Cᵢ hsub
  have hnonneg : 0 ≤ (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ :=
    mul_nonneg (Nat.cast_nonneg _) (maxClusterColResidualOn_nonneg S A part Cᵢ)
  have hfactor : 1 ≤ 1 + ‖A - A.truncatedSVD r‖ ^ 2 := by
    linarith [sq_nonneg ‖A - A.truncatedSVD r‖]
  nlinarith

/-- **Lemma 2 (`\label{lemma2}`, `main.tex` lines 574–592)**:
when `1 ≤ ‖A - A_r‖_F` (matching the division step in `main.tex` line 589),
`‖(1 - C * C⁺) * A‖_F ≤ √(2 |S| γ_C) ‖A - A_r‖_F`, where `|S| ≤ k` is the size of the active
cluster partition. -/
theorem lemma2_frobenius_residual_le {m n k c : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [Finite k] [Fintype c] [DecidableEq m] [DecidableEq n] [DecidableEq k]
    [∀ i, Fintype (d i)]
    (A : Matrix m n ℝ) (r : ℕ) (part : n → k) (S : Finset k)
    (hcover : ∀ i : k, i ∉ S → IsEmpty {j : n // part j = i})
    (C : Matrix m c ℝ) (Cᵢ : ∀ i : k, Matrix m (d i) ℝ)
    (hsub : ∀ i ∈ S, LinearMap.range (Cᵢ i).mulVecLin ≤ LinearMap.range C.mulVecLin)
    (hres : 1 ≤ ‖A - A.truncatedSVD r‖) :
    ‖(1 - C * C.pinv) * A‖ ≤
      Real.sqrt (2 * (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ) *
        ‖A - A.truncatedSVD r‖ := by
  have huncond := lemma2_frobenius_residual_le_uncond A part S hcover C Cᵢ hsub
  have hnonneg : 0 ≤ (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ :=
    mul_nonneg (Nat.cast_nonneg _) (maxClusterColResidualOn_nonneg S A part Cᵢ)
  have hsqrt_mono :
      Real.sqrt ((S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ) ≤
        Real.sqrt (2 * (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ) :=
    Real.sqrt_le_sqrt (by linarith)
  calc ‖(1 - C * C.pinv) * A‖
      ≤ Real.sqrt ((S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ) := huncond
    _ ≤ Real.sqrt (2 * (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ) := hsqrt_mono
    _ = Real.sqrt (2 * (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ) * 1 :=
        (mul_one _).symm
    _ ≤ Real.sqrt (2 * (S.card : ℝ) * maxClusterColResidualOn S A part Cᵢ) *
          ‖A - A.truncatedSVD r‖ :=
        mul_le_mul_of_nonneg_left hres (Real.sqrt_nonneg _)

/-- Instantiation of Lemma 2 directly on the output of `partitionedDeim`. -/
theorem partitionedDeim_lemma2_error_le {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hd_col : ∀ i, d i ≤ Fintype.card {j : Fin n // part j = i})
    (hres : 1 ≤ ‖A - A.truncatedSVD r‖) :
    let C := (partitionedDeim A part d hd_col).2
    let Cᵢ := partitionedDeimBlock A part d hd_col
    ‖(1 - C * C.pinv) * A‖ ≤
      Real.sqrt (2 * (k : ℝ) * maxClusterColResidualOn Finset.univ A part Cᵢ) *
        ‖A - A.truncatedSVD r‖ := by
  have h := lemma2_frobenius_residual_le A r part Finset.univ
    (fun i hi ↦ absurd (Finset.mem_univ i) hi)
    (partitionedDeim A part d hd_col).2 (partitionedDeimBlock A part d hd_col)
    (fun i _ ↦ range_partitionedDeimBlock_le A part d hd_col i) hres
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- Instantiation of Lemma 2 directly on the output of rank-clamped `adaptivePartitionedDeim`. -/
theorem adaptivePartitionedDeim_lemma2_error_le {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (part : Fin n → Fin k) (d : Fin k → ℕ)
    (hres : 1 ≤ ‖A - A.truncatedSVD r‖) :
    let C := (adaptivePartitionedDeim A part d).2
    let Cᵢ := adaptivePartitionedDeimBlock A part d
    ‖(1 - C * C.pinv) * A‖ ≤
      Real.sqrt (2 * (k : ℝ) * maxClusterColResidualOn Finset.univ A part Cᵢ) *
        ‖A - A.truncatedSVD r‖ := by
  have h := lemma2_frobenius_residual_le A r part Finset.univ
    (fun i hi ↦ absurd (Finset.mem_univ i) hi)
    (adaptivePartitionedDeim A part d).2 (adaptivePartitionedDeimBlock A part d)
    (fun i _ ↦ range_adaptivePartitionedDeimBlock_le A part d i) hres
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- **Boundary counterexample for literal `\label{lemma2}` (`0 < ‖A - A_r‖_F < 1`)**:
for `A = diag(10, 1/10)` with `rank(A) = 2`, target rank `r = 1 < 2`, `k = 1`, and `C` selecting
column `0`, we have `‖A - A_1‖_F = 1/10 < 1`, `‖(1 - C * C⁺) * A‖_F = 1/10`, and
`γ_C = 1/100`, so `‖(1 - C * C⁺) * A‖_F > √(2 * 1 * γ_C) * ‖A - A_1‖_F`. -/
theorem lemma2_counterexample_small_residual :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, (1 / 10 : ℝ)]
    let C : Matrix (Fin 2) (Fin 1) ℝ := submatrixCols A (fun _ ↦ (0 : Fin 2))
    let part : Fin 2 → Fin 1 := fun _ ↦ 0
    let Cᵢ : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ C
    let γ_C := maxClusterColResidualOn Finset.univ A part Cᵢ
    A.rank = 2 ∧
      0 < ‖A - A.truncatedSVD 1‖ ∧ ‖A - A.truncatedSVD 1‖ < 1 ∧
      Real.sqrt (2 * (1 : ℝ) * γ_C) * ‖A - A.truncatedSVD 1‖ < ‖(1 - C * C.pinv) * A‖ := by
  intro A C part Cᵢ γ_C
  have hA_rank : A.rank = 2 := by
    refine le_antisymm (by simpa using A.rank_le_card_height) ?_
    have hsurj : Function.Surjective A.mulVecLin := fun y ↦ by
      refine ⟨![y 0 / 10, 10 * y 1], funext fun i ↦ ?_⟩
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]; ring
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top]
    simp
  let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
    if j = 0 then (1 / 10 : ℝ) else 0
  have hC_pinv : C.pinv = G := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [C, G, A, submatrixCols_def, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j <;> simp [C, G, A, submatrixCols_def, Matrix.mul_apply]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, G, A, submatrixCols_def, Matrix.mul_apply]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i; fin_cases j;
        simp [C, G, A, submatrixCols_def, Matrix.mul_apply]
  have hres_C : ‖(1 - C * C.pinv) * A‖ = (1 / 10 : ℝ) := by
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, (1 / 10 : ℝ)]
    have hmat : (1 - C * C.pinv) * A = Rmat := by
      rw [hC_pinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, G, A, Rmat, submatrixCols_def, Matrix.mul_apply]
    rw [hmat, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      ← sum_col_euclidean_sq_eq_frobenius_sq Rmat]
    simp only [Rmat, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Real.norm_eq_abs, sq_abs]
    norm_num
  have hγ_eq : γ_C = (1 / 100 : ℝ) := by
    have hnorm0 : ‖(1 - C * C.pinv) * clusterMatrix A part 0‖ = (1 / 10 : ℝ) := by
      let R0 : Matrix (Fin 2) {j : Fin 2 // part j = 0} ℝ :=
        Matrix.of fun i (j : {j : Fin 2 // part j = 0}) ↦
          if i = 1 ∧ j.1 = 1 then (1 / 10 : ℝ) else 0
      have hmat : (1 - C * C.pinv) * clusterMatrix A part 0 = R0 := by
        rw [hC_pinv]
        ext i j
        have hj : j.1 = 0 ∨ j.1 = 1 := by fin_cases j <;> simp
        rcases hj with hj0 | hj1
        · fin_cases i <;>
            simp [C, G, A, R0, submatrixCols_def, clusterMatrix_apply, Matrix.mul_apply, hj0]
        · fin_cases i <;>
            simp [C, G, A, R0, submatrixCols_def, clusterMatrix_apply, Matrix.mul_apply, hj1]
      rw [hmat, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
        ← sum_col_euclidean_sq_eq_frobenius_sq R0]
      let e : {j : Fin 2 // part j = 0} ≃ Fin 2 := Equiv.subtypeUnivEquiv fun _ ↦ rfl
      rw [Fintype.sum_equiv e _ (fun j : Fin 2 ↦
        ‖WithLp.toLp 2 (fun row ↦ R0 row (e.symm j))‖ ^ 2) (fun j ↦ by simp)]
      simp only [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, R0, e,
        Equiv.subtypeUnivEquiv_symm_apply, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      norm_num
    have h0 : (default : Fin 1) = 0 := rfl
    change maxClusterColResidualOn Finset.univ A part Cᵢ = 1 / 100
    simp only [maxClusterColResidualOn_def, Finset.univ_unique, Finset.sup'_singleton, h0,
      clusterColResidual_def]
    dsimp only [Cᵢ]
    rw [hnorm0]
    norm_num
  have hsvd_norm : ‖A - A.truncatedSVD 1‖ = (1 / 10 : ℝ) := by
    let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    have hadj :
        (Matrix.toEuclideanLin Aᵀ).singularValues = (Matrix.toEuclideanLin A).singularValues := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    have hcomp : LinearMap.adjoint Aᵀ.toEuclideanLin ∘ₗ Aᵀ.toEuclideanLin =
        (A * Aᵀ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        ← Matrix.toLpLin_mul_same]
    have heig : ∀ t : Fin 2,
        (LinearMap.adjoint Aᵀ.toEuclideanLin ∘ₗ Aᵀ.toEuclideanLin) (e t) =
          (![(100 : ℝ), (1 / 100 : ℝ)] t) • e t := by
      intro t
      rw [hcomp]
      ext row
      fin_cases t <;> fin_cases row <;>
        simp [e, A, EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;>
        norm_num
    have hanti : Antitone (![(100 : ℝ), (1 / 100 : ℝ)]) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢; norm_num
    have hsq1 :=
      Aᵀ.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti heig 1
    rw [hadj] at hsq1
    have hfrob : ‖A - A.truncatedSVD 1‖ ^ 2 =
        (Matrix.toEuclideanLin A).singularValues (1 : Fin 2) ^ 2 := by
      rw [A.frobenius_norm_sub_truncatedSVD_sq 1]
      have hfilt : (Finset.univ.filter fun j :
          Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦ 1 ≤ (j : ℕ)) =
          {⟨1, by decide⟩} := by decide
      rw [hfilt, Finset.sum_singleton]
      rfl
    have hsq_eq : ‖A - A.truncatedSVD 1‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [hfrob, hsq1]
      norm_num
    nlinarith [norm_nonneg (A - A.truncatedSVD 1)]
  refine ⟨hA_rank, by rw [hsvd_norm]; norm_num, by rw [hsvd_norm]; norm_num, ?_⟩
  rw [hres_C, hγ_eq, hsvd_norm]
  have hsqrt_lt : Real.sqrt (2 * 1 * (1 / 100 : ℝ)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith

end Lemma2

/-! ### 3. CUR Decomposition Frobenius Error Bound (`main.tex` lines 596–612) -/

section CURBound

open scoped Matrix.Norms.Frobenius

/-- Row-cluster submatrix `Wⱼ` consisting of the rows of `A` assigned to cluster `j` by
`rowPart : m → k₂`, defined via transpose as `(clusterMatrix Aᵀ rowPart j)ᵀ`. -/
def rowClusterMatrix {m n k : Type*} (A : Matrix m n ℝ) (rowPart : m → k) (j : k) :
    Matrix {i : m // rowPart i = j} n ℝ :=
  (clusterMatrix Aᵀ rowPart j)ᵀ

/-- Definitional formula for `rowClusterMatrix`. -/
theorem rowClusterMatrix_def {m n k : Type*} (A : Matrix m n ℝ) (rowPart : m → k) (j : k) :
    rowClusterMatrix A rowPart j = (clusterMatrix Aᵀ rowPart j)ᵀ := rfl

@[simp, grind =]
theorem rowClusterMatrix_apply {m n k : Type*} (A : Matrix m n ℝ) (rowPart : m → k) (j : k)
    (i : {i : m // rowPart i = j}) (col : n) :
    rowClusterMatrix A rowPart j i col = A i.1 col := rfl

/-- Local squared Frobenius row residual `‖Wⱼ * (1 - Rⱼ⁺ * Rⱼ)‖_F²` (`main.tex` line 600). -/
noncomputable def clusterRowResidual {rⱼ n dⱼ : Type*} [Fintype rⱼ] [Fintype n] [Fintype dⱼ]
    [DecidableEq n] (Wⱼ : Matrix rⱼ n ℝ) (Rⱼ : Matrix dⱼ n ℝ) : ℝ :=
  ‖Wⱼ * (1 - Rⱼ.pinv * Rⱼ)‖ ^ 2

/-- Definitional formula for `clusterRowResidual`. -/
theorem clusterRowResidual_def {rⱼ n dⱼ : Type*} [Fintype rⱼ] [Fintype n] [Fintype dⱼ]
    [DecidableEq n] (Wⱼ : Matrix rⱼ n ℝ) (Rⱼ : Matrix dⱼ n ℝ) :
    clusterRowResidual Wⱼ Rⱼ = ‖Wⱼ * (1 - Rⱼ.pinv * Rⱼ)‖ ^ 2 := rfl

/-- Worst-case local row residual `γ_R = max_{j ∈ T} ‖Wⱼ * (1 - Rⱼ⁺ * Rⱼ)‖_F²` over a subset
`T : Finset k₂` of active row clusters (`main.tex` line 600). -/
noncomputable def maxClusterRowResidualOn {m n k : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq k] [∀ j, Fintype (d j)]
    (T : Finset k) (A : Matrix m n ℝ) (rowPart : m → k)
    (Rⱼ : ∀ j : k, Matrix (d j) n ℝ) : ℝ :=
  if hT : T.Nonempty then
    T.sup' hT fun j ↦ clusterRowResidual (rowClusterMatrix A rowPart j) (Rⱼ j)
  else
    0

/-- Definitional formula for `maxClusterRowResidualOn`. -/
theorem maxClusterRowResidualOn_def {m n k : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq k] [∀ j, Fintype (d j)]
    (T : Finset k) (A : Matrix m n ℝ) (rowPart : m → k)
    (Rⱼ : ∀ j : k, Matrix (d j) n ℝ) :
    maxClusterRowResidualOn T A rowPart Rⱼ =
      if hT : T.Nonempty then
        T.sup' hT fun j ↦ clusterRowResidual (rowClusterMatrix A rowPart j) (Rⱼ j)
      else 0 := rfl

private lemma pinv_mul_transpose_eq_transpose_mul_pinv {d n : Type*} [Fintype d] [Fintype n]
    (R : Matrix d n ℝ) :
    (R.pinv * R)ᵀ = Rᵀ * (Rᵀ).pinv := by
  rw [Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.conjTranspose_eq_transpose_of_trivial (A := R.pinv), Matrix.pinv_conjTranspose]

private lemma frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← sum_col_euclidean_sq_eq_frobenius_sq Mᵀ,
    ← sum_col_euclidean_sq_eq_frobenius_sq M]
  simp only [EuclideanSpace.norm_sq_eq, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Transpose duality between row-cluster and column-cluster squared Frobenius residuals:
`‖Wⱼ * (1 - Rⱼ⁺ * Rⱼ)‖_F² = ‖(1 - Rⱼᵀ * (Rⱼᵀ)⁺) * Wⱼᵀ‖_F²`. -/
theorem clusterRowResidual_eq_colResidual_transpose {rⱼ n dⱼ : Type*}
    [Fintype rⱼ] [Fintype n] [Fintype dⱼ] [DecidableEq n]
    (Wⱼ : Matrix rⱼ n ℝ) (Rⱼ : Matrix dⱼ n ℝ) :
    clusterRowResidual Wⱼ Rⱼ = clusterColResidual Wⱼᵀ Rⱼᵀ := by
  rw [clusterRowResidual_def, clusterColResidual_def, ← frobenius_norm_transpose]
  congr 2
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    pinv_mul_transpose_eq_transpose_mul_pinv]

/-- Worst-case row residual `γ_R` on `A` equals worst-case column residual `γ_C` on `Aᵀ`. -/
theorem maxClusterRowResidualOn_eq_col_transpose {m n k : Type*} {d : k → Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq k] [∀ j, Fintype (d j)]
    (T : Finset k) (A : Matrix m n ℝ) (rowPart : m → k)
    (Rⱼ : ∀ j : k, Matrix (d j) n ℝ) :
    maxClusterRowResidualOn T A rowPart Rⱼ =
      maxClusterColResidualOn T Aᵀ rowPart (fun j ↦ (Rⱼ j)ᵀ) := by
  rw [maxClusterRowResidualOn_def, maxClusterColResidualOn_def]
  split_ifs with hT
  · refine Finset.sup'_congr hT rfl fun j _ ↦ ?_
    exact clusterRowResidual_eq_colResidual_transpose (rowClusterMatrix A rowPart j) (Rⱼ j)
  · rfl

/-- The truncated SVD Frobenius approximation error is invariant under matrix transpose:
`‖Aᵀ - Aᵀ.truncatedSVD r‖_F = ‖A - A.truncatedSVD r‖_F`. -/
theorem frobenius_norm_sub_truncatedSVD_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (r : ℕ) :
    ‖Aᵀ - Aᵀ.truncatedSVD r‖ = ‖A - A.truncatedSVD r‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Aᵀ.frobenius_norm_sub_truncatedSVD_sq r, A.frobenius_norm_sub_truncatedSVD_sq r]
  have hadj :
      (Matrix.toEuclideanLin Aᵀ).singularValues = (Matrix.toEuclideanLin A).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  simp_rw [hadj]
  have hmin : min (Fintype.card m) (Fintype.card n) = min (Fintype.card n) (Fintype.card m) :=
    Nat.min_comm _ _
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.cast hmin j)
    (fun j hj _ ↦ by simpa using (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ _ _ h ↦ Fin.cast_injective hmin h)
    (fun j hj hne ↦ ⟨Fin.cast hmin.symm j, by simpa using (Finset.mem_filter.mp hj).2,
      hne, by ext; rfl⟩)
    (fun _ _ _ ↦ rfl)

/-- **Unconditional CUR decomposition Frobenius error bound (`main.tex` lines 598–611)**:
with `U = C⁺ * A * R⁺`,
`‖A - C * (C⁺ * A * R⁺) * R‖_F ≤ √(|S| * γ_C) + √(|T| * γ_R)`. -/
theorem cur_frobenius_residual_le_uncond {m n k₁ k₂ c rCol : Type*}
    {dC : k₁ → Type*} {dR : k₂ → Type*}
    [Fintype m] [Fintype n] [Finite k₁] [Finite k₂] [Fintype c] [Fintype rCol]
    [DecidableEq m] [DecidableEq n] [DecidableEq k₁] [DecidableEq k₂]
    [∀ i, Fintype (dC i)] [∀ j, Fintype (dR j)]
    (A : Matrix m n ℝ)
    (colPart : n → k₁) (S : Finset k₁)
    (hcoverC : ∀ i : k₁, i ∉ S → IsEmpty {j : n // colPart j = i})
    (C : Matrix m c ℝ) (Cᵢ : ∀ i : k₁, Matrix m (dC i) ℝ)
    (hsubC : ∀ i ∈ S, LinearMap.range (Cᵢ i).mulVecLin ≤ LinearMap.range C.mulVecLin)
    (rowPart : m → k₂) (T : Finset k₂)
    (hcoverR : ∀ j : k₂, j ∉ T → IsEmpty {i : m // rowPart i = j})
    (R : Matrix rCol n ℝ) (Rⱼ : ∀ j : k₂, Matrix (dR j) n ℝ)
    (hsubR : ∀ j ∈ T, LinearMap.range (Rⱼ j)ᵀ.mulVecLin ≤ LinearMap.range Rᵀ.mulVecLin) :
    let U := C.pinv * A * R.pinv
    let γ_C := maxClusterColResidualOn S A colPart Cᵢ
    let γ_R := maxClusterRowResidualOn T A rowPart Rⱼ
    ‖A - C * U * R‖ ≤
      Real.sqrt ((S.card : ℝ) * γ_C) + Real.sqrt ((T.card : ℝ) * γ_R) := by
  intro U γ_C γ_R
  have hdecomp : A - C * U * R =
      (1 - C * C.pinv) * A + (C * C.pinv) * (A * (1 - R.pinv * R)) := by
    dsimp only [U]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel
  have htri : ‖A - C * U * R‖ ≤
      ‖(1 - C * C.pinv) * A‖ + ‖(C * C.pinv) * (A * (1 - R.pinv * R))‖ := by
    rw [hdecomp]
    exact norm_add_le _ _
  have hproj_le : ‖(C * C.pinv) * (A * (1 - R.pinv * R))‖ ≤ ‖A * (1 - R.pinv * R)‖ :=
    frobenius_norm_orthProj_mul_le (isOrthProj_mul_pinv C) _
  have hrow_eq : ‖A * (1 - R.pinv * R)‖ = ‖(1 - Rᵀ * (Rᵀ).pinv) * Aᵀ‖ := by
    rw [← frobenius_norm_transpose]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      pinv_mul_transpose_eq_transpose_mul_pinv]
  have hcol_bound : ‖(1 - C * C.pinv) * A‖ ≤ Real.sqrt ((S.card : ℝ) * γ_C) :=
    lemma2_frobenius_residual_le_uncond A colPart S hcoverC C Cᵢ hsubC
  have hrow_bound : ‖A * (1 - R.pinv * R)‖ ≤ Real.sqrt ((T.card : ℝ) * γ_R) := by
    change ‖A * (1 - R.pinv * R)‖ ≤
      Real.sqrt ((T.card : ℝ) * maxClusterRowResidualOn T A rowPart Rⱼ)
    rw [hrow_eq, maxClusterRowResidualOn_eq_col_transpose]
    exact lemma2_frobenius_residual_le_uncond Aᵀ rowPart T hcoverR Rᵀ (fun j ↦ (Rⱼ j)ᵀ) hsubR
  linarith

/-- **Section 7 CUR Decomposition Theorem (`main.tex` lines 596–612)**:
with `U = C⁺ * A * R⁺` and `1 ≤ ‖A - A_r‖_F` (matching Lemma 2),
`‖A - C * (C⁺ * A * R⁺) * R‖_F ≤ (√(2 k₁ γ_C) + √(2 k₂ γ_R)) ‖A - A_r‖_F`. -/
theorem cur_frobenius_residual_le {m n k₁ k₂ c rCol : Type*}
    {dC : k₁ → Type*} {dR : k₂ → Type*}
    [Fintype m] [Fintype n] [Finite k₁] [Finite k₂] [Fintype c] [Fintype rCol]
    [DecidableEq m] [DecidableEq n] [DecidableEq k₁] [DecidableEq k₂]
    [∀ i, Fintype (dC i)] [∀ j, Fintype (dR j)]
    (A : Matrix m n ℝ) (r : ℕ)
    (colPart : n → k₁) (S : Finset k₁)
    (hcoverC : ∀ i : k₁, i ∉ S → IsEmpty {j : n // colPart j = i})
    (C : Matrix m c ℝ) (Cᵢ : ∀ i : k₁, Matrix m (dC i) ℝ)
    (hsubC : ∀ i ∈ S, LinearMap.range (Cᵢ i).mulVecLin ≤ LinearMap.range C.mulVecLin)
    (rowPart : m → k₂) (T : Finset k₂)
    (hcoverR : ∀ j : k₂, j ∉ T → IsEmpty {i : m // rowPart i = j})
    (R : Matrix rCol n ℝ) (Rⱼ : ∀ j : k₂, Matrix (dR j) n ℝ)
    (hsubR : ∀ j ∈ T, LinearMap.range (Rⱼ j)ᵀ.mulVecLin ≤ LinearMap.range Rᵀ.mulVecLin)
    (hres : 1 ≤ ‖A - A.truncatedSVD r‖) :
    let U := C.pinv * A * R.pinv
    let γ_C := maxClusterColResidualOn S A colPart Cᵢ
    let γ_R := maxClusterRowResidualOn T A rowPart Rⱼ
    ‖A - C * U * R‖ ≤
      (Real.sqrt (2 * (S.card : ℝ) * γ_C) + Real.sqrt (2 * (T.card : ℝ) * γ_R)) *
        ‖A - A.truncatedSVD r‖ := by
  intro U γ_C γ_R
  have huncond := cur_frobenius_residual_le_uncond A colPart S hcoverC C Cᵢ hsubC
    rowPart T hcoverR R Rⱼ hsubR
  have hnonnegC : 0 ≤ (S.card : ℝ) * γ_C :=
    mul_nonneg (Nat.cast_nonneg _) (maxClusterColResidualOn_nonneg S A colPart Cᵢ)
  have hnonnegR : 0 ≤ (T.card : ℝ) * γ_R := by
    change 0 ≤ (T.card : ℝ) * maxClusterRowResidualOn T A rowPart Rⱼ
    rw [maxClusterRowResidualOn_eq_col_transpose]
    exact mul_nonneg (Nat.cast_nonneg _) (maxClusterColResidualOn_nonneg T Aᵀ rowPart _)
  have hsqrtC : Real.sqrt ((S.card : ℝ) * γ_C) ≤ Real.sqrt (2 * (S.card : ℝ) * γ_C) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrtR : Real.sqrt ((T.card : ℝ) * γ_R) ≤ Real.sqrt (2 * (T.card : ℝ) * γ_R) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsum_nonneg :
      0 ≤ Real.sqrt (2 * (S.card : ℝ) * γ_C) + Real.sqrt (2 * (T.card : ℝ) * γ_R) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc ‖A - C * U * R‖
      ≤ Real.sqrt ((S.card : ℝ) * γ_C) + Real.sqrt ((T.card : ℝ) * γ_R) := huncond
    _ ≤ Real.sqrt (2 * (S.card : ℝ) * γ_C) + Real.sqrt (2 * (T.card : ℝ) * γ_R) :=
        add_le_add hsqrtC hsqrtR
    _ = (Real.sqrt (2 * (S.card : ℝ) * γ_C) + Real.sqrt (2 * (T.card : ℝ) * γ_R)) * 1 :=
        (mul_one _).symm
    _ ≤ (Real.sqrt (2 * (S.card : ℝ) * γ_C) + Real.sqrt (2 * (T.card : ℝ) * γ_R)) *
          ‖A - A.truncatedSVD r‖ :=
        mul_le_mul_of_nonneg_left hres hsum_nonneg

/-- Instantiation of the Section 7 CUR theorem to `partitionedDeim` applied to `A` and `Aᵀ`. -/
theorem partitionedDeim_cur_error_le {m n k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (colPart : Fin n → Fin k₁) (dC : Fin k₁ → ℕ)
    (hdC_col : ∀ i, dC i ≤ Fintype.card {j : Fin n // colPart j = i})
    (rowPart : Fin m → Fin k₂) (dR : Fin k₂ → ℕ)
    (hdR_row : ∀ j, dR j ≤ Fintype.card {i : Fin m // rowPart i = j})
    (hres : 1 ≤ ‖A - A.truncatedSVD r‖) :
    let C := (partitionedDeim A colPart dC hdC_col).2
    let R := (partitionedDeim Aᵀ rowPart dR hdR_row).2ᵀ
    let U := C.pinv * A * R.pinv
    let Cᵢ := partitionedDeimBlock A colPart dC hdC_col
    let Rⱼ := fun j : Fin k₂ ↦ (partitionedDeimBlock Aᵀ rowPart dR hdR_row j)ᵀ
    let γ_C := maxClusterColResidualOn Finset.univ A colPart Cᵢ
    let γ_R := maxClusterRowResidualOn Finset.univ A rowPart Rⱼ
    ‖A - C * U * R‖ ≤
      (Real.sqrt (2 * (k₁ : ℝ) * γ_C) + Real.sqrt (2 * (k₂ : ℝ) * γ_R)) *
        ‖A - A.truncatedSVD r‖ := by
  have h := cur_frobenius_residual_le A r
    colPart Finset.univ (fun i hi ↦ absurd (Finset.mem_univ i) hi)
    (partitionedDeim A colPart dC hdC_col).2 (partitionedDeimBlock A colPart dC hdC_col)
    (fun i _ ↦ range_partitionedDeimBlock_le A colPart dC hdC_col i)
    rowPart Finset.univ (fun j hj ↦ absurd (Finset.mem_univ j) hj)
    (partitionedDeim Aᵀ rowPart dR hdR_row).2ᵀ
    (fun j : Fin k₂ ↦ (partitionedDeimBlock Aᵀ rowPart dR hdR_row j)ᵀ)
    (fun j _ ↦ by
      simpa only [Matrix.transpose_transpose] using
        range_partitionedDeimBlock_le Aᵀ rowPart dR hdR_row j)
    hres
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- Instantiation of the Section 7 CUR theorem to rank-clamped `adaptivePartitionedDeim` applied to
`A` and `Aᵀ`. -/
theorem adaptivePartitionedDeim_cur_error_le {m n k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (colPart : Fin n → Fin k₁) (dC : Fin k₁ → ℕ)
    (rowPart : Fin m → Fin k₂) (dR : Fin k₂ → ℕ)
    (hres : 1 ≤ ‖A - A.truncatedSVD r‖) :
    let C := (adaptivePartitionedDeim A colPart dC).2
    let R := (adaptivePartitionedDeim Aᵀ rowPart dR).2ᵀ
    let U := C.pinv * A * R.pinv
    let Cᵢ := adaptivePartitionedDeimBlock A colPart dC
    let Rⱼ := fun j : Fin k₂ ↦ (adaptivePartitionedDeimBlock Aᵀ rowPart dR j)ᵀ
    let γ_C := maxClusterColResidualOn Finset.univ A colPart Cᵢ
    let γ_R := maxClusterRowResidualOn Finset.univ A rowPart Rⱼ
    ‖A - C * U * R‖ ≤
      (Real.sqrt (2 * (k₁ : ℝ) * γ_C) + Real.sqrt (2 * (k₂ : ℝ) * γ_R)) *
        ‖A - A.truncatedSVD r‖ := by
  have h := cur_frobenius_residual_le A r
    colPart Finset.univ (fun i hi ↦ absurd (Finset.mem_univ i) hi)
    (adaptivePartitionedDeim A colPart dC).2 (adaptivePartitionedDeimBlock A colPart dC)
    (fun i _ ↦ range_adaptivePartitionedDeimBlock_le A colPart dC i)
    rowPart Finset.univ (fun j hj ↦ absurd (Finset.mem_univ j) hj)
    (adaptivePartitionedDeim Aᵀ rowPart dR).2ᵀ
    (fun j : Fin k₂ ↦ (adaptivePartitionedDeimBlock Aᵀ rowPart dR j)ᵀ)
    (fun j _ ↦ by
      simpa only [Matrix.transpose_transpose] using
        range_adaptivePartitionedDeimBlock_le Aᵀ rowPart dR j)
    hres
  simpa only [Finset.card_univ, Fintype.card_fin] using h

end CURBound

end Papers.arxiv_2402_07325
