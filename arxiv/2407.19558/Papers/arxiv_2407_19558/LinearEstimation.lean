module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunseung Kang, Zijian Guo, Zhonghua Liu,
   Dylan Small, "Identification and Inference with Invalid Instruments", arXiv:2407.19558 (v1),
   https://arxiv.org/abs/2407.19558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19558.Defs
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.List.GetD
import Mathlib.Data.List.Pairwise
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2407_19558.LinearIdentification

/-!
# Linear IV Estimators, Confidence Sets, and Two-Sample Summary MR

Formalization of the finite-sample estimators, pointwise and uniformly valid confidence sets, and
two-sample summary data Mendelian randomization model from Sections 2.3 and 2.4 of Kang, Guo, Liu,
and Small (`arXiv:2407.19558v1`): projection matrices and oracle TSLS, Han's (2008) median
estimator, Kang et al.'s (2016) SISVIVE two-step Lasso reformulation, Kolesár et al.'s (2015)
`k`-class and orthogonality identification, Windmeijer et al.'s (2019, 2021) adaptive Lasso and
CIM, Guo et al.'s (2018) TSHT voting selection, Kang et al.'s (2022) union confidence interval,
Guo's (2023) searching and search-and-sampling confidence sets, and the two-sample summary data MR
model (with ZEMPA and balanced horizontal pleiotropy).

## Source correspondence

Compiled source: `Revision_vFinal.tex` (`arXiv:2407.19558v1`).

- Sec. 2.3.1, `\ref{eq:tsls_est}` (ll. 219–226): `projMatrix`, `residualProjMatrix`,
  `vecProjMatrix`, `submatrixCompl`, `tslsObjective`, `tslsObjective_eq_zero_of_noiseless`,
  `tslsObjective_unique_min_of_noiseless`.
- Sec. 2.3.1, `\ref{eq:med_est}` (ll. 227–248): `olsGammaHat`, `olsgammaHat`, `instrumentRatio`,
  `finiteMedian`, `medianEstimator`, `abs_finiteMedian_sub_le_of_majority`,
  `medianEstimator_eq_of_satisfiesMajorityRule`, `medianEstimator_tendsto_of_satisfiesMajorityRule`.
- Sec. 2.3.1, `\ref{eq:sisVIVE}` (ll. 251–261): `l1Norm`, `sisviveJointObjective`,
  `sisviveBetaOfPi`, `sisviveProfileObjective`, `sisviveJointObjective_eq_profile_add`,
  `isMinOn_sisviveJointObjective_iff`.
- Sec. 2.3.1, `\ref{eq:ortho}` (ll. 263–275): `kClassParameter`, `kClassEstimator`,
  `causalEffect_eq_of_ortho_cov`, `causalEffect_eq_of_ortho`.
- Sec. 2.3.2 (ll. 281–322): `adaptiveLassoInitialPi`, `adaptiveLassoObjective`,
  `adaptiveLassoBetaOfPi`, `tshtVotingMatrix`, `tshtVoteCount`, `tshtSelectedSet`,
  `tshtSelectedSet_eq_validInstruments`, `cimWorkingInterval`, `IsPairwiseOverlappingCluster`,
  `cimSelectedClusters`.
- Sec. 2.3.3, `\ref{eq: thresholding searching}`–`\ref{eq: shrink thre}` (ll. 349–396):
  `unionConfidenceSet`, `unionConfidenceSet_coverage`, `searchingVoteCount`,
  `searchingConfidenceSet`, `mem_searchingConfidenceSet_of_forall_valid`,
  `searchingConfidenceSet_coverage`, `resampledSearchingSet`, `activeResampledIndices`,
  `searchAndSamplingInterval`.
- Sec. 2.4, `\ref{eq:summaryMR}` (ll. 401–411): `TwoSampleSummaryMRModel`, `SatisfiesZempa`,
  `IsBalancedPleiotropy`, `twoSampleSummaryMRWitness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19558

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

/-! ### 1. Projection Matrices & Oracle Two-Stage Least Squares -/

section ProjectionsAndTSLS

variable {n κ ι : Type*}

/-- Orthogonal projection matrix `𝐏_X = X (Xᵀ X)⁻¹ Xᵀ` onto the column space of `X`. -/
noncomputable def projMatrix [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix n κ ℝ) : Matrix n n ℝ :=
  X * (gramMatrix X)⁻¹ * Xᵀ

/-- Definition lemma for `projMatrix`. -/
theorem projMatrix_def [Fintype n] [Fintype κ] [DecidableEq κ] (X : Matrix n κ ℝ) :
    projMatrix X = X * (gramMatrix X)⁻¹ * Xᵀ := by rfl

/-- The projection matrix `projMatrix X` is symmetric. -/
theorem projMatrix_isSymm [Fintype n] [Fintype κ] [DecidableEq κ] (X : Matrix n κ ℝ) :
    (projMatrix X).IsSymm := by
  rw [Matrix.IsSymm, projMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, gramMatrix_transpose,
    Matrix.mul_assoc]

/-- Transpose invariance of `projMatrix X`. -/
@[simp]
theorem projMatrix_transpose [Fintype n] [Fintype κ] [DecidableEq κ] (X : Matrix n κ ℝ) :
    (projMatrix X)ᵀ = projMatrix X :=
  projMatrix_isSymm X

/-- Action of `projMatrix X` on a vector equals fitted OLS values `X *ᵥ multipleOlsEstimate X y`. -/
theorem projMatrix_mulVec_eq_multipleOlsEstimate [Fintype n] [Fintype κ] [DecidableEq κ]
    (X : Matrix n κ ℝ) (y : n → ℝ) :
    projMatrix X *ᵥ y = X *ᵥ multipleOlsEstimate X y := by
  rw [projMatrix_def, multipleOlsEstimate_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Idempotency of `projMatrix X` when `gramMatrix X` has invertible determinant. -/
theorem projMatrix_mul_self [Fintype n] [Fintype κ] [DecidableEq κ] {X : Matrix n κ ℝ}
    (hX : IsUnit (gramMatrix X).det) :
    projMatrix X * projMatrix X = projMatrix X := by
  rw [projMatrix_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᵀ X, ← gramMatrix_def, ← Matrix.mul_assoc (gramMatrix X),
    Matrix.mul_nonsing_inv _ hX, Matrix.one_mul]

/-- Fixed-point property `𝐏_X (X v) = X v` when `gramMatrix X` has invertible determinant. -/
theorem projMatrix_mulVec_mulVec [Fintype n] [Fintype κ] [DecidableEq κ] {X : Matrix n κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (v : κ → ℝ) :
    projMatrix X *ᵥ (X *ᵥ v) = X *ᵥ v := by
  rw [projMatrix_mulVec_eq_multipleOlsEstimate, multipleOlsEstimate_mulVec hX]

/-- Residual orthogonal projection matrix `𝐏_X^⊥ = I - 𝐏_X`. -/
noncomputable def residualProjMatrix [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (X : Matrix n κ ℝ) : Matrix n n ℝ :=
  1 - projMatrix X

/-- Definition lemma for `residualProjMatrix`. -/
theorem residualProjMatrix_def [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (X : Matrix n κ ℝ) :
    residualProjMatrix X = 1 - projMatrix X := by rfl

/-- The residual projection matrix `residualProjMatrix X` is symmetric. -/
theorem residualProjMatrix_isSymm [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (X : Matrix n κ ℝ) :
    (residualProjMatrix X).IsSymm := by
  rw [Matrix.IsSymm, residualProjMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    projMatrix_transpose]

/-- Transpose invariance of `residualProjMatrix X`. -/
@[simp]
theorem residualProjMatrix_transpose [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (X : Matrix n κ ℝ) :
    (residualProjMatrix X)ᵀ = residualProjMatrix X :=
  residualProjMatrix_isSymm X

/-- Idempotency of `residualProjMatrix X` when `gramMatrix X` has invertible determinant. -/
theorem residualProjMatrix_mul_self [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    {X : Matrix n κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    residualProjMatrix X * residualProjMatrix X = residualProjMatrix X := by
  rw [residualProjMatrix_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, projMatrix_mul_self hX]
  abel

/-- Annihilation of column-space vectors `𝐏_X^⊥ (X v) = 0` under full column rank. -/
theorem residualProjMatrix_mulVec_mulVec [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    {X : Matrix n κ ℝ} (hX : IsUnit (gramMatrix X).det) (v : κ → ℝ) :
    residualProjMatrix X *ᵥ (X *ᵥ v) = 0 := by
  rw [residualProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    projMatrix_mulVec_mulVec hX v, sub_self]

/-- Rank-one orthogonal projection matrix `𝐏_u = (1 / (u ⬝ᵥ u)) u uᵀ` onto `span{u}`. -/
noncomputable def vecProjMatrix [Fintype n] (u : n → ℝ) : Matrix n n ℝ :=
  (1 / (u ⬝ᵥ u)) • Matrix.of fun i j ↦ u i * u j

/-- Definition lemma for `vecProjMatrix`. -/
theorem vecProjMatrix_def [Fintype n] (u : n → ℝ) :
    vecProjMatrix u = (1 / (u ⬝ᵥ u)) • Matrix.of fun i j ↦ u i * u j := by rfl

/-- Entrywise evaluation of `vecProjMatrix`. -/
@[simp]
theorem vecProjMatrix_apply [Fintype n] (u : n → ℝ) (i j : n) :
    vecProjMatrix u i j = (u ⬝ᵥ u)⁻¹ * (u i * u j) := by
  simp [vecProjMatrix_def]

/-- The rank-one projection matrix `vecProjMatrix u` is symmetric. -/
theorem vecProjMatrix_isSymm [Fintype n] (u : n → ℝ) : (vecProjMatrix u).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Transpose invariance of `vecProjMatrix u`. -/
@[simp]
theorem vecProjMatrix_transpose [Fintype n] (u : n → ℝ) :
    (vecProjMatrix u)ᵀ = vecProjMatrix u :=
  vecProjMatrix_isSymm u

/-- Action of `vecProjMatrix u` on `v` equals the scalar projection `((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u`. -/
theorem vecProjMatrix_mulVec [Fintype n] (u v : n → ℝ) :
    vecProjMatrix u *ᵥ v = ((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecProjMatrix_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_inv_mul]
  calc (∑ j : n, ((u ⬝ᵥ u)⁻¹ * (u i * u j)) * v j)
    _ = ∑ j : n, ((u ⬝ᵥ u)⁻¹ * u i) * (u j * v j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = ((u ⬝ᵥ u)⁻¹ * u i) * (∑ j : n, u j * v j) := (Finset.mul_sum _ _ _).symm
    _ = (u ⬝ᵥ u)⁻¹ * (∑ j : n, u j * v j) * u i := by ring

private lemma dotProduct_self_pos_of_ne_zero [Fintype n] {u : n → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  have hsq : u ⬝ᵥ u = ∑ i : n, u i ^ 2 := by simp only [dotProduct, sq]
  have hnonneg : 0 ≤ u ⬝ᵥ u := by rw [hsq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg (fun h0 ↦ hu ?_)
  have hzero : (∑ i : n, u i ^ 2) = 0 := by rw [← hsq, ← h0]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (u i)] at hzero
  ext i
  simpa using hzero i (Finset.mem_univ i)

/-- Fixed-point property `vecProjMatrix u *ᵥ u = u` for `u ≠ 0`. -/
theorem vecProjMatrix_mulVec_self [Fintype n] {u : n → ℝ} (hu : u ≠ 0) :
    vecProjMatrix u *ᵥ u = u := by
  have hpos : u ⬝ᵥ u ≠ 0 := (dotProduct_self_pos_of_ne_zero hu).ne'
  rw [vecProjMatrix_mulVec, div_self hpos, one_smul]

/-- Submatrix `Z_{𝒱^c}` formed by restricting `Z` to columns outside `V`. -/
def submatrixCompl (Z : Matrix n ι ℝ) (V : Finset ι) : Matrix n {j : ι // j ∉ V} ℝ :=
  Matrix.of fun i j ↦ Z i j.1

/-- Definition lemma for `submatrixCompl`. -/
theorem submatrixCompl_def (Z : Matrix n ι ℝ) (V : Finset ι) :
    submatrixCompl Z V = Matrix.of fun i j ↦ Z i j.1 := by rfl

/-- Entrywise evaluation of `submatrixCompl`. -/
@[simp]
theorem submatrixCompl_apply (Z : Matrix n ι ℝ) (V : Finset ι) (i : n)
    (j : {j : ι // j ∉ V}) :
    submatrixCompl Z V i j = Z i j.1 := by rfl

private noncomputable def extendCompl (V : Finset ι) (v : {j : ι // j ∉ V} → ℝ) : ι → ℝ := by
  classical
  exact fun j ↦ if hj : j ∈ V then 0 else v ⟨j, hj⟩

private lemma extendCompl_of_mem {V : Finset ι} (v : {j : ι // j ∉ V} → ℝ) {j : ι}
    (hj : j ∈ V) : extendCompl V v j = 0 := by
  simp [extendCompl, hj]

private lemma extendCompl_of_notMem {V : Finset ι} (v : {j : ι // j ∉ V} → ℝ) {j : ι}
    (hj : j ∉ V) : extendCompl V v j = v ⟨j, hj⟩ := by
  simp [extendCompl, hj]

private lemma submatrixCompl_mulVec_eq [Fintype ι] [DecidableEq ι] (Z : Matrix n ι ℝ)
    (V : Finset ι) (v : {j : ι // j ∉ V} → ℝ) :
    submatrixCompl Z V *ᵥ v = Z *ᵥ extendCompl V v := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  conv_rhs =>
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ V)]
  have hzero : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ V), Z i j * extendCompl V v j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [extendCompl_of_mem v (Finset.mem_filter.mp hj).2, mul_zero]
  rw [hzero, zero_add]
  symm
  rw [Finset.sum_subtype (Finset.univ.filter fun j ↦ j ∉ V) (p := fun j ↦ j ∉ V)
    (fun j ↦ by simp) (fun j ↦ Z i j * extendCompl V v j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [submatrixCompl_apply, extendCompl_of_notMem v j.2]

private lemma mulVec_eq_submatrixCompl_of_valid [Fintype ι] [DecidableEq ι] (Z : Matrix n ι ℝ)
    {V : Finset ι} {π : ι → ℝ} (hπ : ∀ j ∈ V, π j = 0) :
    Z *ᵥ π = submatrixCompl Z V *ᵥ (fun j : {j : ι // j ∉ V} ↦ π j.1) := by
  rw [submatrixCompl_mulVec_eq]
  congr 1
  ext j
  by_cases hj : j ∈ V
  · rw [extendCompl_of_mem _ hj, hπ j hj]
  · rw [extendCompl_of_notMem _ hj]

/-- Two-stage least squares objective `1/2 ‖𝐏_Z (Y - b D - Z_{𝒱^c} π_{𝒱^c})‖₂²`
for a candidate valid instrument set `V`. -/
noncomputable def tslsObjective [Fintype n] [Fintype ι] [DecidableEq ι] (Z : Matrix n ι ℝ)
    (D Y : n → ℝ) (V : Finset ι) (b : ℝ) (πCompl : {j : ι // j ∉ V} → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : n, ((projMatrix Z *ᵥ (Y - b • D - submatrixCompl Z V *ᵥ πCompl)) i) ^ 2

/-- Definition lemma for `tslsObjective`. -/
theorem tslsObjective_def [Fintype n] [Fintype ι] [DecidableEq ι] (Z : Matrix n ι ℝ)
    (D Y : n → ℝ) (V : Finset ι) (b : ℝ) (πCompl : {j : ι // j ∉ V} → ℝ) :
    tslsObjective Z D Y V b πCompl =
      (1 / 2 : ℝ) *
        ∑ i : n, ((projMatrix Z *ᵥ (Y - b • D - submatrixCompl Z V *ᵥ πCompl)) i) ^ 2 := by rfl

/-- The TSLS objective is unconditionally nonnegative. -/
theorem tslsObjective_nonneg [Fintype n] [Fintype ι] [DecidableEq ι] (Z : Matrix n ι ℝ)
    (D Y : n → ℝ) (V : Finset ι) (b : ℝ) (πCompl : {j : ι // j ∉ V} → ℝ) :
    0 ≤ tslsObjective Z D Y V b πCompl := by
  rw [tslsObjective_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact recovery and optimality of oracle TSLS when `Y = β D + Z π + ε` with `Zᵀ ε = 0` and
`π_j = 0` for all `j ∈ V`. -/
theorem tslsObjective_eq_zero_of_noiseless [Fintype n] [Fintype ι] [DecidableEq ι]
    {Z : Matrix n ι ℝ} {D Y ε : n → ℝ} {V : Finset ι} {β : ℝ} {π : ι → ℝ}
    (hY : Y = β • D + Z *ᵥ π + ε) (hε : Zᵀ *ᵥ ε = 0) (hV : ∀ j ∈ V, π j = 0) :
    tslsObjective Z D Y V β (fun j : {j : ι // j ∉ V} ↦ π j.1) = 0 ∧
      ∀ b πCompl,
        tslsObjective Z D Y V β (fun j : {j : ι // j ∉ V} ↦ π j.1) ≤
          tslsObjective Z D Y V b πCompl := by
  have hres : Y - β • D - submatrixCompl Z V *ᵥ (fun j : {j : ι // j ∉ V} ↦ π j.1) = ε := by
    rw [hY, ← mulVec_eq_submatrixCompl_of_valid Z hV]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hproj : projMatrix Z *ᵥ ε = 0 := by
    rw [projMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hε, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have h0 : tslsObjective Z D Y V β (fun j : {j : ι // j ∉ V} ↦ π j.1) = 0 := by
    rw [tslsObjective_def, hres, hproj]; simp
  exact ⟨h0, fun b πCompl ↦ h0 ▸ tslsObjective_nonneg Z D Y V b πCompl⟩

/-- Uniqueness of the oracle TSLS minimizer when `gramMatrix Z` is invertible and `𝐏_Z D` is not
in the column space of `Z_{𝒱^c}`. -/
theorem tslsObjective_unique_min_of_noiseless [Fintype n] [Fintype ι] [DecidableEq ι]
    {Z : Matrix n ι ℝ} {D Y ε : n → ℝ} {V : Finset ι} {β : ℝ} {π : ι → ℝ}
    (hZ : IsUnit (gramMatrix Z).det) (hY : Y = β • D + Z *ᵥ π + ε) (hε : Zᵀ *ᵥ ε = 0)
    (hV : ∀ j ∈ V, π j = 0)
    (hcol : ∀ c : {j : ι // j ∉ V} → ℝ, submatrixCompl Z V *ᵥ c ≠ projMatrix Z *ᵥ D)
    {b : ℝ} {πCompl : {j : ι // j ∉ V} → ℝ}
    (hmin : ∀ b' π', tslsObjective Z D Y V b πCompl ≤ tslsObjective Z D Y V b' π') :
    b = β ∧ πCompl = fun j : {j : ι // j ∉ V} ↦ π j.1 := by
  let πCompl₀ : {j : ι // j ∉ V} → ℝ := fun j ↦ π j.1
  have hopt := tslsObjective_eq_zero_of_noiseless hY hε hV
  have hzero_obj : tslsObjective Z D Y V b πCompl = 0 :=
    le_antisymm ((hmin β πCompl₀).trans hopt.1.le) (tslsObjective_nonneg Z D Y V b πCompl)
  rw [tslsObjective_def] at hzero_obj
  have hsum : (∑ i : n,
      ((projMatrix Z *ᵥ (Y - b • D - submatrixCompl Z V *ᵥ πCompl)) i) ^ 2) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum
  have hproj_zero : projMatrix Z *ᵥ (Y - b • D - submatrixCompl Z V *ᵥ πCompl) = 0 := by
    ext i; simpa using hsum i (Finset.mem_univ i)
  have hproj_eps : projMatrix Z *ᵥ (Y - β • D - submatrixCompl Z V *ᵥ πCompl₀) = 0 := by
    rw [hY, ← mulVec_eq_submatrixCompl_of_valid Z hV]
    have hdiff : β • D + Z *ᵥ π + ε - β • D - Z *ᵥ π = ε := by ext i; simp; ring
    rw [hdiff, projMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hε, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hdiff_proj : projMatrix Z *ᵥ
      ((b - β) • D + submatrixCompl Z V *ᵥ (πCompl - πCompl₀)) = 0 := by
    have hvec : (b - β) • D + submatrixCompl Z V *ᵥ (πCompl - πCompl₀) =
        (Y - β • D - submatrixCompl Z V *ᵥ πCompl₀) -
          (Y - b • D - submatrixCompl Z V *ᵥ πCompl) := by
      rw [Matrix.mulVec_sub]; ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec, Matrix.mulVec_sub, hproj_eps, hproj_zero, sub_zero]
  have hproj_sub : projMatrix Z *ᵥ (submatrixCompl Z V *ᵥ (πCompl - πCompl₀)) =
      submatrixCompl Z V *ᵥ (πCompl - πCompl₀) := by
    rw [submatrixCompl_mulVec_eq, projMatrix_mulVec_mulVec hZ]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hproj_sub] at hdiff_proj
  have hb : b = β := by
    by_contra hne
    have hsol : submatrixCompl Z V *ᵥ ((b - β)⁻¹ • (πCompl₀ - πCompl)) = projMatrix Z *ᵥ D := by
      rw [Matrix.mulVec_smul, ← neg_sub πCompl πCompl₀, Matrix.mulVec_neg,
        ← eq_neg_of_add_eq_zero_left hdiff_proj, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne),
        one_smul]
    exact hcol _ hsol
  refine ⟨hb, ?_⟩
  rw [hb, sub_self, zero_smul, zero_add, submatrixCompl_mulVec_eq] at hdiff_proj
  have hext : extendCompl V (πCompl - πCompl₀) = 0 :=
    ((isUnit_det_gramMatrix_iff_injective Z).mp hZ) (hdiff_proj.trans (Matrix.mulVec_zero Z).symm)
  ext j
  have hj := congrFun hext j.1
  rw [extendCompl_of_notMem _ j.2] at hj
  exact sub_eq_zero.mp hj

end ProjectionsAndTSLS

/-! ### 2. Median Estimator (Han 2008) -/

section MedianEstimator

variable {n ι : Type*}

/-- Sample reduced-form outcome OLS estimator `Γ̂ = (Zᵀ Z)⁻¹ Zᵀ Y`. -/
noncomputable def olsGammaHat [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (Y : n → ℝ) : ι → ℝ :=
  multipleOlsEstimate Z Y

/-- Definition lemma for `olsGammaHat`. -/
theorem olsGammaHat_def [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (Y : n → ℝ) :
    olsGammaHat Z Y = multipleOlsEstimate Z Y := by rfl

/-- Sample first-stage OLS estimator `γ̂ = (Zᵀ Z)⁻¹ Zᵀ D`. -/
noncomputable def olsgammaHat [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D : n → ℝ) : ι → ℝ :=
  multipleOlsEstimate Z D

/-- Definition lemma for `olsgammaHat`. -/
theorem olsgammaHat_def [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D : n → ℝ) :
    olsgammaHat Z D = multipleOlsEstimate Z D := by rfl

/-- Instrument-specific Wald ratio `β̃_j = Γ̂_j / γ̂_j`. -/
noncomputable def instrumentRatio (ΓHat γHat : ι → ℝ) (j : ι) : ℝ :=
  ΓHat j / γHat j

/-- Definition lemma for `instrumentRatio`. -/
theorem instrumentRatio_def (ΓHat γHat : ι → ℝ) :
    instrumentRatio ΓHat γHat = fun j ↦ ΓHat j / γHat j := by rfl

/-- Componentwise evaluation of `instrumentRatio`. -/
@[simp]
theorem instrumentRatio_apply (ΓHat γHat : ι → ℝ) (j : ι) :
    instrumentRatio ΓHat γHat j = ΓHat j / γHat j := by rfl

/-- Standard sample median `(L[(p - 1)/2] + L[p/2]) / 2` of the sorted values of `r : ι → ℝ`. -/
noncomputable def finiteMedian [Fintype ι] (r : ι → ℝ) : ℝ :=
  let L := (Finset.univ.val.map r).sort (· ≤ ·)
  let p := Fintype.card ι
  (L.getD ((p - 1) / 2) 0 + L.getD (p / 2) 0) / 2

/-- Definition lemma for `finiteMedian`. -/
theorem finiteMedian_def [Fintype ι] (r : ι → ℝ) :
    finiteMedian r =
      let L := (Finset.univ.val.map r).sort (· ≤ ·)
      let p := Fintype.card ι
      (L.getD ((p - 1) / 2) 0 + L.getD (p / 2) 0) / 2 := by rfl

/-- Han's (2008) median estimator `β̂_med = median{Γ̂_1 / γ̂_1, ..., Γ̂_p / γ̂_p}`. -/
noncomputable def medianEstimator [Fintype ι] (ΓHat γHat : ι → ℝ) : ℝ :=
  finiteMedian (instrumentRatio ΓHat γHat)

/-- Definition lemma for `medianEstimator`. -/
theorem medianEstimator_def [Fintype ι] (ΓHat γHat : ι → ℝ) :
    medianEstimator ΓHat γHat = finiteMedian (instrumentRatio ΓHat γHat) := by rfl

private lemma length_filter_sort_eq [Fintype ι] (r : ι → ℝ) (q : ℝ → Prop) [DecidablePred q] :
    (((Finset.univ.val.map r).sort (· ≤ ·)).filter (fun x ↦ decide (q x))).length =
      (Finset.univ.filter fun j ↦ q (r j)).card := by
  let L := (Finset.univ.val.map r).sort (· ≤ ·)
  have hcoe : (↑(L.filter (fun x ↦ decide (q x))) : Multiset ℝ) =
      Multiset.filter q (Finset.univ.val.map r) := by
    rw [← Multiset.sort_eq (Finset.univ.val.map r) (· ≤ ·), ← Multiset.filter_coe q L]
  have hmap : Multiset.filter q (Finset.univ.val.map r) =
      (Multiset.filter (q ∘ r) Finset.univ.val).map r := Multiset.filter_map q r Finset.univ.val
  rw [← Multiset.coe_card (L.filter (fun x ↦ decide (q x))), hcoe, hmap, Multiset.card_map]
  rfl

/-- Finite-sample majority robustness bound for `finiteMedian`: if strictly more than half of the
indices satisfy `|r j - β| ≤ η`, then `|finiteMedian r - β| ≤ η`. -/
theorem abs_finiteMedian_sub_le_of_majority [Fintype ι] (r : ι → ℝ) {β η : ℝ}
    (hmaj : Fintype.card ι <
      2 * (@Finset.filter ι (fun j ↦ |r j - β| ≤ η) (Classical.decPred _) Finset.univ).card) :
    |finiteMedian r - β| ≤ η := by
  classical
  let q : ℝ → Prop := fun x ↦ |x - β| ≤ η
  let L := (Finset.univ.val.map r).sort (· ≤ ·)
  let p := Fintype.card ι
  have hLlen : L.length = p := by
    rw [Multiset.length_sort, Multiset.card_map]; exact Finset.univ.card_def.symm
  have hLsort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hq_count : Fintype.card ι < 2 * (L.filter (fun x ↦ decide (q x))).length := by
    rw [length_filter_sort_eq r q]; exact hmaj
  have hcard_le : (L.filter (fun x ↦ decide (q x))).length ≤ p := by
    simpa [hLlen] using List.length_filter_le (fun x ↦ decide (q x)) L
  have hp_pos : 0 < p := by omega
  have hi1 : (p - 1) / 2 < L.length := by rw [hLlen]; omega
  have hi2 : p / 2 < L.length := by rw [hLlen]; omega
  have hlow : β - η ≤ L[(p - 1) / 2] := by
    by_contra hlt
    push Not at hlt
    let m := (p - 1) / 2 + 1
    have hsplit : (L.filter (fun x ↦ decide (q x))).length =
        ((L.take m).filter (fun x ↦ decide (q x))).length +
          ((L.drop m).filter (fun x ↦ decide (q x))).length := by
      rw [← List.length_append, ← List.filter_append, List.take_append_drop]
    have htake_empty : (L.take m).filter (fun x ↦ decide (q x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hx
      have hk_le : k ≤ (p - 1) / 2 := by omega
      have hle : L[k] ≤ L[(p - 1) / 2] := by
        obtain rfl | hkl := eq_or_lt_of_le hk_le
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hLsort k ((p - 1) / 2) (by omega) hi1 hkl
      simp only [q, decide_eq_true_eq, abs_sub_le_iff]
      intro habs; linarith
    have hlen_le : (L.filter (fun x ↦ decide (q x))).length ≤ (L.drop m).length := by
      rw [hsplit, htake_empty]; simpa using List.length_filter_le (fun x ↦ decide (q x)) (L.drop m)
    have hdrop_len : (L.drop m).length = p - m := by rw [List.length_drop, hLlen]
    omega
  have hhigh : L[p / 2] ≤ β + η := by
    by_contra hgt
    push Not at hgt
    let m := p / 2
    have hsplit : (L.filter (fun x ↦ decide (q x))).length =
        ((L.take m).filter (fun x ↦ decide (q x))).length +
          ((L.drop m).filter (fun x ↦ decide (q x))).length := by
      rw [← List.length_append, ← List.filter_append, List.take_append_drop]
    have hdrop_empty : (L.drop m).filter (fun x ↦ decide (q x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hx
      have hle : L[p / 2] ≤ L[m + k] := by
        obtain rfl | hkpos := Nat.eq_zero_or_pos k
        · simp [m]
        · exact List.pairwise_iff_getElem.mp hLsort (p / 2) (m + k) hi2 (by omega) (by omega)
      simp only [q, decide_eq_true_eq, abs_sub_le_iff]
      intro habs; linarith
    have hlen_le : (L.filter (fun x ↦ decide (q x))).length ≤ (L.take m).length := by
      rw [hsplit, hdrop_empty]; simpa using List.length_filter_le (fun x ↦ decide (q x)) (L.take m)
    have htake_len : (L.take m).length = min m p := by rw [List.length_take, hLlen]
    omega
  have hmid : L[(p - 1) / 2] ≤ L[p / 2] := by
    obtain heq | hlt := eq_or_lt_of_le (show (p - 1) / 2 ≤ p / 2 by omega)
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp hLsort ((p - 1) / 2) (p / 2) hi1 hi2 hlt
  have hmed_eq : finiteMedian r = (L[(p - 1) / 2] + L[p / 2]) / 2 := by
    rw [finiteMedian_def]; dsimp [L, p]
    rw [List.getD_eq_getElem L 0 hi1, List.getD_eq_getElem L 0 hi2]
  rw [hmed_eq, abs_sub_le_iff]
  constructor <;> linarith

/-- Finite-sample majority robustness bound for `medianEstimator`. -/
theorem abs_medianEstimator_sub_le_of_majority [Fintype ι] (ΓHat γHat : ι → ℝ) {β η : ℝ}
    (hmaj : Fintype.card ι <
      2 * (@Finset.filter ι (fun j ↦ |instrumentRatio ΓHat γHat j - β| ≤ η)
        (Classical.decPred _) Finset.univ).card) :
    |medianEstimator ΓHat γHat - β| ≤ η :=
  abs_finiteMedian_sub_le_of_majority (instrumentRatio ΓHat γHat) hmaj

/-- Exact population recovery of the median estimator under the majority rule. -/
theorem medianEstimator_eq_of_satisfiesMajorityRule [Fintype ι] {γ Γ π : ι → ℝ} {β : ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π) (hγ : ∀ j : ι, γ j ≠ 0)
    (hmaj : SatisfiesMajorityRule π) :
    medianEstimator Γ γ = β := by
  classical
  have hsub : validInstruments π ⊆ Finset.univ.filter fun j ↦ |instrumentRatio Γ γ j - β| ≤ 0 := by
    intro j hj
    rw [mem_validInstruments_iff] at hj
    simp [instrumentRatio_apply, (causalEffect_eq_of_isValidInstrument hdec (hγ j) hj).symm]
  have hcard : Fintype.card ι <
      2 * (Finset.univ.filter fun j ↦ |instrumentRatio Γ γ j - β| ≤ 0).card := by
    have hle := Finset.card_le_card hsub; rw [satisfiesMajorityRule_iff] at hmaj; omega
  have habs := abs_medianEstimator_sub_le_of_majority Γ γ hcard
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))

/-- Consistency of the median estimator under the majority rule as `(Γ̂_k, γ̂_k) → (Γ, γ)`. -/
theorem medianEstimator_tendsto_of_satisfiesMajorityRule [Fintype ι] {α : Type*}
    {F : Filter α} {γ Γ π : ι → ℝ} {β : ℝ} {ΓHat γHat : α → ι → ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π) (hγ : ∀ j : ι, γ j ≠ 0)
    (hmaj : SatisfiesMajorityRule π)
    (hΓ_lim : ∀ j : ι, Filter.Tendsto (fun k ↦ ΓHat k j) F (nhds (Γ j)))
    (hγ_lim : ∀ j : ι, Filter.Tendsto (fun k ↦ γHat k j) F (nhds (γ j))) :
    Filter.Tendsto (fun k ↦ medianEstimator (ΓHat k) (γHat k)) F (nhds β) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ j ∈ validInstruments π,
      ∀ᶠ k in F, |instrumentRatio (ΓHat k) (γHat k) j - β| ≤ ε / 2 := by
    intro j hj
    rw [mem_validInstruments_iff] at hj
    have hratio : Filter.Tendsto (fun k ↦ instrumentRatio (ΓHat k) (γHat k) j) F (nhds β) := by
      rw [causalEffect_eq_of_isValidInstrument hdec (hγ j) hj]
      exact (hΓ_lim j).div (hγ_lim j) (hγ j)
    filter_upwards [(Metric.tendsto_nhds.mp hratio) (ε / 2) (half_pos hε)] with k hk
    simpa [Real.dist_eq] using hk.le
  filter_upwards [(validInstruments π).eventually_all.mpr hev] with k hk
  have hsub : validInstruments π ⊆
      Finset.univ.filter fun j ↦ |instrumentRatio (ΓHat k) (γHat k) j - β| ≤ ε / 2 := fun j hj ↦ by
    simpa using hk j hj
  have hcard : Fintype.card ι <
      2 * (Finset.univ.filter fun j ↦ |instrumentRatio (ΓHat k) (γHat k) j - β| ≤ ε / 2).card := by
    have hle := Finset.card_le_card hsub; rw [satisfiesMajorityRule_iff] at hmaj; omega
  have habs := abs_medianEstimator_sub_le_of_majority (ΓHat k) (γHat k) hcard
  rw [Real.dist_eq]
  linarith

end MedianEstimator

/-! ### 3. SISVIVE Estimator & Two-Step Lasso Reformulation (Kang et al. 2016) -/

section SISVIVE

variable {n ι : Type*}

/-- `ℓ₁` norm `‖v‖₁ = ∑ j, |v_j|` on `ι → ℝ`. -/
def l1Norm [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ j : ι, |v j|

/-- Definition lemma for `l1Norm`. -/
theorem l1Norm_def [Fintype ι] (v : ι → ℝ) : l1Norm v = ∑ j : ι, |v j| := by rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg [Fintype ι] (v : ι → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Joint SISVIVE objective `(1/2) ‖𝐏_Z (Y - b D - Z π)‖₂² + λ ‖π‖₁`. -/
noncomputable def sisviveJointObjective [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (lam b : ℝ) (π : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : n, ((projMatrix Z *ᵥ (Y - b • D - Z *ᵥ π)) i) ^ 2) + lam * l1Norm π

/-- Definition lemma for `sisviveJointObjective`. -/
theorem sisviveJointObjective_def [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (lam b : ℝ) (π : ι → ℝ) :
    sisviveJointObjective Z D Y lam b π =
      (1 / 2 : ℝ) * (∑ i : n, ((projMatrix Z *ᵥ (Y - b • D - Z *ᵥ π)) i) ^ 2) +
        lam * l1Norm π := by rfl

/-- Concentrated second-step SISVIVE estimator `β̂(π) = (𝐏_Z D)ᵀ (Y - Z π) / ‖𝐏_Z D‖₂²`. -/
noncomputable def sisviveBetaOfPi [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (π : ι → ℝ) : ℝ :=
  ((projMatrix Z *ᵥ D) ⬝ᵥ (Y - Z *ᵥ π)) / ((projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D))

/-- Definition lemma for `sisviveBetaOfPi`. -/
theorem sisviveBetaOfPi_def [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (π : ι → ℝ) :
    sisviveBetaOfPi Z D Y π =
      ((projMatrix Z *ᵥ D) ⬝ᵥ (Y - Z *ᵥ π)) / ((projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D)) := by
  rfl

/-- Concentrated SISVIVE profile objective `(1/2) ‖(𝐏_Z - 𝐏_{𝐏_Z D})(Y - Z π)‖₂² + λ ‖π‖₁`. -/
noncomputable def sisviveProfileObjective [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (lam : ℝ) (π : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ i : n, (((projMatrix Z - vecProjMatrix (projMatrix Z *ᵥ D)) *ᵥ (Y - Z *ᵥ π)) i) ^ 2) +
    lam * l1Norm π

/-- Definition lemma for `sisviveProfileObjective`. -/
theorem sisviveProfileObjective_def [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (lam : ℝ) (π : ι → ℝ) :
    sisviveProfileObjective Z D Y lam π =
      (1 / 2 : ℝ) *
          (∑ i : n,
            (((projMatrix Z - vecProjMatrix (projMatrix Z *ᵥ D)) *ᵥ (Y - Z *ᵥ π)) i) ^ 2) +
        lam * l1Norm π := by rfl

private lemma dotProduct_projMatrix_eq [Fintype n] [Fintype ι] [DecidableEq ι]
    {Z : Matrix n ι ℝ} (hZ : IsUnit (gramMatrix Z).det) (D r : n → ℝ) :
    (projMatrix Z *ᵥ D) ⬝ᵥ r = (projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ r) := by
  calc (projMatrix Z *ᵥ D) ⬝ᵥ r
    _ = ((projMatrix Z * projMatrix Z) *ᵥ D) ⬝ᵥ r := by rw [projMatrix_mul_self hZ]
    _ = (projMatrix Z *ᵥ (projMatrix Z *ᵥ D)) ⬝ᵥ r := by rw [Matrix.mulVec_mulVec]
    _ = (projMatrix Z *ᵥ D) ᵥ* (projMatrix Z)ᵀ ⬝ᵥ r := by rw [Matrix.vecMul_transpose]
    _ = (projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ r) := by
      rw [projMatrix_transpose, Matrix.dotProduct_mulVec]

private lemma pythagorean_proj_residual [Fintype n] [Fintype ι] [DecidableEq ι]
    {Z : Matrix n ι ℝ} (hZ : IsUnit (gramMatrix Z).det) {D : n → ℝ}
    (hD : projMatrix Z *ᵥ D ≠ 0) (Y : n → ℝ) (b : ℝ) (π : ι → ℝ) :
    (∑ i : n, ((projMatrix Z *ᵥ (Y - b • D - Z *ᵥ π)) i) ^ 2) =
      (∑ i : n, (((projMatrix Z - vecProjMatrix (projMatrix Z *ᵥ D)) *ᵥ (Y - Z *ᵥ π)) i) ^ 2) +
        (b - sisviveBetaOfPi Z D Y π) ^ 2 * ((projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D)) := by
  let u : n → ℝ := projMatrix Z *ᵥ D
  let r : n → ℝ := Y - Z *ᵥ π
  let w : n → ℝ := projMatrix Z *ᵥ r
  let b0 : ℝ := sisviveBetaOfPi Z D Y π
  have hu_pos : u ⬝ᵥ u ≠ 0 := (dotProduct_self_pos_of_ne_zero hD).ne'
  have hur : u ⬝ᵥ r = u ⬝ᵥ w := dotProduct_projMatrix_eq hZ D r
  have hprof_vec : (projMatrix Z - vecProjMatrix u) *ᵥ r = w - b0 • u := by
    rw [Matrix.sub_mulVec, vecProjMatrix_mulVec]
    rfl
  have hjoint_vec : projMatrix Z *ᵥ (Y - b • D - Z *ᵥ π) = (w - b0 • u) + (b0 - b) • u := by
    have hr : Y - b • D - Z *ᵥ π = r - b • D := by
      ext i
      simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hr, Matrix.mulVec_sub, Matrix.mulVec_smul]
    ext i
    simp only [w, u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have horth : (w - b0 • u) ⬝ᵥ u = 0 := by
    have hdot : (w - b0 • u) ⬝ᵥ u = w ⬝ᵥ u - b0 * (u ⬝ᵥ u) := by
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hdot, dotProduct_comm w u, ← hur]
    change u ⬝ᵥ r - ((u ⬝ᵥ r) / (u ⬝ᵥ u)) * (u ⬝ᵥ u) = 0
    rw [div_mul_cancel₀ _ hu_pos, sub_self]
  rw [hprof_vec, hjoint_vec]
  have hterm : ∀ i : n, ((w - b0 • u + (b0 - b) • u) i) ^ 2 =
      ((w - b0 • u) i) ^ 2 + (b - b0) ^ 2 * (u i * u i) +
        2 * (b0 - b) * ((w - b0 • u) i * u i) := fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have horth_sum : (∑ i : n, (w - b0 • u) i * u i) = 0 := horth
  rw [horth_sum, mul_zero, add_zero]
  have hdot_u : (∑ i : n, u i * u i) = u ⬝ᵥ u := rfl
  rw [hdot_u]

/-- Exact quadratic decomposition linking the joint SISVIVE objective and the concentrated profile
objective. -/
theorem sisviveJointObjective_eq_profile_add [Fintype n] [Fintype ι] [DecidableEq ι]
    {Z : Matrix n ι ℝ} (hZ : IsUnit (gramMatrix Z).det) {D : n → ℝ}
    (hD : projMatrix Z *ᵥ D ≠ 0) (Y : n → ℝ) (lam b : ℝ) (π : ι → ℝ) :
    sisviveJointObjective Z D Y lam b π =
      sisviveProfileObjective Z D Y lam π +
        (1 / 2 : ℝ) * (b - sisviveBetaOfPi Z D Y π) ^ 2 *
          ((projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D)) := by
  rw [sisviveJointObjective_def, sisviveProfileObjective_def,
    pythagorean_proj_residual hZ hD Y b π]
  ring

/-- Lower bound `sisviveProfileObjective ≤ sisviveJointObjective` and attainment at
`b = sisviveBetaOfPi Z D Y π`. -/
theorem sisviveProfileObjective_le_joint [Fintype n] [Fintype ι] [DecidableEq ι]
    {Z : Matrix n ι ℝ} (hZ : IsUnit (gramMatrix Z).det) {D : n → ℝ}
    (hD : projMatrix Z *ᵥ D ≠ 0) (Y : n → ℝ) (lam b : ℝ) (π : ι → ℝ) :
    sisviveProfileObjective Z D Y lam π ≤ sisviveJointObjective Z D Y lam b π ∧
      sisviveJointObjective Z D Y lam (sisviveBetaOfPi Z D Y π) π =
        sisviveProfileObjective Z D Y lam π := by
  have hpos : 0 ≤ (projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D) :=
    (dotProduct_self_pos_of_ne_zero hD).le
  refine ⟨?_, ?_⟩
  · rw [sisviveJointObjective_eq_profile_add hZ hD Y lam b π]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hpos)
  · rw [sisviveJointObjective_eq_profile_add hZ hD Y lam (sisviveBetaOfPi Z D Y π) π]
    simp

/-- Two-step SISVIVE reformulation theorem: `(β̂, π̂)` minimizes `sisviveJointObjective` iff `π̂`
minimizes `sisviveProfileObjective` and `β̂ = sisviveBetaOfPi Z D Y π̂`. -/
theorem isMinOn_sisviveJointObjective_iff [Fintype n] [Fintype ι] [DecidableEq ι]
    {Z : Matrix n ι ℝ} (hZ : IsUnit (gramMatrix Z).det) {D : n → ℝ}
    (hD : projMatrix Z *ᵥ D ≠ 0) (Y : n → ℝ) (lam βHat : ℝ) (πHat : ι → ℝ) :
    IsMinOn (fun p : ℝ × (ι → ℝ) ↦ sisviveJointObjective Z D Y lam p.1 p.2) Set.univ
        (βHat, πHat) ↔
      IsMinOn (sisviveProfileObjective Z D Y lam) Set.univ πHat ∧
        βHat = sisviveBetaOfPi Z D Y πHat := by
  have hu_pos : 0 < (projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D) :=
    dotProduct_self_pos_of_ne_zero hD
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle_b := hmin (sisviveBetaOfPi Z D Y πHat, πHat)
    dsimp only at hle_b
    have h1 := sisviveJointObjective_eq_profile_add hZ hD Y lam βHat πHat
    have h2 := (sisviveProfileObjective_le_joint hZ hD Y lam βHat πHat).2
    rw [h1, h2] at hle_b
    have hquad_zero : (1 / 2 : ℝ) * (βHat - sisviveBetaOfPi Z D Y πHat) ^ 2 *
        ((projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D)) = 0 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) * (βHat - sisviveBetaOfPi Z D Y πHat) ^ 2 *
          ((projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D)) := by positivity
      linarith
    have hsq_zero : (βHat - sisviveBetaOfPi Z D Y πHat) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hquad_zero with hhalf | hnorm
      · linarith
      · exact absurd hnorm hu_pos.ne'
    have hβ : βHat = sisviveBetaOfPi Z D Y πHat := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    refine ⟨fun π ↦ ?_, hβ⟩
    calc sisviveProfileObjective Z D Y lam πHat
      _ = sisviveJointObjective Z D Y lam (sisviveBetaOfPi Z D Y πHat) πHat :=
        (sisviveProfileObjective_le_joint hZ hD Y lam βHat πHat).2.symm
      _ = sisviveJointObjective Z D Y lam βHat πHat := by rw [hβ]
      _ ≤ sisviveJointObjective Z D Y lam (sisviveBetaOfPi Z D Y π) π :=
        hmin (sisviveBetaOfPi Z D Y π, π)
      _ = sisviveProfileObjective Z D Y lam π :=
        (sisviveProfileObjective_le_joint hZ hD Y lam 0 π).2
  · rintro ⟨hprof, hβ⟩ ⟨b, π⟩
    calc sisviveJointObjective Z D Y lam βHat πHat
      _ = sisviveJointObjective Z D Y lam (sisviveBetaOfPi Z D Y πHat) πHat := by rw [hβ]
      _ = sisviveProfileObjective Z D Y lam πHat :=
        (sisviveProfileObjective_le_joint hZ hD Y lam b πHat).2
      _ ≤ sisviveProfileObjective Z D Y lam π := hprof π
      _ ≤ sisviveJointObjective Z D Y lam b π :=
        (sisviveProfileObjective_le_joint hZ hD Y lam b π).1

end SISVIVE

/-! ### 4. k-Class Estimator & Orthogonality Identification (Kolesár et al. 2015) -/

section KClassAndOrthogonality

variable {n ι : Type*}

/-- Kolesár et al. (2015) `k`-class parameter `(1 - 1/n) / (1 - p/n - 1/n)`. -/
noncomputable def kClassParameter (nCard pCard : ℕ) : ℝ :=
  (1 - 1 / (nCard : ℝ)) / (1 - (pCard : ℝ) / (nCard : ℝ) - 1 / (nCard : ℝ))

/-- Definition lemma for `kClassParameter`. -/
theorem kClassParameter_def (nCard pCard : ℕ) :
    kClassParameter nCard pCard =
      (1 - 1 / (nCard : ℝ)) / (1 - (pCard : ℝ) / (nCard : ℝ) - 1 / (nCard : ℝ)) := by rfl

/-- `k`-class estimator `(Dᵀ (I - k 𝐏_Z^⊥) Y) / (Dᵀ (I - k 𝐏_Z^⊥) D)`. -/
noncomputable def kClassEstimator [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (k : ℝ) : ℝ :=
  (D ⬝ᵥ ((1 - k • residualProjMatrix Z) *ᵥ Y)) /
    (D ⬝ᵥ ((1 - k • residualProjMatrix Z) *ᵥ D))

/-- Definition lemma for `kClassEstimator`. -/
theorem kClassEstimator_def [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (k : ℝ) :
    kClassEstimator Z D Y k =
      (D ⬝ᵥ ((1 - k • residualProjMatrix Z) *ᵥ Y)) /
        (D ⬝ᵥ ((1 - k • residualProjMatrix Z) *ᵥ D)) := by rfl

/-- At `k = 1`, the `k`-class estimator reduces to the all-instrument TSLS ratio
`(Dᵀ 𝐏_Z Y) / (Dᵀ 𝐏_Z D)`. -/
theorem kClassEstimator_one [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) :
    kClassEstimator Z D Y 1 = (D ⬝ᵥ (projMatrix Z *ᵥ Y)) / (D ⬝ᵥ (projMatrix Z *ᵥ D)) := by
  rw [kClassEstimator_def, one_smul, residualProjMatrix_def, sub_sub_cancel]

/-- Population orthogonality identification with general instrument covariance `Σ_Z`:
if `Γ = β γ + π`, `πᵀ (Σ_Z γ) = 0`, and `γᵀ (Σ_Z γ) ≠ 0`, then `β = Γᵀ (Σ_Z γ) / γᵀ (Σ_Z γ)`. -/
theorem causalEffect_eq_of_ortho_cov [Fintype ι] {SigmaZ : Matrix ι ι ℝ} {γ Γ π : ι → ℝ} {β : ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π) (hortho : π ⬝ᵥ (SigmaZ *ᵥ γ) = 0)
    (hdenom : γ ⬝ᵥ (SigmaZ *ᵥ γ) ≠ 0) :
    (Γ ⬝ᵥ (SigmaZ *ᵥ γ)) / (γ ⬝ᵥ (SigmaZ *ᵥ γ)) = β := by
  rw [isReducedFormDecomposition_iff] at hdec
  rw [hdec, add_dotProduct, smul_dotProduct, smul_eq_mul, hortho, add_zero,
    mul_div_cancel_right₀ _ hdenom]

/-- If `Σ_Z` is positive definite and `γ ≠ 0`, then `γᵀ (Σ_Z γ) ≠ 0`, guaranteeing identifiability
under the covariance orthogonality condition. -/
theorem causalEffect_eq_of_posDef_ortho_cov [Fintype ι] {SigmaZ : Matrix ι ι ℝ}
    (hSigma : SigmaZ.PosDef) {γ Γ π : ι → ℝ} {β : ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π)
    (hortho : π ⬝ᵥ (SigmaZ *ᵥ γ) = 0) (hγ : γ ≠ 0) :
    (Γ ⬝ᵥ (SigmaZ *ᵥ γ)) / (γ ⬝ᵥ (SigmaZ *ᵥ γ)) = β :=
  causalEffect_eq_of_ortho_cov hdec hortho (hSigma.dotProduct_mulVec_pos hγ).ne'

/-- Euclidean orthogonality identification (`Σ_Z = I`): if `Γ = β γ + π`, `π ⬝ᵥ γ = 0`, and
`γ ≠ 0`, then `(Γ ⬝ᵥ γ) / (γ ⬝ᵥ γ) = β`. -/
theorem causalEffect_eq_of_ortho [Fintype ι] {γ Γ π : ι → ℝ} {β : ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π) (hortho : π ⬝ᵥ γ = 0) (hγ : γ ≠ 0) :
    (Γ ⬝ᵥ γ) / (γ ⬝ᵥ γ) = β := by
  classical
  have hortho' : π ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ γ) = 0 := by simpa using hortho
  have hdenom : γ ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ γ) ≠ 0 := by
    simpa using (dotProduct_self_pos_of_ne_zero hγ).ne'
  simpa using causalEffect_eq_of_ortho_cov hdec hortho' hdenom

end KClassAndOrthogonality

/-! ### 5. Pointwise & Uniformly Valid Inference Procedures -/

section PointwiseInference

variable {n ι : Type*}

/-- Initial invalidity vector `π̂_med = Γ̂ - β̂_med γ̂` for adaptive Lasso SISVIVE. -/
noncomputable def adaptiveLassoInitialPi [Fintype ι] (ΓHat γHat : ι → ℝ) : ι → ℝ :=
  ΓHat - (medianEstimator ΓHat γHat) • γHat

/-- Definition lemma for `adaptiveLassoInitialPi`. -/
theorem adaptiveLassoInitialPi_def [Fintype ι] (ΓHat γHat : ι → ℝ) :
    adaptiveLassoInitialPi ΓHat γHat = ΓHat - (medianEstimator ΓHat γHat) • γHat := by rfl

/-- Componentwise evaluation of `adaptiveLassoInitialPi`. -/
@[simp]
theorem adaptiveLassoInitialPi_apply [Fintype ι] (ΓHat γHat : ι → ℝ) (j : ι) :
    adaptiveLassoInitialPi ΓHat γHat j = ΓHat j - medianEstimator ΓHat γHat * γHat j := by
  simp [adaptiveLassoInitialPi_def]

/-- Adaptive Lasso SISVIVE objective (Windmeijer et al. 2019):
`(1/2) ‖(𝐏_Z - 𝐏_{𝐏_Z D})(Y - Z π)‖₂² + λ ∑ j, |π_j| / |π̂_{med,j}|`. -/
noncomputable def adaptiveLassoObjective [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (lam : ℝ) (πMed π : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ i : n, (((projMatrix Z - vecProjMatrix (projMatrix Z *ᵥ D)) *ᵥ (Y - Z *ᵥ π)) i) ^ 2) +
    lam * ∑ j : ι, (1 / |πMed j|) * |π j|

/-- Definition lemma for `adaptiveLassoObjective`. -/
theorem adaptiveLassoObjective_def [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (lam : ℝ) (πMed π : ι → ℝ) :
    adaptiveLassoObjective Z D Y lam πMed π =
      (1 / 2 : ℝ) *
          (∑ i : n,
            (((projMatrix Z - vecProjMatrix (projMatrix Z *ᵥ D)) *ᵥ (Y - Z *ᵥ π)) i) ^ 2) +
        lam * ∑ j : ι, (1 / |πMed j|) * |π j| := by rfl

/-- Adaptive Lasso second-step estimator `β̂_adlasso = (𝐏_Z D)ᵀ (Y - Z π̂_adp) / ‖𝐏_Z D‖₂²`. -/
noncomputable def adaptiveLassoBetaOfPi [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (πAdp : ι → ℝ) : ℝ :=
  ((projMatrix Z *ᵥ D) ⬝ᵥ (Y - Z *ᵥ πAdp)) / ((projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D))

/-- Definition lemma for `adaptiveLassoBetaOfPi`. -/
theorem adaptiveLassoBetaOfPi_def [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (πAdp : ι → ℝ) :
    adaptiveLassoBetaOfPi Z D Y πAdp =
      ((projMatrix Z *ᵥ D) ⬝ᵥ (Y - Z *ᵥ πAdp)) / ((projMatrix Z *ᵥ D) ⬝ᵥ (projMatrix Z *ᵥ D)) := by
  rfl

/-- Agreement between `adaptiveLassoBetaOfPi` and `sisviveBetaOfPi`. -/
theorem adaptiveLassoBetaOfPi_eq_sisviveBetaOfPi [Fintype n] [Fintype ι] [DecidableEq ι]
    (Z : Matrix n ι ℝ) (D Y : n → ℝ) (πAdp : ι → ℝ) :
    adaptiveLassoBetaOfPi Z D Y πAdp = sisviveBetaOfPi Z D Y πAdp := by
  rw [adaptiveLassoBetaOfPi_def, sisviveBetaOfPi_def]

/-- TSHT voting matrix `H_{j,k} = 1{|Γ̂_j/γ̂_j - Γ̂_k/γ̂_k| ≤ crit · seDiff j k}`
(Guo et al. 2018). -/
noncomputable def tshtVotingMatrix (ΓHat γHat : ι → ℝ) (crit : ℝ) (seDiff : ι → ι → ℝ) :
    Matrix ι ι ℝ := by
  classical
  exact Matrix.of fun j k ↦ if |ΓHat j / γHat j - ΓHat k / γHat k| ≤ crit * seDiff j k then 1 else 0

/-- Definition lemma for `tshtVotingMatrix`. -/
theorem tshtVotingMatrix_def (ΓHat γHat : ι → ℝ) (crit : ℝ) (seDiff : ι → ι → ℝ) :
    tshtVotingMatrix ΓHat γHat crit seDiff =
      @Matrix.of ι ι ℝ (fun j k ↦
        @ite ℝ (|ΓHat j / γHat j - ΓHat k / γHat k| ≤ crit * seDiff j k)
          (Classical.propDecidable _) 1 0) := by
  unfold tshtVotingMatrix; rfl

/-- Entrywise evaluation of `tshtVotingMatrix`. -/
@[simp]
theorem tshtVotingMatrix_apply (ΓHat γHat : ι → ℝ) (crit : ℝ) (seDiff : ι → ι → ℝ) (j k : ι) :
    tshtVotingMatrix ΓHat γHat crit seDiff j k =
      @ite ℝ (|ΓHat j / γHat j - ΓHat k / γHat k| ≤ crit * seDiff j k)
        (Classical.propDecidable _) 1 0 := by
  rw [tshtVotingMatrix_def]; rfl

/-- Row vote count `‖H_{j,·}‖₀ = ∑ k, H_{j,k}` in the TSHT voting matrix. -/
def tshtVoteCount [Fintype ι] (H : Matrix ι ι ℝ) (j : ι) : ℝ :=
  ∑ k : ι, H j k

/-- Definition lemma for `tshtVoteCount`. -/
theorem tshtVoteCount_def [Fintype ι] (H : Matrix ι ι ℝ) (j : ι) :
    tshtVoteCount H j = ∑ k : ι, H j k := by rfl

/-- TSHT selected valid instrument set: instruments receiving strictly more than `p / 2` votes or
achieving the maximum vote count. -/
noncomputable def tshtSelectedSet [Fintype ι] (ΓHat γHat : ι → ℝ) (crit : ℝ)
    (seDiff : ι → ι → ℝ) : Finset ι := by
  classical
  let v := tshtVoteCount (tshtVotingMatrix ΓHat γHat crit seDiff)
  exact Finset.univ.filter fun j ↦ (Fintype.card ι : ℝ) < 2 * v j ∨ ∀ k : ι, v k ≤ v j

/-- Membership characterization for `tshtSelectedSet`. -/
theorem mem_tshtSelectedSet_iff [Fintype ι] (ΓHat γHat : ι → ℝ) (crit : ℝ)
    (seDiff : ι → ι → ℝ) (j : ι) :
    j ∈ tshtSelectedSet ΓHat γHat crit seDiff ↔
      (Fintype.card ι : ℝ) < 2 * tshtVoteCount (tshtVotingMatrix ΓHat γHat crit seDiff) j ∨
        ∀ k : ι,
          tshtVoteCount (tshtVotingMatrix ΓHat γHat crit seDiff) k ≤
            tshtVoteCount (tshtVotingMatrix ΓHat γHat crit seDiff) j := by
  classical
  simp [tshtSelectedSet]

private lemma ratio_sub_eq_invalidityRatio_sub {γ Γ π : ι → ℝ} {β : ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π) (hγ : ∀ j : ι, γ j ≠ 0) (j k : ι) :
    Γ j / γ j - Γ k / γ k = π j / γ j - π k / γ k := by
  have hj := isReducedFormDecomposition_apply hdec j
  have hk := isReducedFormDecomposition_apply hdec k
  have h1 : Γ j / γ j = β + π j / γ j := by rw [hj, add_div, mul_div_cancel_right₀ _ (hγ j)]
  have h2 : Γ k / γ k = β + π k / γ k := by rw [hk, add_div, mul_div_cancel_right₀ _ (hγ k)]
  rw [h1, h2]; ring

/-- Exact plurality voting recovery for TSHT: in the well-separated regime where same-ratio pairs
satisfy `0 ≤ crit * seDiff j k` and distinct-ratio pairs exceed `crit * seDiff j k`, under
`SatisfiesPluralityRule π γ` the TSHT selected set equals `validInstruments π`. -/
theorem tshtSelectedSet_eq_validInstruments [Fintype ι] {γ Γ π : ι → ℝ} {β crit : ℝ}
    {seDiff : ι → ι → ℝ} (hγ : ∀ j : ι, γ j ≠ 0)
    (hdec : IsReducedFormDecomposition γ Γ β π) (hplu : SatisfiesPluralityRule π γ)
    (hzero : ∀ j k : ι, Γ j / γ j = Γ k / γ k → 0 ≤ crit * seDiff j k)
    (hsep : ∀ j k : ι, Γ j / γ j ≠ Γ k / γ k → crit * seDiff j k < |Γ j / γ j - Γ k / γ k|) :
    tshtSelectedSet Γ γ crit seDiff = validInstruments π := by
  classical
  let H := tshtVotingMatrix Γ γ crit seDiff
  have hvotes : ∀ j : ι, tshtVoteCount H j = ((invalidityCluster π γ (π j / γ j)).card : ℝ) := by
    intro j
    rw [tshtVoteCount_def]
    have hH : ∀ k : ι, H j k = if k ∈ invalidityCluster π γ (π j / γ j) then 1 else 0 := by
      intro k
      simp only [H, tshtVotingMatrix_apply, mem_invalidityCluster_iff]
      by_cases hratio : π j / γ j = π k / γ k
      · have hΓratio : Γ j / γ j = Γ k / γ k := by
          have hsub := ratio_sub_eq_invalidityRatio_sub hdec hγ j k
          rw [hratio, sub_self] at hsub; exact sub_eq_zero.mp hsub
        have hle : |Γ j / γ j - Γ k / γ k| ≤ crit * seDiff j k := by
          simpa [hΓratio] using hzero j k hΓratio
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hratio.symm h)]
      · have hΓne : Γ j / γ j ≠ Γ k / γ k := fun heq ↦ by
          have hsub := ratio_sub_eq_invalidityRatio_sub hdec hγ j k
          rw [heq, sub_self] at hsub; exact hratio (sub_eq_zero.mp hsub.symm)
        have hnot : ¬ |Γ j / γ j - Γ k / γ k| ≤ crit * seDiff j k :=
          not_le.mpr (hsep j k hΓne)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hratio)]
    simp_rw [hH]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hvalid_votes : ∀ j ∈ validInstruments π,
      tshtVoteCount H j = ((validInstruments π).card : ℝ) := fun j hj ↦ by
    rw [mem_validInstruments_iff, isValidInstrument_iff] at hj
    rw [hvotes j, hj, zero_div, invalidityCluster_zero_eq_validInstruments hγ]
  have hinvalid_lt : ∀ j : ι, j ∉ validInstruments π →
      (invalidityCluster π γ (π j / γ j)).card < (validInstruments π).card ∧
        2 * (invalidityCluster π γ (π j / γ j)).card < Fintype.card ι := by
    intro j hj
    rw [mem_validInstruments_iff, isValidInstrument_iff] at hj
    have hc : π j / γ j ≠ 0 := div_ne_zero hj (hγ j)
    rw [satisfiesPluralityRule_iff] at hplu
    have hlt := hplu (π j / γ j) hc
    have hdisj : Disjoint (invalidityCluster π γ (π j / γ j)) (validInstruments π) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [mem_invalidityCluster_iff] at hk1
      rw [mem_validInstruments_iff, isValidInstrument_iff] at hk2
      rw [hk2, zero_div] at hk1; exact hc hk1.symm
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle := (invalidityCluster π γ (π j / γ j) ∪ validInstruments π).card_le_univ
    exact ⟨hlt, by omega⟩
  ext j
  rw [mem_tshtSelectedSet_iff]
  change (Fintype.card ι : ℝ) < 2 * tshtVoteCount H j ∨
      (∀ k : ι, tshtVoteCount H k ≤ tshtVoteCount H j) ↔ j ∈ validInstruments π
  constructor
  · intro hj_sel
    by_contra hj_not
    obtain ⟨hlt_card, htwo_lt⟩ := hinvalid_lt j hj_not
    have hj_votes := hvotes j
    rcases hj_sel with hmaj | hmax
    · have : (Fintype.card ι : ℝ) < 2 * ((invalidityCluster π γ (π j / γ j)).card : ℝ) := by
        simpa [hj_votes] using hmaj
      have : Fintype.card ι < 2 * (invalidityCluster π γ (π j / γ j)).card := by exact_mod_cast this
      omega
    · have hVne : (validInstruments π).Nonempty := by
        by_contra hVemp
        rw [Finset.not_nonempty_iff_eq_empty] at hVemp
        rw [hVemp, Finset.card_empty] at hlt_card; omega
      obtain ⟨j0, hj0⟩ := hVne
      have hle_j0 := hmax j0
      rw [hvalid_votes j0 hj0, hj_votes] at hle_j0
      have hle_nat : (validInstruments π).card ≤ (invalidityCluster π γ (π j / γ j)).card := by
        exact_mod_cast hle_j0
      omega
  · intro hj
    right
    intro k
    rw [hvalid_votes j hj]
    by_cases hk : k ∈ validInstruments π
    · rw [hvalid_votes k hk]
    · obtain ⟨hlt_card, _⟩ := hinvalid_lt k hk
      rw [hvotes k]; exact_mod_cast hlt_card.le

/-- Working confidence interval `[ratio j - q · se j, ratio j + q · se j]` in CIM
(Windmeijer et al. 2021). -/
def cimWorkingInterval (ratio se : ι → ℝ) (q : ℝ) (j : ι) : Set ℝ :=
  Set.Icc (ratio j - q * se j) (ratio j + q * se j)

/-- Definition lemma for `cimWorkingInterval`. -/
theorem cimWorkingInterval_def (ratio se : ι → ℝ) (q : ℝ) (j : ι) :
    cimWorkingInterval ratio se q j = Set.Icc (ratio j - q * se j) (ratio j + q * se j) := by rfl

/-- Membership characterization for `cimWorkingInterval`. -/
theorem mem_cimWorkingInterval_iff (ratio se : ι → ℝ) (q : ℝ) (j : ι) (b : ℝ) :
    b ∈ cimWorkingInterval ratio se q j ↔ |ratio j - b| ≤ q * se j := by
  rw [cimWorkingInterval_def, Set.mem_Icc, abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- Predicate stating that all pairs of instruments in `S` have intersecting CIM working
intervals. -/
def IsPairwiseOverlappingCluster (ratio se : ι → ℝ) (q : ℝ) (S : Finset ι) : Prop :=
  ∀ j ∈ S, ∀ k ∈ S, (cimWorkingInterval ratio se q j ∩ cimWorkingInterval ratio se q k).Nonempty

/-- Characterization of `IsPairwiseOverlappingCluster`. -/
theorem isPairwiseOverlappingCluster_iff (ratio se : ι → ℝ) (q : ℝ) (S : Finset ι) :
    IsPairwiseOverlappingCluster ratio se q S ↔
      ∀ j ∈ S, ∀ k ∈ S,
        (cimWorkingInterval ratio se q j ∩ cimWorkingInterval ratio se q k).Nonempty := by rfl

/-- Collection of maximal-cardinality pairwise overlapping instrument clusters selected by CIM. -/
noncomputable def cimSelectedClusters [Fintype ι] (ratio se : ι → ℝ) (q : ℝ) :
    Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun S ↦
    IsPairwiseOverlappingCluster ratio se q S ∧
      ∀ T : Finset ι, IsPairwiseOverlappingCluster ratio se q T → T.card ≤ S.card

/-- When all valid instruments' working intervals contain `β`, `validInstruments π` forms a
pairwise overlapping cluster in CIM. -/
theorem isPairwiseOverlappingCluster_validInstruments [Fintype ι] (ΓHat γHat se : ι → ℝ)
    (π : ι → ℝ) (q β : ℝ)
    (hcover : ∀ j ∈ validInstruments π, |instrumentRatio ΓHat γHat j - β| ≤ q * se j) :
    IsPairwiseOverlappingCluster (instrumentRatio ΓHat γHat) se q (validInstruments π) := by
  intro j hj k hk
  refine ⟨β, ?_, ?_⟩
  · exact (mem_cimWorkingInterval_iff _ se q j β).mpr (hcover j hj)
  · exact (mem_cimWorkingInterval_iff _ se q k β).mpr (hcover k hk)

end PointwiseInference

section UniformInference

variable {Ω ι M : Type*}

/-- Union confidence set `⋃_{V' : |V'| = v, J(V') ≤ qCrit} CI(V')` (Kang et al. 2022). -/
def unionConfidenceSet (v : ℕ) (ci : Finset ι → Set ℝ) (jStat : Finset ι → ℝ)
    (qCrit : ℝ) : Set ℝ :=
  ⋃ (V' : Finset ι) (_ : V'.card = v) (_ : jStat V' ≤ qCrit), ci V'

/-- Membership characterization for `unionConfidenceSet`. -/
theorem mem_unionConfidenceSet_iff (v : ℕ) (ci : Finset ι → Set ℝ) (jStat : Finset ι → ℝ)
    (qCrit b : ℝ) :
    b ∈ unionConfidenceSet v ci jStat qCrit ↔
      ∃ V' : Finset ι, V'.card = v ∧ jStat V' ≤ qCrit ∧ b ∈ ci V' := by
  simp only [unionConfidenceSet, Set.mem_iUnion]
  exact ⟨fun ⟨V', h1, h2, h3⟩ ↦ ⟨V', h1, h2, h3⟩, fun ⟨V', h1, h2, h3⟩ ↦ ⟨V', h1, h2, h3⟩⟩

/-- Finite-sample coverage guarantee for `unionConfidenceSet` (Kang et al. 2022):
if `v ≤ #(validInstruments π)` and every valid `v`-subset satisfies `J`-test size control `≤ α_s`
and CI non-coverage `≤ α_t`, then `unionConfidenceSet` covers `β` with probability at least
`1 - (α_s + α_t)`. -/
theorem unionConfidenceSet_coverage [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {π : ι → ℝ} {v : ℕ} (hv : v ≤ (validInstruments π).card)
    {ci : Ω → Finset ι → Set ℝ} {jStat : Ω → Finset ι → ℝ} {qCrit β αs αt : ℝ}
    (hmeas : MeasurableSet {ω : Ω | β ∈ unionConfidenceSet v (ci ω) (jStat ω) qCrit})
    (hvalid : ∀ V₀ : Finset ι, V₀ ⊆ validInstruments π → V₀.card = v →
      μ.real {ω : Ω | qCrit < jStat ω V₀} ≤ αs ∧ μ.real {ω : Ω | β ∉ ci ω V₀} ≤ αt) :
    1 - (αs + αt) ≤ μ.real {ω : Ω | β ∈ unionConfidenceSet v (ci ω) (jStat ω) qCrit} := by
  obtain ⟨V₀, hV₀_sub, hV₀_card⟩ := Finset.exists_subset_card_eq hv
  obtain ⟨hJ, hCI⟩ := hvalid V₀ hV₀_sub hV₀_card
  let E : Set Ω := {ω : Ω | β ∈ unionConfidenceSet v (ci ω) (jStat ω) qCrit}
  have hsub : Eᶜ ⊆ {ω : Ω | qCrit < jStat ω V₀} ∪ {ω : Ω | β ∉ ci ω V₀} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnot
    exact hω ((mem_unionConfidenceSet_iff v (ci ω) (jStat ω) qCrit β).mpr
      ⟨V₀, hV₀_card, hnot.1, hnot.2⟩)
  have hle : μ.real Eᶜ ≤ μ.real {ω : Ω | qCrit < jStat ω V₀} + μ.real {ω : Ω | β ∉ ci ω V₀} :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hcompl : μ.real Eᶜ = 1 - μ.real E := probReal_compl_eq_one_sub hmeas
  linarith

/-- Number of candidate instruments satisfying `|Γ̂_j - b γ̂_j| ≤ crit · se(b, j)` (Guo 2023). -/
noncomputable def searchingVoteCount [Fintype ι] (ΓHat γHat : ι → ℝ) (crit : ℝ)
    (se : ℝ → ι → ℝ) (b : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j ↦ |ΓHat j - b * γHat j| ≤ crit * se b j).card

/-- Guo's (2023) searching confidence set `{b ∈ ℝ : p < 2 * L(b)}`. -/
def searchingConfidenceSet [Fintype ι] (ΓHat γHat : ι → ℝ) (crit : ℝ)
    (se : ℝ → ι → ℝ) : Set ℝ :=
  {b : ℝ | Fintype.card ι < 2 * searchingVoteCount ΓHat γHat crit se b}

/-- Membership characterization for `searchingConfidenceSet`. -/
theorem mem_searchingConfidenceSet_iff [Fintype ι] (ΓHat γHat : ι → ℝ) (crit : ℝ)
    (se : ℝ → ι → ℝ) (b : ℝ) :
    b ∈ searchingConfidenceSet ΓHat γHat crit se ↔
      Fintype.card ι < 2 * searchingVoteCount ΓHat γHat crit se b := by rfl

/-- Deterministic inclusion: under the majority rule, if every valid instrument satisfies
`|Γ̂_j - β γ̂_j| ≤ crit · se(β, j)`, then `β` belongs to `searchingConfidenceSet`. -/
theorem mem_searchingConfidenceSet_of_forall_valid [Fintype ι] {π : ι → ℝ}
    (hmaj : SatisfiesMajorityRule π) {ΓHat γHat : ι → ℝ} {crit β : ℝ} {se : ℝ → ι → ℝ}
    (hvalid : ∀ j ∈ validInstruments π, |ΓHat j - β * γHat j| ≤ crit * se β j) :
    β ∈ searchingConfidenceSet ΓHat γHat crit se := by
  classical
  rw [mem_searchingConfidenceSet_iff, searchingVoteCount]
  have hle : (validInstruments π).card ≤
      (Finset.univ.filter fun j ↦ |ΓHat j - β * γHat j| ≤ crit * se β j).card :=
    Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvalid j hj⟩
  rw [satisfiesMajorityRule_iff] at hmaj
  omega

/-- Deterministic inclusion in terms of reduced-form estimation errors
`(Γ̂_j - Γ_j) - β(γ̂_j - γ_j)`. -/
theorem mem_searchingConfidenceSet_of_estimationError [Fintype ι] {γ Γ π : ι → ℝ} {β : ℝ}
    (hdec : IsReducedFormDecomposition γ Γ β π) (hmaj : SatisfiesMajorityRule π)
    {ΓHat γHat : ι → ℝ} {crit : ℝ} {se : ℝ → ι → ℝ}
    (herr : ∀ j ∈ validInstruments π,
      |(ΓHat j - Γ j) - β * (γHat j - γ j)| ≤ crit * se β j) :
    β ∈ searchingConfidenceSet ΓHat γHat crit se := by
  refine mem_searchingConfidenceSet_of_forall_valid hmaj fun j hj ↦ ?_
  have hj_val : π j = 0 := (isValidInstrument_iff π j).mp ((mem_validInstruments_iff π j).mp hj)
  have hΓj := isReducedFormDecomposition_apply hdec j
  rw [hj_val, add_zero] at hΓj
  have heq : ΓHat j - β * γHat j = (ΓHat j - Γ j) - β * (γHat j - γ j) := by rw [hΓj]; ring
  rw [heq]; exact herr j hj

/-- Probabilistic Bonferroni union-bound coverage theorem for `searchingConfidenceSet`
under the majority rule (Guo 2023). -/
theorem searchingConfidenceSet_coverage [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {π : ι → ℝ} (hmaj : SatisfiesMajorityRule π)
    {ΓHat γHat : Ω → ι → ℝ} {crit β α : ℝ} {se : Ω → ℝ → ι → ℝ}
    (hmeas : MeasurableSet {ω : Ω | β ∈ searchingConfidenceSet (ΓHat ω) (γHat ω) crit (se ω)})
    (htail : ∀ j ∈ validInstruments π,
      μ.real {ω : Ω | crit * se ω β j < |ΓHat ω j - β * γHat ω j|} ≤ α / (Fintype.card ι : ℝ)) :
    1 - α ≤ μ.real {ω : Ω | β ∈ searchingConfidenceSet (ΓHat ω) (γHat ω) crit (se ω)} := by
  let E : Set Ω := {ω : Ω | β ∈ searchingConfidenceSet (ΓHat ω) (γHat ω) crit (se ω)}
  have hsub : Eᶜ ⊆ ⋃ j ∈ validInstruments π,
      {ω : Ω | crit * se ω β j < |ΓHat ω j - β * γHat ω j|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hω (mem_searchingConfidenceSet_of_forall_valid hmaj hnot)
  have hle_sum : μ.real Eᶜ ≤
      ∑ j ∈ validInstruments π, μ.real {ω : Ω | crit * se ω β j < |ΓHat ω j - β * γHat ω j|} :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hsum_bound :
      (∑ j ∈ validInstruments π, μ.real {ω : Ω | crit * se ω β j < |ΓHat ω j - β * γHat ω j|}) ≤
        ((validInstruments π).card : ℝ) * (α / (Fintype.card ι : ℝ)) := by
    calc (∑ j ∈ validInstruments π, μ.real {ω : Ω | crit * se ω β j < |ΓHat ω j - β * γHat ω j|})
      _ ≤ ∑ _ ∈ validInstruments π, (α / (Fintype.card ι : ℝ)) :=
        Finset.sum_le_sum fun j hj ↦ htail j hj
      _ = ((validInstruments π).card : ℝ) * (α / (Fintype.card ι : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hV_nonempty : 0 < (validInstruments π).card := by
    rw [satisfiesMajorityRule_iff] at hmaj; omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hV_nonempty
  have hαp_nonneg : 0 ≤ α / (Fintype.card ι : ℝ) := measureReal_nonneg.trans (htail j₀ hj₀)
  have hp_pos : (0 : ℝ) < Fintype.card ι := by
    have : 0 < Fintype.card ι := hV_nonempty.trans_le (card_validInstruments_le π)
    exact_mod_cast this
  have hcard_le_real : ((validInstruments π).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast card_validInstruments_le π
  have hα_bound : ((validInstruments π).card : ℝ) * (α / (Fintype.card ι : ℝ)) ≤ α :=
    (mul_le_mul_of_nonneg_right hcard_le_real hαp_nonneg).trans_eq (mul_div_cancel₀ α hp_pos.ne')
  have hcompl : μ.real Eᶜ = 1 - μ.real E := probReal_compl_eq_one_sub hmeas
  linarith

/-- Resampled searching confidence set `CI^{[m]}` with shrinkage parameter `λ` (Guo 2023). -/
def resampledSearchingSet [Fintype ι] (ΓRes γRes : ι → ℝ) (lam crit : ℝ)
    (se : ℝ → ι → ℝ) : Set ℝ :=
  searchingConfidenceSet ΓRes γRes (lam * crit) se

/-- Index set `ℳ = {m : CI^{[m]} ≠ ∅}` of nonempty resampled searching sets. -/
noncomputable def activeResampledIndices [Fintype ι] [Fintype M] (ΓRes γRes : M → ι → ℝ)
    (lam crit : ℝ) (se : ℝ → ι → ℝ) : Finset M := by
  classical
  exact Finset.univ.filter fun m ↦ (resampledSearchingSet (ΓRes m) (γRes m) lam crit se).Nonempty

/-- Membership characterization for `activeResampledIndices`. -/
@[simp]
theorem mem_activeResampledIndices_iff [Fintype ι] [Fintype M] (ΓRes γRes : M → ι → ℝ)
    (lam crit : ℝ) (se : ℝ → ι → ℝ) (m : M) :
    m ∈ activeResampledIndices ΓRes γRes lam crit se ↔
      (resampledSearchingSet (ΓRes m) (γRes m) lam crit se).Nonempty := by
  classical
  simp [activeResampledIndices]

/-- Search-and-sampling confidence interval `CI_ss = (min_{m ∈ ℳ} l^{[m]}, max_{m ∈ ℳ} u^{[m]})`
aggregated over nonempty resampled sets `CI^{[m]}` (Guo 2023). -/
noncomputable def searchAndSamplingInterval [Fintype ι] (ΓRes γRes : M → ι → ℝ)
    (lam crit : ℝ) (se : ℝ → ι → ℝ) : Set ℝ :=
  let ci : M → Set ℝ := fun m ↦ resampledSearchingSet (ΓRes m) (γRes m) lam crit se
  Set.Ioo (sInf (⋃ (m : M) (_ : (ci m).Nonempty), ci m))
    (sSup (⋃ (m : M) (_ : (ci m).Nonempty), ci m))

/-- Endpoint characterization of `searchAndSamplingInterval` via `Finset.inf'` and `Finset.sup'`
when the active resampled index set `ℳ` is nonempty and each `CI^{[m]}` is bounded. -/
theorem searchAndSamplingInterval_eq_Ioo_inf'_sup' [Fintype ι] [Fintype M]
    (ΓRes γRes : M → ι → ℝ) (lam crit : ℝ) (se : ℝ → ι → ℝ)
    (hℳ : (activeResampledIndices ΓRes γRes lam crit se).Nonempty)
    (hbddLow : ∀ m : M, (resampledSearchingSet (ΓRes m) (γRes m) lam crit se).Nonempty →
      BddBelow (resampledSearchingSet (ΓRes m) (γRes m) lam crit se))
    (hbddHigh : ∀ m : M, (resampledSearchingSet (ΓRes m) (γRes m) lam crit se).Nonempty →
      BddAbove (resampledSearchingSet (ΓRes m) (γRes m) lam crit se)) :
    let ci : M → Set ℝ := fun m ↦ resampledSearchingSet (ΓRes m) (γRes m) lam crit se
    let ℳ := activeResampledIndices ΓRes γRes lam crit se
    searchAndSamplingInterval ΓRes γRes lam crit se =
      Set.Ioo (ℳ.inf' hℳ fun m ↦ sInf (ci m)) (ℳ.sup' hℳ fun m ↦ sSup (ci m)) := by
  intro ci ℳ
  have hS_ne : (⋃ (m : M) (_ : (ci m).Nonempty), ci m).Nonempty := by
    obtain ⟨m₀, hm₀⟩ := hℳ
    obtain ⟨x, hx⟩ := (mem_activeResampledIndices_iff _ _ _ _ _ m₀).mp hm₀
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨m₀, ⟨x, hx⟩, hx⟩⟩
  have hlow_val : ∀ x ∈ (⋃ (m : M) (_ : (ci m).Nonempty), ci m),
      ℳ.inf' hℳ (fun m ↦ sInf (ci m)) ≤ x := fun x hx ↦ by
    obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp hx
    exact (Finset.inf'_le (fun m ↦ sInf (ci m))
      ((mem_activeResampledIndices_iff _ _ _ _ _ m).mpr hm)).trans (csInf_le (hbddLow m hm) hxm)
  have hhigh_val : ∀ x ∈ (⋃ (m : M) (_ : (ci m).Nonempty), ci m),
      x ≤ ℳ.sup' hℳ (fun m ↦ sSup (ci m)) := fun x hx ↦ by
    obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp hx
    exact (le_csSup (hbddHigh m hm) hxm).trans
      (Finset.le_sup' (fun m ↦ sSup (ci m)) ((mem_activeResampledIndices_iff _ _ _ _ _ m).mpr hm))
  have hS_low : BddBelow (⋃ (m : M) (_ : (ci m).Nonempty), ci m) := ⟨_, hlow_val⟩
  have hS_high : BddAbove (⋃ (m : M) (_ : (ci m).Nonempty), ci m) := ⟨_, hhigh_val⟩
  have hinf : sInf (⋃ (m : M) (_ : (ci m).Nonempty), ci m) = ℳ.inf' hℳ (fun m ↦ sInf (ci m)) := by
    refine le_antisymm ?_ (le_csInf hS_ne hlow_val)
    rw [Finset.le_inf'_iff]
    intro m hmℳ
    have hm : (ci m).Nonempty := (mem_activeResampledIndices_iff _ _ _ _ _ m).mp hmℳ
    exact csInf_le_csInf hS_low hm (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨m, hm, hx⟩)
  have hsup : sSup (⋃ (m : M) (_ : (ci m).Nonempty), ci m) = ℳ.sup' hℳ (fun m ↦ sSup (ci m)) := by
    refine le_antisymm (csSup_le hS_ne hhigh_val) ?_
    rw [Finset.sup'_le_iff]
    intro m hmℳ
    have hm : (ci m).Nonempty := (mem_activeResampledIndices_iff _ _ _ _ _ m).mp hmℳ
    exact csSup_le_csSup hS_high hm (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨m, hm, hx⟩)
  rw [searchAndSamplingInterval, hinf, hsup]

end UniformInference

/-! ### 6. Two-Sample Summary Data Mendelian Randomization -/

section TwoSampleSummaryMR

/-- Two-sample summary data Mendelian randomization model: `Γ = β γ + π` with independent normal
summary estimates `Γ̂_j ~ N(Γ_j, σ_j²)`, `γ̂_j ~ N(γ_j, ω_j²)`, and sample independence
`Γ̂ ⟂ᵢ γ̂`. -/
structure TwoSampleSummaryMRModel (Ω ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Outcome summary-statistic vector `Γ̂`. -/
  ΓHat : Ω → ι → ℝ
  /-- Exposure summary-statistic vector `γ̂`. -/
  γHat : Ω → ι → ℝ
  /-- True reduced-form outcome association vector `Γ`. -/
  Γ : ι → ℝ
  /-- True first-stage instrument-exposure association vector `γ`. -/
  γ : ι → ℝ
  /-- Structural causal effect `β`. -/
  β : ℝ
  /-- Horizontal pleiotropy / invalidity vector `π`. -/
  π : ι → ℝ
  /-- Variance vector `(σ_j²)` of `Γ̂`. -/
  σSq : ι → ℝ≥0
  /-- Variance vector `(ω_j²)` of `γ̂`. -/
  ωSq : ι → ℝ≥0
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Reduced-form relation `Γ = β • γ + π`. -/
  reducedForm_eq : IsReducedFormDecomposition γ Γ β π
  /-- Marginal Gaussian laws `Γ̂_j ~ N(Γ_j, σ_j²)`. -/
  hasLaw_ΓHat : ∀ j : ι, HasLaw (fun ω ↦ ΓHat ω j) (gaussianReal (Γ j) (σSq j)) μ
  /-- Marginal Gaussian laws `γ̂_j ~ N(γ_j, ω_j²)`. -/
  hasLaw_γHat : ∀ j : ι, HasLaw (fun ω ↦ γHat ω j) (gaussianReal (γ j) (ωSq j)) μ
  /-- Mutual independence across instruments of `Γ̂_j`. -/
  iIndepFun_ΓHat : iIndepFun (fun j ω ↦ ΓHat ω j) μ
  /-- Mutual independence across instruments of `γ̂_j`. -/
  iIndepFun_γHat : iIndepFun (fun j ω ↦ γHat ω j) μ
  /-- Independence between the two samples' summary vectors `Γ̂` and `γ̂`. -/
  indepFun_ΓHat_γHat : IndepFun ΓHat γHat μ

attribute [instance] TwoSampleSummaryMRModel.isProbabilityMeasure

/-- Zero Modal Pleiotropy Assumption (ZEMPA), identical to the plurality rule. -/
def SatisfiesZempa {ι : Type*} [Fintype ι] (π γ : ι → ℝ) : Prop :=
  SatisfiesPluralityRule π γ

/-- Definition lemma for `SatisfiesZempa`. -/
theorem satisfiesZempa_def {ι : Type*} [Fintype ι] (π γ : ι → ℝ) :
    SatisfiesZempa π γ = SatisfiesPluralityRule π γ := by rfl

/-- Characterization of `SatisfiesZempa`. -/
@[simp]
theorem satisfiesZempa_iff {ι : Type*} [Fintype ι] (π γ : ι → ℝ) :
    SatisfiesZempa π γ ↔ SatisfiesPluralityRule π γ := by rfl

/-- Balanced horizontal pleiotropy: random pleiotropy terms `π_j ~ N(0, τ²)` are mutually
independent across `j` and jointly independent of `(Γ̂, γ̂)`. -/
def IsBalancedPleiotropy {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (πRV ΓHat γHat : Ω → ι → ℝ) (τSq : ℝ≥0) : Prop :=
  (∀ j : ι, HasLaw (fun ω ↦ πRV ω j) (gaussianReal 0 τSq) μ) ∧
    iIndepFun (fun j ω ↦ πRV ω j) μ ∧
    IndepFun πRV (fun ω ↦ (ΓHat ω, γHat ω)) μ

/-- Characterization of `IsBalancedPleiotropy`. -/
theorem isBalancedPleiotropy_iff {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (πRV ΓHat γHat : Ω → ι → ℝ) (τSq : ℝ≥0) :
    IsBalancedPleiotropy μ πRV ΓHat γHat τSq ↔
      (∀ j : ι, HasLaw (fun ω ↦ πRV ω j) (gaussianReal 0 τSq) μ) ∧
        iIndepFun (fun j ω ↦ πRV ω j) μ ∧
        IndepFun πRV (fun ω ↦ (ΓHat ω, γHat ω)) μ := by rfl

/-- Unbiasedness of `Γ̂_j` for `Γ_j` in the two-sample summary MR model. -/
theorem TwoSampleSummaryMRModel.integral_ΓHat_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : TwoSampleSummaryMRModel Ω ι) (j : ι) :
    ∫ ω, M.ΓHat ω j ∂M.μ = M.Γ j :=
  (M.hasLaw_ΓHat j).integral_eq.trans integral_id_gaussianReal

/-- Unbiasedness of `γ̂_j` for `γ_j` in the two-sample summary MR model. -/
theorem TwoSampleSummaryMRModel.integral_γHat_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : TwoSampleSummaryMRModel Ω ι) (j : ι) :
    ∫ ω, M.γHat ω j ∂M.μ = M.γ j :=
  (M.hasLaw_γHat j).integral_eq.trans integral_id_gaussianReal

/-- Identification compatibility: for any relevant valid instrument `j`, `β` equals the ratio of
expected summary statistics `𝔼[Γ̂_j] / 𝔼[γ̂_j]`. -/
theorem TwoSampleSummaryMRModel.causalEffect_eq_div_integral {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (M : TwoSampleSummaryMRModel Ω ι) {j : ι} (hγ : M.γ j ≠ 0)
    (hval : IsValidInstrument M.π j) :
    M.β = (∫ ω, M.ΓHat ω j ∂M.μ) / (∫ ω, M.γHat ω j ∂M.μ) := by
  rw [M.integral_ΓHat_eq, M.integral_γHat_eq]
  exact causalEffect_eq_of_isValidInstrument M.reducedForm_eq hγ hval

/-- ZEMPA identification: under relevant instruments, any alternative decomposition `(β', π')`
with the same `(γ, Γ)` satisfying ZEMPA agrees with `(M.β, M.π)`. -/
theorem TwoSampleSummaryMRModel.unique_of_satisfiesZempa {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (M : TwoSampleSummaryMRModel Ω ι) (hγ : ∀ j : ι, M.γ j ≠ 0)
    (hzempa : SatisfiesZempa M.π M.γ) {β' : ℝ} {π' : ι → ℝ}
    (hdec' : IsReducedFormDecomposition M.γ M.Γ β' π') (hzempa' : SatisfiesZempa π' M.γ) :
    M.β = β' ∧ M.π = π' :=
  unique_of_satisfiesPluralityRule hγ M.reducedForm_eq hdec' hzempa hzempa'

section SummaryMRWitness

private def witnessMRGamma : Fin 3 → ℝ := ![1, 2, 3]
private def witnessMRPi : Fin 3 → ℝ := ![0, 0, 5]
private def witnessMRGammaOut : Fin 3 → ℝ := ![2, 4, 11]

private noncomputable def witnessMRMeasure1 : Measure (Fin 3 → ℝ) :=
  Measure.pi fun j : Fin 3 ↦ gaussianReal (witnessMRGammaOut j) 1

private noncomputable def witnessMRMeasure2 : Measure (Fin 3 → ℝ) :=
  Measure.pi fun j : Fin 3 ↦ gaussianReal (witnessMRGamma j) 1

private lemma witnessMRMeasure1_isProb : IsProbabilityMeasure witnessMRMeasure1 := by
  dsimp [witnessMRMeasure1]
  infer_instance

private lemma witnessMRMeasure2_isProb : IsProbabilityMeasure witnessMRMeasure2 := by
  dsimp [witnessMRMeasure2]
  infer_instance

/-- Non-degenerate three-instrument Gaussian product-space witness for `TwoSampleSummaryMRModel`,
with unit variances `σ_j² = ω_j² = 1`, two valid instruments (`0, 1`), and one invalid instrument
(`2`). -/
noncomputable def twoSampleSummaryMRWitness :
    TwoSampleSummaryMRModel ((Fin 3 → ℝ) × (Fin 3 → ℝ)) (Fin 3) :=
  have : IsProbabilityMeasure witnessMRMeasure1 := witnessMRMeasure1_isProb
  have : IsProbabilityMeasure witnessMRMeasure2 := witnessMRMeasure2_isProb
  { μ := witnessMRMeasure1.prod witnessMRMeasure2
    ΓHat := Prod.fst
    γHat := Prod.snd
    Γ := witnessMRGammaOut
    γ := witnessMRGamma
    β := 2
    π := witnessMRPi
    σSq := fun _ ↦ 1
    ωSq := fun _ ↦ 1
    isProbabilityMeasure := inferInstance
    reducedForm_eq := by
      rw [isReducedFormDecomposition_iff]
      ext j
      fin_cases j <;> simp [witnessMRGammaOut, witnessMRGamma, witnessMRPi] <;> norm_num
    hasLaw_ΓHat := fun j ↦
      (measurePreserving_eval (fun k : Fin 3 ↦ gaussianReal (witnessMRGammaOut k) 1) j).hasLaw.comp
        measurePreserving_fst.hasLaw
    hasLaw_γHat := fun j ↦
      (measurePreserving_eval (fun k : Fin 3 ↦ gaussianReal (witnessMRGamma k) 1) j).hasLaw.comp
        measurePreserving_snd.hasLaw
    iIndepFun_ΓHat := by
      refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).aemeasurable).mpr ?_
      have hfst : (witnessMRMeasure1.prod witnessMRMeasure2).map Prod.fst = witnessMRMeasure1 :=
        measurePreserving_fst.map_eq
      have hfun : (fun (ω : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) ↦
          ((fun f : Fin 3 → ℝ ↦ f i) ∘ Prod.fst) ω) = Prod.fst := rfl
      rw [hfun, hfst]
      dsimp only [witnessMRMeasure1]
      congr 1
      ext j : 1
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst, measurePreserving_fst.map_eq,
        (measurePreserving_eval (fun k : Fin 3 ↦ gaussianReal (witnessMRGammaOut k) 1) j).map_eq]
    iIndepFun_γHat := by
      refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        ((measurable_pi_apply j).comp measurable_snd).aemeasurable).mpr ?_
      have hsnd : (witnessMRMeasure1.prod witnessMRMeasure2).map Prod.snd = witnessMRMeasure2 :=
        measurePreserving_snd.map_eq
      have hfun : (fun (ω : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) ↦
          ((fun f : Fin 3 → ℝ ↦ f i) ∘ Prod.snd) ω) = Prod.snd := rfl
      rw [hfun, hsnd]
      dsimp only [witnessMRMeasure2]
      congr 1
      ext j : 1
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, measurePreserving_snd.map_eq,
        (measurePreserving_eval (fun k : Fin 3 ↦ gaussianReal (witnessMRGamma k) 1) j).map_eq]
    indepFun_ΓHat_γHat := indepFun_prod measurable_id measurable_id }

/-- The concrete two-sample summary MR witness satisfies ZEMPA (`SatisfiesPluralityRule`). -/
theorem twoSampleSummaryMRWitness_satisfiesZempa :
    SatisfiesZempa twoSampleSummaryMRWitness.π twoSampleSummaryMRWitness.γ := by
  classical
  have hval : validInstruments twoSampleSummaryMRWitness.π = ({0, 1} : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> simp [twoSampleSummaryMRWitness, witnessMRPi]
  have hmaj : SatisfiesMajorityRule twoSampleSummaryMRWitness.π := by
    rw [satisfiesMajorityRule_iff, hval]
    decide
  have hγ : ∀ j : Fin 3, twoSampleSummaryMRWitness.γ j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp [twoSampleSummaryMRWitness, witnessMRGamma]
  exact (satisfiesZempa_iff _ _).mpr (satisfiesPluralityRule_of_satisfiesMajorityRule hγ hmaj)

end SummaryMRWitness

end TwoSampleSummaryMR

end Papers.arxiv_2407_19558

end
