module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Jian Yang, Shangsong Liang,
   Dongsheng Luo, "Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of
   Function Slices Approach", arXiv:2404.15354 (v1), https://arxiv.org/abs/2404.15354, DOI:
   https://doi.org/10.1145/3696410.3714760. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15354.TrigonometricFilter
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Constructions

/-!
# Taylor-Based Parameter Decomposition and Decoupled TFGNN

This module formalizes the Maclaurin expansion of trigonometric filter harmonics, the Taylor-based
parameter decomposition (TPD) spectral-to-spatial graph convolution identity, asymptotic
convergence of the TPD Laplacian-power filter to the exact trigonometric spectral convolution as
the Taylor order `D → ∞`, and the medium-scale and large-scale decoupled TFGNN architectures and
parameter-space dimension from Sections 4.2–4.4 of Li, Yang, Liang, and Luo
(`arXiv:2404.15354v1`), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.15354».taylorSinCoeff`, `Papers.«arxiv-2404.15354».taylorCosCoeff`,
  `Papers.«arxiv-2404.15354».taylorSinMatrix`, and `Papers.«arxiv-2404.15354».taylorCosMatrix`:
  Maclaurin series coefficients `γ_{kd}`, `θ_{kd}` for `sin(k ω λ)` and `cos(k ω λ)` and their
  `(K + 1) × (D + 1)` coefficient matrices `Γ`, `Θ`.
* `Papers.«arxiv-2404.15354».tendsto_sum_taylorSinCoeff` and
  `Papers.«arxiv-2404.15354».tendsto_sum_taylorCosCoeff`: Maclaurin partial-sum convergence to
  `sin(k ω x)` and `cos(k ω x)` as `D → ∞`.
* `Papers.«arxiv-2404.15354».tpdSpectralConv` and `Papers.«arxiv-2404.15354».tpdLaplacianConv`:
  spectral-side and spatial Laplacian-power TPD convolution operators, linked by
  `tpdSpectralConv_eq_tpdLaplacianConv` and `tpdSpectralConv_normLapMatrix_eq`, with asymptotic
  exactness `tendsto_tpdLaplacianConv_normLapMatrix_trigoSpectralConv` and Frobenius-norm decay
  `tendsto_frobenius_tpdLaplacianConv_normLapMatrix`.
* `Papers.«arxiv-2404.15354».tfgnnMedium` and `Papers.«arxiv-2404.15354».tfgnnLarge`:
  decoupled TFGNN architectures, their exact equivalence under linear feature maps
  `tfgnnMedium_linear_eq_tfgnnLarge_linear`, and parameter dimension `tfgnnParamFinrank`.

## Source correspondence

* Section 4.2 (`TFGNN.tex:612-640`, `eq:graph-conv-TPD`): `taylorSinCoeff`, `taylorCosCoeff`,
  `taylorSinMatrix`, `taylorCosMatrix`, `tendsto_sum_taylorSinCoeff`, `tendsto_sum_taylorCosCoeff`,
  `tpdSpectralConv`, `tpdLaplacianConv`, `tpdSpectralConv_eq_tpdLaplacianConv`,
  `tpdSpectralConv_normLapMatrix_eq`, `tendsto_tpdLaplacianConv_normLapMatrix_trigoSpectralConv`,
  `tendsto_frobenius_tpdLaplacianConv_normLapMatrix`.
* Section 4.3 (`TFGNN.tex:643-671`, `eq:decoupled-TFGNN-medium`, `eq:decoupled-TFGNN-large`):
  `tfgnnMedium`, `tfgnnLarge`, `tfgnnMedium_linear_eq_tfgnnLarge_linear`.
* Section 4.4 (`TFGNN.tex:699-717`, `table-complexity`): `laplacianPow_succ_mul_features`,
  `tfgnnParamFinrank`.
-/

public section

namespace Papers.arxiv_2404_15354

open Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Section 4.2: Maclaurin Coefficient Matrices and Series Convergence -/

/-- Maclaurin coefficient `γ_{kd}` of `λ^d` in `sin(k ω λ)`:
`(-1)^(d / 2) (k ω)^d / d!` for odd `d`, and `0` for even `d`. -/
noncomputable def taylorSinCoeff (ω : ℝ) (k d : ℕ) : ℝ :=
  if d % 2 = 1 then (-1 : ℝ) ^ (d / 2) * ((k : ℝ) * ω) ^ d / (Nat.factorial d : ℝ) else 0

theorem taylorSinCoeff_def (ω : ℝ) (k d : ℕ) :
    taylorSinCoeff ω k d =
      if d % 2 = 1 then (-1 : ℝ) ^ (d / 2) * ((k : ℝ) * ω) ^ d / (Nat.factorial d : ℝ)
      else 0 := by rfl

/-- Maclaurin coefficient `θ_{kd}` of `λ^d` in `cos(k ω λ)`:
`(-1)^(d / 2) (k ω)^d / d!` for even `d`, and `0` for odd `d`. -/
noncomputable def taylorCosCoeff (ω : ℝ) (k d : ℕ) : ℝ :=
  if d % 2 = 0 then (-1 : ℝ) ^ (d / 2) * ((k : ℝ) * ω) ^ d / (Nat.factorial d : ℝ) else 0

theorem taylorCosCoeff_def (ω : ℝ) (k d : ℕ) :
    taylorCosCoeff ω k d =
      if d % 2 = 0 then (-1 : ℝ) ^ (d / 2) * ((k : ℝ) * ω) ^ d / (Nat.factorial d : ℝ)
      else 0 := by rfl

/-- Even-degree sine Maclaurin coefficients vanish. -/
@[simp] theorem taylorSinCoeff_two_mul (ω : ℝ) (k m : ℕ) :
    taylorSinCoeff ω k (2 * m) = 0 := by
  simp [taylorSinCoeff_def]

/-- Odd-degree sine Maclaurin coefficients equal `(-1)^m (k ω)^(2m + 1) / (2m + 1)!`. -/
@[simp] theorem taylorSinCoeff_two_mul_add_one (ω : ℝ) (k m : ℕ) :
    taylorSinCoeff ω k (2 * m + 1) =
      (-1 : ℝ) ^ m * ((k : ℝ) * ω) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [taylorSinCoeff_def, hmod, hdiv]

/-- Even-degree cosine Maclaurin coefficients equal `(-1)^m (k ω)^(2m) / (2m)!`. -/
@[simp] theorem taylorCosCoeff_two_mul (ω : ℝ) (k m : ℕ) :
    taylorCosCoeff ω k (2 * m) =
      (-1 : ℝ) ^ m * ((k : ℝ) * ω) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) := by
  simp [taylorCosCoeff_def]

/-- Odd-degree cosine Maclaurin coefficients vanish. -/
@[simp] theorem taylorCosCoeff_two_mul_add_one (ω : ℝ) (k m : ℕ) :
    taylorCosCoeff ω k (2 * m + 1) = 0 := by
  simp [taylorCosCoeff_def]

/-- Sine Maclaurin coefficient matrix `Γ ∈ ℝ^{(K + 1) × (D + 1)}` with entries `γ_{kd}`. -/
noncomputable def taylorSinMatrix (K D : ℕ) (ω : ℝ) : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun k d ↦ taylorSinCoeff ω k d

theorem taylorSinMatrix_def (K D : ℕ) (ω : ℝ) :
    taylorSinMatrix K D ω =
      Matrix.of fun (k : Fin (K + 1)) (d : Fin (D + 1)) ↦ taylorSinCoeff ω k d := by rfl

@[simp] theorem taylorSinMatrix_apply (K D : ℕ) (ω : ℝ) (k : Fin (K + 1)) (d : Fin (D + 1)) :
    taylorSinMatrix K D ω k d = taylorSinCoeff ω k d := by rfl

/-- Cosine Maclaurin coefficient matrix `Θ ∈ ℝ^{(K + 1) × (D + 1)}` with entries `θ_{kd}`. -/
noncomputable def taylorCosMatrix (K D : ℕ) (ω : ℝ) : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun k d ↦ taylorCosCoeff ω k d

theorem taylorCosMatrix_def (K D : ℕ) (ω : ℝ) :
    taylorCosMatrix K D ω =
      Matrix.of fun (k : Fin (K + 1)) (d : Fin (D + 1)) ↦ taylorCosCoeff ω k d := by rfl

@[simp] theorem taylorCosMatrix_apply (K D : ℕ) (ω : ℝ) (k : Fin (K + 1)) (d : Fin (D + 1)) :
    taylorCosMatrix K D ω k d = taylorCosCoeff ω k d := by rfl

private lemma sum_taylorSinCoeff_eq (ω : ℝ) (k : ℕ) (x : ℝ) (D : ℕ) :
    (∑ d ∈ Finset.range (D + 1), taylorSinCoeff ω k d * x ^ d) =
      ∑ j ∈ Finset.range ((D + 1) / 2),
        (-1 : ℝ) ^ j * ((k : ℝ) * ω * x) ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ) := by
  induction D with
  | zero => simp [taylorSinCoeff_def]
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hpar : (D + 1) % 2 = 1
    · set m := (D + 1) / 2
      have hm1 : D + 1 = 2 * m + 1 := by omega
      have hm2 : (D + 1 + 1) / 2 = m + 1 := by omega
      rw [hm2, Finset.sum_range_succ, hm1, taylorSinCoeff_two_mul_add_one]
      congr 1
      rw [mul_pow]
      ring
    · have hm2 : (D + 1 + 1) / 2 = (D + 1) / 2 := by omega
      rw [hm2, taylorSinCoeff_def]
      simp [hpar]

private lemma sum_taylorCosCoeff_eq (ω : ℝ) (k : ℕ) (x : ℝ) (D : ℕ) :
    (∑ d ∈ Finset.range (D + 1), taylorCosCoeff ω k d * x ^ d) =
      ∑ j ∈ Finset.range (D / 2 + 1),
        (-1 : ℝ) ^ j * ((k : ℝ) * ω * x) ^ (2 * j) / (Nat.factorial (2 * j) : ℝ) := by
  induction D with
  | zero => simp [taylorCosCoeff_def]
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hpar : (D + 1) % 2 = 0
    · set m := (D + 1) / 2
      have hm1 : D + 1 = 2 * m := by omega
      have hm0 : D / 2 + 1 = m := by omega
      rw [hm0, Finset.sum_range_succ, hm1, taylorCosCoeff_two_mul]
      congr 1
      rw [mul_pow]
      ring
    · have hm2 : (D + 1) / 2 = D / 2 := by omega
      rw [hm2, taylorCosCoeff_def]
      simp [hpar]

/-- Partial sums of `∑_{d=0}^D γ_{kd} x^d` converge to `sin(k ω x)` as `D → ∞`. -/
theorem tendsto_sum_taylorSinCoeff (ω : ℝ) (k : ℕ) (x : ℝ) :
    Tendsto (fun D : ℕ ↦ ∑ d ∈ Finset.range (D + 1), taylorSinCoeff ω k d * x ^ d)
      atTop (𝓝 (Real.sin ((k : ℝ) * ω * x))) := by
  simp_rw [sum_taylorSinCoeff_eq]
  have hdiv : Tendsto (fun D : ℕ ↦ (D + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun D hD ↦ by omega⟩
  exact (Real.hasSum_sin ((k : ℝ) * ω * x)).tendsto_sum_nat.comp hdiv

/-- Partial sums of `∑_{d=0}^D θ_{kd} x^d` converge to `cos(k ω x)` as `D → ∞`. -/
theorem tendsto_sum_taylorCosCoeff (ω : ℝ) (k : ℕ) (x : ℝ) :
    Tendsto (fun D : ℕ ↦ ∑ d ∈ Finset.range (D + 1), taylorCosCoeff ω k d * x ^ d)
      atTop (𝓝 (Real.cos ((k : ℝ) * ω * x))) := by
  simp_rw [sum_taylorCosCoeff_eq]
  have hdiv : Tendsto (fun D : ℕ ↦ D / 2 + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun D hD ↦ by omega⟩
  exact (Real.hasSum_cos ((k : ℝ) * ω * x)).tendsto_sum_nat.comp hdiv

/-- Truncated degree-`D` Taylor polynomial approximation to `trigoFilter K ω α β` at `x`. -/
noncomputable def taylorTrigoPoly (K D : ℕ) (ω : ℝ) (α β : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1),
    (α k * (∑ d ∈ Finset.range (D + 1), taylorSinCoeff ω k d * x ^ d) +
      β k * (∑ d ∈ Finset.range (D + 1), taylorCosCoeff ω k d * x ^ d))

theorem taylorTrigoPoly_def (K D : ℕ) (ω : ℝ) (α β : ℕ → ℝ) (x : ℝ) :
    taylorTrigoPoly K D ω α β x =
      ∑ k ∈ Finset.range (K + 1),
        (α k * (∑ d ∈ Finset.range (D + 1), taylorSinCoeff ω k d * x ^ d) +
          β k * (∑ d ∈ Finset.range (D + 1), taylorCosCoeff ω k d * x ^ d)) := by rfl

/-- Pointwise convergence of the degree-`D` Taylor polynomial filter `taylorTrigoPoly K D ω α β x`
to `trigoFilter K ω α β x` as `D → ∞`. -/
theorem tendsto_taylorTrigoPoly (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) (x : ℝ) :
    Tendsto (fun D : ℕ ↦ taylorTrigoPoly K D ω α β x)
      atTop (𝓝 (trigoFilter K ω α β x)) := by
  rw [trigoFilter_apply]
  simp_rw [taylorTrigoPoly_def]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  exact ((tendsto_sum_taylorSinCoeff ω k x).const_mul (α k)).add
    ((tendsto_sum_taylorCosCoeff ω k x).const_mul (β k))

/-! ### Section 4.2: Taylor-Based Parameter Decomposition Convolution Identity -/

/-- Spectral-domain Taylor-based parameter decomposition (TPD) graph convolution
`U (∑_k (α_k ∑_d Γ_{kd} diag(λ^d) + β_k ∑_d Θ_{kd} diag(λ^d))) Uᵀ X` (`eq:graph-conv-TPD`). -/
def tpdSpectralConv {n m K D : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  U * (∑ k : Fin (K + 1),
    (α k • ∑ d : Fin (D + 1), Γ k d • Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)) +
      β k • ∑ d : Fin (D + 1), Θ k d • Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)))) * Uᵀ * X

theorem tpdSpectralConv_def {n m K D : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) :
    tpdSpectralConv U lam X α β Γ Θ =
      U * (∑ k : Fin (K + 1),
        (α k • ∑ d : Fin (D + 1), Γ k d • Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)) +
          β k • ∑ d : Fin (D + 1), Θ k d • Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)))) *
        Uᵀ * X := by rfl

/-- Spatial Laplacian-power Taylor-based parameter decomposition (TPD) graph convolution
`∑_{d=0}^D (α · Γ_{:,d} + β · Θ_{:,d}) • (L^d X)` (`eq:graph-conv-TPD`). -/
def tpdLaplacianConv {n m K D : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  ∑ d : Fin (D + 1),
    (dotProduct α (fun k ↦ Γ k d) + dotProduct β (fun k ↦ Θ k d)) • (L ^ (d : ℕ) * X)

theorem tpdLaplacianConv_def {n m K D : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) :
    tpdLaplacianConv L X α β Γ Θ =
      ∑ d : Fin (D + 1),
        (dotProduct α (fun k ↦ Γ k d) + dotProduct β (fun k ↦ Θ k d)) • (L ^ (d : ℕ) * X) := by
  rfl

private lemma orthog_conj_diagonal_pow {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (d : ℕ) :
    (U * Matrix.diagonal lam * Uᵀ) ^ d = U * Matrix.diagonal (fun i ↦ lam i ^ d) * Uᵀ := by
  have h := aeval_orthog_conj_diagonal hU lam (Polynomial.X ^ d)
  simpa using h

/-- Spectral-to-spatial Taylor-based parameter decomposition identity (`eq:graph-conv-TPD`):
for any orthogonal matrix `U`, `tpdSpectralConv U lam X α β Γ Θ` equals
`tpdLaplacianConv (U * diagonal lam * Uᵀ) X α β Γ Θ`. -/
theorem tpdSpectralConv_eq_tpdLaplacianConv {n m K D : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) :
    tpdSpectralConv U lam X α β Γ Θ =
      tpdLaplacianConv (U * Matrix.diagonal lam * Uᵀ) X α β Γ Θ := by
  rw [tpdSpectralConv_def, tpdLaplacianConv_def]
  have hmid : (∑ k : Fin (K + 1),
      (α k • ∑ d : Fin (D + 1), Γ k d • Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)) +
        β k • ∑ d : Fin (D + 1), Θ k d • Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)))) =
      ∑ d : Fin (D + 1),
        (dotProduct α (fun k ↦ Γ k d) + dotProduct β (fun k ↦ Θ k d)) •
          Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)) := by
    have hstep : ∀ k : Fin (K + 1),
        (α k • ∑ d : Fin (D + 1), Γ k d • Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)) +
          β k • ∑ d : Fin (D + 1), Θ k d • Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ))) =
        ∑ d : Fin (D + 1), (α k * Γ k d + β k * Θ k d) •
          Matrix.diagonal (fun i ↦ lam i ^ (d : ℕ)) := by
      intro k
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp [dotProduct, Finset.sum_add_distrib]
  rw [hmid, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [orthog_conj_diagonal_pow hU lam (d : ℕ), Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- Specialization of `tpdSpectralConv_eq_tpdLaplacianConv` to the normalized Laplacian
`G.normLapMatrix` of any finite simple graph `G` (`eq:graph-conv-TPD`). -/
theorem tpdSpectralConv_normLapMatrix_eq {n m K D : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) :
    tpdSpectralConv (normLapEigenvectors G) (normLapEigenvaluesAsc G) X α β Γ Θ =
      tpdLaplacianConv G.normLapMatrix X α β Γ Θ := by
  rw [normLapMatrix_eq_spectral G]
  exact tpdSpectralConv_eq_tpdLaplacianConv (normLapEigenvectors_mem_orthogonalGroup G)
    (normLapEigenvaluesAsc G) X α β Γ Θ

private lemma tpdSpectralConv_taylor_eq_spectralFilterMat {n m K D : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (ω : ℝ) (α β : ℕ → ℝ) :
    tpdSpectralConv U lam X (fun k : Fin (K + 1) ↦ α k) (fun k : Fin (K + 1) ↦ β k)
      (taylorSinMatrix K D ω) (taylorCosMatrix K D ω) =
      spectralFilterMat U lam (taylorTrigoPoly K D ω α β) X := by
  rw [tpdSpectralConv_def, spectralFilterMat_def]
  congr 2
  congr 1
  ext r s
  by_cases hrs : r = s
  · subst hrs
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      taylorSinMatrix_apply, taylorCosMatrix_apply, Function.comp_apply, taylorTrigoPoly_def,
      smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      α k * (∑ d : Fin (D + 1), taylorSinCoeff ω k d * lam r ^ (d : ℕ)) +
        β k * (∑ d : Fin (D + 1), taylorCosCoeff ω k d * lam r ^ (d : ℕ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    · rw [Fin.sum_univ_eq_sum_range (fun d ↦ taylorSinCoeff ω k d * lam r ^ d)]
    · rw [Fin.sum_univ_eq_sum_range (fun d ↦ taylorCosCoeff ω k d * lam r ^ d)]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hrs]

private lemma tendsto_spectralFilterMat_of_pointwise {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hgf : ∀ x : ℝ, Tendsto (fun D : ℕ ↦ g D x) atTop (𝓝 (f x))) :
    Tendsto (fun D : ℕ ↦ spectralFilterMat U lam (g D) X)
      atTop (𝓝 (spectralFilterMat U lam f X)) := by
  simp_rw [spectralFilterMat_def]
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦ ?_
  have hentry : ∀ h : ℝ → ℝ,
      (U * Matrix.diagonal (h ∘ lam) * Uᵀ * X) r c =
        ∑ q : Fin n, (∑ p : Fin n, U r p * h (lam p) * U q p) * X q c := by
    intro h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hentry]
  refine tendsto_finsetSum _ fun q _ ↦ ?_
  refine (tendsto_finsetSum _ fun p _ ↦ ?_).mul_const (X q c)
  exact ((hgf (lam p)).const_mul (U r p)).mul_const (U q p)

/-- Asymptotic exactness of TPD convolution on any orthogonally diagonalizable matrix
`L = U diag(λ) Uᵀ`: as the Taylor order `D → ∞`, `tpdLaplacianConv` with `taylorSinMatrix` and
`taylorCosMatrix` converges to `trigoSpectralConv U lam K ω α β X`. -/
theorem tendsto_tpdLaplacianConv_trigoSpectralConv {n m : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) :
    Tendsto (fun D : ℕ ↦
        tpdLaplacianConv (U * Matrix.diagonal lam * Uᵀ) X
          (fun k : Fin (K + 1) ↦ α k) (fun k : Fin (K + 1) ↦ β k)
          (taylorSinMatrix K D ω) (taylorCosMatrix K D ω))
      atTop (𝓝 (trigoSpectralConv U lam K ω α β X)) := by
  have heq : (fun D : ℕ ↦
      tpdLaplacianConv (U * Matrix.diagonal lam * Uᵀ) X
        (fun k : Fin (K + 1) ↦ α k) (fun k : Fin (K + 1) ↦ β k)
        (taylorSinMatrix K D ω) (taylorCosMatrix K D ω)) =
      fun D : ℕ ↦ spectralFilterMat U lam (taylorTrigoPoly K D ω α β) X := by
    ext D : 1
    rw [← tpdSpectralConv_eq_tpdLaplacianConv hU, tpdSpectralConv_taylor_eq_spectralFilterMat]
  rw [heq, trigoSpectralConv_def]
  exact tendsto_spectralFilterMat_of_pointwise U lam X
    (fun D ↦ taylorTrigoPoly K D ω α β) (trigoFilter K ω α β)
    (tendsto_taylorTrigoPoly K ω α β)

/-- Asymptotic exactness of spatial TPD convolution on `G.normLapMatrix`: as `D → ∞`,
`tpdLaplacianConv G.normLapMatrix X` with Maclaurin matrices `taylorSinMatrix K D ω` and
`taylorCosMatrix K D ω` converges to the exact trigonometric spectral convolution
`trigoSpectralConv (normLapEigenvectors G) (normLapEigenvaluesAsc G) K ω α β X`. -/
theorem tendsto_tpdLaplacianConv_normLapMatrix_trigoSpectralConv {n m : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Matrix (Fin n) (Fin m) ℝ)
    (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) :
    Tendsto (fun D : ℕ ↦
        tpdLaplacianConv G.normLapMatrix X
          (fun k : Fin (K + 1) ↦ α k) (fun k : Fin (K + 1) ↦ β k)
          (taylorSinMatrix K D ω) (taylorCosMatrix K D ω))
      atTop
      (𝓝 (trigoSpectralConv (normLapEigenvectors G) (normLapEigenvaluesAsc G) K ω α β X)) := by
  rw [normLapMatrix_eq_spectral G]
  exact tendsto_tpdLaplacianConv_trigoSpectralConv
    (normLapEigenvectors_mem_orthogonalGroup G) (normLapEigenvaluesAsc G) X K ω α β

/-- Frobenius-norm approximation error between spatial TPD convolution on `G.normLapMatrix` and
exact trigonometric spectral convolution converges to `0` as `D → ∞`. -/
theorem tendsto_frobenius_tpdLaplacianConv_normLapMatrix {n m : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (X : Matrix (Fin n) (Fin m) ℝ)
    (K : ℕ) (ω : ℝ) (α β : ℕ → ℝ) :
    Tendsto (fun D : ℕ ↦
        ‖tpdLaplacianConv G.normLapMatrix X
            (fun k : Fin (K + 1) ↦ α k) (fun k : Fin (K + 1) ↦ β k)
            (taylorSinMatrix K D ω) (taylorCosMatrix K D ω) -
          trigoSpectralConv (normLapEigenvectors G) (normLapEigenvaluesAsc G) K ω α β X‖)
      atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_tpdLaplacianConv_normLapMatrix_trigoSpectralConv G X K ω α β)

/-! ### Sections 4.3–4.4: Decoupled TFGNN Paradigms and Complexity Structure -/

/-- Medium-to-large graph decoupled TFGNN architecture (`eq:decoupled-TFGNN-medium`):
first transforms features `H = mlp X`, then applies spatial TPD Laplacian convolution. -/
def tfgnnMedium {n m c K D : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (mlp : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) : Matrix (Fin n) (Fin c) ℝ :=
  tpdLaplacianConv L (mlp X) α β Γ Θ

@[simp] theorem tfgnnMedium_def {n m c K D : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (mlp : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) :
    tfgnnMedium L mlp X α β Γ Θ = tpdLaplacianConv L (mlp X) α β Γ Θ := by rfl

/-- Exceptionally-large graph decoupled TFGNN architecture (`eq:decoupled-TFGNN-large`):
first precomputes spatial TPD Laplacian convolution `H = tpdLaplacianConv L X α β Γ Θ`, then
applies `mlp H`. -/
def tfgnnLarge {n m c K D : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (mlp : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) : Matrix (Fin n) (Fin c) ℝ :=
  mlp (tpdLaplacianConv L X α β Γ Θ)

@[simp] theorem tfgnnLarge_def {n m c K D : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (mlp : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) :
    tfgnnLarge L mlp X α β Γ Θ = mlp (tpdLaplacianConv L X α β Γ Θ) := by rfl

/-- When the feature transformation `mlp` is a right-linear weight projection `H ↦ H * W`, the
medium-scale and large-scale decoupled TFGNN architectures produce identical outputs. -/
theorem tfgnnMedium_linear_eq_tfgnnLarge_linear {n m c K D : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin m) (Fin c) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (α β : Fin (K + 1) → ℝ)
    (Γ Θ : Matrix (Fin (K + 1)) (Fin (D + 1)) ℝ) :
    tfgnnMedium L (fun H ↦ H * W) X α β Γ Θ =
      tfgnnLarge L (fun H ↦ H * W) X α β Γ Θ := by
  simp only [tfgnnMedium_def, tfgnnLarge_def, tpdLaplacianConv_def, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc]

/-- Recursive Laplacian-power propagation step `L^(d + 1) * X = L * (L^d * X)` underlying the
iterative propagation complexity of TPD graph convolution (`table-complexity`). -/
theorem laplacianPow_succ_mul_features {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (d : ℕ) :
    L ^ (d + 1) * X = L * (L ^ d * X) := by
  rw [pow_succ', Matrix.mul_assoc]

/-- Dimension of the trainable trigonometric filter parameter space `(α, β) ∈ ℝ^{K+1} × ℝ^{K+1}`
equals `2 * (K + 1)`. -/
theorem tfgnnParamFinrank (K : ℕ) :
    Module.finrank ℝ ((Fin (K + 1) → ℝ) × (Fin (K + 1) → ℝ)) = 2 * (K + 1) := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]

end Papers.arxiv_2404_15354
