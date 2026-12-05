module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Sqrt
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2409_16207.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Congruence Eigenvalue Bounds and Multivariate Gaussian KL / Variance Bounds

This module formalizes the Courant–Fischer congruence extreme-eigenvalue bounds, positive
semidefinite product trace inequality, and multivariate Gaussian Kullback–Leibler divergence and
log-likelihood-ratio variance bounds from Appendix A of Claudia Kirch, Alexander Meier, Renate
Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with
nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16207».isHermitian_transpose_mul_mul`,
  `Papers.«arxiv-2409.16207».posSemidef_transpose_mul_mul_same`,
  `Papers.«arxiv-2409.16207».posDef_transpose_mul_mul_of_rank_eq`,
  `Papers.«arxiv-2409.16207».cfLike_minEigenvalue_ge`,
  `Papers.«arxiv-2409.16207».cfLike_maxEigenvalue_le`,
  `Papers.«arxiv-2409.16207».cfLike_trace_mul_le`: Courant–Fischer congruence extreme-eigenvalue
  bounds and positive-semidefinite product trace bound.
- `Papers.«arxiv-2409.16207».two_mul_log_div_multivariateGaussianPDFReal`,
  `Papers.«arxiv-2409.16207».integral_log_div_multivariateGaussianPDFReal_eq_toReal_klDiv`,
  `Papers.«arxiv-2409.16207».klDiv_multivariateGaussian_le_frobenius_add_norm_sq`,
  `Papers.«arxiv-2409.16207».variance_llr_multivariateGaussian_le_frobenius_add_norm_sq`,
  `Papers.«arxiv-2409.16207».klDiv_and_variance_llr_multivariateGaussian_le`,
  `Papers.«arxiv-2409.16207».whittleKLDensity_and_whittleKLVar_le`: quadratic log-likelihood-ratio
  expansion, dimension-free Frobenius-plus-mean upper bounds on multivariate Gaussian KL
  divergence and log-likelihood-ratio variance, and Whittle pseudo-likelihood specialization.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`, `\label{sec:technical}`):
  - `\label{lemma:cfLike}` (L1227–1238): `cfLike_minEigenvalue_ge`, `cfLike_maxEigenvalue_le`,
    `cfLike_trace_mul_le`.
  - `\label{lemma:KLhelpRealValued}` & `\label{eq:KLrealMultiHelp}` (L1242–1305):
    `two_mul_log_div_multivariateGaussianPDFReal`,
    `klDiv_multivariateGaussian_le_frobenius_add_norm_sq`,
    `variance_llr_multivariateGaussian_le_frobenius_add_norm_sq`,
    `klDiv_and_variance_llr_multivariateGaussian_le`,
    `whittleKLDensity_and_whittleKLVar_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Congruence Eigenvalue Sandwiches and Positive-Semidefinite Trace Bound -/

section CongruenceAndTrace

/-- Real matrix congruence `Aᵀ * B * A` preserves Hermitian symmetry (`IsHermitian`). -/
theorem isHermitian_transpose_mul_mul {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) :
    (Aᵀ * B * A).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul A hB

/-- Real matrix congruence `Aᵀ * B * A` preserves positive semidefiniteness (`PosSemidef`). -/
theorem posSemidef_transpose_mul_mul_same {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    (Aᵀ * B * A).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hB.conjTranspose_mul_mul_same A

private lemma inner_transpose_mul_mul_toEuclideanLin {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    ⟪x, (Aᵀ * B * A).toEuclideanLin x⟫ =
      ⟪A.toEuclideanLin x, B.toEuclideanLin (A.toEuclideanLin x)⟫ := by
  symm
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    A.inner_toEuclideanLin_toEuclideanLin B x

private lemma norm_toEuclideanLin_sq_eq_inner_gram {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one]
    using (inner_transpose_mul_mul_toEuclideanLin A 1 x).symm

private lemma exists_unit_inner_eq_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ⟪u, M.toEuclideanLin u⟫ = hM.minEigenvalue := by
  obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  refine ⟨hM.eigenvectorBasis i, hM.eigenvectorBasis.orthonormal.1 i, ?_⟩
  rw [hM.toEuclideanLin_eigenvectorBasis i, RCLike.ofReal_real_eq_id, id_eq,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i,
    one_pow, mul_one, hi]

private lemma exists_unit_inner_eq_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ⟪u, M.toEuclideanLin u⟫ = hM.maxEigenvalue := by
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  refine ⟨hM.eigenvectorBasis i, hM.eigenvectorBasis.orthonormal.1 i, ?_⟩
  rw [hM.toEuclideanLin_eigenvectorBasis i, RCLike.ofReal_real_eq_id, id_eq,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i,
    one_pow, mul_one, hi]

/-- Lower congruence eigenvalue inequality: for `A : Matrix (Fin n) (Fin r) ℝ` and positive
semidefinite `B : Matrix (Fin n) (Fin n) ℝ` (`n, r ≥ 1`),
`λ_min(Aᵀ A) * λ_min(B) ≤ λ_min(Aᵀ B A)`. -/
theorem cfLike_minEigenvalue_ge {n r : ℕ} [NeZero n] [NeZero r]
    (A : Matrix (Fin n) (Fin r) ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef)
    (hABA : (Aᵀ * B * A).IsHermitian := isHermitian_transpose_mul_mul A hB.isHermitian) :
    (isHermitian_gram A).minEigenvalue * hB.isHermitian.minEigenvalue ≤ hABA.minEigenvalue := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_minEigenvalue hABA
  have hB_nn := hB.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hB
  have hgram : (isHermitian_gram A).minEigenvalue ≤ ‖A.toEuclideanLin u‖ ^ 2 := by
    simpa only [RCLike.re_to_real, hu_norm, one_pow, mul_one,
      ← norm_toEuclideanLin_sq_eq_inner_gram] using
      (isHermitian_gram A).minEigenvalue_mul_norm_sq_le_re_inner u
  have hB_lo : hB.isHermitian.minEigenvalue * ‖A.toEuclideanLin u‖ ^ 2 ≤
      ⟪A.toEuclideanLin u, B.toEuclideanLin (A.toEuclideanLin u)⟫ := by
    simpa only [RCLike.re_to_real] using
      hB.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (A.toEuclideanLin u)
  calc (isHermitian_gram A).minEigenvalue * hB.isHermitian.minEigenvalue
      = hB.isHermitian.minEigenvalue * (isHermitian_gram A).minEigenvalue := mul_comm _ _
    _ ≤ hB.isHermitian.minEigenvalue * ‖A.toEuclideanLin u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hgram hB_nn
    _ ≤ ⟪A.toEuclideanLin u, B.toEuclideanLin (A.toEuclideanLin u)⟫ := hB_lo
    _ = hABA.minEigenvalue := by rw [← inner_transpose_mul_mul_toEuclideanLin, hu_eq]

/-- Upper congruence eigenvalue inequality: for `A : Matrix (Fin n) (Fin r) ℝ` and positive
semidefinite `B : Matrix (Fin n) (Fin n) ℝ` (`n, r ≥ 1`),
`λ_max(Aᵀ B A) ≤ λ_max(Aᵀ A) * λ_max(B)`. -/
theorem cfLike_maxEigenvalue_le {n r : ℕ} [NeZero n] [NeZero r]
    (A : Matrix (Fin n) (Fin r) ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef)
    (hABA : (Aᵀ * B * A).IsHermitian := isHermitian_transpose_mul_mul A hB.isHermitian) :
    hABA.maxEigenvalue ≤ (isHermitian_gram A).maxEigenvalue * hB.isHermitian.maxEigenvalue := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_maxEigenvalue hABA
  have hB_nn : 0 ≤ hB.isHermitian.maxEigenvalue :=
    (hB.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hB).trans
      hB.isHermitian.minEigenvalue_le_maxEigenvalue
  have hgram : ‖A.toEuclideanLin u‖ ^ 2 ≤ (isHermitian_gram A).maxEigenvalue := by
    simpa only [RCLike.re_to_real, hu_norm, one_pow, mul_one,
      ← norm_toEuclideanLin_sq_eq_inner_gram] using
      (isHermitian_gram A).re_inner_le_maxEigenvalue_mul_norm_sq u
  have hB_hi : ⟪A.toEuclideanLin u, B.toEuclideanLin (A.toEuclideanLin u)⟫ ≤
      hB.isHermitian.maxEigenvalue * ‖A.toEuclideanLin u‖ ^ 2 := by
    simpa only [RCLike.re_to_real] using
      hB.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq (A.toEuclideanLin u)
  calc hABA.maxEigenvalue
      = ⟪A.toEuclideanLin u, B.toEuclideanLin (A.toEuclideanLin u)⟫ := by
        rw [← inner_transpose_mul_mul_toEuclideanLin, hu_eq]
    _ ≤ hB.isHermitian.maxEigenvalue * ‖A.toEuclideanLin u‖ ^ 2 := hB_hi
    _ ≤ hB.isHermitian.maxEigenvalue * (isHermitian_gram A).maxEigenvalue :=
        mul_le_mul_of_nonneg_left hgram hB_nn
    _ = (isHermitian_gram A).maxEigenvalue * hB.isHermitian.maxEigenvalue := mul_comm _ _

/-- If `A : Matrix (Fin n) (Fin r) ℝ` has full column rank `A.rank = r` and `B` is positive
definite, then `Aᵀ * B * A` is positive definite. -/
theorem posDef_transpose_mul_mul_of_rank_eq {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hrank : A.rank = r) :
    (Aᵀ * B * A).PosDef := by
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    have hdim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at hdim
    have hr : Module.finrank ℝ (LinearMap.range A.mulVecLin) = r := hrank
    exact Submodule.finrank_eq_zero.mp (by omega)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_transpose_mul_mul A hB.isHermitian, fun x hx ↦ ?_⟩
  have hAx : A *ᵥ x ≠ 0 :=
    fun h0 ↦ hx ((LinearMap.ker_eq_bot.mp hker) (by simpa using h0))
  have hB_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hAx
  simp only [star_trivial] at hB_pos ⊢
  have hid : x ⬝ᵥ (Aᵀ * B * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ B *ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rwa [hid]

/-- Trace upper bound for the product of a real symmetric matrix `B` and a positive-semidefinite
matrix `C` on `Fin n` (`n ≥ 1`): `(B * C).trace ≤ λ_max(B) * C.trace`. -/
theorem cfLike_trace_mul_le {n : ℕ} [NeZero n]
    {B C : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) (hC : C.PosSemidef) :
    (B * C).trace ≤ hB.maxEigenvalue * C.trace := by
  have hC_eq : CFC.sqrt C * (CFC.sqrt C)ᵀ = C := hC.sqrt_mul_transpose_sqrt
  have htr_BC : (B * C).trace =
      ∑ j : Fin n, (fun i ↦ CFC.sqrt C i j) ⬝ᵥ (B *ᵥ fun i ↦ CFC.sqrt C i j) := by
    nth_rw 1 [← hC_eq]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (B * CFC.sqrt C) (CFC.sqrt C)ᵀ,
      ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have htr_C : C.trace =
      ∑ j : Fin n, (fun i ↦ CFC.sqrt C i j) ⬝ᵥ (fun i ↦ CFC.sqrt C i j) := by
    nth_rw 1 [← hC_eq]
    rw [Matrix.trace_mul_comm (CFC.sqrt C) (CFC.sqrt C)ᵀ]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct]
  rw [htr_BC, htr_C, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    hB.dotProduct_le_maxEigenvalue_mul (fun i ↦ CFC.sqrt C i j)

end CongruenceAndTrace

/-! ### 2. Multivariate Gaussian KL Divergence and Log-Likelihood-Ratio Variance Bounds -/

section MultivariateGaussianKLAndVar

open scoped Matrix.Norms.Frobenius

private lemma log_div_multivariateGaussianPDFReal {d : ℕ}
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ z /
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ z) =
      2⁻¹ * (Real.log (S₁.det / S₀.det) -
        ⟪z - μ₀, S₀⁻¹.toEuclideanLin (z - μ₀)⟫ + ⟪z - μ₁, S₁⁻¹.toEuclideanLin (z - μ₁)⟫) := by
  have hp₀ := TauCeti.Probability.multivariateGaussianPDFReal_pos hS₀.det_pos μ₀ z
  have hp₁ := TauCeti.Probability.multivariateGaussianPDFReal_pos hS₁.det_pos μ₁ z
  have hdet₀ := hS₀.det_pos
  have hdet₁ := hS₁.det_pos
  rw [Real.log_div hp₀.ne' hp₁.ne', Real.log_div hdet₁.ne' hdet₀.ne',
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ₀ S₀) z,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ₁ S₁) z,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₀ _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₁ _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hdet₀, Real.log_rpow hdet₁]
  ring

/-- Exact quadratic decomposition of twice the log-likelihood ratio between two positive-definite
multivariate Gaussian Lebesgue densities on `EuclideanSpace ℝ (Fin d)`. -/
theorem two_mul_log_div_multivariateGaussianPDFReal {d : ℕ}
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    2 * Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ z /
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ z) =
      (Real.log S₁.det - Real.log S₀.det +
          ⟪z - μ₀, (S₁⁻¹ - S₀⁻¹).toEuclideanLin (z - μ₀)⟫) +
        2 * ⟪μ₀ - μ₁, S₁⁻¹.toEuclideanLin (z - μ₀)⟫ +
        ⟪μ₀ - μ₁, S₁⁻¹.toEuclideanLin (μ₀ - μ₁)⟫ := by
  have hsym₁ : S₁⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₁.inv.isHermitian
  have hshift : ⟪z - μ₁, S₁⁻¹.toEuclideanLin (z - μ₁)⟫ =
      ⟪z - μ₀, S₁⁻¹.toEuclideanLin (z - μ₀)⟫ + 2 * ⟪μ₀ - μ₁, S₁⁻¹.toEuclideanLin (z - μ₀)⟫ +
        ⟪μ₀ - μ₁, S₁⁻¹.toEuclideanLin (μ₀ - μ₁)⟫ := by
    have hz : z - μ₁ = (z - μ₀) + (μ₀ - μ₁) := by abel
    have hcross : ⟪z - μ₀, S₁⁻¹.toEuclideanLin (μ₀ - μ₁)⟫ =
        ⟪μ₀ - μ₁, S₁⁻¹.toEuclideanLin (z - μ₀)⟫ :=
      (hsym₁ (z - μ₀) (μ₀ - μ₁)).symm.trans (real_inner_comm _ _)
    rw [hz, map_add, inner_add_left, inner_add_right, inner_add_right, hcross]; ring
  have hsub_quad : ⟪z - μ₀, (S₁⁻¹ - S₀⁻¹).toEuclideanLin (z - μ₀)⟫ =
      ⟪z - μ₀, S₁⁻¹.toEuclideanLin (z - μ₀)⟫ - ⟪z - μ₀, S₀⁻¹.toEuclideanLin (z - μ₀)⟫ := by
    have hsubM : (S₁⁻¹ - S₀⁻¹).toEuclideanLin (z - μ₀) =
        S₁⁻¹.toEuclideanLin (z - μ₀) - S₀⁻¹.toEuclideanLin (z - μ₀) := by
      apply WithLp.ofLp_injective 2
      exact Matrix.sub_mulVec S₁⁻¹ S₀⁻¹ (z - μ₀).ofLp
    rw [hsubM, inner_sub_right]
  rw [log_div_multivariateGaussianPDFReal μ₀ μ₁ hS₀ hS₁ z,
    Real.log_div hS₁.det_pos.ne' hS₀.det_pos.ne', hshift, hsub_quad]
  ring

/-- Bridge identifying the expected log-density ratio under `multivariateGaussian μ₀ S₀` with
`(InformationTheory.klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian μ₁ S₁)).toReal`. -/
theorem integral_log_div_multivariateGaussianPDFReal_eq_toReal_klDiv {d : ℕ}
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    ∫ z, Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ z /
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ z)
        ∂multivariateGaussian μ₀ S₀ =
      (InformationTheory.klDiv
        (multivariateGaussian μ₀ S₀) (multivariateGaussian μ₁ S₁)).toReal := by
  have hac := InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
    μ₀ μ₁ hS₀ hS₁
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  refine integral_congr_ae ?_
  filter_upwards [InformationTheory.llr_multivariateGaussian_ae μ₀ μ₁ hS₀ hS₁] with z hz
  rw [hz, log_div_multivariateGaussianPDFReal μ₀ μ₁ hS₀ hS₁ z]

private lemma sub_one_sub_log_le_two_mul_sq {x : ℝ} (hx : 1 / 2 ≤ x) :
    x - 1 - Real.log x ≤ 2 * (x - 1) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hlog : -Real.log x ≤ x⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
  have halg : x - 1 + (x⁻¹ - 1) = (x - 1) ^ 2 / x := by field_simp; ring
  have hdiv : (x - 1) ^ 2 / x ≤ 2 * (x - 1) ^ 2 := by
    rw [div_le_iff₀ hx_pos]; nlinarith [sq_nonneg (x - 1)]
  linarith

private lemma trace_transpose_mul_self_eq_frobenius_sq {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℝ) :
    (Nᵀ * N).trace = ‖N‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]

private lemma trace_inv_mul_diff_sq_le {d : ℕ} [NeZero d]
    {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.IsHermitian) (hS₁ : S₁.PosDef)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hS₁_min : τ₀ ≤ hS₁.isHermitian.minEigenvalue) :
    (S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁)).trace ≤ τ₀⁻¹ ^ 2 * ‖S₀ - S₁‖ ^ 2 := by
  set Δ : Matrix (Fin d) (Fin d) ℝ := S₀ - S₁
  have hΔ_sym : Δᵀ = Δ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hS₀.sub hS₁.isHermitian).eq
  have hC₁_psd : (Δ * S₁⁻¹ * Δ).PosSemidef := by
    nth_rw 1 [← hΔ_sym]; exact posSemidef_transpose_mul_mul_same Δ hS₁.inv.posSemidef
  have hC₂_psd : (Δ * Δ).PosSemidef := by
    nth_rw 1 [← hΔ_sym]; exact Matrix.posSemidef_transpose_mul_self Δ
  have hmax_inv : hS₁.inv.isHermitian.maxEigenvalue ≤ τ₀⁻¹ := by
    rw [hS₁.maxEigenvalue_inv]; exact inv_anti₀ hτ₀ hS₁_min
  have hstep1 := cfLike_trace_mul_le hS₁.inv.isHermitian hC₁_psd
  have hstep2 : (Δ * S₁⁻¹ * Δ).trace ≤
      hS₁.inv.isHermitian.maxEigenvalue * (Δ * Δ).trace := by
    rw [Matrix.trace_mul_cycle Δ S₁⁻¹ Δ, Matrix.trace_mul_comm (Δ * Δ) S₁⁻¹]
    exact cfLike_trace_mul_le hS₁.inv.isHermitian hC₂_psd
  have htr_Δ : (Δ * Δ).trace = ‖Δ‖ ^ 2 := by
    nth_rw 1 [← hΔ_sym]; exact trace_transpose_mul_self_eq_frobenius_sq Δ
  have htr_C₁_nn : 0 ≤ (Δ * S₁⁻¹ * Δ).trace := by
    rw [hC₁_psd.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hC₁_psd.eigenvalues_nonneg i
  calc (S₁⁻¹ * Δ * S₁⁻¹ * Δ).trace
      = (S₁⁻¹ * (Δ * S₁⁻¹ * Δ)).trace := by simp only [Matrix.mul_assoc]
    _ ≤ hS₁.inv.isHermitian.maxEigenvalue * (Δ * S₁⁻¹ * Δ).trace := hstep1
    _ ≤ τ₀⁻¹ * (Δ * S₁⁻¹ * Δ).trace := mul_le_mul_of_nonneg_right hmax_inv htr_C₁_nn
    _ ≤ τ₀⁻¹ * (hS₁.inv.isHermitian.maxEigenvalue * (Δ * Δ).trace) :=
        mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hτ₀.le)
    _ ≤ τ₀⁻¹ * (τ₀⁻¹ * (Δ * Δ).trace) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmax_inv (by rw [htr_Δ]; positivity))
          (inv_nonneg.mpr hτ₀.le)
    _ = τ₀⁻¹ ^ 2 * ‖Δ‖ ^ 2 := by rw [htr_Δ]; ring

/-- Dimension-free upper bound on the Kullback–Leibler divergence between `N_d(μ₀, S₀)` and
`N_d(μ₁, S₁)` in terms of `‖S₀ - S₁‖_F ^ 2 + ‖μ₀ - μ₁‖ ^ 2` when `λ_min(S₁) ≥ τ₀ > 0` and
`λ_min(S₁^{-1/2} S₀ S₁^{-1/2}) ≥ 1 / 2`. -/
theorem klDiv_multivariateGaussian_le_frobenius_add_norm_sq {d : ℕ} [NeZero d]
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hS₁_min : τ₀ ≤ hS₁.isHermitian.minEigenvalue)
    (hcond : 1 / 2 ≤ (Matrix.isHermitian_sqrt_mul_mul_sqrt S₁⁻¹ hS₀.isHermitian).minEigenvalue) :
    (InformationTheory.klDiv
        (multivariateGaussian μ₀ S₀) (multivariateGaussian μ₁ S₁)).toReal ≤
      max (τ₀⁻¹ ^ 2) ((2 * τ₀)⁻¹) * (‖S₀ - S₁‖ ^ 2 + ‖μ₀ - μ₁‖ ^ 2) := by
  set M := CFC.sqrt (S₁⁻¹) * S₀ * CFC.sqrt (S₁⁻¹)
  have hM : M.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S₁⁻¹ hS₀.isHermitian
  have hR_sq := CFC.sqrt_mul_sqrt_self (S₁⁻¹) hS₁.inv.posSemidef.nonneg
  have hM_eig_ge : ∀ j : Fin d, 1 / 2 ≤ hM.eigenvalues j := fun j ↦
    hcond.trans (hM.minEigenvalue_le_eigenvalues j)
  have hM_det : M.det = S₀.det / S₁.det := by
    calc M.det = ((CFC.sqrt (S₁⁻¹)).det * (CFC.sqrt (S₁⁻¹)).det) * S₀.det := by
          rw [Matrix.det_mul, Matrix.det_mul]; ring
      _ = (S₁⁻¹).det * S₀.det := by rw [← Matrix.det_mul, hR_sq]
      _ = S₀.det / S₁.det := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_inv_mul]
  have hlog_det : Real.log (S₁.det / S₀.det) = -∑ j : Fin d, Real.log (hM.eigenvalues j) := by
    have hprod : M.det = ∏ j : Fin d, hM.eigenvalues j := by
      simpa using hM.det_eq_prod_eigenvalues
    rw [← inv_div, Real.log_inv, ← hM_det, hprod,
      Real.log_prod fun j _ ↦ by linarith [hM_eig_ge j]]
  have hM_tr : (S₁⁻¹ * S₀).trace = ∑ j : Fin d, hM.eigenvalues j := by
    rw [Matrix.trace_mul_comm S₁⁻¹ S₀, ← hS₁.inv.posSemidef.trace_sqrt_mul_mul_sqrt S₀]
    simpa using hM.trace_eq_sum_eigenvalues
  have hM_tr_sq : (M * M).trace = ∑ j : Fin d, (hM.eigenvalues j) ^ 2 := by
    simpa [sq] using hM.trace_pow_eq_sum_eigenvalues_pow 2
  have hsum_sq : ∑ j : Fin d, (hM.eigenvalues j - 1) ^ 2 =
      (S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁)).trace := by
    have hexp : ∑ j : Fin d, (hM.eigenvalues j - 1) ^ 2 =
        (∑ j : Fin d, (hM.eigenvalues j) ^ 2) - 2 * (∑ j : Fin d, hM.eigenvalues j) +
          (d : ℝ) := by
      have : ∀ j : Fin d, (hM.eigenvalues j - 1) ^ 2 =
          (hM.eigenvalues j) ^ 2 - 2 * hM.eigenvalues j + 1 := fun _ ↦ by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hinv₁ : S₁⁻¹ * S₁ = 1 :=
      Matrix.nonsing_inv_mul S₁ ((Matrix.isUnit_iff_isUnit_det S₁).mp hS₁.isUnit)
    have hprod_expand : S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁) =
        S₁⁻¹ * (S₀ * S₁⁻¹ * S₀) - S₁⁻¹ * S₀ - S₁⁻¹ * S₀ + 1 := by
      calc S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁)
          = (S₁⁻¹ * (S₀ - S₁)) * (S₁⁻¹ * (S₀ - S₁)) := by simp only [Matrix.mul_assoc]
        _ = (S₁⁻¹ * S₀ - 1) * (S₁⁻¹ * S₀ - 1) := by rw [Matrix.mul_sub, hinv₁]
        _ = S₁⁻¹ * (S₀ * S₁⁻¹ * S₀) - S₁⁻¹ * S₀ - S₁⁻¹ * S₀ + 1 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.mul_assoc]; abel
    rw [hexp, ← hM_tr_sq, hS₁.inv.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self S₀, ← hM_tr,
      hprod_expand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, Matrix.trace_mul_comm S₁⁻¹ (S₀ * S₁⁻¹ * S₀)]
    simp only [Matrix.mul_assoc]; ring
  have hcov_part : 2⁻¹ * (Real.log (S₁.det / S₀.det) - (d : ℝ) + (S₁⁻¹ * S₀).trace) ≤
      τ₀⁻¹ ^ 2 * ‖S₀ - S₁‖ ^ 2 := by
    have hsum_id : Real.log (S₁.det / S₀.det) - (d : ℝ) + (S₁⁻¹ * S₀).trace =
        ∑ j : Fin d, (hM.eigenvalues j - 1 - Real.log (hM.eigenvalues j)) := by
      rw [hlog_det, hM_tr]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; ring
    calc 2⁻¹ * (Real.log (S₁.det / S₀.det) - (d : ℝ) + (S₁⁻¹ * S₀).trace)
        = 2⁻¹ * ∑ j : Fin d, (hM.eigenvalues j - 1 - Real.log (hM.eigenvalues j)) := by
            rw [hsum_id]
      _ ≤ 2⁻¹ * ∑ j : Fin d, 2 * (hM.eigenvalues j - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ sub_one_sub_log_le_two_mul_sq (hM_eig_ge j))
            (by positivity)
      _ = (S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁)).trace := by rw [← Finset.mul_sum, ← hsum_sq]; ring
      _ ≤ τ₀⁻¹ ^ 2 * ‖S₀ - S₁‖ ^ 2 := trace_inv_mul_diff_sq_le hS₀.isHermitian hS₁ hτ₀ hS₁_min
  have hmean_part : 2⁻¹ * ⟪μ₁ - μ₀, S₁⁻¹.toEuclideanLin (μ₁ - μ₀)⟫ ≤
      (2 * τ₀)⁻¹ * ‖μ₀ - μ₁‖ ^ 2 := by
    have hq := (hS₁.inv_quadratic_bounds (μ₁ - μ₀)).2
    simp only [RCLike.re_to_real, norm_sub_rev μ₁ μ₀] at hq
    have hinv_le : hS₁.isHermitian.minEigenvalue⁻¹ ≤ τ₀⁻¹ := inv_anti₀ hτ₀ hS₁_min
    calc 2⁻¹ * ⟪μ₁ - μ₀, S₁⁻¹.toEuclideanLin (μ₁ - μ₀)⟫
        ≤ 2⁻¹ * (τ₀⁻¹ * ‖μ₀ - μ₁‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)))
            (by positivity)
      _ = (2 * τ₀)⁻¹ * ‖μ₀ - μ₁‖ ^ 2 := by ring
  rw [InformationTheory.toReal_klDiv_multivariateGaussian μ₀ μ₁ hS₀ hS₁, Fintype.card_fin]
  calc 2⁻¹ * (Real.log (S₁.det / S₀.det) - (d : ℝ) + (S₁⁻¹ * S₀).trace +
          ⟪μ₁ - μ₀, S₁⁻¹.toEuclideanLin (μ₁ - μ₀)⟫)
      ≤ τ₀⁻¹ ^ 2 * ‖S₀ - S₁‖ ^ 2 + (2 * τ₀)⁻¹ * ‖μ₀ - μ₁‖ ^ 2 := by linarith
    _ ≤ max (τ₀⁻¹ ^ 2) ((2 * τ₀)⁻¹) * (‖S₀ - S₁‖ ^ 2 + ‖μ₀ - μ₁‖ ^ 2) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private lemma variance_add_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U W : Ω → ℝ} (hU : MemLp U 2 P) (hW : MemLp W 2 P) :
    variance (fun ω ↦ U ω + W ω) P ≤ 2 * variance U P + 2 * variance W P := by
  have hUW : MemLp (fun ω ↦ U ω + W ω) 2 P := hU.add hW
  rw [variance_eq_integral hUW.aemeasurable, variance_eq_integral hU.aemeasurable,
    variance_eq_integral hW.aemeasurable,
    integral_add (hU.integrable one_le_two) (hW.integrable one_le_two)]
  set mU := ∫ ω, U ω ∂P
  set mW := ∫ ω, W ω ∂P
  have hU_sq : Integrable (fun ω ↦ (U ω - mU) ^ 2) P := (hU.sub (memLp_const mU)).integrable_sq
  have hW_sq : Integrable (fun ω ↦ (W ω - mW) ^ 2) P := (hW.sub (memLp_const mW)).integrable_sq
  have hUW_sq : Integrable (fun ω ↦ (U ω + W ω - (mU + mW)) ^ 2) P :=
    (hUW.sub (memLp_const (mU + mW))).integrable_sq
  calc ∫ ω, (U ω + W ω - (mU + mW)) ^ 2 ∂P
      ≤ ∫ ω, (2 * (U ω - mU) ^ 2 + 2 * (W ω - mW) ^ 2) ∂P :=
        integral_mono hUW_sq ((hU_sq.const_mul 2).add (hW_sq.const_mul 2)) fun ω ↦ by
          nlinarith [sq_nonneg ((U ω - mU) - (W ω - mW))]
    _ = 2 * ∫ ω, (U ω - mU) ^ 2 ∂P + 2 * ∫ ω, (W ω - mW) ^ 2 ∂P := by
        rw [integral_add (hU_sq.const_mul 2) (hW_sq.const_mul 2),
          integral_const_mul, integral_const_mul]

private lemma memLp_two_sq_gaussianReal_zero_one :
    MemLp (fun u : ℝ ↦ u ^ 2) 2 (gaussianReal 0 1) := by
  refine (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr ?_
  have hint := (memLp_id_gaussianReal 4 (μ := 0) (v := 1)).integrable_norm_rpow (by norm_num)
    (by norm_num)
  refine hint.congr (ae_of_all _ fun u ↦ ?_)
  change ‖id u‖ ^ ((4 : ENNReal)).toReal = (u ^ 2) ^ 2
  have h4 : ((4 : ENNReal)).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast, id_eq, Real.norm_eq_abs]
  calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
    _ = (u ^ 2) ^ 2 := by rw [sq_abs]

private lemma variance_sq_gaussianReal_zero_one :
    variance (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) = 2 := by
  have hvar := variance_eq_sub memLp_two_sq_gaussianReal_zero_one
  simp only [Pi.pow_apply] at hvar
  have hmean : ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hfourth : ∫ u : ℝ, (u ^ 2) ^ 2 ∂gaussianReal 0 1 = 3 := by
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
    exact (integral_congr_ae (ae_of_all _ fun u ↦ by ring)).trans h4
  rw [hfourth, hmean] at hvar; norm_num at hvar ⊢; exact hvar

private lemma memLp_inner_stdGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, A.toEuclideanLin ξ⟫) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let ψ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ ∑ j : Fin d, c j • hA.eigenvectorBasis j
  rw [stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis,
    memLp_map_measure_iff (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))]
  have hmem_j : ∀ j : Fin d, MemLp (fun c : Fin d → ℝ ↦ hA.eigenvalues j * (c j) ^ 2) 2 ν :=
    fun j ↦ (memLp_two_sq_gaussianReal_zero_one.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) j)).const_mul
      (hA.eigenvalues j)
  have hsum_mem :
      MemLp (∑ j : Fin d, fun c : Fin d → ℝ ↦ hA.eigenvalues j * (c j) ^ 2) 2 ν := by
    have hind : ∀ s : Finset (Fin d),
        MemLp (∑ j ∈ s, fun c : Fin d → ℝ ↦ hA.eigenvalues j * (c j) ^ 2) 2 ν := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hmem_j j).add ih
    exact hind Finset.univ
  refine hsum_mem.congr_norm (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with c
  simp only [Function.comp_apply, Finset.sum_apply]; congr 1; symm
  simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
    hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis c

private lemma variance_inner_stdGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    variance (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, A.toEuclideanLin ξ⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) = 2 * (A * A).trace := by
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let ψ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ ∑ j : Fin d, c j • hA.eigenvectorBasis j
  rw [stdGaussian_eq_map_pi_orthonormalBasis hA.eigenvectorBasis,
    variance_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop))]
  have hcomp : ((fun ξ : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, A.toEuclideanLin ξ⟫) ∘ ψ) =
      ∑ j : Fin d, fun c : Fin d → ℝ ↦ hA.eigenvalues j * (c j) ^ 2 := by
    ext c; simp only [Function.comp_apply, ψ, Finset.sum_apply]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  have hindep_sq :
      iIndepFun (fun (j : Fin d) (c : Fin d → ℝ) ↦ hA.eigenvalues j * (c j) ^ 2) ν :=
    (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).comp
      (fun j (u : ℝ) ↦ hA.eigenvalues j * u ^ 2) (fun _ ↦ by fun_prop)
  have hmem_j : ∀ j : Fin d, MemLp (fun c : Fin d → ℝ ↦ hA.eigenvalues j * (c j) ^ 2) 2 ν :=
    fun j ↦ (memLp_two_sq_gaussianReal_zero_one.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) j)).const_mul
      (hA.eigenvalues j)
  rw [hcomp, IndepFun.variance_sum (s := Finset.univ) (fun j _ ↦ hmem_j j)
    (fun i _ j _ hij ↦ hindep_sq.indepFun hij)]
  have hterm : ∀ j : Fin d,
      variance (fun c : Fin d → ℝ ↦ hA.eigenvalues j * (c j) ^ 2) ν =
        2 * (hA.eigenvalues j) ^ 2 := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) j
    let g : ℝ → ℝ := fun u ↦ hA.eigenvalues j * u ^ 2
    have hmap_var : variance (g ∘ Function.eval j) ν = variance g (gaussianReal 0 1) := by
      rw [← variance_map (Measurable.aemeasurable (by fun_prop)) hmp.measurable.aemeasurable,
        hmp.map_eq]
    change variance (g ∘ Function.eval j) ν = 2 * (hA.eigenvalues j) ^ 2
    rw [hmap_var]; dsimp only [g]
    rw [variance_const_mul, variance_sq_gaussianReal_zero_one]; ring
  have htr : (A * A).trace = ∑ j : Fin d, (hA.eigenvalues j) ^ 2 := by
    simpa [sq] using hA.trace_pow_eq_sum_eigenvalues_pow 2
  simp_rw [hterm, ← Finset.mul_sum, htr]

/-- Dimension-free upper bound on the log-likelihood-ratio variance between `N_d(μ₀, S₀)` and
`N_d(μ₁, S₁)` under `N_d(μ₀, S₀)` in terms of `‖S₀ - S₁‖_F ^ 2 + ‖μ₀ - μ₁‖ ^ 2`. -/
theorem variance_llr_multivariateGaussian_le_frobenius_add_norm_sq {d : ℕ} [NeZero d]
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (hS₀_max : hS₀.isHermitian.maxEigenvalue ≤ τ₁)
    (hS₁_min : τ₀ ≤ hS₁.isHermitian.minEigenvalue) :
    variance (fun z : EuclideanSpace ℝ (Fin d) ↦
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ z /
          TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ z))
        (multivariateGaussian μ₀ S₀) ≤
      max (τ₀⁻¹ ^ 2) (2 * τ₁ * τ₀⁻¹ ^ 2) * (‖S₀ - S₁‖ ^ 2 + ‖μ₀ - μ₁‖ ^ 2) := by
  let R₀ := CFC.sqrt S₀
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ξ ↦ μ₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) R₀ ξ
  let A : Matrix (Fin d) (Fin d) ℝ := R₀ * (S₁⁻¹ - S₀⁻¹) * R₀
  have hA : A.IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ (hS₁.inv.isHermitian.sub hS₀.inv.isHermitian)
  let L_dual : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (innerSL ℝ (S₁⁻¹.toEuclideanLin (μ₀ - μ₁))).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) R₀)
  let c₀ : ℝ := 2⁻¹ * (Real.log S₁.det - Real.log S₀.det +
    ⟪μ₀ - μ₁, S₁⁻¹.toEuclideanLin (μ₀ - μ₁)⟫)
  have hllr_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ z /
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ z)) :=
    Real.measurable_log.comp
      ((TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₀ S₀).div
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₁ S₁))
  have hmv : multivariateGaussian μ₀ S₀ = (stdGaussian (EuclideanSpace ℝ (Fin d))).map φ := rfl
  rw [hmv, variance_map hllr_meas.aemeasurable (Measurable.aemeasurable (by fun_prop))]
  have hcomp_eq : ((fun z : EuclideanSpace ℝ (Fin d) ↦
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ z /
          TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ z)) ∘ φ) =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦
        2⁻¹ * (⟪ξ, A.toEuclideanLin ξ⟫ + 2 * L_dual ξ) + c₀ := by
    ext ξ; simp only [Function.comp_apply, c₀]
    have h2 := two_mul_log_div_multivariateGaussianPDFReal μ₀ μ₁ hS₀ hS₁ (φ ξ)
    have hφ_sub : φ ξ - μ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) R₀ ξ := add_sub_cancel_left _ _
    have hquad : ⟪φ ξ - μ₀, (S₁⁻¹ - S₀⁻¹).toEuclideanLin (φ ξ - μ₀)⟫ =
        ⟪ξ, A.toEuclideanLin ξ⟫ := by
      rw [hφ_sub]; exact Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S₀ (S₁⁻¹ - S₀⁻¹) ξ
    have hlin : ⟪μ₀ - μ₁, S₁⁻¹.toEuclideanLin (φ ξ - μ₀)⟫ = L_dual ξ := by
      rw [hφ_sub]
      have hsym₁ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₁.inv.isHermitian
      simpa only [L_dual, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
        (hsym₁ (μ₀ - μ₁) _).symm
    linarith [h2, hquad, hlin]
  have hmem_quad := memLp_inner_stdGaussian hA
  have hmem_lin : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * L_dual ξ) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) L_dual 2
      (by simp)).const_mul 2
  rw [hcomp_eq, variance_add_const (Measurable.aestronglyMeasurable (by fun_prop)),
    variance_const_mul]
  have hsplit := variance_add_le_two_mul_add hmem_quad hmem_lin
  have hvar_quad : variance (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, A.toEuclideanLin ξ⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ 2 * τ₀⁻¹ ^ 2 * ‖S₀ - S₁‖ ^ 2 := by
    have hvar_tr : variance (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, A.toEuclideanLin ξ⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) =
        2 * ((S₁⁻¹ - S₀⁻¹) * S₀ * (S₁⁻¹ - S₀⁻¹) * S₀).trace := by
      rw [variance_inner_stdGaussian hA]
      exact congrArg (2 * ·)
        (hS₀.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self (S₁⁻¹ - S₀⁻¹))
    have hinv₀ : S₀⁻¹ * S₀ = 1 :=
      Matrix.nonsing_inv_mul S₀ ((Matrix.isUnit_iff_isUnit_det S₀).mp hS₀.isUnit)
    have hinv₁ : S₁⁻¹ * S₁ = 1 :=
      Matrix.nonsing_inv_mul S₁ ((Matrix.isUnit_iff_isUnit_det S₁).mp hS₁.isUnit)
    have hsimp_prod : (S₁⁻¹ - S₀⁻¹) * S₀ = S₁⁻¹ * (S₀ - S₁) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, hinv₀, hinv₁]
    have hprod_eq : (S₁⁻¹ - S₀⁻¹) * S₀ * (S₁⁻¹ - S₀⁻¹) * S₀ =
        S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁) := by
      calc (S₁⁻¹ - S₀⁻¹) * S₀ * (S₁⁻¹ - S₀⁻¹) * S₀
          = ((S₁⁻¹ - S₀⁻¹) * S₀) * ((S₁⁻¹ - S₀⁻¹) * S₀) := by simp only [Matrix.mul_assoc]
        _ = (S₁⁻¹ * (S₀ - S₁)) * (S₁⁻¹ * (S₀ - S₁)) := by rw [hsimp_prod]
        _ = S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁) := by simp only [Matrix.mul_assoc]
    have htr_eq : ((S₁⁻¹ - S₀⁻¹) * S₀ * (S₁⁻¹ - S₀⁻¹) * S₀).trace =
        (S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁)).trace := congrArg Matrix.trace hprod_eq
    have hle := mul_le_mul_of_nonneg_left
      (trace_inv_mul_diff_sq_le hS₀.isHermitian hS₁ hτ₀ hS₁_min) zero_le_two
    rw [hvar_tr, htr_eq]
    calc 2 * (S₁⁻¹ * (S₀ - S₁) * S₁⁻¹ * (S₀ - S₁)).trace
        ≤ 2 * (τ₀⁻¹ ^ 2 * ‖S₀ - S₁‖ ^ 2) := hle
      _ = 2 * τ₀⁻¹ ^ 2 * ‖S₀ - S₁‖ ^ 2 := by ring
  have hvar_lin : variance (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * L_dual ξ)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ 4 * τ₁ * τ₀⁻¹ ^ 2 * ‖μ₀ - μ₁‖ ^ 2 := by
    rw [variance_const_mul, variance_dual_stdGaussian L_dual]
    set w : EuclideanSpace ℝ (Fin d) := S₁⁻¹.toEuclideanLin (μ₀ - μ₁)
    have hR₀_tr : R₀ᵀ = R₀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₀)).isHermitian.eq
    have hL_norm : ‖L_dual‖ = ‖R₀.toEuclideanLin w‖ := by
      have heq : L_dual = innerSL ℝ (R₀.toEuclideanLin w) := by
        ext ξ; change ⟪w, R₀.toEuclideanLin ξ⟫ = ⟪R₀.toEuclideanLin w, ξ⟫
        exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₀)).isHermitian) w ξ).symm
      rw [heq, innerSL_apply_norm]
    have hRw_sq : ‖R₀.toEuclideanLin w‖ ^ 2 ≤ τ₁ * ‖w‖ ^ 2 := by
      have hRR : R₀ᵀ * R₀ = S₀ := by
        rw [hR₀_tr]; exact CFC.sqrt_mul_sqrt_self S₀ hS₀.posSemidef.nonneg
      rw [norm_toEuclideanLin_sq_eq_inner_gram R₀ w, hRR]
      have hup := hS₀.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq w
      simp only [RCLike.re_to_real] at hup
      exact hup.trans (mul_le_mul_of_nonneg_right hS₀_max (sq_nonneg _))
    have hw_norm : ‖w‖ ≤ τ₀⁻¹ * ‖μ₀ - μ₁‖ :=
      (hS₁.norm_toEuclideanLin_inv_le (μ₀ - μ₁)).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hτ₀ hS₁_min) (norm_nonneg _))
    have hτ₁_nn : 0 ≤ τ₁ :=
      (hS₀.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hS₀.posSemidef).trans
        (hS₀.isHermitian.minEigenvalue_le_maxEigenvalue.trans hS₀_max)
    have hw_sq : ‖w‖ ^ 2 ≤ τ₀⁻¹ ^ 2 * ‖μ₀ - μ₁‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
    rw [hL_norm]
    calc (2 : ℝ) ^ 2 * ‖R₀.toEuclideanLin w‖ ^ 2
        ≤ 4 * (τ₁ * ‖w‖ ^ 2) := by nlinarith
      _ ≤ 4 * (τ₁ * (τ₀⁻¹ ^ 2 * ‖μ₀ - μ₁‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_sq hτ₁_nn) (by positivity)
      _ = 4 * τ₁ * τ₀⁻¹ ^ 2 * ‖μ₀ - μ₁‖ ^ 2 := by ring
  calc (2⁻¹ : ℝ) ^ 2 * variance (fun ξ ↦ ⟪ξ, A.toEuclideanLin ξ⟫ + 2 * L_dual ξ)
          (stdGaussian (EuclideanSpace ℝ (Fin d)))
      ≤ τ₀⁻¹ ^ 2 * ‖S₀ - S₁‖ ^ 2 + (2 * τ₁ * τ₀⁻¹ ^ 2) * ‖μ₀ - μ₁‖ ^ 2 := by nlinarith
    _ ≤ max (τ₀⁻¹ ^ 2) (2 * τ₁ * τ₀⁻¹ ^ 2) * (‖S₀ - S₁‖ ^ 2 + ‖μ₀ - μ₁‖ ^ 2) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Combined multivariate Gaussian KL-divergence and log-likelihood-ratio variance bound with
constants depending only on `(τ₀, τ₁)`. -/
theorem klDiv_and_variance_llr_multivariateGaussian_le {d : ℕ} [NeZero d]
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀)
    (heig : (τ₀ ≤ hS₀.isHermitian.minEigenvalue ∧ hS₀.isHermitian.maxEigenvalue ≤ τ₁) ∧
      (τ₀ ≤ hS₁.isHermitian.minEigenvalue ∧ hS₁.isHermitian.maxEigenvalue ≤ τ₁))
    (hcond : 1 / 2 ≤ (Matrix.isHermitian_sqrt_mul_mul_sqrt S₁⁻¹ hS₀.isHermitian).minEigenvalue) :
    let C := max (max (τ₀⁻¹ ^ 2) ((2 * τ₀)⁻¹)) (2 * τ₁ * τ₀⁻¹ ^ 2)
    (∫ z, Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ z /
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ z)
        ∂multivariateGaussian μ₀ S₀ ≤ C * (‖S₀ - S₁‖ ^ 2 + ‖μ₀ - μ₁‖ ^ 2)) ∧
      (variance (fun z : EuclideanSpace ℝ (Fin d) ↦
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ₀ S₀ z /
            TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ z))
          (multivariateGaussian μ₀ S₀) ≤ C * (‖S₀ - S₁‖ ^ 2 + ‖μ₀ - μ₁‖ ^ 2)) := by
  dsimp only
  have hsum_nn : 0 ≤ ‖S₀ - S₁‖ ^ 2 + ‖μ₀ - μ₁‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [integral_log_div_multivariateGaussianPDFReal_eq_toReal_klDiv μ₀ μ₁ hS₀ hS₁]
    exact (klDiv_multivariateGaussian_le_frobenius_add_norm_sq μ₀ μ₁ hS₀ hS₁ hτ₀ heig.2.1
      hcond).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nn)
  · exact (variance_llr_multivariateGaussian_le_frobenius_add_norm_sq μ₀ μ₁ hS₀ hS₁ hτ₀ heig.1.2
      heig.2.1).trans (mul_le_mul_of_nonneg_right
        (max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)) hsum_nn)

private lemma half_le_minEigenvalue_sqrt_inv_mul_of_quad {d : ℕ} [NeZero d]
    {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (hquad : ∀ y : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ⟪y, S₁.toEuclideanLin y⟫ ≤ ⟪y, S₀.toEuclideanLin y⟫) :
    1 / 2 ≤ (Matrix.isHermitian_sqrt_mul_mul_sqrt S₁⁻¹ hS₀.isHermitian).minEigenvalue := by
  set R := CFC.sqrt (S₁⁻¹)
  set S := CFC.sqrt S₁
  have hM := Matrix.isHermitian_sqrt_mul_mul_sqrt S₁⁻¹ hS₀.isHermitian
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_minEigenvalue hM
  have hR_eq : R = S⁻¹ := (hS₁.posSemidef.inv_sqrt).symm
  have hS_unit : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hpos := hS₁.det_pos
    rw [← CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hSR : S * R = 1 := by rw [hR_eq]; exact Matrix.mul_nonsing_inv S hS_unit
  set y : EuclideanSpace ℝ (Fin d) := R.toEuclideanLin u
  have hSy : S.toEuclideanLin y = u := by
    apply WithLp.ofLp_injective 2
    change S *ᵥ (R *ᵥ u.ofLp) = u.ofLp
    rw [Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec]
  have hS_tr : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₁)).isHermitian.eq
  have hy_norm : ⟪y, S₁.toEuclideanLin y⟫ = 1 := by
    have hSS : Sᵀ * S = S₁ := by
      rw [hS_tr]; exact CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
    rw [← hSS, ← norm_toEuclideanLin_sq_eq_inner_gram S y, hSy, hu_norm, one_pow]
  have hR_tr : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (S₁⁻¹))).isHermitian.eq
  have hy_S₀ : ⟪y, S₀.toEuclideanLin y⟫ = hM.minEigenvalue := by
    have hcongr := inner_transpose_mul_mul_toEuclideanLin R S₀ u
    rw [hR_tr] at hcongr; exact hcongr.symm.trans hu_eq
  linarith [hquad y, hy_norm, hy_S₀]

private lemma whittleDiag_posDef {n : ℕ} {g : SpecFun} {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hg : ∀ ω : SpecDom, τ₀ ≤ g ω) : (whittleDiag n g).PosDef := by
  rw [whittleDiag_def, Matrix.posDef_diagonal_iff]
  exact fun k ↦ mul_pos (by positivity) (hτ₀.trans_le (hg (whittleFreq n k)))

private lemma whittleDiag_eigenvalue_bounds {n : ℕ} [NeZero n] {g : SpecFun} {τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hg : ∀ ω : SpecDom, τ₀ ≤ g ω ∧ g ω ≤ τ₁)
    (hpd : (whittleDiag n g).PosDef := whittleDiag_posDef hτ₀ (fun ω ↦ (hg ω).1)) :
    2 * Real.pi * τ₀ ≤ hpd.isHermitian.minEigenvalue ∧
      hpd.isHermitian.maxEigenvalue ≤ 2 * Real.pi * τ₁ := by
  have hH_diag := Matrix.isHermitian_diagonal (fun k : Fin n ↦ 2 * Real.pi * g (whittleFreq n k))
  refine ⟨?_, ?_⟩
  · rw [hpd.isHermitian.minEigenvalue_congr (whittleDiag_def n g) hH_diag,
      Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact Matrix.le_eigenvalues₀_last_diagonal fun k ↦
      mul_le_mul_of_nonneg_left (hg _).1 (by positivity)
  · obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_maxEigenvalue hpd.isHermitian
    have hq : ⟪u, (whittleDiag n g).toEuclideanLin u⟫ =
        ∑ k : Fin n, ‖u k‖ ^ 2 * (2 * Real.pi * g (whittleFreq n k)) := by
      rw [whittleDiag_def, real_inner_comm]
      exact Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) _ u
    have hunorm : ∑ k : Fin n, ‖u k‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu_norm, one_pow]
    calc hpd.isHermitian.maxEigenvalue
        = ∑ k : Fin n, ‖u k‖ ^ 2 * (2 * Real.pi * g (whittleFreq n k)) := by rw [← hu_eq, hq]
      _ ≤ ∑ k : Fin n, ‖u k‖ ^ 2 * (2 * Real.pi * τ₁) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hg _).2 (by positivity)) (sq_nonneg _)
      _ = 2 * Real.pi * τ₁ := by rw [← Finset.sum_mul, hunorm, one_mul]

/-- Specialized Whittle KL-divergence and variance upper bound: when `f₀` and `f` take values in
`[τ₀, τ₁]` (`0 < τ₀`) and `‖f - f₀‖ ≤ τ₀`, both `whittleKLDensity X (θ₀, f₀) (θ, f)` and
`whittleKLVar X (θ₀, f₀) (θ, f)` are bounded by
`CW * (‖f - f₀‖ ^ 2 + (n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2)` for every
`n : ℕ`. -/
theorem whittleKLDensity_and_whittleKLVar_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin r)) {f₀ f : SpecFun} {τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hf₀ : ∀ ω : SpecDom, τ₀ ≤ f₀ ω ∧ f₀ ω ≤ τ₁)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁) (hclose : ‖f - f₀‖ ≤ τ₀) :
    let τ₀' := 2 * Real.pi * τ₀
    let τ₁' := 2 * Real.pi * τ₁
    let C₀ := max (max (τ₀'⁻¹ ^ 2) ((2 * τ₀')⁻¹)) (2 * τ₁' * τ₀'⁻¹ ^ 2)
    let CW := C₀ * max ((2 * Real.pi) ^ 2) 1
    0 < CW ∧
      whittleKLDensity X (θ₀, f₀) (θ, f) ≤
        CW * (‖f - f₀‖ ^ 2 +
          (n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2) ∧
      whittleKLVar X (θ₀, f₀) (θ, f) ≤
        CW * (‖f - f₀‖ ^ 2 +
          (n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2) := by
  dsimp only
  set τ₀' := 2 * Real.pi * τ₀
  set τ₁' := 2 * Real.pi * τ₁
  set C₀ := max (max (τ₀'⁻¹ ^ 2) ((2 * τ₀')⁻¹)) (2 * τ₁' * τ₀'⁻¹ ^ 2)
  set CW := C₀ * max ((2 * Real.pi) ^ 2) 1
  have hτ₀' : 0 < τ₀' := by positivity
  have hC₀_pos : 0 < C₀ :=
    (pow_pos (inv_pos.mpr hτ₀') 2).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨mul_pos hC₀_pos (lt_max_of_lt_right zero_lt_one), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [whittleKLDensity_def, whittleKLVar_def]
    simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact ⟨by positivity, by positivity⟩
  · have : NeZero n := ⟨hn_pos.ne'⟩
    have hS₀_pd := whittleDiag_posDef (n := n) hτ₀ (fun ω ↦ (hf₀ ω).1)
    have hS₁_pd := whittleDiag_posDef (n := n) hτ₀ (fun ω ↦ (hf ω).1)
    have hcond : 1 / 2 ≤
        (Matrix.isHermitian_sqrt_mul_mul_sqrt (whittleDiag n f)⁻¹
          hS₀_pd.isHermitian).minEigenvalue := by
      refine half_le_minEigenvalue_sqrt_inv_mul_of_quad hS₀_pd hS₁_pd fun y ↦ ?_
      have hq₀ : ⟪y, (whittleDiag n f₀).toEuclideanLin y⟫ =
          ∑ k : Fin n, ‖y k‖ ^ 2 * (2 * Real.pi * f₀ (whittleFreq n k)) := by
        rw [whittleDiag_def, real_inner_comm]
        exact Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) _ y
      have hq₁ : ⟪y, (whittleDiag n f).toEuclideanLin y⟫ =
          ∑ k : Fin n, ‖y k‖ ^ 2 * (2 * Real.pi * f (whittleFreq n k)) := by
        rw [whittleDiag_def, real_inner_comm]
        exact Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) _ y
      rw [hq₀, hq₁, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hdiff : |f (whittleFreq n k) - f₀ (whittleFreq n k)| ≤ τ₀ := by
        simpa only [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs] using
          (ContinuousMap.norm_coe_le_norm (f - f₀) (whittleFreq n k)).trans hclose
      have hf_le : f (whittleFreq n k) ≤ 2 * f₀ (whittleFreq n k) := by
        linarith [(abs_le.mp hdiff).2, (hf₀ (whittleFreq n k)).1]
      calc (1 / 2 : ℝ) * (‖y k‖ ^ 2 * (2 * Real.pi * f (whittleFreq n k)))
          = ‖y k‖ ^ 2 * (Real.pi * f (whittleFreq n k)) := by ring
        _ ≤ ‖y k‖ ^ 2 * (2 * Real.pi * f₀ (whittleFreq n k)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_pos]) (sq_nonneg _)
    set μ₀ := (freqDesign X).toEuclideanLin θ₀
    set μ₁ := (freqDesign X).toEuclideanLin θ
    have hKV := klDiv_and_variance_llr_multivariateGaussian_le μ₀ μ₁ hS₀_pd hS₁_pd hτ₀'
      ⟨whittleDiag_eigenvalue_bounds hτ₀ hf₀ hS₀_pd, whittleDiag_eigenvalue_bounds hτ₀ hf hS₁_pd⟩
      hcond
    have hfrob : ‖whittleDiag n f₀ - whittleDiag n f‖ ^ 2 ≤
        (n : ℝ) * (2 * Real.pi) ^ 2 * ‖f - f₀‖ ^ 2 := by
      have hdiag_sub : whittleDiag n f₀ - whittleDiag n f =
          Matrix.diagonal (fun k : Fin n ↦
            2 * Real.pi * (f₀ (whittleFreq n k) - f (whittleFreq n k))) := by
        ext i j; simp only [Matrix.sub_apply, whittleDiag_apply]
        split_ifs with hij
        · subst hij; simp; ring
        · simp [hij]
      rw [hdiag_sub, Matrix.frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin n, ‖2 * Real.pi * (f₀ (whittleFreq n k) - f (whittleFreq n k))‖ ^ 2
          ≤ ∑ _k : Fin n, ((2 * Real.pi) ^ 2 * ‖f - f₀‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hk : |f₀ (whittleFreq n k) - f (whittleFreq n k)| ≤ ‖f - f₀‖ := by
                rw [abs_sub_comm]
                exact ContinuousMap.norm_coe_le_norm (f - f₀) (whittleFreq n k)
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), mul_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) hk 2) (by positivity)
        _ = (n : ℝ) * (2 * Real.pi) ^ 2 * ‖f - f₀‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hmean_eq : ‖μ₀ - μ₁‖ = ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ := by
      rw [norm_sub_rev μ₀ μ₁, ← map_sub]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hterm2_le : (n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2 ≤
        max ((2 * Real.pi) ^ 2) 1 *
          ((n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2) := by
      have hnn : 0 ≤ (n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2 := by positivity
      have h1 : (1 : ℝ) ≤ max ((2 * Real.pi) ^ 2) 1 := le_max_right _ _
      nlinarith
    have hrhs_le : (n : ℝ)⁻¹ *
          (C₀ * (‖whittleDiag n f₀ - whittleDiag n f‖ ^ 2 + ‖μ₀ - μ₁‖ ^ 2)) ≤
        CW * (‖f - f₀‖ ^ 2 + (n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2) := by
      rw [hmean_eq]
      calc (n : ℝ)⁻¹ * (C₀ * (‖whittleDiag n f₀ - whittleDiag n f‖ ^ 2 +
              ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2))
          ≤ (n : ℝ)⁻¹ * (C₀ * ((n : ℝ) * (2 * Real.pi) ^ 2 * ‖f - f₀‖ ^ 2 +
              ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hfrob le_rfl) hC₀_pos.le) (by positivity)
        _ = C₀ * ((2 * Real.pi) ^ 2 * ‖f - f₀‖ ^ 2 +
              (n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2) := by field_simp
        _ ≤ C₀ * (max ((2 * Real.pi) ^ 2) 1 * ‖f - f₀‖ ^ 2 +
              max ((2 * Real.pi) ^ 2) 1 *
                ((n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hterm2_le)
              hC₀_pos.le
        _ = CW * (‖f - f₀‖ ^ 2 +
              (n : ℝ)⁻¹ * ‖(freqDesign X).toEuclideanLin (θ - θ₀)‖ ^ 2) := by
            ring
    rw [whittleKLDensity_def, whittleKLVar_def, whittleFreqLaw_def]
    exact ⟨(mul_le_mul_of_nonneg_left hKV.1 (by positivity)).trans hrhs_le,
      (mul_le_mul_of_nonneg_left hKV.2 (by positivity)).trans hrhs_le⟩

end MultivariateGaussianKLAndVar

end Papers.arxiv_2409_16207
