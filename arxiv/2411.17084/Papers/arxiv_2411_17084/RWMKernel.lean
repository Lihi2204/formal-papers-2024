module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2411_17084.Potential
public import Papers.arxiv_2411_17084.Preliminaries
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.InverseSegment
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Adaptive Random-Walk Metropolis: Covariance Parameter Space and Markov Kernel

This module formalizes the covariance parameter space `Y`, sample covariance recursion, and
random-walk Metropolis (RWM) Markov kernel family `P_γ` in Section 6 of Austin Brown and
Jeffrey S. Rosenthal, *Upper and lower bounds on the subgeometric convergence of adaptive Markov
chain Monte Carlo* (`arXiv:2411.17084`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.covParamSet`, `Papers.arxiv_2411_17084.CovParam`: compact convex
  spectral-box space `{γ : γᵀ = γ, λ_min I ≤ γ ≤ λ_max I}` with Frobenius metric, eigenvalue,
  determinant, square-root, and inverse-trace bounds.
* `Papers.arxiv_2411_17084.sampleMean`, `Papers.arxiv_2411_17084.sampleCov`,
  `Papers.arxiv_2411_17084.sampleCov_succ_eq`: Welford algebraic recursion identity for the
  scaled sample covariance matrix.
* `Papers.arxiv_2411_17084.rwmAcceptProb`, `Papers.arxiv_2411_17084.rwmKernel`,
  `Papers.arxiv_2411_17084.integral_rwmKernel_eq_add_stdGaussian`,
  `Papers.arxiv_2411_17084.invariant_rwmKernel_rwmTargetMeasure`: Gaussian RWM Markov kernel
  `P_γ(x, ·)`, Bochner expectation formula, and detailed-balance invariance under
  `rwmTargetMeasure U`.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 6 (lines 1106–1176
  and 1348–1377).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2411_17084

/-! ### 1. Covariance Parameter Space -/

section CovarianceParams

/-- Spectral-box covariance parameter set
`{γ ∈ ℝ^{d × d} : γᵀ = γ, lamMin I ≤ γ ≤ lamMax I}`. -/
@[expose] def covParamSet (d : ℕ) (lamMin lamMax : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {γ : Matrix (Fin d) (Fin d) ℝ | γ.IsSymm ∧ lamMin • 1 ≤ γ ∧ γ ≤ lamMax • 1}

/-- Definitional characterization of membership in `covParamSet`. -/
theorem mem_covParamSet_iff {d : ℕ} {lamMin lamMax : ℝ} {γ : Matrix (Fin d) (Fin d) ℝ} :
    γ ∈ covParamSet d lamMin lamMax ↔ γ.IsSymm ∧ lamMin • 1 ≤ γ ∧ γ ≤ lamMax • 1 := Iff.rfl

/-- `covParamSet d lamMin lamMax` is convex. -/
theorem convex_covParamSet (d : ℕ) (lamMin lamMax : ℝ) :
    Convex ℝ (covParamSet d lamMin lamMax) := by
  rintro γ₁ ⟨h₁_sym, h₁_lo, h₁_hi⟩ γ₂ ⟨h₂_sym, h₂_lo, h₂_hi⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      h₁_sym.eq, h₂_sym.eq]
  · rw [Matrix.le_iff] at h₁_lo h₂_lo ⊢
    have hsub : a • γ₁ + b • γ₂ - lamMin • (1 : Matrix (Fin d) (Fin d) ℝ) =
        a • (γ₁ - lamMin • 1) + b • (γ₂ - lamMin • 1) := by
      calc
        a • γ₁ + b • γ₂ - lamMin • (1 : Matrix (Fin d) (Fin d) ℝ)
          = a • γ₁ + b • γ₂ - (1 : ℝ) • (lamMin • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
              rw [one_smul]
        _ = a • γ₁ + b • γ₂ - (a + b) • (lamMin • 1) := by rw [hab]
        _ = a • (γ₁ - lamMin • 1) + b • (γ₂ - lamMin • 1) := by
              rw [add_smul]; simp only [smul_sub]; abel
    rw [hsub]
    exact (h₁_lo.smul ha).add (h₂_lo.smul hb)
  · rw [Matrix.le_iff] at h₁_hi h₂_hi ⊢
    have hsub : lamMax • (1 : Matrix (Fin d) (Fin d) ℝ) - (a • γ₁ + b • γ₂) =
        a • (lamMax • 1 - γ₁) + b • (lamMax • 1 - γ₂) := by
      calc
        lamMax • (1 : Matrix (Fin d) (Fin d) ℝ) - (a • γ₁ + b • γ₂)
          = (1 : ℝ) • (lamMax • (1 : Matrix (Fin d) (Fin d) ℝ)) - (a • γ₁ + b • γ₂) := by
              rw [one_smul]
        _ = (a + b) • (lamMax • 1) - (a • γ₁ + b • γ₂) := by rw [hab]
        _ = a • (lamMax • 1 - γ₁) + b • (lamMax • 1 - γ₂) := by
              rw [add_smul]; simp only [smul_sub]; abel
    rw [hsub]
    exact (h₁_hi.smul ha).add (h₂_hi.smul hb)

/-- `covParamSet d lamMin lamMax` is closed in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isClosed_covParamSet (d : ℕ) (lamMin lamMax : ℝ) :
    IsClosed (covParamSet d lamMin lamMax) := by
  have hsym : IsClosed {γ : Matrix (Fin d) (Fin d) ℝ | γ.IsSymm} :=
    isClosed_eq continuous_id.matrix_transpose continuous_id
  have hlo : IsClosed {γ : Matrix (Fin d) (Fin d) ℝ | lamMin • 1 ≤ γ} :=
    isClosed_le continuous_const continuous_id
  have hhi : IsClosed {γ : Matrix (Fin d) (Fin d) ℝ | γ ≤ lamMax • 1} :=
    isClosed_le continuous_id continuous_const
  exact hsym.inter (hlo.inter hhi)

/-- `covParamSet d lamMin lamMax` is compact in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isCompact_covParamSet (d : ℕ) (lamMin lamMax : ℝ) :
    IsCompact (covParamSet d lamMin lamMax) := by
  refine (isCompact_Icc (a := lamMin • (1 : Matrix (Fin d) (Fin d) ℝ))
    (b := lamMax • 1)).of_isClosed_subset (isClosed_covParamSet d lamMin lamMax) ?_
  intro γ hγ
  exact ⟨hγ.2.1, hγ.2.2⟩

/-- When `lamMin ≤ lamMax`, `lamMin • 1` belongs to `covParamSet d lamMin lamMax`. -/
theorem smul_one_mem_covParamSet {d : ℕ} {lamMin lamMax : ℝ} (hle : lamMin ≤ lamMax) :
    lamMin • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ covParamSet d lamMin lamMax := by
  refine ⟨?_, le_rfl, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  · rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hle)

/-- Nonemptiness of `covParamSet d lamMin lamMax` when `lamMin ≤ lamMax`. -/
theorem nonempty_covParamSet {d : ℕ} {lamMin lamMax : ℝ} (hle : lamMin ≤ lamMax) :
    (covParamSet d lamMin lamMax).Nonempty :=
  ⟨lamMin • 1, smul_one_mem_covParamSet hle⟩

/-- Covariance parameter space `Y = {γ ∈ ℝ^{d × d} : γᵀ = γ, lamMin I ≤ γ ≤ lamMax I}`. -/
abbrev CovParam (d : ℕ) (lamMin lamMax : ℝ) : Type :=
  {γ : Matrix (Fin d) (Fin d) ℝ // γ ∈ covParamSet d lamMin lamMax}

open scoped Matrix.Norms.Frobenius in
/-- Frobenius subtype metric on `CovParam d lamMin lamMax`. -/
instance instMetricSpaceCovParam (d : ℕ) (lamMin lamMax : ℝ) :
    MetricSpace (CovParam d lamMin lamMax) :=
  Subtype.metricSpace

open scoped Matrix.Norms.Frobenius in
/-- Distance on `CovParam d lamMin lamMax` is the Frobenius norm `‖γ'.1 - γ.1‖`. -/
theorem dist_covParam_eq_frobenius {d : ℕ} {lamMin lamMax : ℝ}
    (γ' γ : CovParam d lamMin lamMax) : dist γ' γ = ‖γ'.1 - γ.1‖ := rfl

/-- Compactness of `CovParam d lamMin lamMax`. -/
instance instCompactSpaceCovParam (d : ℕ) (lamMin lamMax : ℝ) :
    CompactSpace (CovParam d lamMin lamMax) :=
  isCompact_iff_compactSpace.mp (isCompact_covParamSet d lamMin lamMax)

/-- Borel measurable space instance on `CovParam d lamMin lamMax`. -/
instance instBorelSpaceCovParam (d : ℕ) (lamMin lamMax : ℝ) :
    BorelSpace (CovParam d lamMin lamMax) :=
  Subtype.borelSpace _

/-- Symmetry of `γ.1` for `γ : CovParam d lamMin lamMax`. -/
theorem CovParam.isSymm {d : ℕ} {lamMin lamMax : ℝ} (γ : CovParam d lamMin lamMax) :
    γ.1.IsSymm := γ.2.1

/-- Hermiticity of `γ.1` for `γ : CovParam d lamMin lamMax`. -/
theorem CovParam.isHermitian {d : ℕ} {lamMin lamMax : ℝ} (γ : CovParam d lamMin lamMax) :
    γ.1.IsHermitian := γ.2.1

/-- Positive definiteness of `γ.1` for `γ : CovParam d lamMin lamMax` when `0 < lamMin`. -/
theorem CovParam.posDef {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ : CovParam d lamMin lamMax) : γ.1.PosDef := by
  have h1 : (lamMin • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hmin
  have h2 : (γ.1 - lamMin • 1).PosSemidef := Matrix.le_iff.mp γ.2.2.1
  simpa only [add_sub_cancel] using h1.add_posSemidef h2

/-- Quadratic form bounds `lamMin ‖v‖² ≤ vᵀ γ v ≤ lamMax ‖v‖²` for `γ : CovParam`. -/
theorem CovParam.quad_bounds {d : ℕ} {lamMin lamMax : ℝ} (γ : CovParam d lamMin lamMax)
    (v : EuclideanSpace ℝ (Fin d)) :
    lamMin * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ γ.1 *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ γ.1 *ᵥ v.ofLp ≤ lamMax * ‖v‖ ^ 2 := by
  have hv2 : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hlo : 0 ≤ v.ofLp ⬝ᵥ (γ.1 - lamMin • 1) *ᵥ v.ofLp :=
    (Matrix.le_iff.mp γ.2.2.1).dotProduct_mulVec_nonneg v.ofLp
  have hhi : 0 ≤ v.ofLp ⬝ᵥ (lamMax • 1 - γ.1) *ᵥ v.ofLp :=
    (Matrix.le_iff.mp γ.2.2.2).dotProduct_mulVec_nonneg v.ofLp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hv2, sub_nonneg] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Exact norm identity `‖(CFC.sqrt γ.1).toEuclideanCLM v‖² = vᵀ γ v`. -/
theorem CovParam.norm_sq_sqrt_clm {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ : CovParam d lamMin lamMax) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) v‖ ^ 2 = v.ofLp ⬝ᵥ γ.1 *ᵥ v.ofLp := by
  have hpos := (γ.posDef hmin).posSemidef
  have hsqrt_pos : (CFC.sqrt γ.1).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg γ.1)
  have hsqrt_sq : (CFC.sqrt γ.1)ᴴ * CFC.sqrt γ.1 = γ.1 := by
    rw [hsqrt_pos.isHermitian.eq, CFC.sqrt_mul_sqrt_self γ.1 hpos.nonneg]
  rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply]
  have h1 : ⟪(CFC.sqrt γ.1).toEuclideanLin v, (CFC.sqrt γ.1).toEuclideanLin v⟫_ℝ =
      ⟪(CFC.sqrt γ.1).toEuclideanLin v,
        (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
          ((CFC.sqrt γ.1).toEuclideanLin v)⟫_ℝ := by
    simp
  rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.mul_one, hsqrt_sq]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Operator norm bounds `√lamMin ‖v‖ ≤ ‖(CFC.sqrt γ.1).toEuclideanCLM v‖ ≤ √lamMax ‖v‖`. -/
theorem CovParam.norm_sqrt_clm_bounds {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ : CovParam d lamMin lamMax) (v : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt lamMin * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) v‖ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) v‖ ≤ Real.sqrt lamMax * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hqb := γ.quad_bounds v
    have hle : lamMin * ‖v‖ ^ 2 ≤ lamMax * ‖v‖ ^ 2 := hqb.1.trans hqb.2
    have hmax : 0 ≤ lamMax := by
      have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
      have h1 : lamMin ≤ lamMax := le_of_mul_le_mul_right hle hv2
      exact hmin.le.trans h1
    have hlo : Real.sqrt (lamMin * ‖v‖ ^ 2) ≤
        Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) v‖ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [γ.norm_sq_sqrt_clm hmin]
      exact hqb.1
    have hhi : Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) v‖ ^ 2) ≤
        Real.sqrt (lamMax * ‖v‖ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [γ.norm_sq_sqrt_clm hmin]
      exact hqb.2
    rw [Real.sqrt_mul hmin.le, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hlo
    rw [Real.sqrt_mul hmax, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hhi
    exact ⟨hlo, hhi⟩

/-- Eigenvalues of `γ : CovParam d lamMin lamMax` lie in `[lamMin, lamMax]`. -/
theorem CovParam.eigenvalues_mem_Icc {d : ℕ} {lamMin lamMax : ℝ} (γ : CovParam d lamMin lamMax)
    (i : Fin d) : γ.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax := by
  let v := γ.isHermitian.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := γ.isHermitian.eigenvectorBasis.orthonormal.1 i
  have heig : γ.1 *ᵥ v.ofLp = γ.isHermitian.eigenvalues i • v.ofLp :=
    γ.isHermitian.mulVec_eigenvectorBasis i
  have hquad : v.ofLp ⬝ᵥ γ.1 *ᵥ v.ofLp = γ.isHermitian.eigenvalues i := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hv2 : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hv2, hv_norm, one_pow, mul_one]
  have hqb := γ.quad_bounds v
  rw [hquad, hv_norm, one_pow, mul_one, mul_one] at hqb
  exact hqb

/-- Determinant bounds `lamMin ^ d ≤ γ.1.det ≤ lamMax ^ d` for `0 < lamMin`. -/
theorem CovParam.det_mem_Icc {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ : CovParam d lamMin lamMax) : γ.1.det ∈ Set.Icc (lamMin ^ d) (lamMax ^ d) := by
  rw [γ.isHermitian.det_eq_prod_eigenvalues]
  have heig := fun i ↦ γ.eigenvalues_mem_Icc i
  refine ⟨?_, ?_⟩
  · calc
      lamMin ^ d = ∏ _i : Fin d, lamMin := by simp
      _ ≤ ∏ i : Fin d, γ.isHermitian.eigenvalues i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hmin.le) fun i _ ↦ (heig i).1
  · calc
      ∏ i : Fin d, γ.isHermitian.eigenvalues i
        ≤ ∏ _i : Fin d, lamMax :=
          Finset.prod_le_prod₀ (fun i _ ↦ le_trans hmin.le (heig i).1) fun i _ ↦ (heig i).2
      _ = lamMax ^ d := by simp

private lemma CovParam.inv_eq_conjStarAlgAut {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ : CovParam d lamMin lamMax) :
    γ.1⁻¹ = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
      γ.isHermitian.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) := by
  let U : Matrix (Fin d) (Fin d) ℝ := γ.isHermitian.eigenvectorUnitary
  let U' : Matrix (Fin d) (Fin d) ℝ := (star γ.isHermitian.eigenvectorUnitary : _)
  have hU1 : U' * U = 1 := by simp [U, U']
  have hU2 : U * U' = 1 := by simp [U, U']
  have hne : ∀ i, γ.isHermitian.eigenvalues i ≠ 0 := fun i ↦
    (lt_of_lt_of_le hmin (γ.eigenvalues_mem_Icc i).1).ne'
  have hmul :
      (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) γ.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹)) * γ.1 = 1 := by
    conv_lhs =>
      rhs
      rw [γ.isHermitian.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply]
    change (U * (Matrix.diagonal fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * U') *
        (U * Matrix.diagonal (RCLike.ofReal ∘ γ.isHermitian.eigenvalues) * U') = 1
    calc
      (U * (Matrix.diagonal fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * U') *
          (U * Matrix.diagonal (RCLike.ofReal ∘ γ.isHermitian.eigenvalues) * U')
        = U * (Matrix.diagonal fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * (U' * U) *
            Matrix.diagonal (RCLike.ofReal ∘ γ.isHermitian.eigenvalues) * U' := by
          simp only [Matrix.mul_assoc]
      _ = U * ((Matrix.diagonal fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) *
            Matrix.diagonal (RCLike.ofReal ∘ γ.isHermitian.eigenvalues)) * U' := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * U' := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [hne i]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU2]
  exact Matrix.inv_eq_left_inv hmul

/-- Inverse trace bound `(γ.1⁻¹).trace ≤ d / lamMin` for `0 < lamMin`. -/
theorem CovParam.trace_inv_le {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ : CovParam d lamMin lamMax) : (γ.1⁻¹).trace ≤ (d : ℝ) / lamMin := by
  rw [γ.inv_eq_conjStarAlgAut hmin, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  calc
    ∑ i : Fin d, (γ.isHermitian.eigenvalues i)⁻¹
      ≤ ∑ _i : Fin d, lamMin⁻¹ := Finset.sum_le_sum fun i _ ↦
        (inv_le_inv₀ (lt_of_lt_of_le hmin (γ.eigenvalues_mem_Icc i).1) hmin).mpr
          (γ.eigenvalues_mem_Icc i).1
    _ = (d : ℝ) / lamMin := by simp [div_eq_mul_inv]

open scoped Matrix.Norms.Frobenius in
/-- Inverse Frobenius norm bound `‖γ.1⁻¹‖ ≤ √d / lamMin` for `0 < lamMin`. -/
theorem CovParam.frobenius_norm_inv_le {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (γ : CovParam d lamMin lamMax) : ‖γ.1⁻¹‖ ≤ Real.sqrt d / lamMin := by
  have hinv_symm : (γ.1⁻¹).IsHermitian := γ.isHermitian.inv
  have hsq : ‖γ.1⁻¹‖ ^ 2 = (γ.1⁻¹ * γ.1⁻¹).trace := by
    simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : γ.1⁻¹ j i = γ.1⁻¹ i j := by
      have := congrFun (congrFun hinv_symm.eq j) i
      simpa using this.symm
    rw [hji, sq]
  have htr : (γ.1⁻¹ * γ.1⁻¹).trace ≤ (d : ℝ) / lamMin ^ 2 := by
    rw [γ.inv_eq_conjStarAlgAut hmin, Unitary.conjStarAlgAut_apply]
    let U := γ.isHermitian.eigenvectorUnitary
    let U' : Matrix (Fin d) (Fin d) ℝ := (star U : _)
    have hU1 : U' * (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by simp [U, U']
    have hmul :
        ((U : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * U') *
          ((U : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * U') =
          (U : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.diagonal (fun i ↦ ((γ.isHermitian.eigenvalues i)⁻¹) ^ 2) * U' := by
      calc
        _ = (U : Matrix (Fin d) (Fin d) ℝ) *
              Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * (U' * U) *
              Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * U' := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hU1, Matrix.mul_one]
            simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, sq]
    change (((U : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * U') *
      ((U : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i ↦ (γ.isHermitian.eigenvalues i)⁻¹) * U')).trace ≤ _
    rw [hmul]
    change ((U : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i ↦ ((γ.isHermitian.eigenvalues i)⁻¹) ^ 2) *
        (star (U : Matrix (Fin d) (Fin d) ℝ))).trace ≤ _
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal]
    calc
      ∑ i : Fin d, ((γ.isHermitian.eigenvalues i)⁻¹) ^ 2
        ≤ ∑ _i : Fin d, (lamMin⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have h0 : 0 ≤ (γ.isHermitian.eigenvalues i)⁻¹ :=
            (inv_pos.mpr (lt_of_lt_of_le hmin (γ.eigenvalues_mem_Icc i).1)).le
          have hle := (inv_le_inv₀ (lt_of_lt_of_le hmin (γ.eigenvalues_mem_Icc i).1) hmin).mpr
            (γ.eigenvalues_mem_Icc i).1
          exact sq_le_sq' (by linarith [h0, inv_pos.mpr hmin]) hle
      _ = (d : ℝ) / lamMin ^ 2 := by simp [div_eq_mul_inv, inv_pow]
  have hsqrt := Real.sqrt_le_sqrt (hsq ▸ htr)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hmin.le]
    at hsqrt
  exact hsqrt

end CovarianceParams

/-! ### 2. Sample Covariance Welford Recursion -/

section SampleCovariance

/-- Sample mean `X̄_t = (t + 1)⁻¹ ∑_{s=0}^t X_s`. -/
@[expose] def sampleMean {d : ℕ} (X : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ((t : ℝ) + 1)⁻¹ • ∑ s ∈ Finset.range (t + 1), X s

/-- Scaled sample covariance matrix
`Γ_t = (h / t) ∑_{s=0}^t (X_s - X̄_t)(X_s - X̄_t)ᵀ`. -/
@[expose] def sampleCov {d : ℕ} (h : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (h / (t : ℝ)) • ∑ s ∈ Finset.range (t + 1),
    Matrix.vecMulVec (X s - sampleMean X t).ofLp (X s - sampleMean X t).ofLp

/-- Welford algebraic recursion identity for the scaled sample covariance
(`t ≥ 1`):
`Γ_t = ((t - 1) / t) • Γ_{t - 1} + (h / (t + 1)) • (X_t - X̄_{t - 1})(X_t - X̄_{t - 1})ᵀ`. -/
theorem sampleCov_succ_eq {d : ℕ} (h : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) :
    sampleCov h X t =
      (((t : ℝ) - 1) / (t : ℝ)) • sampleCov h X (t - 1) +
        (h / ((t : ℝ) + 1)) •
          Matrix.vecMulVec (X t - sampleMean X (t - 1)).ofLp
            (X t - sampleMean X (t - 1)).ofLp := by
  cases t with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    ext i j
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    set S : ℝ := ∑ s ∈ Finset.range (n + 1), (X s).ofLp i
    set T : ℝ := ∑ s ∈ Finset.range (n + 1), (X s).ofLp j
    have hm_prev_i : (sampleMean X n).ofLp i = S / ((n : ℝ) + 1) := by
      simp [sampleMean, S, div_eq_inv_mul]
    have hm_prev_j : (sampleMean X n).ofLp j = T / ((n : ℝ) + 1) := by
      simp [sampleMean, T, div_eq_inv_mul]
    have hm_curr_i :
        (sampleMean X (n + 1)).ofLp i = (S + (X (n + 1)).ofLp i) / ((n : ℝ) + 2) := by
      rw [sampleMean, PiLp.smul_apply, smul_eq_mul, Finset.sum_range_succ (n := n + 1),
        PiLp.add_apply]
      have hS : (∑ s ∈ Finset.range (n + 1), X s).ofLp i = S := by simp [S]
      rw [hS, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
      ring
    have hm_curr_j :
        (sampleMean X (n + 1)).ofLp j = (T + (X (n + 1)).ofLp j) / ((n : ℝ) + 2) := by
      rw [sampleMean, PiLp.smul_apply, smul_eq_mul, Finset.sum_range_succ (n := n + 1),
        PiLp.add_apply]
      have hT : (∑ s ∈ Finset.range (n + 1), X s).ofLp j = T := by simp [T]
      rw [hT, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
      ring
    set Δᵢ : ℝ := (X (n + 1)).ofLp i - (sampleMean X n).ofLp i
    set Δⱼ : ℝ := (X (n + 1)).ofLp j - (sampleMean X n).ofLp j
    have hdiff_m_i :
        (sampleMean X (n + 1)).ofLp i - (sampleMean X n).ofLp i = Δᵢ / ((n : ℝ) + 2) := by
      dsimp only [Δᵢ]; rw [hm_curr_i, hm_prev_i]; field_simp [hn1_ne, hn2_ne]; ring
    have hdiff_m_j :
        (sampleMean X (n + 1)).ofLp j - (sampleMean X n).ofLp j = Δⱼ / ((n : ℝ) + 2) := by
      dsimp only [Δⱼ]; rw [hm_curr_j, hm_prev_j]; field_simp [hn1_ne, hn2_ne]; ring
    have hsum_zero_i :
        ∑ s ∈ Finset.range (n + 1), ((X s).ofLp i - (sampleMean X n).ofLp i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hm_prev_i]
      have hS_eq : ∑ x ∈ Finset.range (n + 1), (X x).ofLp i = S := rfl
      rw [hS_eq, Nat.cast_add, Nat.cast_one]
      field_simp [hn1_ne]; ring
    have hsum_zero_j :
        ∑ s ∈ Finset.range (n + 1), ((X s).ofLp j - (sampleMean X n).ofLp j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hm_prev_j]
      have hT_eq : ∑ x ∈ Finset.range (n + 1), (X x).ofLp j = T := rfl
      rw [hT_eq, Nat.cast_add, Nat.cast_one]
      field_simp [hn1_ne]; ring
    set Q : ℝ := ∑ s ∈ Finset.range (n + 1),
      ((X s).ofLp i - (sampleMean X n).ofLp i) * ((X s).ofLp j - (sampleMean X n).ofLp j)
    have hsum_split :
        ∑ s ∈ Finset.range (n + 1),
          ((X s).ofLp i - (sampleMean X (n + 1)).ofLp i) *
            ((X s).ofLp j - (sampleMean X (n + 1)).ofLp j) =
          Q + ((n : ℝ) + 1) * (Δᵢ / ((n : ℝ) + 2)) * (Δⱼ / ((n : ℝ) + 2)) := by
      have hterm (s : ℕ) :
          ((X s).ofLp i - (sampleMean X (n + 1)).ofLp i) *
              ((X s).ofLp j - (sampleMean X (n + 1)).ofLp j) =
            ((X s).ofLp i - (sampleMean X n).ofLp i) *
                ((X s).ofLp j - (sampleMean X n).ofLp j) -
              ((X s).ofLp i - (sampleMean X n).ofLp i) * (Δⱼ / ((n : ℝ) + 2)) -
              (Δᵢ / ((n : ℝ) + 2)) * ((X s).ofLp j - (sampleMean X n).ofLp j) +
              (Δᵢ / ((n : ℝ) + 2)) * (Δⱼ / ((n : ℝ) + 2)) := by
        rw [← hdiff_m_i, ← hdiff_m_j]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hsum_zero_i, hsum_zero_j]
      simp [Q, mul_assoc]
    have hlast_term :
        ((X (n + 1)).ofLp i - (sampleMean X (n + 1)).ofLp i) *
            ((X (n + 1)).ofLp j - (sampleMean X (n + 1)).ofLp j) =
          (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2 * (Δᵢ * Δⱼ) := by
      have hi' : (X (n + 1)).ofLp i - (sampleMean X (n + 1)).ofLp i =
          (((n : ℝ) + 1) / ((n : ℝ) + 2)) * Δᵢ := by
        have : (X (n + 1)).ofLp i - (sampleMean X (n + 1)).ofLp i =
            Δᵢ - ((sampleMean X (n + 1)).ofLp i - (sampleMean X n).ofLp i) := by
          dsimp only [Δᵢ]; ring
        rw [this, hdiff_m_i]; field_simp [hn2_ne]; ring
      have hj' : (X (n + 1)).ofLp j - (sampleMean X (n + 1)).ofLp j =
          (((n : ℝ) + 1) / ((n : ℝ) + 2)) * Δⱼ := by
        have : (X (n + 1)).ofLp j - (sampleMean X (n + 1)).ofLp j =
            Δⱼ - ((sampleMean X (n + 1)).ofLp j - (sampleMean X n).ofLp j) := by
          dsimp only [Δⱼ]; ring
        rw [this, hdiff_m_j]; field_simp [hn2_ne]; ring
      rw [hi', hj']; ring
    have hQ0 : n = 0 → Q = 0 := fun hn0 ↦ by
      subst hn0
      simp only [Q, zero_add, Finset.range_one, Finset.sum_singleton]
      have hm0 : (sampleMean X 0).ofLp i = (X 0).ofLp i := by simp [sampleMean]
      have hm1 : (sampleMean X 0).ofLp j = (X 0).ofLp j := by simp [sampleMean]
      rw [hm0, hm1, sub_self, zero_mul]
    simp only [sampleCov, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, PiLp.sub_apply, smul_eq_mul]
    rw [Finset.sum_range_succ (n := n + 1), hsum_split, hlast_term]
    have hQ_eq :
        (∑ c ∈ Finset.range (n + 1),
          ((X c).ofLp i - (sampleMean X n).ofLp i) *
            ((X c).ofLp j - (sampleMean X n).ofLp j)) = Q := rfl
    rw [hQ_eq, show (X (n + 1)).ofLp i - (sampleMean X n).ofLp i = Δᵢ from rfl,
      show (X (n + 1)).ofLp j - (sampleMean X n).ofLp j = Δⱼ from rfl, Nat.cast_add, Nat.cast_one]
    by_cases hn0 : n = 0
    · subst hn0
      rw [hQ0 rfl]
      norm_num
      ring
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      field_simp [hn_ne, hn1_ne, hn2_ne]
      ring

end SampleCovariance

/-! ### 3. Random-Walk Metropolis Markov Kernel and Invariance -/

section RWMKernelDef

/-- Metropolis acceptance probability `a(x, y) = min (exp (U x - U y)) 1` for potential `U`. -/
@[expose] def rwmAcceptProb {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (Real.exp (U x - U y)) 1

/-- Definitional expansion of `rwmAcceptProb`. -/
theorem rwmAcceptProb_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    rwmAcceptProb U x y = min (Real.exp (U x - U y)) 1 := rfl

/-- `0 ≤ rwmAcceptProb U x y`. -/
@[simp]
theorem rwmAcceptProb_nonneg {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ rwmAcceptProb U x y :=
  le_min (Real.exp_pos _).le zero_le_one

/-- `rwmAcceptProb U x y ≤ 1`. -/
@[simp]
theorem rwmAcceptProb_le_one {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : rwmAcceptProb U x y ≤ 1 :=
  min_le_right _ _

/-- Detailed-balance symmetry `exp(-U x) * a(x, y) = min (exp(-U y)) (exp(-U x))`. -/
theorem exp_neg_mul_rwmAcceptProb_comm {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-U x) * rwmAcceptProb U x y = Real.exp (-U y) * rwmAcceptProb U y x := by
  rw [rwmAcceptProb_def, rwmAcceptProb_def, mul_min_of_nonneg _ _ (Real.exp_pos _).le,
    mul_min_of_nonneg _ _ (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, mul_one, mul_one]
  rw [show -U x + (U x - U y) = -U y by ring, show -U y + (U y - U x) = -U x by ring]
  exact min_comm _ _

private def rwmAcceptRejectKernel {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : Measurable U) :
    Kernel (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) where
  toFun p :=
    ENNReal.ofReal (rwmAcceptProb U p.1 p.2) • Measure.dirac p.2 +
      ENNReal.ofReal (1 - rwmAcceptProb U p.1 p.2) • Measure.dirac p.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have ha_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        rwmAcceptProb U p.1 p.2 :=
      ((Real.continuous_exp.measurable.comp ((hU.comp measurable_fst).sub
        (hU.comp measurable_snd))).min measurable_const)
    have hcoeff1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (rwmAcceptProb U p.1 p.2) * A.indicator 1 p.2 :=
      ha_meas.ennreal_ofReal.mul ((measurable_const.indicator hA).comp measurable_snd)
    have hcoeff2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (1 - rwmAcceptProb U p.1 p.2) * A.indicator 1 p.1 :=
      (measurable_const.sub ha_meas).ennreal_ofReal.mul
        ((measurable_const.indicator hA).comp measurable_fst)
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    exact hcoeff1.add hcoeff2

private instance instIsMarkovKernel_rwmAcceptRejectKernel {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Measurable U) :
    IsMarkovKernel (rwmAcceptRejectKernel U hU) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  simp only [rwmAcceptRejectKernel, Kernel.coe_mk, add_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (rwmAcceptProb_nonneg U p.1 p.2)
    (sub_nonneg.mpr (rwmAcceptProb_le_one U p.1 p.2)), add_sub_cancel, ENNReal.ofReal_one]

private def rwmProposalKernel (d : ℕ) (lamMin lamMax : ℝ) :
    Kernel (CovParam d lamMin lamMax × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun p := multivariateGaussian p.2 p.1.1
  measurable' :=
    measurable_multivariateGaussian.comp
      (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst))

private instance instIsMarkovKernel_rwmProposalKernel (d : ℕ) (lamMin lamMax : ℝ) :
    IsMarkovKernel (rwmProposalKernel d lamMin lamMax) :=
  ⟨fun p ↦ by change IsProbabilityMeasure (multivariateGaussian p.2 p.1.1); infer_instance⟩

/-- Random-walk Metropolis Markov kernel `P_γ(x, ·)` with Gaussian proposal `N(x, γ)`
and acceptance function `a(x, y) = min (exp (U x - U y)) 1`. -/
def rwmKernel {d : ℕ} {lamMin lamMax : ℝ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : Measurable U) :
    Kernel (CovParam d lamMin lamMax × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (rwmAcceptRejectKernel U hU) ∘ₖ
    ((Kernel.deterministic Prod.snd measurable_snd) ×ₖ rwmProposalKernel d lamMin lamMax)

/-- `rwmKernel U hU` is a Markov kernel. -/
instance instIsMarkovKernel_rwmKernel {d : ℕ} {lamMin lamMax : ℝ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Measurable U) :
    IsMarkovKernel (rwmKernel (lamMin := lamMin) (lamMax := lamMax) U hU) := by
  dsimp only [rwmKernel]
  infer_instance

/-- Measure-evaluation formula for `rwmKernel U hU (γ, x) A`. -/
theorem rwmKernel_apply {d : ℕ} {lamMin lamMax : ℝ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : Measurable U) (γ : CovParam d lamMin lamMax) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    rwmKernel U hU (γ, x) A =
      ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) ∂multivariateGaussian x γ.1 +
        A.indicator 1 x *
          ∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) ∂multivariateGaussian x γ.1 := by
  rw [rwmKernel, Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply]
  have ha_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rwmAcceptProb U p.1 p.2 :=
    (Real.continuous_exp.measurable.comp ((hU.comp measurable_fst).sub
      (hU.comp measurable_snd))).min measurable_const
  have hf_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rwmAcceptRejectKernel U hU p A :=
    Kernel.measurable_coe _ hA
  rw [lintegral_prod _ hf_meas.aemeasurable, Kernel.deterministic_apply, lintegral_dirac]
  have hterm : ∀ y,
      rwmAcceptRejectKernel U hU (x, y) A =
        A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) +
          A.indicator 1 x * ENNReal.ofReal (1 - rwmAcceptProb U x y) := fun y ↦ by
    simp only [rwmAcceptRejectKernel, Kernel.coe_mk, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hA, mul_comm]
  simp_rw [hterm]
  change (∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) +
      A.indicator 1 x * ENNReal.ofReal (1 - rwmAcceptProb U x y) ∂multivariateGaussian x γ.1) = _
  rw [lintegral_add_left, lintegral_const_mul]
  · fun_prop
  · exact (measurable_const.indicator hA).mul
      ((ha_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)

/-- Integrability of bounded measurable functions under `rwmKernel U hU (γ, x)`. -/
theorem integrable_of_bounded_rwmKernel {d : ℕ} {lamMin lamMax : ℝ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Measurable U)
    (γ : CovParam d lamMin lamMax) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {C : ℝ} (hf_bd : ∀ z, |f z| ≤ C) :
    Integrable f (rwmKernel U hU (γ, x)) :=
  Integrable.of_bound hf_meas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bd z)

/-- Bochner integral decomposition of `rwmKernel U hU (γ, x)` against `multivariateGaussian`. -/
theorem integral_rwmKernel_eq_add_multivariateGaussian {d : ℕ} {lamMin lamMax : ℝ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Measurable U)
    (γ : CovParam d lamMin lamMax) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : Integrable f (rwmKernel U hU (γ, x))) :
    ∫ z, f z ∂rwmKernel U hU (γ, x) =
      f x + ∫ y, (f y - f x) * rwmAcceptProb U x y ∂multivariateGaussian x γ.1 := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (Measure.dirac x).prod (multivariateGaussian x γ.1)
  have hcomp : rwmKernel U hU (γ, x) = μ₀.bind (rwmAcceptRejectKernel U hU) := by
    rw [rwmKernel, Kernel.comp_apply, Kernel.prod_apply, Kernel.deterministic_apply]
    rfl
  rw [hcomp] at hf_int ⊢
  rw [Measure.integral_bind (Kernel.aemeasurable _) hf_int]
  have hbind_int : Integrable (fun p ↦ ∫ z, f z ∂rwmAcceptRejectKernel U hU p) μ₀ :=
    Measure.integrable_integral_bind (Kernel.measurable _) hf_int
  have hdirac_prod : μ₀ = (multivariateGaussian x γ.1).map (Prod.mk x) :=
    Measure.dirac_prod x
  have har_eval (x₀ y₀ : EuclideanSpace ℝ (Fin d)) :
      ∫ z, f z ∂rwmAcceptRejectKernel U hU (x₀, y₀) =
        f x₀ + (f y₀ - f x₀) * rwmAcceptProb U x₀ y₀ := by
    have h1 : Integrable f (ENNReal.ofReal (rwmAcceptProb U x₀ y₀) • Measure.dirac y₀) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    have h2 : Integrable f (ENNReal.ofReal (1 - rwmAcceptProb U x₀ y₀) • Measure.dirac x₀) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    change ∫ z, f z ∂(ENNReal.ofReal (rwmAcceptProb U x₀ y₀) • Measure.dirac y₀ +
        ENNReal.ofReal (1 - rwmAcceptProb U x₀ y₀) • Measure.dirac x₀) = _
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac f y₀, integral_dirac f x₀,
      ENNReal.toReal_ofReal (rwmAcceptProb_nonneg U x₀ y₀),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (rwmAcceptProb_le_one U x₀ y₀))]
    simp only [smul_eq_mul]
    ring
  have hmeas_inner :
      AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ z, f z ∂rwmAcceptRejectKernel U hU p) μ₀ :=
    hbind_int.aestronglyMeasurable
  rw [hdirac_prod] at hbind_int hmeas_inner ⊢
  rw [integral_map measurable_prodMk_left.aemeasurable hmeas_inner]
  simp_rw [har_eval]
  have hint_y : Integrable (fun y ↦ f x + (f y - f x) * rwmAcceptProb U x y)
      (multivariateGaussian x γ.1) := by
    have h1 := (integrable_map_measure hmeas_inner measurable_prodMk_left.aemeasurable).mp hbind_int
    refine h1.congr (Filter.Eventually.of_forall fun y ↦ har_eval x y)
  have hint_sub : Integrable (fun y ↦ (f y - f x) * rwmAcceptProb U x y)
      (multivariateGaussian x γ.1) :=
    (hint_y.sub (integrable_const (f x))).congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]; ring)
  rw [integral_add (integrable_const (f x)) hint_sub, integral_const]
  simp

/-- Bochner integral decomposition of `rwmKernel U hU (γ, x)` against `stdGaussian`. -/
theorem integral_rwmKernel_eq_add_stdGaussian {d : ℕ} {lamMin lamMax : ℝ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Measurable U)
    (γ : CovParam d lamMin lamMax) (x : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : Integrable f (rwmKernel U hU (γ, x)))
    (hf_meas : Measurable f) :
    ∫ z, f z ∂rwmKernel U hU (γ, x) =
      f x + ∫ ξ, (f (x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ) - f x) *
          rwmAcceptProb U x (x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [integral_rwmKernel_eq_add_multivariateGaussian U hU γ x hf_int]
  congr 1
  change ∫ y, (f y - f x) * rwmAcceptProb U x y
      ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun ξ ↦ x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ)) = _
  have hmeas_φ : Measurable fun y ↦ (f y - f x) * rwmAcceptProb U x y :=
    (hf_meas.sub measurable_const).mul
      ((Real.continuous_exp.measurable.comp (measurable_const.sub hU)).min measurable_const)
  rw [integral_map (by fun_prop) hmeas_φ.aestronglyMeasurable]

/-- `rwmTargetMeasure U` is invariant for `kernelAt (rwmKernel U hU) γ` for every
`γ : CovParam d lamMin lamMax`. -/
theorem invariant_rwmKernel_rwmTargetMeasure {d : ℕ} {lamMin lamMax : ℝ} {m : ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    (hmin : 0 < lamMin) (γ : CovParam d lamMin lamMax) :
    (kernelAt (rwmKernel U hU.contDiff.continuous.measurable) γ) ∘ₘ rwmTargetMeasure U =
      rwmTargetMeasure U := by
  have hmeasU : Measurable U := hU.contDiff.continuous.measurable
  have hpos : γ.1.PosDef := γ.posDef hmin
  have hsym : γ.1.IsSymm := γ.isSymm
  have hZpos : 0 < rwmTargetZ U := hU.rwmTargetZ_pos
  ext A hA
  rw [Measure.bind_apply hA ((kernelAt (rwmKernel U hmeasU) γ).aemeasurable)]
  simp only [kernelAt_apply, rwmTargetMeasure_def, smul_apply]
  rw [lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  congr 1
  have hdens_meas : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-U x)) :=
    (Real.continuous_exp.measurable.comp hmeasU.neg).ennreal_ofReal
  have hk_meas : Measurable fun x ↦ rwmKernel U hmeasU (γ, x) A :=
    (Kernel.measurable_coe _ hA).comp measurable_prodMk_left
  rw [lintegral_withDensity_eq_lintegral_mul volume hdens_meas hk_meas,
    withDensity_apply _ hA, ← setLIntegral_univ, ← lintegral_indicator hA]
  simp only [setLIntegral_univ, Pi.mul_apply]
  have hrwm (x : EuclideanSpace ℝ (Fin d)) :
      rwmKernel U hmeasU (γ, x) A =
        ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) ∂multivariateGaussian x γ.1 +
          A.indicator 1 x *
            ∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) ∂multivariateGaussian x γ.1 :=
    rwmKernel_apply U hmeasU γ x hA
  simp_rw [hrwm, mul_add]
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x y ↦ TauCeti.Probability.multivariateGaussianPDF x γ.1 y
  have hq_symm (x y : EuclideanSpace ℝ (Fin d)) : q x y = q y x := by
    simp only [q, TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    congr 2
    have hsub : x - y = -(y - x) := by abel
    rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hgauss_dens (x : EuclideanSpace ℝ (Fin d)) :
      multivariateGaussian x γ.1 = volume.withDensity (q x) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hpos x
  have hq_meas : Measurable (Function.uncurry q) := by
    simp only [q, Function.uncurry_def, TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hclm : Continuous (γ.1⁻¹.toEuclideanLin) :=
      LinearMap.continuous_of_finiteDimensional _
    exact (measurable_const.mul
      (Real.continuous_exp.measurable.comp (by fun_prop))).ennreal_ofReal
  have hqx (x : EuclideanSpace ℝ (Fin d)) : Measurable (q x) :=
    hq_meas.comp measurable_prodMk_left
  have hmeas_a : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rwmAcceptProb U p.1 p.2 :=
    (Real.continuous_exp.measurable.comp ((hmeasU.comp measurable_fst).sub
      (hmeasU.comp measurable_snd))).min measurable_const
  have h_ind_a (x : EuclideanSpace ℝ (Fin d)) :
      Measurable fun y ↦ A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) :=
    (measurable_const.indicator hA).mul (hmeas_a.comp measurable_prodMk_left).ennreal_ofReal
  have h_sub_a (x : EuclideanSpace ℝ (Fin d)) :
      Measurable fun y ↦ ENNReal.ofReal (1 - rwmAcceptProb U x y) :=
    (measurable_const.sub (hmeas_a.comp measurable_prodMk_left)).ennreal_ofReal
  have h_ind_aq (x : EuclideanSpace ℝ (Fin d)) :
      Measurable fun y ↦ A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) * q x y :=
    (h_ind_a x).mul (hqx x)
  have h_aq (x : EuclideanSpace ℝ (Fin d)) :
      Measurable fun y ↦ ENNReal.ofReal (rwmAcceptProb U x y) * q x y :=
    (hmeas_a.comp measurable_prodMk_left).ennreal_ofReal.mul (hqx x)
  have h_sub_aq (x : EuclideanSpace ℝ (Fin d)) :
      Measurable fun y ↦ ENNReal.ofReal (1 - rwmAcceptProb U x y) * q x y :=
    (h_sub_a x).mul (hqx x)
  have h1_int (x : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) ∂multivariateGaussian x γ.1 =
        ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume := by
    rw [hgauss_dens x, lintegral_withDensity_eq_lintegral_mul volume (hqx x) (h_ind_a x)]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [Pi.mul_apply]; ring
  have h2_int (x : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) ∂multivariateGaussian x γ.1 =
        ∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) * q x y ∂volume := by
    rw [hgauss_dens x, lintegral_withDensity_eq_lintegral_mul volume (hqx x) (h_sub_a x)]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [Pi.mul_apply]; ring
  have hmeas1 : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-U x)) *
      ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume := by
    refine hdens_meas.mul (Measurable.lintegral_prod_right'
      (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A.indicator 1 p.2 * ENNReal.ofReal (rwmAcceptProb U p.1 p.2) * q p.1 p.2) ?_)
    exact (((measurable_const.indicator hA).comp measurable_snd).mul
      hmeas_a.ennreal_ofReal).mul hq_meas
  simp_rw [h1_int, h2_int]
  rw [lintegral_add_left hmeas1]
  have hswap :
      ∫⁻ x, ENNReal.ofReal (Real.exp (-U x)) *
          ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume ∂volume =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-U x)) * (A.indicator 1 x *
          ∫⁻ y, ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume) ∂volume := by
    have hinner (x : EuclideanSpace ℝ (Fin d)) :
        ENNReal.ofReal (Real.exp (-U x)) *
            ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume =
          ∫⁻ y, A.indicator 1 y *
            (ENNReal.ofReal (Real.exp (-U x) * rwmAcceptProb U x y) * q x y) ∂volume := by
      rw [← lintegral_const_mul _ (h_ind_aq x)]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    simp_rw [hinner]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun x ↦ ?_
      have hcomm (y : EuclideanSpace ℝ (Fin d)) :
          A.indicator 1 x * (ENNReal.ofReal (Real.exp (-U y) * rwmAcceptProb U y x) * q y x) =
            (ENNReal.ofReal (Real.exp (-U x)) * A.indicator 1 x) *
              (ENNReal.ofReal (rwmAcceptProb U x y) * q x y) := by
        rw [exp_neg_mul_rwmAcceptProb_comm, ENNReal.ofReal_mul (Real.exp_pos _).le, hq_symm y x]
        ring
      simp_rw [hcomm]
      rw [lintegral_const_mul _ (h_aq x)]
      ring
    · exact (((measurable_const.indicator hA).comp measurable_snd).mul
        (((Real.continuous_exp.measurable.comp (hmeasU.comp measurable_fst).neg).mul
          hmeas_a).ennreal_ofReal.mul hq_meas)).aemeasurable
  have hmeas1' : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-U x)) * (A.indicator 1 x *
      ∫⁻ y, ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume) := by
    refine hdens_meas.mul ((measurable_const.indicator hA).mul
      (Measurable.lintegral_prod_right'
        (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (rwmAcceptProb U p.1 p.2) * q p.1 p.2) ?_))
    exact hmeas_a.ennreal_ofReal.mul hq_meas
  rw [hswap, ← lintegral_add_left hmeas1']
  refine lintegral_congr fun x ↦ ?_
  have hsum_y :
      (∫⁻ y, ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume) +
        (∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) * q x y ∂volume) = 1 := by
    rw [← lintegral_add_left (h_aq x)]
    have hpt (y : EuclideanSpace ℝ (Fin d)) :
        ENNReal.ofReal (rwmAcceptProb U x y) * q x y +
          ENNReal.ofReal (1 - rwmAcceptProb U x y) * q x y = q x y := by
      rw [← add_mul, ← ENNReal.ofReal_add (rwmAcceptProb_nonneg U x y)
        (sub_nonneg.mpr (rwmAcceptProb_le_one U x y)), add_sub_cancel, ENNReal.ofReal_one, one_mul]
    simp_rw [hpt]
    have h1 : (∫⁻ y, q x y ∂volume) = (multivariateGaussian x γ.1) Set.univ := by
      rw [hgauss_dens x, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [h1, measure_univ]
  calc
    ENNReal.ofReal (Real.exp (-U x)) * (A.indicator 1 x *
        ∫⁻ y, ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume) +
      ENNReal.ofReal (Real.exp (-U x)) * (A.indicator 1 x *
        ∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) * q x y ∂volume)
      = ENNReal.ofReal (Real.exp (-U x)) * A.indicator 1 x *
          ((∫⁻ y, ENNReal.ofReal (rwmAcceptProb U x y) * q x y ∂volume) +
           (∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) * q x y ∂volume)) := by ring
    _ = A.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-U z))) x := by
        rw [hsum_y, mul_one]
        by_cases hx : x ∈ A <;> simp [hx]

end RWMKernelDef

end Papers.arxiv_2411_17084
