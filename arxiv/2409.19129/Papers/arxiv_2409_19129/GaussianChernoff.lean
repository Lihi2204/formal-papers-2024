module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Probability.Distributions.ChiSquaredLimit
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian and Chi-Squared Chernoff Tail Bounds (`arXiv:2409.19129`)

This module formalizes the chi-squared Chernoff upper tail bound, independent multivariate Gaussian
pair-difference laws, spectral Rayleigh bounds for positive semidefinite covariance matrices
(including singular/rank-deficient matrices), and the resulting within-cluster and between-cluster
pairwise squared-distance tail bounds from Yu Zheng, Leo L. Duan, and Arkaprava Roy,
*"Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian Spanning
Forest"* (`arXiv:2409.19129`, `CC0 1.0`).

## Main declarations

* `chiSquaredMeasure_Ioi_le_exp_of_lt`, `tailbound_chiSquared_real`, `tailbound_chiSquared`:
  chi-squared Cramér–Chernoff upper tail bound `P(X > a) ≤ exp (-p / 2 * (a / p - 1 - log (a / p)))`
  for `a > p > 0`.
* `hasLaw_sub_multivariateGaussian`, `hasLaw_sub_sub_multivariateGaussian`,
  `hasLaw_sub_multivariateGaussian_same`: laws of differences of independent multivariate Gaussian
  random vectors with arbitrary positive semidefinite covariances.
* `stdGaussian_map_norm_sq`: squared Euclidean norm of a standard Gaussian vector has law
  `chiSquaredMeasure (Fintype.card ι)`.
* `dotProduct_mulVec_le_largestEigenvalue`, `largestEigenvalue_nonneg`,
  `largestEigenvalue_add_le`, `largestEigenvalue_le_of_dotProduct_le`,
  `norm_toEuclideanCLM_sqrt_sq_eq`: Rayleigh-quotient spectral bounds and matrix square-root norm
  identity for real Hermitian and positive semidefinite matrices.
* `measureReal_multivariateGaussian_zero_norm_sq_gt_le`, `hasLaw_prob_norm_sq_gt_le_exp`:
  Chernoff upper tail bound for `‖Z‖ ^ 2` when `Z ~ N(0, S)` with `S.PosSemidef` and
  `x ⬝ᵥ S *ᵥ x ≤ Λ * ‖x‖ ^ 2`.
* `sub_one_sub_log_ge_half`, `exp_chiSquared_tail_le_exp_div_four`: elementary logarithmic
  comparison `u / 2 ≤ u - 1 - log u` for `u ≥ 6` and its chi-squared tail exponent specialization.
* `withinCluster_gaussian_dist_sq_tail_exact`, `withinCluster_gaussian_dist_sq_tail_exp`,
  `betweenCluster_gaussian_dist_sq_tail_exact`, `betweenCluster_gaussian_dist_sq_tail_exp`:
  exact and simplified exponential upper bounds for within-cluster and between-cluster pairwise
  squared Euclidean distances of independent multivariate Gaussians.
* `singularRankOneCov`, `singularRankOneCov_posSemidef`, `singularRankOneCov_det_eq_zero`,
  `largestEigenvalue_singularRankOneCov`, `singularRankOneCov_gaussian_norm_sq_tail`,
  `singularRankOneCov_withinCluster_tail_exp`: concrete rank-one singular covariance witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Section 4.1 (`main_bj.tex` lines 637–643, `\label{lem:tailbound}`):
  `chiSquaredMeasure_Ioi_le_exp_of_lt`, `tailbound_chiSquared_real`, `tailbound_chiSquared`.
* Supplementary Section S2, Proof of Theorem 4.2 (`main_bj.tex` lines 1762–1804):
  `hasLaw_sub_multivariateGaussian`, `hasLaw_sub_sub_multivariateGaussian`,
  `hasLaw_sub_multivariateGaussian_same`, `measureReal_multivariateGaussian_zero_norm_sq_gt_le`,
  `hasLaw_prob_norm_sq_gt_le_exp`, `withinCluster_gaussian_dist_sq_tail_exact`,
  `withinCluster_gaussian_dist_sq_tail_exp`, `betweenCluster_gaussian_dist_sq_tail_exact`,
  `betweenCluster_gaussian_dist_sq_tail_exp`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2409_19129

/-! ### 1. Chi-Squared Upper Tail (`lem:tailbound`) -/

section ChiSquaredTail

/-- Chi-squared Cramér–Chernoff upper tail bound on `(TauCeti.Probability.chiSquaredMeasure p)`:
for `0 < p` and `p < a`,
`(chiSquaredMeasure p).real (Ioi a) ≤ exp (-p / 2 * (a / p - 1 - log (a / p)))`. -/
theorem chiSquaredMeasure_Ioi_le_exp_of_lt {p a : ℝ} (hp : 0 < p) (ha : p < a) :
    (TauCeti.Probability.chiSquaredMeasure p).real (Set.Ioi a) ≤
      Real.exp (-p / 2 * (a / p - 1 - Real.log (a / p))) := by
  have hε : 0 < a / p - 1 := sub_pos.mpr ((one_lt_div hp).mpr ha)
  have hbound := measureReal_chiSquaredMeasure_Ioi_le_exp hp hε
  have hthresh : (1 + (a / p - 1)) * p = a := by
    have h1 : 1 + (a / p - 1) = a / p := by ring
    rw [h1, div_mul_cancel₀ _ hp.ne']
  have hexp : -p * (a / p - 1 - Real.log (1 + (a / p - 1))) / 2 =
      -p / 2 * (a / p - 1 - Real.log (a / p)) := by
    rw [show (1 : ℝ) + (a / p - 1) = a / p by ring]
    ring
  rwa [hthresh, hexp] at hbound

/-- Real-degree chi-squared upper tail bound: if `X` has law `chiSquaredMeasure p` under `P`
with `0 < p` and `p < a`, then
`P.real {ω | a < X ω} ≤ exp (-p / 2 * (a / p - 1 - log (a / p)))`. -/
theorem tailbound_chiSquared_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hX : HasLaw X (TauCeti.Probability.chiSquaredMeasure p) P)
    {a : ℝ} (ha : p < a) :
    P.real {ω | a < X ω} ≤ Real.exp (-p / 2 * (a / p - 1 - Real.log (a / p))) :=
  (hX.measureReal_eq measurableSet_Ioi).trans_le
    (chiSquaredMeasure_Ioi_le_exp_of_lt hp ha)

/-- Natural-degree chi-squared upper tail bound: if `X` has law `chiSquaredMeasure p` under `P`
with `0 < p` and `(p : ℝ) < a`, then
`P.real {ω | a < X ω} ≤ exp (-p / 2 * (a / p - 1 - log (a / p)))`. -/
theorem tailbound_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : ℕ} (hp : 0 < p)
    (hX : HasLaw X (TauCeti.Probability.chiSquaredMeasure p) P)
    {a : ℝ} (ha : (p : ℝ) < a) :
    P.real {ω | a < X ω} ≤
      Real.exp (-(p : ℝ) / 2 * (a / p - 1 - Real.log (a / p))) :=
  tailbound_chiSquared_real (Nat.cast_pos.mpr hp) hX ha

end ChiSquaredTail

/-! ### 2. Independent Multivariate Gaussian Pair-Difference Laws -/

section GaussianPairDifference

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The difference `Y₁ - Y₂` of two independent multivariate Gaussian random vectors
`Y₁ ~ N(μ₁, S₁)` and `Y₂ ~ N(μ₂, S₂)` has law `N(μ₁ - μ₂, S₁ + S₂)`. -/
theorem hasLaw_sub_multivariateGaussian
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ ι}
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hIndep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (multivariateGaussian μ₁ S₁) P)
    (hY₂ : HasLaw Y₂ (multivariateGaussian μ₂ S₂) P)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    HasLaw (fun ω ↦ Y₁ ω - Y₂ ω) (multivariateGaussian (μ₁ - μ₂) (S₁ + S₂)) P where
  aemeasurable := hY₁.aemeasurable.sub hY₂.aemeasurable
  map_eq := by
    have hP : IsProbabilityMeasure P := hY₁.isProbabilityMeasure
    have hneg_indep : Y₁ ⟂ᵢ[P] (fun ω ↦ -Y₂ ω) :=
      hIndep.comp measurable_id measurable_neg
    refine Measure.ext_of_charFun (funext fun x ↦ ?_)
    have hsub_eq : (fun ω ↦ Y₁ ω - Y₂ ω) = Y₁ + (-Y₂) := rfl
    rw [hsub_eq]
    have hcf := congrFun
      (hneg_indep.charFun_map_add_eq_mul hY₁.aemeasurable hY₂.aemeasurable.neg) x
    rw [Pi.mul_apply, hY₁.map_eq] at hcf
    have hneg_cf : charFun (P.map (-Y₂)) x =
        charFun (multivariateGaussian μ₂ S₂) (-x) := by
      have hsm : (-Y₂) = fun ω ↦ (-1 : ℝ) • Y₂ ω := by
        funext ω; simp
      rw [hsm, charFun_map_smul_comp hY₂.aemeasurable (-1) x, hY₂.map_eq, neg_one_smul]
    rw [hcf, hneg_cf, charFun_multivariateGaussian hS₁ x, charFun_multivariateGaussian hS₂ (-x),
      charFun_multivariateGaussian (hS₁.add hS₂) x, ← Complex.exp_add]
    congr 1
    have hinner : ⟪x, μ₁ - μ₂⟫ = ⟪x, μ₁⟫ - ⟪x, μ₂⟫ := inner_sub_right x μ₁ μ₂
    have hinner_neg : ⟪-x, μ₂⟫ = -⟪x, μ₂⟫ := inner_neg_left x μ₂
    have hquad_neg : (-x).ofLp ⬝ᵥ S₂ *ᵥ (-x).ofLp = x.ofLp ⬝ᵥ S₂ *ᵥ x.ofLp := by
      simp [mulVec_neg]
    have hquad_add : x.ofLp ⬝ᵥ (S₁ + S₂) *ᵥ x.ofLp =
        x.ofLp ⬝ᵥ S₁ *ᵥ x.ofLp + x.ofLp ⬝ᵥ S₂ *ᵥ x.ofLp := by
      rw [add_mulVec, dotProduct_add]
    rw [hinner, hinner_neg, hquad_neg, hquad_add]
    push_cast
    ring

/-- The centered difference `(Y₁ - Y₂) - (μ₁ - μ₂)` of two independent multivariate Gaussian
random vectors `Y₁ ~ N(μ₁, S₁)` and `Y₂ ~ N(μ₂, S₂)` has law `N(0, S₁ + S₂)`. -/
theorem hasLaw_sub_sub_multivariateGaussian
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ ι}
    {μ₁ μ₂ : EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ}
    (hIndep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (multivariateGaussian μ₁ S₁) P)
    (hY₂ : HasLaw Y₂ (multivariateGaussian μ₂ S₂) P)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    HasLaw (fun ω ↦ (Y₁ ω - Y₂ ω) - (μ₁ - μ₂))
      (multivariateGaussian 0 (S₁ + S₂)) P := by
  have hsub := hasLaw_sub_multivariateGaussian hIndep hY₁ hY₂ hS₁ hS₂
  have hshift : HasLaw (fun z : EuclideanSpace ℝ ι ↦ z - (μ₁ - μ₂))
      (multivariateGaussian 0 (S₁ + S₂)) (multivariateGaussian (μ₁ - μ₂) (S₁ + S₂)) := by
    refine ⟨by fun_prop, Measure.ext_of_charFun (funext fun x ↦ ?_)⟩
    have hadd_eq : (fun z : EuclideanSpace ℝ ι ↦ z - (μ₁ - μ₂)) = (· + -(μ₁ - μ₂)) := by
      funext z; exact sub_eq_add_neg z (μ₁ - μ₂)
    rw [hadd_eq, charFun_map_add_const, charFun_multivariateGaussian (hS₁.add hS₂) x,
      charFun_multivariateGaussian (hS₁.add hS₂) x, ← Complex.exp_add]
    congr 1
    rw [inner_zero_right, inner_neg_left, real_inner_comm (μ₁ - μ₂) x]
    push_cast
    ring
  exact hshift.fun_comp hsub

/-- The difference `Y₁ - Y₂` of two independent identically distributed multivariate Gaussian
random vectors `Y₁, Y₂ ~ N(μ, S)` has law `N(0, 2 • S)`. -/
theorem hasLaw_sub_multivariateGaussian_same
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ ι}
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hIndep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (multivariateGaussian μ S) P)
    (hY₂ : HasLaw Y₂ (multivariateGaussian μ S) P)
    (hS : S.PosSemidef) :
    HasLaw (fun ω ↦ Y₁ ω - Y₂ ω) (multivariateGaussian 0 ((2 : ℝ) • S)) P := by
  have hsub := hasLaw_sub_multivariateGaussian hIndep hY₁ hY₂ hS hS
  rwa [sub_self, ← two_smul ℝ S] at hsub

end GaussianPairDifference

/-! ### 3. Spectral Rayleigh Bound and PSD Gaussian Norm-Squared Chernoff Tail -/

section SpectralRayleigh

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_self_eq_norm_sq (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

variable [DecidableEq ι]

/-- Rayleigh quotient upper bound: for any Hermitian real matrix `S` on a nonempty finite index
type, `x ⬝ᵥ S *ᵥ x ≤ largestEigenvalue hS * ‖x‖ ^ 2`. -/
theorem dotProduct_mulVec_le_largestEigenvalue [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ S *ᵥ x.ofLp ≤ Matrix.largestEigenvalue hS * ‖x‖ ^ 2 := by
  let U : Matrix ι ι ℝ := hS.eigenvectorUnitary
  let y : ι → ℝ := (star U) *ᵥ x.ofLp
  have hUs : Uᵀ = star U := by simp [Matrix.star_eq_conjTranspose]
  have hsUt : (star U)ᵀ = U := by simp [Matrix.star_eq_conjTranspose]
  have hspec : S = U * Matrix.diagonal hS.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hS.spectral_theorem
  have hquad : x.ofLp ⬝ᵥ S *ᵥ x.ofLp = ∑ k, hS.eigenvalues k * (y k) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hUs,
      ← mulVec_mulVec]
    simp [y, dotProduct, mulVec_diagonal, sq, mul_left_comm]
  have hnorm_y : ∑ k, (y k) ^ 2 = ‖x‖ ^ 2 := by
    have hdot : y ⬝ᵥ y = x.ofLp ⬝ᵥ x.ofLp := by
      dsimp only [y]
      rw [dotProduct_mulVec, ← mulVec_transpose, hsUt, mulVec_mulVec,
        ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mulVec]
    rw [← dotProduct_self_eq_norm_sq, ← hdot]
    simp [dotProduct, sq]
  rw [hquad, ← hnorm_y, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_le : hS.eigenvalues k ≤ Matrix.largestEigenvalue hS := by
    rw [Matrix.largestEigenvalue_def]
    exact hS.eigenvalues₀_antitone (Fin.zero_le _)
  exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)

/-- The largest eigenvalue of a positive semidefinite real matrix on a nonempty finite index type
is nonnegative. -/
theorem largestEigenvalue_nonneg [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    0 ≤ Matrix.largestEigenvalue hS.isHermitian := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [Matrix.largestEigenvalue_def]
  exact (hS.eigenvalues_nonneg i₀).trans (hS.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))

/-- Weyl's subadditivity for the largest eigenvalue of Hermitian real matrices:
`largestEigenvalue (hA.add hB) ≤ largestEigenvalue hA + largestEigenvalue hB`. -/
theorem largestEigenvalue_add_le [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Matrix.largestEigenvalue (hA.add hB) ≤
      Matrix.largestEigenvalue hA + Matrix.largestEigenvalue hB := by
  rw [Matrix.largestEigenvalue_def, Matrix.largestEigenvalue_def, Matrix.largestEigenvalue_def]
  exact hA.eigenvalues₀_add_le hB (k := ⟨0, Fintype.card_pos⟩) (by simp)

/-- Upper bound on `largestEigenvalue hS` from a Rayleigh quotient bound
`x ⬝ᵥ S *ᵥ x ≤ c * ‖x‖ ^ 2`. -/
theorem largestEigenvalue_le_of_dotProduct_le [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {c : ℝ}
    (hc : ∀ x : EuclideanSpace ℝ ι, x.ofLp ⬝ᵥ S *ᵥ x.ofLp ≤ c * ‖x‖ ^ 2) :
    Matrix.largestEigenvalue hS ≤ c := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let v : EuclideanSpace ℝ ι := hS.eigenvectorBasis (e k₀)
  have hv_norm : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.1 (e k₀)
  have hv_eig : S *ᵥ v.ofLp = Matrix.largestEigenvalue hS • v.ofLp := by
    have hmul := hS.mulVec_eigenvectorBasis (e k₀)
    have heig : hS.eigenvalues (e k₀) = Matrix.largestEigenvalue hS := by
      rw [Matrix.largestEigenvalue_def, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
    simpa only [v, heig] using hmul
  have hv_ray : v.ofLp ⬝ᵥ S *ᵥ v.ofLp = Matrix.largestEigenvalue hS := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq, hv_norm,
      one_pow, mul_one]
  have hv_le := hc v
  rw [hv_ray, hv_norm, one_pow, mul_one] at hv_le
  exact hv_le

/-- For any positive semidefinite real matrix `S`,
`‖toEuclideanCLM (CFC.sqrt S) x‖ ^ 2 = x ⬝ᵥ S *ᵥ x`. -/
theorem norm_toEuclideanCLM_sqrt_sq_eq
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ ^ 2 = x.ofLp ⬝ᵥ S *ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
    IsSelfAdjoint.adjoint_eq ((CFC.sqrt_nonneg S).isSelfAdjoint.map _),
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.inner_toEuclideanCLM]

end SpectralRayleigh

section GaussianNormTail

/-- The squared Euclidean norm of a standard Gaussian vector on `EuclideanSpace ℝ ι` has
chi-squared law with `Fintype.card ι` degrees of freedom. -/
theorem stdGaussian_map_norm_sq {ι : Type*} [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun w ↦ ‖w‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (Fintype.card ι) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun w : EuclideanSpace ℝ ι ↦ ‖w‖ ^ 2) ∘ (WithLp.toLp 2) =
      fun y : ι → ℝ ↦ ∑ i, y i ^ 2 := by
    funext y
    exact EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)
  rw [hcomp]
  simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := ι) (1 : NNReal)

/-- Norm-squared Chernoff upper tail bound for centered multivariate Gaussian measures with
arbitrary positive semidefinite covariance `S` (not requiring invertibility) bounded above in
quadratic form by `Λ`. -/
theorem measureReal_multivariateGaussian_zero_norm_sq_gt_le
    {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {Λ : ℝ} (hΛPos : 0 < Λ)
    (hΛ : ∀ x : EuclideanSpace ℝ (Fin p), x.ofLp ⬝ᵥ S *ᵥ x.ofLp ≤ Λ * ‖x‖ ^ 2)
    {t : ℝ} (ht : (p : ℝ) * Λ < t) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).real {x | t < ‖x‖ ^ 2} ≤
      Real.exp (-(p : ℝ) / 2 * (t / ((p : ℝ) * Λ) - 1 - Real.log (t / ((p : ℝ) * Λ)))) := by
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S]
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ (Fin p) | t < ‖x‖ ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [map_measureReal_apply (by fun_prop) hmeas_set]
  have hsub :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) ⁻¹'
          {x : EuclideanSpace ℝ (Fin p) | t < ‖x‖ ^ 2} ⊆
        {w : EuclideanSpace ℝ (Fin p) | t / Λ < ‖w‖ ^ 2} := by
    intro w hw
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hw ⊢
    rw [norm_toEuclideanCLM_sqrt_sq_eq hS w] at hw
    exact (div_lt_iff₀ hΛPos).mpr (by linarith [hΛ w])
  have hmono : (stdGaussian (EuclideanSpace ℝ (Fin p))).real
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) ⁻¹'
        {x : EuclideanSpace ℝ (Fin p) | t < ‖x‖ ^ 2}) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin p))).real
        {w : EuclideanSpace ℝ (Fin p) | t / Λ < ‖w‖ ^ 2} :=
    measureReal_mono hsub
  have hchi : (stdGaussian (EuclideanSpace ℝ (Fin p))).real
      {w : EuclideanSpace ℝ (Fin p) | t / Λ < ‖w‖ ^ 2} =
      (TauCeti.Probability.chiSquaredMeasure p).real (Set.Ioi (t / Λ)) := by
    have hcard : (Fintype.card (Fin p) : ℝ) = p := by simp
    rw [← hcard, ← stdGaussian_map_norm_sq, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    rfl
  have htail := chiSquaredMeasure_Ioi_le_exp_of_lt (Nat.cast_pos.mpr hp)
    ((lt_div_iff₀ hΛPos).mpr ht)
  rw [div_div, mul_comm Λ (p : ℝ)] at htail
  exact hmono.trans (hchi ▸ htail)

/-- Norm-squared Chernoff upper tail bound for a random vector `Z` with centered multivariate
Gaussian law `N(0, S)`, where `S` is positive semidefinite with `x ⬝ᵥ S *ᵥ x ≤ Λ * ‖x‖ ^ 2`. -/
theorem hasLaw_prob_norm_sq_gt_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {Z : Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P)
    {Λ : ℝ} (hΛPos : 0 < Λ)
    (hΛ : ∀ x : EuclideanSpace ℝ (Fin p), x.ofLp ⬝ᵥ S *ᵥ x.ofLp ≤ Λ * ‖x‖ ^ 2)
    {t : ℝ} (ht : (p : ℝ) * Λ < t) :
    P.real {ω | t < ‖Z ω‖ ^ 2} ≤
      Real.exp (-(p : ℝ) / 2 * (t / ((p : ℝ) * Λ) - 1 - Real.log (t / ((p : ℝ) * Λ)))) :=
  (hZ.measureReal_eq (measurableSet_lt measurable_const (by fun_prop))).trans_le
    (measureReal_multivariateGaussian_zero_norm_sq_gt_le hp hS hΛPos hΛ ht)

end GaussianNormTail

/-! ### 4. Within-Cluster and Between-Cluster Gaussian Pair-Difference Bounds -/

section ExponentialSimplification

/-- Elementary logarithmic inequality `u / 2 ≤ u - 1 - log u` for `u ≥ 6`. -/
theorem sub_one_sub_log_ge_half {u : ℝ} (hu : 6 ≤ u) :
    u / 2 ≤ u - 1 - Real.log u := by
  let f : ℝ → ℝ := fun x ↦ x / 2 - 1 - Real.log x
  have hderiv : ∀ x ∈ Set.Ici (2 : ℝ), HasDerivAt f (1 / 2 - x⁻¹) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
    exact (((hasDerivAt_id' x).div_const 2).sub_const 1).sub (hasDerivAt_log hx_pos.ne')
      |>.congr_deriv (by ring)
  have hmono : f 6 ≤ f u := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (2 : ℝ))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx2 : (2 : ℝ) ≤ x := interior_subset hx
      have hinv : x⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx2
      linarith)
    (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hu
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    have he := Real.exp_one_gt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog6 : Real.log 6 < 2 := by
    have hlt := Real.log_lt_log (by norm_num) hexp2
    rwa [Real.log_exp] at hlt
  have hf6 : 0 ≤ f 6 := by
    dsimp only [f]
    linarith
  have hfu : 0 ≤ f u := hf6.trans hmono
  dsimp only [f] at hfu
  linarith

/-- Simplifies the chi-squared Chernoff exponent to `exp (-t / (4 * Λ))` when `6 * p * Λ ≤ t`. -/
theorem exp_chiSquared_tail_le_exp_div_four {p Λ t : ℝ} (hp : 0 < p) (hΛ : 0 < Λ)
    (ht : 6 * p * Λ ≤ t) :
    Real.exp (-p / 2 * (t / (p * Λ) - 1 - Real.log (t / (p * Λ)))) ≤
      Real.exp (-t / (4 * Λ)) := by
  have hpΛ : 0 < p * Λ := mul_pos hp hΛ
  have hu : 6 ≤ t / (p * Λ) := (le_div_iff₀ hpΛ).mpr (by linarith)
  have hsub := sub_one_sub_log_ge_half hu
  have hmul : -p / 2 * (t / (p * Λ) - 1 - Real.log (t / (p * Λ))) ≤
      -p / 2 * (t / (p * Λ) / 2) :=
    mul_le_mul_of_nonpos_left hsub (by linarith)
  have hsimp : -p / 2 * (t / (p * Λ) / 2) = -t / (4 * Λ) := by
    field_simp [hp.ne', hΛ.ne']
    ring
  exact Real.exp_le_exp.mpr (hmul.trans_eq hsimp)

end ExponentialSimplification

section GaussianPairTails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exact chi-squared Chernoff upper bound for the within-cluster pairwise squared distance
`‖Y₁ - Y₂‖ ^ 2` of two independent draws from `N(μ, S)` when `2 * p * Λ < b`. -/
theorem withinCluster_gaussian_dist_sq_tail_exact
    {p : ℕ} [Nonempty (Fin p)]
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    {Λ b : ℝ}
    (hΛPos : 0 < Λ) (hS : S.PosSemidef)
    (hSLe : Matrix.largestEigenvalue hS.isHermitian ≤ Λ)
    (hIndep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (multivariateGaussian μ S) P)
    (hY₂ : HasLaw Y₂ (multivariateGaussian μ S) P)
    (hb : 2 * (p : ℝ) * Λ < b) :
    P.real {ω | b < ‖Y₁ ω - Y₂ ω‖ ^ 2} ≤
      Real.exp (-(p : ℝ) / 2 *
        (b / (2 * (p : ℝ) * Λ) - 1 - Real.log (b / (2 * (p : ℝ) * Λ)))) := by
  have hp : 0 < p := Fin.pos_iff_nonempty.mpr inferInstance
  have hsub := hasLaw_sub_multivariateGaussian_same hIndep hY₁ hY₂ hS
  have h2S : ((2 : ℝ) • S).PosSemidef := hS.smul (by norm_num)
  have hray : ∀ x : EuclideanSpace ℝ (Fin p),
      x.ofLp ⬝ᵥ ((2 : ℝ) • S) *ᵥ x.ofLp ≤ (2 * Λ) * ‖x‖ ^ 2 := fun x ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hle := dotProduct_mulVec_le_largestEigenvalue hS.isHermitian x
    have hle' : Matrix.largestEigenvalue hS.isHermitian * ‖x‖ ^ 2 ≤ Λ * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hSLe (sq_nonneg _)
    linarith
  have htail := hasLaw_prob_norm_sq_gt_le_exp hp h2S hsub (by positivity : 0 < 2 * Λ) hray
    (by linarith : (p : ℝ) * (2 * Λ) < b)
  simpa only [show (p : ℝ) * (2 * Λ) = 2 * (p : ℝ) * Λ by ring] using htail

/-- Simplified exponential upper bound `exp (-b / (8 * Λ))` for the within-cluster pairwise
squared distance `‖Y₁ - Y₂‖ ^ 2` of two independent draws from `N(μ, S)` when
`12 * p * Λ ≤ b`. -/
theorem withinCluster_gaussian_dist_sq_tail_exp
    {p : ℕ} [Nonempty (Fin p)]
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    {Λ b : ℝ}
    (hΛPos : 0 < Λ) (hS : S.PosSemidef)
    (hSLe : Matrix.largestEigenvalue hS.isHermitian ≤ Λ)
    (hIndep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (multivariateGaussian μ S) P)
    (hY₂ : HasLaw Y₂ (multivariateGaussian μ S) P)
    (hb : 12 * (p : ℝ) * Λ ≤ b) :
    P.real {ω | b < ‖Y₁ ω - Y₂ ω‖ ^ 2} ≤ Real.exp (-b / (8 * Λ)) := by
  have hp : 0 < p := Fin.pos_iff_nonempty.mpr inferInstance
  have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hb_gt : 2 * (p : ℝ) * Λ < b := by nlinarith
  have hexact := withinCluster_gaussian_dist_sq_tail_exact
    hΛPos hS hSLe hIndep hY₁ hY₂ hb_gt
  have hsimp := exp_chiSquared_tail_le_exp_div_four hp_real (by positivity : 0 < 2 * Λ)
    (by linarith : 6 * (p : ℝ) * (2 * Λ) ≤ b)
  rw [show (p : ℝ) * (2 * Λ) = 2 * (p : ℝ) * Λ by ring,
    show -b / (4 * (2 * Λ)) = -b / (8 * Λ) by ring] at hsimp
  exact hexact.trans hsimp

/-- Exact chi-squared Chernoff upper bound for the between-cluster pairwise squared distance
`‖Y₁ - Y₂‖ ^ 2 < a` of independent draws `Y₁ ~ N(μ₁, S₁)` and `Y₂ ~ N(μ₂, S₂)` separated by
`0 ≤ D ≤ ‖μ₁ - μ₂‖`, when `16 * a ≤ D ^ 2` and `4 * p * Λ < D ^ 2`. -/
theorem betweenCluster_gaussian_dist_sq_tail_exact
    {p : ℕ} [Nonempty (Fin p)]
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin p)}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    {Λ D a : ℝ}
    (hΛPos : 0 < Λ)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hS₁Le : Matrix.largestEigenvalue hS₁.isHermitian ≤ Λ)
    (hS₂Le : Matrix.largestEigenvalue hS₂.isHermitian ≤ Λ)
    (hIndep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (multivariateGaussian μ₁ S₁) P)
    (hY₂ : HasLaw Y₂ (multivariateGaussian μ₂ S₂) P)
    (hDNonneg : 0 ≤ D) (hD : D ≤ ‖μ₁ - μ₂‖)
    (ha : 16 * a ≤ D ^ 2)
    (hDGt : 4 * (p : ℝ) * Λ < D ^ 2) :
    P.real {ω | ‖Y₁ ω - Y₂ ω‖ ^ 2 < a} ≤
      Real.exp (-(p : ℝ) / 2 *
        (D ^ 2 / (4 * (p : ℝ) * Λ) - 1 - Real.log (D ^ 2 / (4 * (p : ℝ) * Λ)))) := by
  have hp : 0 < p := Fin.pos_iff_nonempty.mpr inferInstance
  have hP : IsProbabilityMeasure P := hY₁.isProbabilityMeasure
  have hsub := hasLaw_sub_sub_multivariateGaussian hIndep hY₁ hY₂ hS₁ hS₂
  have hS_sum : (S₁ + S₂).PosSemidef := hS₁.add hS₂
  have heig_sum : Matrix.largestEigenvalue (hS₁.isHermitian.add hS₂.isHermitian) ≤ 2 * Λ :=
    (largestEigenvalue_add_le hS₁.isHermitian hS₂.isHermitian).trans
      (by linarith)
  have hray : ∀ x : EuclideanSpace ℝ (Fin p),
      x.ofLp ⬝ᵥ (S₁ + S₂) *ᵥ x.ofLp ≤ (2 * Λ) * ‖x‖ ^ 2 := fun x ↦ by
    have hle := dotProduct_mulVec_le_largestEigenvalue
      (hS₁.isHermitian.add hS₂.isHermitian) x
    have hle' : Matrix.largestEigenvalue (hS₁.isHermitian.add hS₂.isHermitian) * ‖x‖ ^ 2 ≤
        (2 * Λ) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right heig_sum (sq_nonneg _)
    exact hle.trans hle'
  have hincl : {ω | ‖Y₁ ω - Y₂ ω‖ ^ 2 < a} ⊆
      {ω | D ^ 2 / 2 < ‖(Y₁ ω - Y₂ ω) - (μ₁ - μ₂)‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hlt_sq : ‖Y₁ ω - Y₂ ω‖ ^ 2 < (D / 4) ^ 2 := by linarith
    have hlt_norm : ‖Y₁ ω - Y₂ ω‖ < D / 4 := by
      by_contra hge
      push Not at hge
      have hsq : (D / 4) ^ 2 ≤ ‖Y₁ ω - Y₂ ω‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) hge 2
      linarith
    have htri : ‖μ₁ - μ₂‖ ≤ ‖(Y₁ ω - Y₂ ω) - (μ₁ - μ₂)‖ + ‖Y₁ ω - Y₂ ω‖ := by
      calc ‖μ₁ - μ₂‖ = ‖((μ₁ - μ₂) - (Y₁ ω - Y₂ ω)) + (Y₁ ω - Y₂ ω)‖ := by
              rw [sub_add_cancel]
        _ ≤ ‖(μ₁ - μ₂) - (Y₁ ω - Y₂ ω)‖ + ‖Y₁ ω - Y₂ ω‖ := norm_add_le _ _
        _ = ‖(Y₁ ω - Y₂ ω) - (μ₁ - μ₂)‖ + ‖Y₁ ω - Y₂ ω‖ := by rw [norm_sub_rev]
    have hdiff_gt : 3 * D / 4 < ‖(Y₁ ω - Y₂ ω) - (μ₁ - μ₂)‖ := by linarith
    have hsq_gt : (3 * D / 4) ^ 2 < ‖(Y₁ ω - Y₂ ω) - (μ₁ - μ₂)‖ ^ 2 := by
      nlinarith [norm_nonneg ((Y₁ ω - Y₂ ω) - (μ₁ - μ₂))]
    have hhalf_le : D ^ 2 / 2 ≤ (3 * D / 4) ^ 2 := by nlinarith
    exact hhalf_le.trans_lt hsq_gt
  have hmono : P.real {ω | ‖Y₁ ω - Y₂ ω‖ ^ 2 < a} ≤
      P.real {ω | D ^ 2 / 2 < ‖(Y₁ ω - Y₂ ω) - (μ₁ - μ₂)‖ ^ 2} :=
    measureReal_mono hincl
  have htail := hasLaw_prob_norm_sq_gt_le_exp hp hS_sum hsub (by positivity : 0 < 2 * Λ) hray
    (by linarith : (p : ℝ) * (2 * Λ) < D ^ 2 / 2)
  have hrat : (D ^ 2 / 2) / ((p : ℝ) * (2 * Λ)) = D ^ 2 / (4 * (p : ℝ) * Λ) := by
    field_simp
    ring
  rw [hrat] at htail
  exact hmono.trans htail

/-- Simplified exponential upper bound `exp (-D ^ 2 / (16 * Λ))` for the between-cluster pairwise
squared distance `‖Y₁ - Y₂‖ ^ 2 < a` of independent draws `Y₁ ~ N(μ₁, S₁)` and
`Y₂ ~ N(μ₂, S₂)` separated by `0 ≤ D ≤ ‖μ₁ - μ₂‖`, when `16 * a ≤ D ^ 2` and
`24 * p * Λ ≤ D ^ 2`. -/
theorem betweenCluster_gaussian_dist_sq_tail_exp
    {p : ℕ} [Nonempty (Fin p)]
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin p)}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    {Λ D a : ℝ}
    (hΛPos : 0 < Λ)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hS₁Le : Matrix.largestEigenvalue hS₁.isHermitian ≤ Λ)
    (hS₂Le : Matrix.largestEigenvalue hS₂.isHermitian ≤ Λ)
    (hIndep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (multivariateGaussian μ₁ S₁) P)
    (hY₂ : HasLaw Y₂ (multivariateGaussian μ₂ S₂) P)
    (hDNonneg : 0 ≤ D) (hD : D ≤ ‖μ₁ - μ₂‖)
    (ha : 16 * a ≤ D ^ 2)
    (hDGe : 24 * (p : ℝ) * Λ ≤ D ^ 2) :
    P.real {ω | ‖Y₁ ω - Y₂ ω‖ ^ 2 < a} ≤ Real.exp (-D ^ 2 / (16 * Λ)) := by
  have hp : 0 < p := Fin.pos_iff_nonempty.mpr inferInstance
  have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hDGt : 4 * (p : ℝ) * Λ < D ^ 2 := by nlinarith
  have hexact := betweenCluster_gaussian_dist_sq_tail_exact
    hΛPos hS₁ hS₂ hS₁Le hS₂Le hIndep hY₁ hY₂ hDNonneg hD ha hDGt
  have hsimp := exp_chiSquared_tail_le_exp_div_four hp_real (by positivity : 0 < 2 * Λ)
    (by linarith : 6 * (p : ℝ) * (2 * Λ) ≤ D ^ 2 / 2)
  have hrat : (D ^ 2 / 2) / ((p : ℝ) * (2 * Λ)) = D ^ 2 / (4 * (p : ℝ) * Λ) := by
    field_simp
    ring
  have hrat2 : -(D ^ 2 / 2) / (4 * (2 * Λ)) = -D ^ 2 / (16 * Λ) := by
    field_simp
    ring
  rw [hrat, hrat2] at hsimp
  exact hexact.trans hsimp

end GaussianPairTails

/-! ### 5. Concrete Singular Rank-One Covariance Witness on `EuclideanSpace ℝ (Fin 2)` -/

section SingularWitness

/-- Rank-one singular covariance matrix `diag(1, 0)` on `Fin 2`. -/
def singularRankOneCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0)

theorem singularRankOneCov_def :
    singularRankOneCov = Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) :=
  rfl

@[simp, grind =]
theorem singularRankOneCov_apply (i j : Fin 2) :
    singularRankOneCov i j = if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := rfl

private lemma singularRankOneCov_eq_diagonal :
    singularRankOneCov = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- `singularRankOneCov` is positive semidefinite even though it is singular. -/
theorem singularRankOneCov_posSemidef : singularRankOneCov.PosSemidef := by
  rw [singularRankOneCov_eq_diagonal]
  refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
  fin_cases i <;> norm_num

/-- `singularRankOneCov` is singular (`det = 0`), witnessing that positive definiteness is not
needed for the Gaussian Chernoff bounds. -/
theorem singularRankOneCov_det_eq_zero : singularRankOneCov.det = 0 := by
  rw [Matrix.det_fin_two]
  simp

/-- The largest eigenvalue of `singularRankOneCov` equals `1`. -/
theorem largestEigenvalue_singularRankOneCov :
    Matrix.largestEigenvalue singularRankOneCov_posSemidef.isHermitian = 1 := by
  refine le_antisymm ?_ ?_
  · refine largestEigenvalue_le_of_dotProduct_le singularRankOneCov_posSemidef.isHermitian
      fun x ↦ ?_
    have hdot : x.ofLp ⬝ᵥ singularRankOneCov *ᵥ x.ofLp = (x 0) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, sq]
    have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hdot, hnorm]
    linarith [sq_nonneg (x 1)]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    have hdot : e₀.ofLp ⬝ᵥ singularRankOneCov *ᵥ e₀.ofLp = 1 := by
      simp [e₀, dotProduct, mulVec]
    have hle := dotProduct_mulVec_le_largestEigenvalue
      singularRankOneCov_posSemidef.isHermitian e₀
    rw [hdot, he₀_norm, one_pow, mul_one] at hle
    exact hle

/-- Singular rank-one Gaussian norm-squared tail bound on `EuclideanSpace ℝ (Fin 2)`: even though
`singularRankOneCov` has determinant `0`, `N(0, singularRankOneCov)` satisfies the chi-squared
Chernoff tail bound for every `t > 2`. -/
theorem singularRankOneCov_gaussian_norm_sq_tail {t : ℝ} (ht : 2 < t) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) singularRankOneCov).real
        {x | t < ‖x‖ ^ 2} ≤
      Real.exp (-(t / 2 - 1 - Real.log (t / 2))) := by
  have hray : ∀ x : EuclideanSpace ℝ (Fin 2),
      x.ofLp ⬝ᵥ singularRankOneCov *ᵥ x.ofLp ≤ (1 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    have hle := dotProduct_mulVec_le_largestEigenvalue
      singularRankOneCov_posSemidef.isHermitian x
    rwa [largestEigenvalue_singularRankOneCov] at hle
  have ht' : ((2 : ℕ) : ℝ) * 1 < t := by norm_num; exact ht
  have htail := measureReal_multivariateGaussian_zero_norm_sq_gt_le (p := 2) (by norm_num)
    singularRankOneCov_posSemidef zero_lt_one hray ht'
  simpa [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
    show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] using htail

/-- Singular rank-one within-cluster pair-difference witness on `EuclideanSpace ℝ (Fin 2)`:
for independent `Y₁, Y₂ ~ N(μ, singularRankOneCov)` and `b ≥ 24`,
`P.real {ω | b < ‖Y₁ ω - Y₂ ω‖ ^ 2} ≤ exp (-b / 8)`. -/
theorem singularRankOneCov_withinCluster_tail_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin 2)} {μ : EuclideanSpace ℝ (Fin 2)}
    (hIndep : IndepFun Y₁ Y₂ P)
    (hY₁ : HasLaw Y₁ (multivariateGaussian μ singularRankOneCov) P)
    (hY₂ : HasLaw Y₂ (multivariateGaussian μ singularRankOneCov) P)
    {b : ℝ} (hb : 24 ≤ b) :
    P.real {ω | b < ‖Y₁ ω - Y₂ ω‖ ^ 2} ≤ Real.exp (-b / 8) := by
  have hb' : 12 * ((2 : ℕ) : ℝ) * 1 ≤ b := by norm_num; exact hb
  have htail := withinCluster_gaussian_dist_sq_tail_exp (p := 2) (Λ := 1)
    zero_lt_one singularRankOneCov_posSemidef
    largestEigenvalue_singularRankOneCov.le hIndep hY₁ hY₂ hb'
  simpa [show (8 : ℝ) * 1 = 8 by norm_num] using htail

end SingularWitness

end Papers.arxiv_2409_19129

end
