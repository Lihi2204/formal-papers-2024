module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Mohamed Adil, Jon Cockayne,
   "Calibrated Computation-Aware Gaussian Processes", arXiv:2410.08796 (v1),
   https://arxiv.org/abs/2410.08796v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import PaperLib.Statistics.Bayesian.StrongCalibration
public import PaperLib.Statistics.GaussianProcess.Calibration
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.Probability.Distributions.GaussianSum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Process Observation Model, Reparameterization, Bayesian PLS, and CAGP Marginalization

This module formalizes the Gaussian process observation model, exact GP posterior, Bayesian
probabilistic linear solver (PLS), computation-aware GP (CAGP) marginalization, and
reparameterized observation model from `arXiv:2410.08796v1` (Sections 2.1, 2.2, and 3), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_08796.vecOn`, `gramMatrix`, `gramian`, `vStar`, `gpPostMean`, `gpPostCov`:
  exact GP Gramian, reparameterized linear system `G v⋆ = b`, and GP posterior mean/covariance.
* `Papers.arxiv_2410_08796.bplsDowndate`, `bplsMean`, `bplsCov`: Bayesian PLS posterior under the
  inverse prior and its strong calibration (`isStronglyCalibrated_bpls`).
* `Papers.arxiv_2410_08796.cagpMean`, `cagpCov`, `cagpAlgorithm`: marginalized CAGP posterior,
  `G⁻¹` cancellation (`cagpCov_eq_gpPostCov_add`), Loewner dominance (`gpPostCov_le_cagpCov`),
  and kernel marginalization (`bind_gpPosterior_eq_cagp`).
* `Papers.arxiv_2410_08796.prop_reparam_obs_model`, `corr_cagp_req_prior`: joint Gaussian law of
  `(f(X'), v)`, inverse prior law `v ~ N(0, G⁻¹)`, regression residual independence, and regular
  conditional distribution equivalence `f(X') | y = f(X') | v`.

## Source correspondence

* `main.tex` (`arXiv:2410.08796v1`):
  * `\label{eq:gp_posterior}`,
    `\label{eq:the_system}`: `gpPostMean`, `gpPostCov`, `gramian_toEuclideanLin_vStar`,
    `gpPostMean_eq_simpleKrigingPredMean`.
  * `\label{eq:pls_posterior}`, `\label{eq:pls_dd}`:
    `bplsDowndate`, `bplsMean`, `bplsCov`, `isStronglyCalibrated_bpls`.
  * `\label{eq:cagp_req_posterior}`,
    `\label{alg:cagp}`: `cagpMean`, `cagpCov`, `cagpAlgorithm`, `cagpCov_eq_gpPostCov_add`,
    `gpPostCov_le_cagpCov`, `bind_gpPosterior_eq_cagp`.
  * `\label{prop:reparam_obs_model}`: `prop_reparam_obs_model`, `hasLaw_fX'_v`,
    `reparamNoise_hasLaw`.
  * `\label{corr:cagp_req_prior}`: `corr_cagp_req_prior`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2410_08796

/-! ### 1. Gaussian Process Observation Model and Exact Posterior -/

section GpPosterior

variable {𝒟 ι κ r : Type*}

/-- Evaluation vector of a scalar function `m : 𝒟 → ℝ` on finite sample sites `X : ι → 𝒟`
in `EuclideanSpace ℝ ι`. -/
@[expose] def vecOn (m : 𝒟 → ℝ) (X : ι → 𝒟) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ m (X i))

/-- Unfolding equation for `vecOn`. -/
theorem vecOn_def (m : 𝒟 → ℝ) (X : ι → 𝒟) :
    vecOn m X = WithLp.toLp 2 (fun i ↦ m (X i)) :=
  rfl

/-- Coordinate evaluation of `vecOn`. -/
@[simp]
theorem vecOn_apply (m : 𝒟 → ℝ) (X : ι → 𝒟) (i : ι) :
    vecOn m X i = m (X i) :=
  rfl

/-- Cross-Gram matrix `K(X, X') = (k (X i) (X' j))_{i, j}` of a scalar kernel `k`. -/
@[expose] def gramMatrix (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ k (X i) (X' j)

/-- Unfolding equation for `gramMatrix`. -/
theorem gramMatrix_def (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟) :
    gramMatrix k X X' = Matrix.of fun i j ↦ k (X i) (X' j) :=
  rfl

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp]
theorem gramMatrix_apply (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟) (i : ι) (j : κ) :
    gramMatrix k X X' i j = k (X i) (X' j) :=
  rfl

/-- Transposition of `gramMatrix` under a symmetric covariance kernel. -/
theorem transpose_gramMatrix {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X : ι → 𝒟) (X' : κ → 𝒟) :
    (gramMatrix k X X')ᵀ = gramMatrix k X' X := by
  ext j i
  exact hk.symm (X i) (X' j)

/-- Regularized training Gramian `G = K(X, X) + σ^2 I` as `ProbabilityTheory.nuggetMatrix`. -/
@[expose] def gramian [DecidableEq ι] (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (σ : ℝ) : Matrix ι ι ℝ :=
  nuggetMatrix (gramMatrix k X X) (σ ^ 2)

/-- Unfolding equation for `gramian`. -/
theorem gramian_def [DecidableEq ι] (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (σ : ℝ) :
    gramian k X σ = nuggetMatrix (gramMatrix k X X) (σ ^ 2) :=
  rfl

/-- Entrywise evaluation of `gramian`. -/
@[simp]
theorem gramian_apply [DecidableEq ι] (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (σ : ℝ) (i j : ι) :
    gramian k X σ i j = gramMatrix k X X i j + σ ^ 2 * (1 : Matrix ι ι ℝ) i j :=
  rfl

/-- A covariance kernel yields a positive-semidefinite nodal Gram matrix `gramMatrix k X X` even
with repeated sites. -/
theorem posSemidef_gramMatrix [Finite ι] {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X : ι → 𝒟) :
    (gramMatrix k X X).PosSemidef := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  exact (hk.comp X Finset.univ).submatrix fun i : ι ↦ ⟨i, Finset.mem_univ i⟩

/-- For any covariance kernel `k` and nonzero observation noise `σ ≠ 0`, `gramian k X σ` is
strictly positive definite. -/
theorem posDef_gramian [Finite ι] [DecidableEq ι] {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X : ι → 𝒟) {σ : ℝ} (hσ : σ ≠ 0) :
    (gramian k X σ).PosDef := by
  rw [gramian_def]
  exact posDef_nuggetMatrix_of_posSemidef (posSemidef_gramMatrix hk X) (sq_pos_of_ne_zero hσ)

private lemma posSemidef_fromBlocks_topLeft_smul_one {ι κ : Type*}
    [Finite ι] [DecidableEq ι] [Finite κ] (σ : ℝ) :
    (Matrix.fromBlocks (σ ^ 2 • (1 : Matrix ι ι ℝ)) (0 : Matrix ι κ ℝ)
      (0 : Matrix κ ι ℝ) (0 : Matrix κ κ ℝ)).PosSemidef := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Fintype κ := Fintype.ofFinite κ
  let E : Matrix (ι ⊕ κ) ι ℝ := Matrix.fromRows (1 : Matrix ι ι ℝ) (0 : Matrix κ ι ℝ)
  have hcov : E * (σ ^ 2 • (1 : Matrix ι ι ℝ)) * Eᵀ =
      Matrix.fromBlocks (σ ^ 2 • (1 : Matrix ι ι ℝ)) (0 : Matrix ι κ ℝ)
        (0 : Matrix κ ι ℝ) (0 : Matrix κ κ ℝ) := by
    dsimp only [E]
    rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_zero]
    ext (a | a) (b | b) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← hcov]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.one.smul (sq_nonneg σ)).mul_mul_conjTranspose_same E

variable [Fintype ι] [DecidableEq ι]

/-- Reparameterized representer weights `v⋆ = G⁻¹ (y - m₀(X))`. -/
@[expose] def vStar (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (m₀ : 𝒟 → ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (gramian k X σ)⁻¹.toEuclideanLin (y - vecOn m₀ X)

/-- Unfolding equation for `vStar`. -/
theorem vStar_def (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (m₀ : 𝒟 → ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ ι) :
    vStar k X m₀ σ y = (gramian k X σ)⁻¹.toEuclideanLin (y - vecOn m₀ X) :=
  rfl

/-- Coordinatewise evaluation of `vStar`. -/
@[simp]
theorem vStar_apply (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (m₀ : 𝒟 → ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ ι) (i : ι) :
    vStar k X m₀ σ y i = ((gramian k X σ)⁻¹ *ᵥ (y.ofLp - (vecOn m₀ X).ofLp)) i := by
  simp [vStar_def, Matrix.toLpLin_apply]

/-- Linear system equation `G v⋆ = y - m₀(X)`. -/
theorem gramian_toEuclideanLin_vStar {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X : ι → 𝒟) (m₀ : 𝒟 → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ ι) :
    (gramian k X σ).toEuclideanLin (vStar k X m₀ σ y) = y - vecOn m₀ X := by
  have hG : (gramian k X σ).PosDef := posDef_gramian hk X hσ
  have hdet : IsUnit (gramian k X σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hcomp := DFunLike.congr_fun
    (Matrix.toLpLin_mul 2 2 2 (gramian k X σ) (gramian k X σ)⁻¹) (y - vecOn m₀ X)
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one, LinearMap.id_apply] at hcomp
  simpa only [vStar_def, LinearMap.comp_apply] using hcomp.symm

/-- Exact Gaussian process posterior mean `m₀(X') + K(X', X) v⋆`. -/
@[expose] def gpPostMean (k : 𝒟 → 𝒟 → ℝ) (m₀ : 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟)
    (σ : ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin (vStar k X m₀ σ y)

/-- Unfolding equation for `gpPostMean`. -/
theorem gpPostMean_def (k : 𝒟 → 𝒟 → ℝ) (m₀ : 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟)
    (σ : ℝ) (y : EuclideanSpace ℝ ι) :
    gpPostMean k m₀ X X' σ y =
      vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin (vStar k X m₀ σ y) :=
  rfl

/-- Bridge equating `gpPostMean` with `ProbabilityTheory.simpleKrigingPredMean`. -/
theorem gpPostMean_eq_simpleKrigingPredMean
    (k : 𝒟 → 𝒟 → ℝ) (m₀ : 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟)
    (σ : ℝ) (y : EuclideanSpace ℝ ι) :
    gpPostMean k m₀ X X' σ y =
      WithLp.toLp 2 (simpleKrigingPredMean (gramian k X σ) (gramMatrix k X' X) y.ofLp
        (fun i ↦ m₀ (X i)) (fun j ↦ m₀ (X' j))) := by
  ext j
  simp [gpPostMean_def, simpleKrigingPredMean_apply, Matrix.toLpLin_apply, vStar_def]
  rfl

/-- Exact Gaussian process posterior covariance `K(X', X') - K(X', X) G⁻¹ K(X, X')`, defined
via `ProbabilityTheory.simpleKrigingPredCov`. -/
@[expose] def gpPostCov (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟) (σ : ℝ) : Matrix κ κ ℝ :=
  simpleKrigingPredCov (gramMatrix k X' X') (gramMatrix k X' X) (gramian k X σ)

/-- Unfolding equation for `gpPostCov`. -/
theorem gpPostCov_def (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟) (σ : ℝ) :
    gpPostCov k X X' σ =
      simpleKrigingPredCov (gramMatrix k X' X') (gramMatrix k X' X) (gramian k X σ) :=
  rfl

/-- Explicit Schur-complement formula `K(X', X') - K(X', X) G⁻¹ K(X, X')` when `k` is symmetric. -/
theorem gpPostCov_eq_sub {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X : ι → 𝒟) (X' : κ → 𝒟) (σ : ℝ) :
    gpPostCov k X X' σ =
      gramMatrix k X' X' - gramMatrix k X' X * (gramian k X σ)⁻¹ * gramMatrix k X X' := by
  rw [gpPostCov_def, simpleKrigingPredCov_def, transpose_gramMatrix hk X' X]

/-- Positive semidefiniteness of `gpPostCov k X X' σ` for any covariance kernel `k` and `σ ≠ 0`. -/
theorem posSemidef_gpPostCov [Finite κ] {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X : ι → 𝒟) (X' : κ → 𝒟) {σ : ℝ} (hσ : σ ≠ 0) :
    (gpPostCov k X X' σ).PosSemidef := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  have hG : (gramian k X σ).PosDef := posDef_gramian hk X hσ
  have hjoint : (gramMatrix k (Sum.elim X X') (Sum.elim X X')).PosSemidef :=
    posSemidef_gramMatrix hk (Sum.elim X X')
  have hblock :
      (Matrix.fromBlocks (gramian k X σ) (gramMatrix k X' X)ᵀ (gramMatrix k X' X)
        (gramMatrix k X' X')).PosSemidef := by
    have hsum :
        Matrix.fromBlocks (gramian k X σ) (gramMatrix k X' X)ᵀ (gramMatrix k X' X)
            (gramMatrix k X' X') =
          gramMatrix k (Sum.elim X X') (Sum.elim X X') +
            Matrix.fromBlocks (σ ^ 2 • (1 : Matrix ι ι ℝ)) 0 0 0 := by
      ext (a | a) (b | b) <;> simp [gramian_def, hk.symm]
    rw [hsum]
    exact hjoint.add (posSemidef_fromBlocks_topLeft_smul_one σ)
  exact posSemidef_simpleKrigingPredCov hG hblock

/-- Wait-free strict positive definiteness of `gpPostCov k X X' σ` whenever `K(X', X')` is
positive definite (and `k` is a covariance kernel with `σ ≠ 0`). -/
theorem posDef_gpPostCov_of_posDef [Finite κ] {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X : ι → 𝒟) (X' : κ → 𝒟) {σ : ℝ} (hσ : σ ≠ 0)
    (hK' : (gramMatrix k X' X').PosDef) :
    (gpPostCov k X X' σ).PosDef := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  have hG : (gramian k X σ).PosDef := posDef_gramian hk X hσ
  have hpsd := posSemidef_gpPostCov hk X X' hσ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun w hw ↦ ?_
  set u : ι → ℝ := -((gramian k X σ)⁻¹ *ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w))
  have hGu : gramian k X σ *ᵥ u = -((gramMatrix k X' X)ᵀ *ᵥ w) := by
    have hdet : IsUnit (gramian k X σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
    simp only [u, Matrix.mulVec_neg]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hKjoint := posSemidef_gramMatrix hk (Sum.elim X' X)
  have hquad_nn : 0 ≤ (Sum.elim w u) ⬝ᵥ
      (gramMatrix k (Sum.elim X' X) (Sum.elim X' X) *ᵥ Sum.elim w u) := by
    simpa only [star_trivial] using hKjoint.dotProduct_mulVec_nonneg (Sum.elim w u)
  have hidentity :
      w ⬝ᵥ (gpPostCov k X X' σ *ᵥ w) =
        (Sum.elim w u) ⬝ᵥ (gramMatrix k (Sum.elim X' X) (Sum.elim X' X) *ᵥ Sum.elim w u) +
          σ ^ 2 * (u ⬝ᵥ u) := by
    have hK'wu : w ⬝ᵥ (gramMatrix k X' X *ᵥ u) = u ⬝ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hwu_cov :
        w ⬝ᵥ ((gramMatrix k X' X * (gramian k X σ)⁻¹ * (gramMatrix k X' X)ᵀ) *ᵥ w) =
          -(u ⬝ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w)) := by
      have h1 :
          (gramMatrix k X' X * (gramian k X σ)⁻¹ * (gramMatrix k X' X)ᵀ) *ᵥ w =
            -(gramMatrix k X' X *ᵥ u) := by
        simp only [u, Matrix.mulVec_neg, neg_neg, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [h1, dotProduct_neg, hK'wu]
    have huGu : u ⬝ᵥ (gramian k X σ *ᵥ u) = -(u ⬝ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w)) := by
      rw [hGu, dotProduct_neg]
    have hsplit_sum :
        (Sum.elim w u) ⬝ᵥ (gramMatrix k (Sum.elim X' X) (Sum.elim X' X) *ᵥ Sum.elim w u) =
          w ⬝ᵥ (gramMatrix k X' X' *ᵥ w) + 2 * (u ⬝ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w)) +
            u ⬝ᵥ (gramMatrix k X X *ᵥ u) := by
      have hblocks :
          gramMatrix k (Sum.elim X' X) (Sum.elim X' X) *ᵥ Sum.elim w u =
            Sum.elim (gramMatrix k X' X' *ᵥ w + gramMatrix k X' X *ᵥ u)
              (gramMatrix k X X' *ᵥ w + gramMatrix k X X *ᵥ u) := by
        ext (j | i) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
      rw [hblocks]
      have hcross1 : ∑ x : κ, w x * (gramMatrix k X' X *ᵥ u) x =
          u ⬝ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w) := hK'wu
      have hcross2 : ∑ x : ι, u x * (gramMatrix k X X' *ᵥ w) x =
          u ⬝ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w) := by
        rw [transpose_gramMatrix hk X' X]
        rfl
      have hs1 : ∑ x : κ, w x * ((gramMatrix k X' X' *ᵥ w) x + (gramMatrix k X' X *ᵥ u) x) =
          w ⬝ᵥ (gramMatrix k X' X' *ᵥ w) + u ⬝ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hcross1]
        rfl
      have hs2 : ∑ x : ι, u x * ((gramMatrix k X X' *ᵥ w) x + (gramMatrix k X X *ᵥ u) x) =
          u ⬝ᵥ ((gramMatrix k X' X)ᵀ *ᵥ w) + u ⬝ᵥ (gramMatrix k X X *ᵥ u) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hcross2]
        rfl
      change ∑ s : κ ⊕ ι, Sum.elim w u s *
          Sum.elim (gramMatrix k X' X' *ᵥ w + gramMatrix k X' X *ᵥ u)
            (gramMatrix k X X' *ᵥ w + gramMatrix k X X *ᵥ u) s = _
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, hs1, hs2]
      ring
    have hu_gram : u ⬝ᵥ (gramian k X σ *ᵥ u) =
        u ⬝ᵥ (gramMatrix k X X *ᵥ u) + σ ^ 2 * (u ⬝ᵥ u) := by
      simp [gramian_def, nuggetMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [gpPostCov_def, simpleKrigingPredCov_def, Matrix.sub_mulVec, dotProduct_sub, hwu_cov,
      hsplit_sum]
    linarith [hu_gram, huGu]
  rw [star_trivial, hidentity]
  by_cases hu : u = 0
  · have hK'pos : 0 < w ⬝ᵥ (gramMatrix k X' X' *ᵥ w) := by
      simpa only [star_trivial] using hK'.dotProduct_mulVec_pos hw
    have hsub : w ⬝ᵥ (gpPostCov k X X' σ *ᵥ w) = w ⬝ᵥ (gramMatrix k X' X' *ᵥ w) := by
      rw [gpPostCov_def, simpleKrigingPredCov_def, Matrix.sub_mulVec, dotProduct_sub]
      have h1 : (gramMatrix k X' X * (gramian k X σ)⁻¹ * (gramMatrix k X' X)ᵀ) *ᵥ w =
          -(gramMatrix k X' X *ᵥ u) := by
        simp only [u, Matrix.mulVec_neg, neg_neg, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [h1, hu, Matrix.mulVec_zero, neg_zero, dotProduct_zero, sub_zero]
    rw [← hidentity, hsub]
    exact hK'pos
  · have hu_pos : 0 < u ⬝ᵥ u := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := u)).mpr hu
    have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    nlinarith

/-- If `k` is a strictly positive-definite kernel (`Matrix.IsStrictlyPosDef k`) and `X'` is an
injective sequence of test sites, then `gpPostCov k X X' σ` is strictly positive definite. -/
theorem posDef_gpPostCov_of_isStrictlyPosDef [Finite κ] {k : 𝒟 → 𝒟 → ℝ}
    (hk : Matrix.IsStrictlyPosDef k)
    (X : ι → 𝒟) {X' : κ → 𝒟} (hX' : Function.Injective X') {σ : ℝ} (hσ : σ ≠ 0) :
    (gpPostCov k X X' σ).PosDef := by
  classical
  have hk_cov : IsCovarianceKernel k :=
    fun I ↦ (hk.posDef_submatrix Subtype.val_injective).posSemidef
  exact posDef_gpPostCov_of_posDef hk_cov X X' hσ (hk.posDef_submatrix hX')

end GpPosterior

/-! ### 2. Bayesian Probabilistic Linear Solvers and Marginalized CAGP Posterior -/

section BplsAndCagp

variable {𝒟 ι κ r : Type*} [Fintype ι]

/-- Bayesian PLS precision downdate matrix `D_m^Bayes = S (Sᵀ G S)⁻¹ Sᵀ`. -/
@[expose] def bplsDowndate [Fintype r] [DecidableEq r] (G : Matrix ι ι ℝ) (S : Matrix ι r ℝ) :
    Matrix ι ι ℝ :=
  S * (Sᵀ * G * S)⁻¹ * Sᵀ

/-- Unfolding equation for `bplsDowndate`. -/
theorem bplsDowndate_def [Fintype r] [DecidableEq r] (G : Matrix ι ι ℝ) (S : Matrix ι r ℝ) :
    bplsDowndate G S = S * (Sᵀ * G * S)⁻¹ * Sᵀ :=
  rfl

/-- Bayesian PLS posterior mean `v̄_m = D_m^Bayes b`. -/
@[expose] def bplsMean [DecidableEq ι] [Fintype r] [DecidableEq r]
    (G : Matrix ι ι ℝ) (S : Matrix ι r ℝ) (b : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (bplsDowndate G S).toEuclideanLin b

/-- Unfolding equation for `bplsMean`. -/
theorem bplsMean_def [DecidableEq ι] [Fintype r] [DecidableEq r]
    (G : Matrix ι ι ℝ) (S : Matrix ι r ℝ) (b : EuclideanSpace ℝ ι) :
    bplsMean G S b = (bplsDowndate G S).toEuclideanLin b :=
  rfl

/-- Bayesian PLS posterior covariance `C̄_m = G⁻¹ - D_m^Bayes`. -/
@[expose] def bplsCov [DecidableEq ι] [Fintype r] [DecidableEq r]
    (G : Matrix ι ι ℝ) (S : Matrix ι r ℝ) : Matrix ι ι ℝ :=
  G⁻¹ - bplsDowndate G S

/-- Unfolding equation for `bplsCov`. -/
theorem bplsCov_def [DecidableEq ι] [Fintype r] [DecidableEq r]
    (G : Matrix ι ι ℝ) (S : Matrix ι r ℝ) :
    bplsCov G S = G⁻¹ - bplsDowndate G S :=
  rfl

/-- If `G.PosDef` and search direction matrix `S` has linearly independent columns (`Injective
S.mulVec`), then `Sᵀ * G * S` is positive definite. -/
theorem posDef_transpose_mul_mul_of_injective [Fintype r]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {S : Matrix ι r ℝ} (hS : Function.Injective S.mulVec) :
    (Sᵀ * G * S).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hG.conjTranspose_mul_mul_same hS

/-- Symmetry of the Bayesian PLS downdate matrix `D_m^Bayes` when `G` is symmetric. -/
theorem bplsDowndate_isSymm [Fintype r] [DecidableEq r]
    {G : Matrix ι ι ℝ} (hG : G.IsSymm) (S : Matrix ι r ℝ) :
    (bplsDowndate G S).IsSymm := by
  have hinner : (Sᵀ * G * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hG.eq, Matrix.mul_assoc]
  rw [bplsDowndate_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hinner.inv.eq, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Precision idempotence `D * G * D = D` of the Bayesian PLS downdate matrix. -/
theorem bplsDowndate_mul_gramian_mul_self [Fintype r] [DecidableEq r]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {S : Matrix ι r ℝ} (hS : Function.Injective S.mulVec) :
    bplsDowndate G S * G * bplsDowndate G S = bplsDowndate G S := by
  have hP := posDef_transpose_mul_mul_of_injective hG hS
  have hdet : IsUnit (Sᵀ * G * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  calc bplsDowndate G S * G * bplsDowndate G S
      = S * (Sᵀ * G * S)⁻¹ * ((Sᵀ * G * S) * (Sᵀ * G * S)⁻¹) * Sᵀ := by
          simp only [bplsDowndate_def, Matrix.mul_assoc]
    _ = S * (Sᵀ * G * S)⁻¹ * Sᵀ := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = bplsDowndate G S := rfl

/-- Under the inverse prior `v = G⁻¹ (y - m₀(X)) ~ N(0, G⁻¹)`, Bayesian PLS with linearly
independent search directions produces a positive-semidefinite posterior covariance `G⁻¹ - D_m`
and is strongly calibrated. -/
theorem isStronglyCalibrated_bpls [DecidableEq ι] [Fintype r] [DecidableEq r]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {y : Ω → EuclideanSpace ℝ ι} {m₀X : EuclideanSpace ℝ ι}
    {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {S : Matrix ι r ℝ} (hS : Function.Injective S.mulVec)
    (hv : HasLaw (fun ω ↦ G⁻¹.toEuclideanLin (y ω - m₀X)) (multivariateGaussian 0 G⁻¹) P) :
    (bplsCov G S).PosSemidef ∧
      IsStronglyCalibrated P
        (fun ω ↦ G⁻¹.toEuclideanLin (y ω - m₀X))
        (fun ω ↦ bplsMean G S (y ω - m₀X)) (bplsCov G S) := by
  simpa only [bplsCov_def, bplsMean_def] using
    isStronglyCalibrated_precisionApprox_of_idempotent hG
      (bplsDowndate_isSymm hG.isHermitian.isSymm S) (bplsDowndate_mul_gramian_mul_self hG hS) hv

/-- Marginalized computation-aware GP posterior mean `m₀(X') + K(X', X) v̄`. -/
@[expose] def cagpMean [DecidableEq ι] (k : 𝒟 → 𝒟 → ℝ) (m₀ : 𝒟 → ℝ)
    (X' : κ → 𝒟) (X : ι → 𝒟) (vBar : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin vBar

/-- Unfolding equation for `cagpMean`. -/
theorem cagpMean_def [DecidableEq ι] (k : 𝒟 → 𝒟 → ℝ) (m₀ : 𝒟 → ℝ)
    (X' : κ → 𝒟) (X : ι → 𝒟) (vBar : EuclideanSpace ℝ ι) :
    cagpMean k m₀ X' X vBar = vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin vBar :=
  rfl

/-- Marginalized computation-aware GP posterior covariance `K(X', X') - K(X', X) D K(X, X')`. -/
@[expose] def cagpCov (k : 𝒟 → 𝒟 → ℝ) (X' : κ → 𝒟) (X : ι → 𝒟) (D : Matrix ι ι ℝ) :
    Matrix κ κ ℝ :=
  gramMatrix k X' X' - gramMatrix k X' X * D * (gramMatrix k X' X)ᵀ

/-- Unfolding equation for `cagpCov`. -/
theorem cagpCov_def (k : 𝒟 → 𝒟 → ℝ) (X' : κ → 𝒟) (X : ι → 𝒟) (D : Matrix ι ι ℝ) :
    cagpCov k X' X D = gramMatrix k X' X' - gramMatrix k X' X * D * (gramMatrix k X' X)ᵀ :=
  rfl

/-- Cancellation of `G⁻¹`: exact decomposition
`cagpCov = gpPostCov + K(X', X) (G⁻¹ - D) K(X', X)ᵀ`. -/
theorem cagpCov_eq_gpPostCov_add [DecidableEq ι] (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟)
    (σ : ℝ) (D : Matrix ι ι ℝ) :
    cagpCov k X' X D =
      gpPostCov k X X' σ + gramMatrix k X' X * ((gramian k X σ)⁻¹ - D) * (gramMatrix k X' X)ᵀ := by
  rw [cagpCov_def, gpPostCov_def, simpleKrigingPredCov_def, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Loewner covariance dominance of CAGP over the exact GP posterior: whenever `G⁻¹ - D` is
positive semidefinite, `gpPostCov k X X' σ ≤ cagpCov k X' X D`. -/
theorem gpPostCov_le_cagpCov [DecidableEq ι] [Finite κ] (k : 𝒟 → 𝒟 → ℝ) (X : ι → 𝒟)
    (X' : κ → 𝒟) (σ : ℝ) {D : Matrix ι ι ℝ} (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef) :
    gpPostCov k X X' σ ≤ cagpCov k X' X D := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  rw [Matrix.le_iff, cagpCov_eq_gpPostCov_add, add_sub_cancel_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hCm.mul_mul_conjTranspose_same (gramMatrix k X' X)

/-- Positive semidefiniteness of `cagpCov` whenever `gpPostCov.PosSemidef` and
`(G⁻¹ - D).PosSemidef`. -/
theorem posSemidef_cagpCov [DecidableEq ι] [Finite κ] {k : 𝒟 → 𝒟 → ℝ}
    (hk : IsCovarianceKernel k) (X : ι → 𝒟) (X' : κ → 𝒟) {σ : ℝ} (hσ : σ ≠ 0)
    {D : Matrix ι ι ℝ} (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef) :
    (cagpCov k X' X D).PosSemidef := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  rw [cagpCov_eq_gpPostCov_add]
  refine (posSemidef_gpPostCov hk X X' hσ).add ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hCm.mul_mul_conjTranspose_same (gramMatrix k X' X)

/-- Strict positive definiteness of `cagpCov` whenever `gpPostCov.PosDef` and
`(G⁻¹ - D).PosSemidef`. -/
theorem posDef_cagpCov [DecidableEq ι] [Finite κ] {k : 𝒟 → 𝒟 → ℝ}
    {X : ι → 𝒟} {X' : κ → 𝒟} {σ : ℝ} (hCBar : (gpPostCov k X X' σ).PosDef)
    {D : Matrix ι ι ℝ} (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef) :
    (cagpCov k X' X D).PosDef := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  rw [cagpCov_eq_gpPostCov_add]
  refine hCBar.add_posSemidef ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hCm.mul_mul_conjTranspose_same (gramMatrix k X' X)

/-- Gaussian kernel marginalization of `f(X') | v` against `η = N(v̄, G⁻¹ - D)` produces the CAGP
posterior `N(cagpMean, cagpCov)`. -/
theorem bind_gpPosterior_eq_cagp [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k) (m₀ : 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟)
    {σ : ℝ} (hσ : σ ≠ 0) (vBar : EuclideanSpace ℝ ι) {D : Matrix ι ι ℝ}
    (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef) :
    (multivariateGaussian vBar ((gramian k X σ)⁻¹ - D)).bind
        (fun v ↦ multivariateGaussian (vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin v)
          (gpPostCov k X X' σ)) =
      multivariateGaussian (cagpMean k m₀ X' X vBar) (cagpCov k X' X D) := by
  rw [bind_linearGaussianKernel_multivariateGaussian vBar hCm (vecOn m₀ X')
    (gramMatrix k X' X) (posSemidef_gpPostCov hk X X' hσ), ← cagpMean_def,
    ← cagpCov_eq_gpPostCov_add]

/-- Computation-Aware GP wrapper algorithm returning `(m̃, k̃)` from a solver routine
`pls : (G, b, V) ↦ (V v̄, V D Vᵀ)`. -/
@[expose] def cagpAlgorithm [DecidableEq ι] (k : 𝒟 → 𝒟 → ℝ) (m₀ : 𝒟 → ℝ)
    (X : ι → 𝒟) (X' : κ → 𝒟) (σ : ℝ) (y : EuclideanSpace ℝ ι)
    (pls : Matrix ι ι ℝ → EuclideanSpace ℝ ι → Matrix κ ι ℝ →
      EuclideanSpace ℝ κ × Matrix κ κ ℝ) :
    EuclideanSpace ℝ κ × Matrix κ κ ℝ :=
  let b := y - vecOn m₀ X
  let V := gramMatrix k X' X
  let G := gramian k X σ
  let res := pls G b V
  (vecOn m₀ X' + res.1, gramMatrix k X' X' - res.2)

/-- Correctness of `cagpAlgorithm` when `pls` returns `(V v̄, V D Vᵀ)`. -/
theorem cagpAlgorithm_eq [DecidableEq ι] (k : 𝒟 → 𝒟 → ℝ) (m₀ : 𝒟 → ℝ)
    (X : ι → 𝒟) (X' : κ → 𝒟) (σ : ℝ) (y : EuclideanSpace ℝ ι)
    (pls : Matrix ι ι ℝ → EuclideanSpace ℝ ι → Matrix κ ι ℝ →
      EuclideanSpace ℝ κ × Matrix κ κ ℝ)
    (vBar : EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ)
    (hpls : pls (gramian k X σ) (y - vecOn m₀ X) (gramMatrix k X' X) =
      ((gramMatrix k X' X).toEuclideanLin vBar,
        gramMatrix k X' X * D * (gramMatrix k X' X)ᵀ)) :
    cagpAlgorithm k m₀ X X' σ y pls =
      (cagpMean k m₀ X' X vBar, cagpCov k X' X D) := by
  simp only [cagpAlgorithm, hpls, cagpMean_def, cagpCov_def]

end BplsAndCagp

/-! ### 3. Reparameterized Observation Model and Posterior Equivalence -/

section ReparamObsModel

private lemma sum_elim_toLp {𝒟 ι κ Ω : Type*} [Fintype ι] [Fintype κ] {f : 𝒟 → Ω → ℝ}
    (X' : κ → 𝒟) (X : ι → 𝒟) (ω : Ω) :
    (WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) =
      EuclideanSpace.sumEquivProd.symm
        (WithLp.toLp 2 fun j ↦ f (X' j) ω, WithLp.toLp 2 fun i ↦ f (X i) ω) := by
  ext (j | i) <;> rfl

private lemma fromRows_zero_one_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (z : EuclideanSpace ℝ ι) :
    (Matrix.fromRows (0 : Matrix κ ι ℝ) (1 : Matrix ι ι ℝ)).toEuclideanLin z =
      EuclideanSpace.sumEquivProd.symm ((0 : EuclideanSpace ℝ κ), z) := by
  ext (j | i) <;> simp [Matrix.toLpLin_apply]

private lemma fromRows_zero_one_cov {ι : Type*} (κ : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ) :
    (Matrix.fromRows (0 : Matrix κ ι ℝ) (1 : Matrix ι ι ℝ)) * (σ ^ 2 • (1 : Matrix ι ι ℝ)) *
        (Matrix.fromRows (0 : Matrix κ ι ℝ) (1 : Matrix ι ι ℝ))ᵀ =
      Matrix.fromBlocks (0 : Matrix κ κ ℝ) 0 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)) := by
  rw [Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.transpose_one]
  ext (a | a) (b | b) <;> simp [Matrix.mul_apply, Matrix.one_apply]

private lemma posSemidef_fromRows_zero_one_cov {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Finite κ] (σ : ℝ) :
    (Matrix.fromBlocks (0 : Matrix κ κ ℝ) 0 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))).PosSemidef := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Fintype κ := Fintype.ofFinite κ
  rw [← fromRows_zero_one_cov κ σ]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.one.smul (sq_nonneg σ)).mul_mul_conjTranspose_same
      (Matrix.fromRows (0 : Matrix κ ι ℝ) (1 : Matrix ι ι ℝ))

private lemma jointCov_f_y_eq {𝒟 ι κ : Type*} [DecidableEq ι] {k : 𝒟 → 𝒟 → ℝ}
    (X' : κ → 𝒟) (X : ι → 𝒟) (σ : ℝ) :
    gramMatrix k (Sum.elim X' X) (Sum.elim X' X) +
        Matrix.fromBlocks (0 : Matrix κ κ ℝ) 0 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)) =
      Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X')
        (gramian k X σ) := by
  ext (a | a) (b | b) <;> simp [gramian_def]

private lemma posSemidef_jointCov_f_y {𝒟 ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Finite κ] {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X' : κ → 𝒟) (X : ι → 𝒟) (σ : ℝ) :
    (Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X')
      (gramian k X σ)).PosSemidef := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Fintype κ := Fintype.ofFinite κ
  rw [← jointCov_f_y_eq X' X σ]
  exact (posSemidef_gramMatrix hk (Sum.elim X' X)).add (posSemidef_fromRows_zero_one_cov σ)

private lemma mul_jointCov_f_y_mul_transpose {𝒟 ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X' : κ → 𝒟) (X : ι → 𝒟) {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 0 (gramian k X σ)⁻¹ *
        Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X')
          (gramian k X σ) *
        (Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 0 (gramian k X σ)⁻¹)ᵀ =
      Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X * (gramian k X σ)⁻¹)
        ((gramian k X σ)⁻¹ * gramMatrix k X X') (gramian k X σ)⁻¹ := by
  have hG : (gramian k X σ).PosDef := posDef_gramian hk X hσ
  have hdet : IsUnit (gramian k X σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hGinv_symm : (gramian k X σ)⁻¹ᵀ = (gramian k X σ)⁻¹ := hG.inv.isHermitian.isSymm.eq
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero, hGinv_symm,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (a | a) (b | b) <;> simp [Matrix.nonsing_inv_mul _ hdet]

private lemma posSemidef_jointCov_f_v {𝒟 ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] {k : 𝒟 → 𝒟 → ℝ} (hk : IsCovarianceKernel k)
    (X' : κ → 𝒟) (X : ι → 𝒟) {σ : ℝ} (hσ : σ ≠ 0) :
    (Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X * (gramian k X σ)⁻¹)
      ((gramian k X σ)⁻¹ * gramMatrix k X X') (gramian k X σ)⁻¹).PosSemidef := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  rw [← mul_jointCov_f_y_mul_transpose hk X' X hσ]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_jointCov_f_y hk X' X σ).mul_mul_conjTranspose_same
      (Matrix.fromBlocks (1 : Matrix κ κ ℝ) 0 0 (gramian k X σ)⁻¹)

private lemma fromCols_one_neg_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (B : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    (Matrix.fromCols (1 : Matrix κ κ ℝ) (-B)).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (u, v)) =
      u - B.toEuclideanLin v := by
  ext j
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sub_eq_add_neg]

section NoiseAndPrior

variable {𝒟 ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Under `G = K(X, X) + σ^2 I`, the transformed observation noise `ζBar = G⁻¹ ζ` has law
`N(0, σ^2 G⁻¹ * G⁻¹)` and is independent of `(f(X'), f(X))`. -/
theorem reparamNoise_hasLaw {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hk : IsCovarianceKernel k)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
    (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ (gramian k X σ)⁻¹.toEuclideanLin (ζ ω))
        (multivariateGaussian 0 (σ ^ 2 • ((gramian k X σ)⁻¹ * (gramian k X σ)⁻¹))) P ∧
      IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω)
        (fun ω ↦ (gramian k X σ)⁻¹.toEuclideanLin (ζ ω)) P := by
  set G := gramian k X σ
  have hG : G.PosDef := posDef_gramian hk X hσ
  have hGinv_symm : G⁻¹ᵀ = G⁻¹ := hG.inv.isHermitian.isSymm.eq
  have haff :
      HasLaw (fun z : EuclideanSpace ℝ ι ↦ G⁻¹.toEuclideanLin z + 0)
        (multivariateGaussian (G⁻¹.toEuclideanLin 0 + 0)
          (G⁻¹ * (σ ^ 2 • (1 : Matrix ι ι ℝ)) * G⁻¹ᵀ))
        (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul (sq_nonneg σ)) G⁻¹ 0⟩
  have hcov : G⁻¹ * (σ ^ 2 • (1 : Matrix ι ι ℝ)) * G⁻¹ᵀ = σ ^ 2 • (G⁻¹ * G⁻¹) := by
    rw [hGinv_symm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hcov, add_zero, map_zero] at haff
  exact ⟨by simpa only [add_zero] using haff.fun_comp hζ,
    hindep.comp measurable_id (by fun_prop)⟩

/-- **Inverse prior corollary**: under `f ~ GP(m₀, k)` and independent observation noise
`ζ ~ N(0, σ² I)` (`σ ≠ 0`), the marginal prior law of `v = G⁻¹ (y - m₀(X))` is `N(0, G⁻¹)`. -/
theorem corr_cagp_req_prior {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ}
    {k : 𝒟 → 𝒟 → ℝ} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun i ↦ f (X i) ω) ζ P)
    (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      (multivariateGaussian 0 (gramian k X σ)⁻¹) P := by
  have hk : IsCovarianceKernel k := hGP.isCovarianceKernel
  set G := gramian k X σ
  have hG : G.PosDef := posDef_gramian hk X hσ
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hGinv_symm : G⁻¹ᵀ = G⁻¹ := hG.inv.isHermitian.isSymm.eq
  have hfX : HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ f (X i) ω)
      (multivariateGaussian (vecOn m₀ X) (gramMatrix k X X)) P := by
    simpa [vecOn_def, gramMatrix_def] using hGP.hasLaw_toLp X
  have hy : HasLaw (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)
      (multivariateGaussian (vecOn m₀ X) G) P := by
    have hsum := hindep.hasLaw_add_multivariateGaussian hfX hζ
      (posSemidef_gramMatrix hk X) (Matrix.PosSemidef.one.smul (sq_nonneg σ))
    have hG_eq : gramMatrix k X X + σ ^ 2 • (1 : Matrix ι ι ℝ) = G := by
      ext i j; simp [G, gramian_apply]
    rw [add_zero, hG_eq] at hsum
    exact hsum.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  let c : EuclideanSpace ℝ ι := -(G⁻¹.toEuclideanLin (vecOn m₀ X))
  have haff :
      HasLaw (fun yVal : EuclideanSpace ℝ ι ↦ G⁻¹.toEuclideanLin yVal + c)
        (multivariateGaussian (G⁻¹.toEuclideanLin (vecOn m₀ X) + c) (G⁻¹ * G * G⁻¹ᵀ))
        (multivariateGaussian (vecOn m₀ X) G) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian (vecOn m₀ X) hG.posSemidef
      G⁻¹ c⟩
  have hm : G⁻¹.toEuclideanLin (vecOn m₀ X) + c = 0 := add_neg_cancel _
  have hcov : G⁻¹ * G * G⁻¹ᵀ = G⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, hGinv_symm]
  rw [hm, hcov] at haff
  refine (haff.fun_comp hy).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply, c]
  rw [vStar_def, map_sub, sub_eq_add_neg]

end NoiseAndPrior

section JointAndConditional

variable {𝒟 ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Ω]

/-- Joint Gaussian law of `(f(X'), y)` under `f ~ GP(m₀, k)` and independent noise
`ζ ~ N(0, σ² I)`. -/
theorem hasLaw_fX'_y {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P) :
    HasLaw
      (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (WithLp.toLp 2 fun j ↦ f (X' j) ω,
          (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      (multivariateGaussian (vecOn m₀ (Sum.elim X' X))
        (Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X')
          (gramian k X σ))) P := by
  have hk : IsCovarianceKernel k := hGP.isCovarianceKernel
  have hZ : HasLaw (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω)
      (multivariateGaussian (vecOn m₀ (Sum.elim X' X))
        (gramMatrix k (Sum.elim X' X) (Sum.elim X' X))) P := by
    simpa [vecOn_def, gramMatrix_def] using hGP.hasLaw_toLp (Sum.elim X' X)
  let E := Matrix.fromRows (0 : Matrix κ ι ℝ) (1 : Matrix ι ι ℝ)
  have hEζ : HasLaw (fun ω ↦ E.toEuclideanLin (ζ ω))
      (multivariateGaussian 0
        (Matrix.fromBlocks (0 : Matrix κ κ ℝ) 0 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)))) P := by
    have haff :
        HasLaw (fun z : EuclideanSpace ℝ ι ↦ E.toEuclideanLin z + 0)
          (multivariateGaussian (E.toEuclideanLin 0 + 0)
            (E * (σ ^ 2 • (1 : Matrix ι ι ℝ)) * Eᵀ))
          (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) :=
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0
        (Matrix.PosSemidef.one.smul (sq_nonneg σ)) E 0⟩
    rw [fromRows_zero_one_cov κ σ, add_zero, map_zero] at haff
    simpa only [add_zero] using haff.fun_comp hζ
  have hindE : IndepFun
      (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω)
      (fun ω ↦ E.toEuclideanLin (ζ ω)) P :=
    hindep.comp measurable_id (by fun_prop)
  have hpsdZ := posSemidef_gramMatrix hk (Sum.elim X' X)
  have hpsdE := posSemidef_fromRows_zero_one_cov (κ := κ) (ι := ι) σ
  have hsum := hindE.hasLaw_add_multivariateGaussian hZ hEζ hpsdZ hpsdE
  rw [add_zero, jointCov_f_y_eq X' X σ] at hsum
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.add_apply, sum_elim_toLp X' X ω]
  dsimp only [E]
  rw [fromRows_zero_one_toEuclideanLin]
  ext (j | i) <;> simp

/-- Joint Gaussian law of `(f(X'), v)` where `v = G⁻¹ (y - m₀(X))`. -/
theorem hasLaw_fX'_v {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
    (hσ : σ ≠ 0) :
    HasLaw
      (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (WithLp.toLp 2 fun j ↦ f (X' j) ω,
          vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)))
      (multivariateGaussian
        (EuclideanSpace.sumEquivProd.symm (vecOn m₀ X', (0 : EuclideanSpace ℝ ι)))
        (Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X * (gramian k X σ)⁻¹)
          ((gramian k X σ)⁻¹ * gramMatrix k X X') (gramian k X σ)⁻¹)) P := by
  have hk : IsCovarianceKernel k := hGP.isCovarianceKernel
  have hfy := hasLaw_fX'_y hGP hζ hindep
  set G := gramian k X σ
  have hpsd_fy := posSemidef_jointCov_f_y hk X' X σ
  let A : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := Matrix.fromBlocks 1 0 0 G⁻¹
  let c : EuclideanSpace ℝ (κ ⊕ ι) :=
    EuclideanSpace.sumEquivProd.symm (0, -(G⁻¹.toEuclideanLin (vecOn m₀ X)))
  have haff :
      HasLaw (fun x : EuclideanSpace ℝ (κ ⊕ ι) ↦ A.toEuclideanLin x + c)
        (multivariateGaussian (A.toEuclideanLin (vecOn m₀ (Sum.elim X' X)) + c)
          (A * Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X') G *
            Aᵀ))
        (multivariateGaussian (vecOn m₀ (Sum.elim X' X))
          (Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X') G)) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian _ hpsd_fy A c⟩
  have hmean :
      A.toEuclideanLin (vecOn m₀ (Sum.elim X' X)) + c =
        EuclideanSpace.sumEquivProd.symm (vecOn m₀ X', (0 : EuclideanSpace ℝ ι)) := by
    ext (j | i)
    · simp [A, c, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply]
    · simp [A, c, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcov :
      A * Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X') G * Aᵀ =
        Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X * G⁻¹)
          (G⁻¹ * gramMatrix k X X') G⁻¹ :=
    mul_jointCov_f_y_mul_transpose hk X' X hσ
  rw [hmean, hcov] at haff
  refine (haff.fun_comp hfy).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  ext (j | i)
  · simp [A, c, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
  · simp [A, c, G, vStar_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, sub_eq_add_neg, mul_add, Finset.sum_add_distrib]

/-- The exact GP regression residual `ε = f(X') - gpPostMean y` has law `N(0, gpPostCov)`, is
independent of `(y, v)`, and makes the exact GP posterior strongly calibrated. -/
theorem gpResidual_hasLaw_and_indep {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ}
    {k : 𝒟 → 𝒟 → ℝ} {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
    (hσ : σ ≠ 0) :
    let y : Ω → EuclideanSpace ℝ ι := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
    let fX' : Ω → EuclideanSpace ℝ κ := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
    let eps : Ω → EuclideanSpace ℝ κ := fun ω ↦ fX' ω - gpPostMean k m₀ X X' σ (y ω)
    HasLaw eps (multivariateGaussian 0 (gpPostCov k X X' σ)) P ∧
      IndepFun eps y P ∧
      IndepFun eps (fun ω ↦ vStar k X m₀ σ (y ω)) P ∧
      IsStronglyCalibrated P fX' (fun ω ↦ gpPostMean k m₀ X X' σ (y ω))
        (gpPostCov k X X' σ) := by
  intro y fX' eps
  have hk : IsCovarianceKernel k := hGP.isCovarianceKernel
  have hfy := hasLaw_fX'_y hGP hζ hindep
  have hG : (gramian k X σ).PosDef := posDef_gramian hk X hσ
  have _ : IsProbabilityMeasure P := hfy.isProbabilityMeasure
  let S_fy := Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X')
    (gramian k X σ)
  have hS_fy : S_fy.PosSemidef := posSemidef_jointCov_f_y hk X' X σ
  have hS12_eq : S_fy.submatrix Sum.inl Sum.inr = gramMatrix k X' X := by ext i j; rfl
  have hS22_eq : S_fy.submatrix Sum.inr Sum.inr = gramian k X σ := by ext i j; rfl
  have hS22 : (S_fy.submatrix Sum.inr Sum.inr).PosDef := hS22_eq ▸ hG
  have hfy' :
      HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (fX' ω, y ω))
        (multivariateGaussian (vecOn m₀ (Sum.elim X' X)) S_fy) P := hfy
  have hind_res := hfy'.indepFun_gaussianResidual
  let B : Matrix κ ι ℝ := gramMatrix k X' X * (gramian k X σ)⁻¹
  have hB_eq : ∀ z : EuclideanSpace ℝ ι, B.toEuclideanLin z =
      (gramMatrix k X' X).toEuclideanLin ((gramian k X σ)⁻¹.toEuclideanLin z) :=
    fun z ↦ DFunLike.congr_fun
      (Matrix.toLpLin_mul 2 2 2 (gramMatrix k X' X) (gramian k X σ)⁻¹) z
  have hind_y : IndepFun eps y P := by
    have hm_fst : (EuclideanSpace.sumEquivProd (vecOn m₀ (Sum.elim X' X))).1 = vecOn m₀ X' := by
      ext j; rfl
    have hm_snd : (EuclideanSpace.sumEquivProd (vecOn m₀ (Sum.elim X' X))).2 = vecOn m₀ X := by
      ext i; rfl
    have hfun2 : (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (fX' ω, y ω))).2) = y :=
      funext fun ω ↦ by rw [ContinuousLinearEquiv.apply_symm_apply]
    have hfun1 :
        (fun ω ↦ (EuclideanSpace.sumEquivProd
          (EuclideanSpace.sumEquivProd.symm (fX' ω, y ω))).1 -
          (EuclideanSpace.sumEquivProd (vecOn m₀ (Sum.elim X' X))).1 -
          (S_fy.submatrix Sum.inl Sum.inr *
            (S_fy.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
            ((EuclideanSpace.sumEquivProd
              (EuclideanSpace.sumEquivProd.symm (fX' ω, y ω))).2 -
              (EuclideanSpace.sumEquivProd (vecOn m₀ (Sum.elim X' X))).2)) = eps := by
      ext ω : 1
      rw [ContinuousLinearEquiv.apply_symm_apply, hm_fst, hm_snd,
        Matrix.covariancePseudoInverse_of_posDef hS22, hS12_eq, hS22_eq]
      dsimp only [eps, gpPostMean_def, vStar_def]
      rw [← hB_eq]
      abel
    rw [hfun1, hfun2] at hind_res
    exact hind_res
  have hind_v : IndepFun eps (fun ω ↦ vStar k X m₀ σ (y ω)) P := by
    have hv_eq : (fun ω ↦ vStar k X m₀ σ (y ω)) =
        (fun yVal : EuclideanSpace ℝ ι ↦ (gramian k X σ)⁻¹.toEuclideanLin (yVal - vecOn m₀ X)) ∘
          y := rfl
    rw [hv_eq]
    exact hind_y.comp measurable_id (by fun_prop)
  let R_mat : Matrix κ (κ ⊕ ι) ℝ := Matrix.fromCols 1 (-B)
  let c_res : EuclideanSpace ℝ κ := B.toEuclideanLin (vecOn m₀ X) - vecOn m₀ X'
  have heps_aff :
      HasLaw eps
        (multivariateGaussian (R_mat.toEuclideanLin (vecOn m₀ (Sum.elim X' X)) + c_res)
          (R_mat * S_fy * R_matᵀ)) P := by
    have haff :
        HasLaw (fun x : EuclideanSpace ℝ (κ ⊕ ι) ↦ R_mat.toEuclideanLin x + c_res)
          (multivariateGaussian (R_mat.toEuclideanLin (vecOn m₀ (Sum.elim X' X)) + c_res)
            (R_mat * S_fy * R_matᵀ))
          (multivariateGaussian (vecOn m₀ (Sum.elim X' X)) S_fy) :=
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian _ hS_fy R_mat c_res⟩
    refine (haff.fun_comp hfy).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [R_mat, c_res, Function.comp_apply]
    change fX' ω - (vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin
        ((gramian k X σ)⁻¹.toEuclideanLin (y ω - vecOn m₀ X))) =
      (Matrix.fromCols (1 : Matrix κ κ ℝ) (-B)).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (fX' ω, y ω)) +
        (B.toEuclideanLin (vecOn m₀ X) - vecOn m₀ X')
    rw [fromCols_one_neg_toEuclideanLin, ← hB_eq, map_sub]
    abel
  have hm_res : R_mat.toEuclideanLin (vecOn m₀ (Sum.elim X' X)) + c_res = 0 := by
    dsimp only [R_mat, c_res]
    have hm_split : vecOn m₀ (Sum.elim X' X) =
        EuclideanSpace.sumEquivProd.symm (vecOn m₀ X', vecOn m₀ X) := by
      ext (j | i) <;> rfl
    rw [hm_split, fromCols_one_neg_toEuclideanLin]
    abel
  have hcov_res : R_mat * S_fy * R_matᵀ = gpPostCov k X X' σ := by
    have hdet : IsUnit (gramian k X σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
    have hGinv_symm : (gramian k X σ)⁻¹ᵀ = (gramian k X σ)⁻¹ :=
      hG.inv.isHermitian.isSymm.eq
    rw [gpPostCov_eq_sub hk]
    dsimp only [R_mat, S_fy, B]
    rw [Matrix.transpose_fromCols, Matrix.transpose_one, Matrix.transpose_neg,
      Matrix.transpose_mul, hGinv_symm, transpose_gramMatrix hk X' X,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg]
    have hcancel : -(gramMatrix k X' X * (gramian k X σ)⁻¹ * gramian k X σ) +
        gramMatrix k X' X = 0 := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, neg_add_cancel]
    have h1 : gramMatrix k X' X + -(gramMatrix k X' X * (gramian k X σ)⁻¹ * gramian k X σ) = 0 := by
      rw [add_comm, hcancel]
    rw [h1, Matrix.zero_mul, neg_zero, add_zero, sub_eq_add_neg]
  rw [hm_res, hcov_res] at heps_aff
  refine ⟨heps_aff, hind_y, hind_v, ?_⟩
  rw [isStronglyCalibrated_iff_sub_hasLaw (posSemidef_gpPostCov hk X X' hσ)]
  exact (isStronglyCalibrated_iff_sub_hasLaw (posSemidef_gpPostCov hk X X' hσ)).mp
    ((isStronglyCalibrated_symm (posSemidef_gpPostCov hk X X' hσ)).mpr
      ((isStronglyCalibrated_iff_sub_hasLaw (posSemidef_gpPostCov hk X X' hσ)).mpr heps_aff))

/-- **Reparameterized observation model**: under `y = f(X) + ζ` and
`v = G⁻¹ (y - m₀(X)) = G⁻¹ (f(X) - m₀(X)) + G⁻¹ ζ`, the regular conditional distributions
`f(X') | y` and `f(X') | v` agree with the exact GP posterior kernel `N(gpPostMean, gpPostCov)`
and match identically on every `(yVal, vVal)` with `vVal = G⁻¹ (yVal - m₀(X))`. -/
theorem prop_reparam_obs_model {P : Measure Ω} [IsProbabilityMeasure P]
    {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
    (hσ : σ ≠ 0) :
    let y : Ω → EuclideanSpace ℝ ι := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
    let v : Ω → EuclideanSpace ℝ ι := fun ω ↦ vStar k X m₀ σ (y ω)
    let fX' : Ω → EuclideanSpace ℝ κ := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
    condDistrib fX' y P =ᵐ[P.map y]
        (fun yVal ↦ multivariateGaussian (gpPostMean k m₀ X X' σ yVal)
          (gpPostCov k X X' σ)) ∧
      condDistrib fX' v P =ᵐ[P.map v]
        (fun vVal ↦ multivariateGaussian
          (vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin vVal)
          (gpPostCov k X X' σ)) ∧
      ∀ yVal : EuclideanSpace ℝ ι,
        multivariateGaussian (gpPostMean k m₀ X X' σ yVal) (gpPostCov k X X' σ) =
          multivariateGaussian
            (vecOn m₀ X' + (gramMatrix k X' X).toEuclideanLin (vStar k X m₀ σ yVal))
            (gpPostCov k X X' σ) := by
  intro y v fX'
  have hk : IsCovarianceKernel k := hGP.isCovarianceKernel
  have hG : (gramian k X σ).PosDef := posDef_gramian hk X hσ
  have hdet : IsUnit (gramian k X σ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  let S_fy : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
    Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X) (gramMatrix k X X') (gramian k X σ)
  have hfy : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (fX' ω, y ω))
      (multivariateGaussian (vecOn m₀ (Sum.elim X' X)) S_fy) P :=
    hasLaw_fX'_y hGP hζ hindep
  have hS_fy : S_fy.PosSemidef := posSemidef_jointCov_f_y hk X' X σ
  have hS_fy_11 : S_fy.submatrix Sum.inl Sum.inl = gramMatrix k X' X' := by ext i j; rfl
  have hS_fy_12 : S_fy.submatrix Sum.inl Sum.inr = gramMatrix k X' X := by ext i j; rfl
  have hS_fy_21 : S_fy.submatrix Sum.inr Sum.inl = gramMatrix k X X' := by ext i j; rfl
  have hS_fy_22 : S_fy.submatrix Sum.inr Sum.inr = gramian k X σ := by ext i j; rfl
  let S_fv : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
    Matrix.fromBlocks (gramMatrix k X' X') (gramMatrix k X' X * (gramian k X σ)⁻¹)
      ((gramian k X σ)⁻¹ * gramMatrix k X X') (gramian k X σ)⁻¹
  have hfv : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (fX' ω, v ω))
      (multivariateGaussian
        (EuclideanSpace.sumEquivProd.symm (vecOn m₀ X', (0 : EuclideanSpace ℝ ι))) S_fv) P :=
    hasLaw_fX'_v hGP hζ hindep hσ
  have hS_fv : S_fv.PosSemidef := posSemidef_jointCov_f_v hk X' X hσ
  have hS_fv_11 : S_fv.submatrix Sum.inl Sum.inl = gramMatrix k X' X' := by ext i j; rfl
  have hS_fv_12 : S_fv.submatrix Sum.inl Sum.inr = gramMatrix k X' X * (gramian k X σ)⁻¹ := by
    ext i j; rfl
  have hS_fv_21 : S_fv.submatrix Sum.inr Sum.inl = (gramian k X σ)⁻¹ * gramMatrix k X X' := by
    ext i j; rfl
  have hS_fv_22 : S_fv.submatrix Sum.inr Sum.inr = (gramian k X σ)⁻¹ := by ext i j; rfl
  refine ⟨?_, ?_, fun _ ↦ rfl⟩
  · have hcond_y := TauCeti.Probability.condDistrib_multivariateGaussian
      (fun ω ↦ EuclideanSpace.sumEquivProd.symm (fX' ω, y ω))
      (vecOn m₀ (Sum.elim X' X)) hfy hS_fy
    have hfun1 : (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (fX' ω, y ω))).1) = fX' :=
      funext fun ω ↦ by rw [ContinuousLinearEquiv.apply_symm_apply]
    have hfun2 : (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (fX' ω, y ω))).2) = y :=
      funext fun ω ↦ by rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hfun1, hfun2] at hcond_y
    filter_upwards [hcond_y] with yVal hyVal
    rw [hyVal, EuclideanSpace.gaussianCondKernel_apply,
      EuclideanSpace.gaussianCondMean_of_posDef _ (hS_fy_22 ▸ hG),
      Matrix.gaussianCondCov_of_posDef (hS_fy_22 ▸ hG)]
    congr 1
    · ext j
      simp [gpPostMean_def, vStar_def, hS_fy_12, hS_fy_22, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    · rw [gpPostCov_eq_sub hk, hS_fy_11, hS_fy_12, hS_fy_21, hS_fy_22]
  · have hcond_v := TauCeti.Probability.condDistrib_multivariateGaussian
      (fun ω ↦ EuclideanSpace.sumEquivProd.symm (fX' ω, v ω))
      (EuclideanSpace.sumEquivProd.symm (vecOn m₀ X', (0 : EuclideanSpace ℝ ι))) hfv hS_fv
    have hfun1 : (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (fX' ω, v ω))).1) = fX' :=
      funext fun ω ↦ by rw [ContinuousLinearEquiv.apply_symm_apply]
    have hfun2 : (fun ω ↦ (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (fX' ω, v ω))).2) = v :=
      funext fun ω ↦ by rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hfun1, hfun2] at hcond_v
    filter_upwards [hcond_v] with vVal hvVal
    rw [hvVal, EuclideanSpace.gaussianCondKernel_apply,
      EuclideanSpace.gaussianCondMean_of_posDef _ (hS_fv_22 ▸ hG.inv),
      Matrix.gaussianCondCov_of_posDef (hS_fv_22 ▸ hG.inv)]
    congr 1
    · have hmul : gramMatrix k X' X * (gramian k X σ)⁻¹ * (gramian k X σ)⁻¹⁻¹ =
          gramMatrix k X' X := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_nonsing_inv _ hdet,
          Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
      rw [ContinuousLinearEquiv.apply_symm_apply, hS_fv_12, hS_fv_22, hmul, sub_zero]
    · have hmul : gramMatrix k X' X * (gramian k X σ)⁻¹ * (gramian k X σ)⁻¹⁻¹ *
          ((gramian k X σ)⁻¹ * gramMatrix k X X') =
          gramMatrix k X' X * (gramian k X σ)⁻¹ * gramMatrix k X X' := by
        rw [Matrix.mul_assoc (gramMatrix k X' X),
          Matrix.nonsing_inv_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
          Matrix.mul_assoc]
      rw [gpPostCov_eq_sub hk, hS_fv_11, hS_fv_12, hS_fv_21, hS_fv_22, hmul]

end JointAndConditional

end ReparamObsModel

end Papers.arxiv_2410_08796
