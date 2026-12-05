module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Offen, "Machine learning of
   discrete field theories with guaranteed convergence and uncertainty quantification",
   arXiv:2407.07642, https://arxiv.org/abs/2407.07642. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, "Machine learning of discrete field theories with guaranteed convergence and
uncertainty quantification", arXiv:2407.07642, https://arxiv.org/abs/2407.07642.
Original paper copyright (c) 2024 Christian Offen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2407_07642/README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Reproducing Kernel Hilbert Spaces, Canonical Gaussian Processes, and Optimal Recovery

Functional-analytic and probabilistic foundations for learning discrete field theories via
Gaussian process regression in reproducing kernel Hilbert spaces:

1. **Riesz covariance isomorphism $\mathcal{K} \colon U^* \to U$**: `rkhsCovOp U` identifies
   `StrongDual ℝ U` isometrically with $U$, satisfying symmetry, nonnegativity, inner-product
   duality, the scalar RKHS reproducing formula `rkhsCovOp U Φ x = Φ (RKHS.scalarKer U x)`, and
   realization of positive-semidefinite and strictly positive-definite kernels via `RKHS.OfKernel`.
2. **Canonical Gaussian process $\xi \in \mathcal{N}(0, \mathcal{K})$**: `dualCovKernel U`,
   `canonicalGPLaw U`, `IsCanonicalGaussianProcess`, unconditional existence on every real Hilbert
   space (`isCanonicalGaussianProcess_canonicalGPLaw`), and multivariate normal marginals.
3. **Gram matrix $\Theta$, posterior mean, optimal recovery, and covariance**: `gramMatrix`,
   `posDef_gramMatrix_iff_linearIndependent`, `posteriorMean`, `posteriorCovBilin`,
   `posteriorCovOp`, exact interpolation, Pythagorean minimum-norm optimal recovery (under
   `LinearIndependent ℝ Φ` and for arbitrary `Φ` via `minNormInterpolant`), and orthogonal
   projection characterizations of `posteriorCovOp`.
4. **Probabilistic Gaussian conditioning and uncertainty quantification**: for any
   `IsCanonicalGaussianProcess U P ξ` and linearly independent `Φ`, `posteriorResidual Φ ξ ψ` is
   mean-zero Gaussian, uncorrelated and independent of `fun ω i ↦ ξ (Φ i) ω`, with
   `Var[R_ψ; P] = posteriorCovBilin Φ ψ ψ`, posterior standard deviation formula, and `condExp`
   identities (under `LinearIndependent ℝ Φ` and for arbitrary `Φ` via `minNormInterpolant`).
5. **Concrete nontrivial 2D RKHS witness**: `finTwoSPDKernel` and `FinTwoSPDRKHS` on `Fin 2`.

## Main declarations

* Covariance operator & RKHS realization: `Papers.arxiv_2407_07642.rkhsCovOp`,
  `Papers.arxiv_2407_07642.rkhsCovOp_apply`, `Papers.arxiv_2407_07642.apply_rkhsCovOp_comm`,
  `Papers.arxiv_2407_07642.apply_rkhsCovOp_self_nonneg`,
  `Papers.arxiv_2407_07642.inner_rkhsCovOp`,
  `Papers.arxiv_2407_07642.exists_scalarRKHS_of_posSemidef`,
  `Papers.arxiv_2407_07642.exists_scalarRKHS_of_isStrictlyPosDef`,
  `Papers.arxiv_2407_07642.isStrictlyPosDef_iff_linearIndependent_eval`.
* Canonical Gaussian process: `Papers.arxiv_2407_07642.dualCovKernel`,
  `Papers.arxiv_2407_07642.isCovarianceKernel_dualCovKernel`,
  `Papers.arxiv_2407_07642.canonicalGPLaw`,
  `Papers.arxiv_2407_07642.IsCanonicalGaussianProcess`,
  `Papers.arxiv_2407_07642.isCanonicalGaussianProcess_canonicalGPLaw`,
  `Papers.arxiv_2407_07642.IsCanonicalGaussianProcess.hasLaw_toLp_pi`.
* Gram matrix, posterior mean, optimal recovery & covariance:
  `Papers.arxiv_2407_07642.gramMatrix`,
  `Papers.arxiv_2407_07642.isHermitian_gramMatrix`,
  `Papers.arxiv_2407_07642.gramMatrix_transpose`,
  `Papers.arxiv_2407_07642.posSemidef_gramMatrix`,
  `Papers.arxiv_2407_07642.posDef_gramMatrix_iff_linearIndependent`,
  `Papers.arxiv_2407_07642.posteriorMean`, `Papers.arxiv_2407_07642.posteriorCovBilin`,
  `Papers.arxiv_2407_07642.posteriorCovOp`, `Papers.arxiv_2407_07642.apply_posteriorCovOp`,
  `Papers.arxiv_2407_07642.apply_posteriorMean_self`,
  `Papers.arxiv_2407_07642.norm_sq_eq_posteriorMean_add_sub`,
  `Papers.arxiv_2407_07642.posteriorMean_unique_min_norm`, `Papers.arxiv_2407_07642.obsSpan`,
  `Papers.arxiv_2407_07642.obsKernel`, `Papers.arxiv_2407_07642.minNormInterpolant`,
  `Papers.arxiv_2407_07642.existsUnique_min_norm_interpolant`,
  `Papers.arxiv_2407_07642.minNormInterpolant_eq_posteriorMean`,
  `Papers.arxiv_2407_07642.posteriorCovOp_eq_starProjection_obsKernel`,
  `Papers.arxiv_2407_07642.posteriorCovBilin_eq_inner_posteriorCovOp`,
  `Papers.arxiv_2407_07642.isCovarianceKernel_posteriorCovBilin`.
* Probabilistic Gaussian conditioning & concrete witness:
  `Papers.arxiv_2407_07642.posteriorWeights`,
  `Papers.arxiv_2407_07642.posteriorResidual`,
  `Papers.arxiv_2407_07642.covariance_posteriorResidual_obs_eq_zero`,
  `Papers.arxiv_2407_07642.indepFun_posteriorResidual_obs`,
  `Papers.arxiv_2407_07642.hasGaussianLaw_posteriorResidual`,
  `Papers.arxiv_2407_07642.integral_posteriorResidual_eq_zero`,
  `Papers.arxiv_2407_07642.variance_posteriorResidual`,
  `Papers.arxiv_2407_07642.eval_eq_apply_posteriorMean_add_posteriorResidual`,
  `Papers.arxiv_2407_07642.sqrt_variance_posteriorResidual`,
  `Papers.arxiv_2407_07642.condExp_eval_eq_apply_posteriorMean`,
  `Papers.arxiv_2407_07642.condExp_eval_eq_apply_minNormInterpolant`,
  `Papers.arxiv_2407_07642.finTwoSPDKernel`, `Papers.arxiv_2407_07642.FinTwoSPDRKHS`,
  `Papers.arxiv_2407_07642.finTwoSPDRKHS_joint_witness`.

## Source correspondence

From `ml_method.tex` and
`Experiment_DiscreteWave.tex`:

* `\label{sec:MLSetting}` (`ml_method.tex` lines 15–26): `Papers.arxiv_2407_07642.rkhsCovOp`,
  `Papers.arxiv_2407_07642.rkhsCovOp_apply`, `Papers.arxiv_2407_07642.dualCovKernel`,
  `Papers.arxiv_2407_07642.canonicalGPLaw`,
  `Papers.arxiv_2407_07642.IsCanonicalGaussianProcess`,
  `Papers.arxiv_2407_07642.isCanonicalGaussianProcess_canonicalGPLaw`.
* `\label{sec:PosteriorComputation}`, `\label{eq:ConvexOpt}` (`ml_method.tex` lines 72–143):
  `Papers.arxiv_2407_07642.gramMatrix`,
  `Papers.arxiv_2407_07642.posDef_gramMatrix_iff_linearIndependent`,
  `Papers.arxiv_2407_07642.posteriorMean`, `Papers.arxiv_2407_07642.posteriorCovBilin`,
  `Papers.arxiv_2407_07642.posteriorCovOp`,
  `Papers.arxiv_2407_07642.norm_sq_eq_posteriorMean_add_sub`,
  `Papers.arxiv_2407_07642.posteriorMean_unique_min_norm`,
  `Papers.arxiv_2407_07642.existsUnique_min_norm_interpolant`,
  `Papers.arxiv_2407_07642.indepFun_posteriorResidual_obs`,
  `Papers.arxiv_2407_07642.variance_posteriorResidual`,
  `Papers.arxiv_2407_07642.condExp_eval_eq_apply_posteriorMean`.
* `\label{eq:StndDEL}` (`Experiment_DiscreteWave.tex` lines 44–48):
  `Papers.arxiv_2407_07642.sqrt_variance_posteriorResidual`.

## Formalization Notes

None. Note that `ml_method.tex` lines 113 and 122 write $2, \ldots, M$ in display illustrations of
$\psi \mathcal{K} {\Phi_b^M}^\top$ and $\Phi_b^M \mathcal{K} \phi$ (where `\eqref{eq:PhibM}` sets
the full range $1, \ldots, M$) and line 111 writes $\psi \mathcal{K}_{\Phi_b^M} \phi$ where the
prior term $\psi \mathcal{K} \phi = \psi^1 \phi^2 K$ is being explained; the governing equations
`\eqref{eq:LdPosterior}` and `\eqref{eq:CovPosteriorLd}` hold under linear independence of the
observation functionals.
-/

public noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Submodule WithLp
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2407_07642

/-! ### 1. Riesz covariance isomorphism $\mathcal{K} \colon U^* \to U$ and RKHS realization -/

section CovarianceIsomorphism

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Riesz covariance isomorphism `𝒦 : StrongDual ℝ U ≃ₗᵢ[ℝ] U` via `(toDual ℝ U).symm`. -/
def rkhsCovOp : StrongDual ℝ U ≃ₗᵢ[ℝ] U := (InnerProductSpace.toDual ℝ U).symm
theorem rkhsCovOp_def : rkhsCovOp U = (InnerProductSpace.toDual ℝ U).symm := by rfl

variable {U}

@[simp, grind =] theorem inner_rkhsCovOp_left (Φ : StrongDual ℝ U) (u : U) :
    ⟪rkhsCovOp U Φ, u⟫_ℝ = Φ u := InnerProductSpace.toDual_symm_apply
theorem inner_rkhsCovOp_right (u : U) (Φ : StrongDual ℝ U) : ⟪u, rkhsCovOp U Φ⟫_ℝ = Φ u := by
  rw [real_inner_comm, inner_rkhsCovOp_left]
@[simp, grind =] theorem rkhsCovOp_symm_apply (u v : U) : (rkhsCovOp U).symm u v = ⟪u, v⟫_ℝ :=
  InnerProductSpace.toDual_apply_apply
/-- Inner product identity `⟪𝒦 Φ, 𝒦 Ψ⟫_ℝ = Φ (𝒦 Ψ)` for dual functionals on `U`. -/
theorem inner_rkhsCovOp (Φ Ψ : StrongDual ℝ U) :
    ⟪rkhsCovOp U Φ, rkhsCovOp U Ψ⟫_ℝ = Φ (rkhsCovOp U Ψ) := inner_rkhsCovOp_left Φ (rkhsCovOp U Ψ)
/-- Symmetry `Ψ (𝒦 Φ) = Φ (𝒦 Ψ)` of the Riesz covariance operator on `StrongDual ℝ U`. -/
theorem apply_rkhsCovOp_comm (Φ Ψ : StrongDual ℝ U) : Ψ (rkhsCovOp U Φ) = Φ (rkhsCovOp U Ψ) := by
  rw [← inner_rkhsCovOp, ← inner_rkhsCovOp, real_inner_comm]
/-- Dual norm-square identity `Φ (𝒦 Φ) = ‖Φ‖ ^ 2`. -/
theorem apply_rkhsCovOp_self_eq_norm_sq (Φ : StrongDual ℝ U) : Φ (rkhsCovOp U Φ) = ‖Φ‖ ^ 2 := by
  rw [← inner_rkhsCovOp, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
/-- Nonnegativity `0 ≤ Φ (𝒦 Φ)` of the Riesz covariance quadratic form. -/
theorem apply_rkhsCovOp_self_nonneg (Φ : StrongDual ℝ U) : 0 ≤ Φ (rkhsCovOp U Φ) := by
  rw [apply_rkhsCovOp_self_eq_norm_sq]; exact sq_nonneg ‖Φ‖
@[simp, grind =] theorem apply_rkhsCovOp_self_eq_zero_iff {Φ : StrongDual ℝ U} :
    Φ (rkhsCovOp U Φ) = 0 ↔ Φ = 0 := by
  rw [apply_rkhsCovOp_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
theorem apply_rkhsCovOp_self_pos_iff {Φ : StrongDual ℝ U} : 0 < Φ (rkhsCovOp U Φ) ↔ Φ ≠ 0 := by
  rw [apply_rkhsCovOp_self_eq_norm_sq, sq_pos_iff, norm_ne_zero_iff]
private theorem linearIndependent_rkhsCovOp_comp_iff {ι : Type*} {Φ : ι → StrongDual ℝ U} :
    LinearIndependent ℝ (fun i ↦ rkhsCovOp U (Φ i)) ↔ LinearIndependent ℝ Φ :=
  LinearMap.linearIndependent_iff (rkhsCovOp U).toLinearMap
    (LinearMap.ker_eq_bot.mpr (rkhsCovOp U).injective)

end CovarianceIsomorphism

section ScalarRKHS

variable {X U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [RKHS ℝ U X ℝ]

/-- Pointwise reproducing formula `(𝒦 Φ)(x) = Φ (K(x, ·))` in any real scalar RKHS `U`. -/
@[simp, grind =] theorem rkhsCovOp_apply (Φ : StrongDual ℝ U) (x : X) :
    rkhsCovOp U Φ x = Φ (RKHS.scalarKer U x) := by
  rw [← RKHS.inner_scalarKer_left x (rkhsCovOp U Φ), inner_rkhsCovOp_right]
/-- Function-level form `⇑(rkhsCovOp U Φ) = fun x ↦ Φ (RKHS.scalarKer U x)`. -/
theorem coe_rkhsCovOp (Φ : StrongDual ℝ U) :
    ⇑(rkhsCovOp U Φ) = fun x ↦ Φ (RKHS.scalarKer U x) := funext (rkhsCovOp_apply Φ)
/-- Symmetry of scalar reproducing kernel evaluations `scalarKer U x y = scalarKer U y x`. -/
theorem scalarKer_apply_comm (x y : X) : RKHS.scalarKer U x y = RKHS.scalarKer U y x := by
  rw [← RKHS.inner_scalarKer_left y (RKHS.scalarKer U x),
    ← RKHS.inner_scalarKer_left x (RKHS.scalarKer U y), real_inner_comm]
/-- Reproducing inner-product identity `⟪K(x, ·), K(y, ·)⟫_ℝ = K(x, y)` in a real scalar RKHS. -/
theorem inner_scalarKer_scalarKer (x y : X) :
    ⟪RKHS.scalarKer U x, RKHS.scalarKer U y⟫_ℝ = RKHS.kernel U x y 1 := by
  rw [RKHS.inner_scalarKer_left, RKHS.scalarKer_apply]
/-- Applying `rkhsCovOp U` to point evaluation `RKHS.eval U x` yields `RKHS.scalarKer U x`. -/
@[simp, grind =] theorem rkhsCovOp_eval (x : X) :
    rkhsCovOp U (RKHS.eval U x) = RKHS.scalarKer U x := by
  ext y; rw [rkhsCovOp_apply, RKHS.eval_apply, scalarKer_apply_comm]

end ScalarRKHS

section KernelRealization

universe u

/-- Every positive-semidefinite real kernel `K : X → X → ℝ` is realized as the reproducing kernel
of a complete real scalar RKHS via `RKHS.OfKernel` (`TauCeti.posSemidef_feature_rkhs_tfae`). -/
theorem exists_scalarRKHS_of_posSemidef {X : Type u} {K : X → X → ℝ} (hK : Matrix.PosSemidef K) :
    ∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (_ : CompleteSpace U)
      (_ : RKHS ℝ U X ℝ), (∀ x y, RKHS.kernel U x y 1 = K x y) ∧
        (∀ x y, ⟪RKHS.scalarKer U x, RKHS.scalarKer U y⟫_ℝ = K x y) := by
  obtain ⟨U, hN, hI, hC, hR, hker⟩ := ((TauCeti.posSemidef_feature_rkhs_tfae K).out 1 4).mp hK
  exact ⟨U, hN, hI, hC, hR, hker, fun x y ↦ (inner_scalarKer_scalarKer x y).trans (hker x y)⟩

/-- Every strictly positive-definite real kernel `K : X → X → ℝ` is realized by a complete real
scalar RKHS in which point evaluations at pairwise distinct points are linearly independent. -/
theorem exists_scalarRKHS_of_isStrictlyPosDef {X : Type u} {K : X → X → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) :
    ∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (_ : CompleteSpace U)
      (_ : RKHS ℝ U X ℝ), (∀ x y, RKHS.kernel U x y 1 = K x y) ∧
        (∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
          LinearIndependent ℝ (fun i ↦ RKHS.eval U (x i))) := by
  obtain ⟨U, hN, hI, hC, hR, hker, hinner⟩ := exists_scalarRKHS_of_posSemidef hK.posSemidef
  refine ⟨U, hN, hI, hC, hR, hker, fun n x hx ↦ ?_⟩
  have hgram : Matrix.gram ℝ (fun i ↦ RKHS.scalarKer U (x i)) =
      Matrix.of fun i j : Fin n ↦ K (x i) (x j) := Matrix.ext fun i j ↦ hinner (x i) (x j)
  have hli_ker := Matrix.posDef_gram_iff_linearIndependent.mp (hgram ▸ hK.posDef_submatrix hx)
  have heq : (fun i ↦ RKHS.scalarKer U (x i)) = fun i ↦ rkhsCovOp U (RKHS.eval U (x i)) :=
    funext fun i ↦ (rkhsCovOp_eval (x i)).symm
  rwa [heq, linearIndependent_rkhsCovOp_comp_iff] at hli_ker

/-- For any real scalar RKHS `U` over `X`, its scalar kernel `(x, y) ↦ RKHS.kernel U x y 1` is
strictly positive definite iff point evaluations along every injective finite tuple are linearly
independent. -/
theorem isStrictlyPosDef_iff_linearIndependent_eval {X U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [RKHS ℝ U X ℝ] :
    Matrix.IsStrictlyPosDef (fun x y : X ↦ RKHS.kernel U x y 1) ↔
      ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
        LinearIndependent ℝ (fun i ↦ RKHS.eval U (x i)) := by
  have hpsd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := U) fun _ _ ↦ rfl).1
  rw [Matrix.isStrictlyPosDef_iff]
  have hgram (n : ℕ) (x : Fin n → X) : Matrix.gram ℝ (fun i ↦ RKHS.scalarKer U (x i)) =
      Matrix.of fun i j : Fin n ↦ RKHS.kernel U (x i) (x j) 1 :=
    Matrix.ext fun i j ↦ inner_scalarKer_scalarKer (x i) (x j)
  have heq (n : ℕ) (x : Fin n → X) :
      (fun i ↦ RKHS.scalarKer U (x i)) = fun i ↦ rkhsCovOp U (RKHS.eval U (x i)) :=
    funext fun i ↦ (rkhsCovOp_eval (x i)).symm
  refine ⟨fun ⟨_, hpos⟩ n x hx ↦ ?_, fun hli ↦ ⟨hpsd.isHermitian, fun n x hx ↦ ?_⟩⟩
  · have hli_ker := Matrix.posDef_gram_iff_linearIndependent.mp (hgram n x ▸ hpos n x hx)
    rwa [heq n x, linearIndependent_rkhsCovOp_comp_iff] at hli_ker
  · have hli_ker : LinearIndependent ℝ (fun i ↦ RKHS.scalarKer U (x i)) := by
      rw [heq n x, linearIndependent_rkhsCovOp_comp_iff]; exact hli n x hx
    exact hgram n x ▸ Matrix.posDef_gram_iff_linearIndependent.mpr hli_ker

end KernelRealization

/-! ### 2. Canonical Gaussian process $\xi \in \mathcal{N}(0, \mathcal{K})$ on $U^*$ -/

section CanonicalGP

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Canonical covariance kernel `(Φ, Ψ) ↦ Φ (𝒦 Ψ)` on `StrongDual ℝ U`. -/
def dualCovKernel (Φ Ψ : StrongDual ℝ U) : ℝ := Φ (rkhsCovOp U Ψ)
theorem dualCovKernel_def (Φ Ψ : StrongDual ℝ U) : dualCovKernel U Φ Ψ = Φ (rkhsCovOp U Ψ) := by rfl
@[simp, grind =] theorem dualCovKernel_apply (Φ Ψ : StrongDual ℝ U) :
    dualCovKernel U Φ Ψ = Φ (rkhsCovOp U Ψ) := by rfl
/-- `dualCovKernel U` is a positive-semidefinite covariance kernel on `StrongDual ℝ U`. -/
theorem isCovarianceKernel_dualCovKernel :
    ProbabilityTheory.IsCovarianceKernel (dualCovKernel U) := by
  have heq : dualCovKernel U = fun Φ Ψ ↦ ⟪rkhsCovOp U Φ, rkhsCovOp U Ψ⟫_ℝ := by ext Φ Ψ; simp
  exact heq ▸ ProbabilityTheory.isCovarianceKernel_inner (rkhsCovOp U)

/-- Kolmogorov projective-limit law on `StrongDual ℝ U → ℝ` for `𝒩(0, rkhsCovOp U)`. -/
def canonicalGPLaw : Measure (StrongDual ℝ U → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw 0 (dualCovKernel U) (isCovarianceKernel_dualCovKernel U)
theorem canonicalGPLaw_def : canonicalGPLaw U =
    ProbabilityTheory.gaussianProcessLaw 0 (dualCovKernel U)
      (isCovarianceKernel_dualCovKernel U) := by rfl
/-- `canonicalGPLaw U` is a probability measure on `StrongDual ℝ U → ℝ`. -/
instance instIsProbabilityMeasureCanonicalGPLaw : IsProbabilityMeasure (canonicalGPLaw U) := by
  rw [canonicalGPLaw_def]; infer_instance

/-- Predicate stating that `ξ : StrongDual ℝ U → Ω_prob → ℝ` on `(Ω_prob, P)` is a canonical
zero-mean Gaussian process on `U` with covariance `cov[ξ Φ, ξ Ψ; P] = Φ (𝒦 Ψ)`. -/
def IsCanonicalGaussianProcess {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
    (ξ : StrongDual ℝ U → Ω_prob → ℝ) : Prop :=
  ProbabilityTheory.IsGaussianProcess ξ P ∧ (∀ Φ, ∫ ω, ξ Φ ω ∂P = 0) ∧
    (∀ Φ Ψ, cov[ξ Φ, ξ Ψ; P] = Φ (rkhsCovOp U Ψ))
theorem isCanonicalGaussianProcess_def {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) (ξ : StrongDual ℝ U → Ω_prob → ℝ) :
    IsCanonicalGaussianProcess U P ξ = (ProbabilityTheory.IsGaussianProcess ξ P ∧
      (∀ Φ, ∫ ω, ξ Φ ω ∂P = 0) ∧ (∀ Φ Ψ, cov[ξ Φ, ξ Ψ; P] = Φ (rkhsCovOp U Ψ))) := by rfl
variable {U} in
@[simp, grind =] theorem isCanonicalGaussianProcess_iff {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {ξ : StrongDual ℝ U → Ω_prob → ℝ} :
    IsCanonicalGaussianProcess U P ξ ↔ ProbabilityTheory.IsGaussianProcess ξ P ∧
      (∀ Φ, ∫ ω, ξ Φ ω ∂P = 0) ∧ (∀ Φ Ψ, cov[ξ Φ, ξ Ψ; P] = Φ (rkhsCovOp U Ψ)) := by rfl

/-- Canonical coordinate evaluation `(Φ, ω) ↦ ω Φ` on `(StrongDual ℝ U → ℝ, canonicalGPLaw U)` is a
canonical Gaussian process on `U`, proving unconditional existence on every real Hilbert space. -/
theorem isCanonicalGaussianProcess_canonicalGPLaw :
    IsCanonicalGaussianProcess U (canonicalGPLaw U) (fun Φ ω ↦ ω Φ) := by
  refine ⟨?_, fun Φ ↦ ?_, fun Φ Ψ ↦ ?_⟩
  · rw [canonicalGPLaw_def]; exact ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw _ _ _
  · rw [canonicalGPLaw_def, ProbabilityTheory.integral_eval_gaussianProcessLaw]; rfl
  · rw [canonicalGPLaw_def, ProbabilityTheory.covariance_eval_gaussianProcessLaw,
      dualCovKernel_apply]

end CanonicalGP

namespace IsCanonicalGaussianProcess

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} {ξ : StrongDual ℝ U → Ω_prob → ℝ}

/-- Underlying `IsGaussianProcess` of a canonical Gaussian process. -/
theorem isGaussianProcess (hξ : IsCanonicalGaussianProcess U P ξ) :
    ProbabilityTheory.IsGaussianProcess ξ P := hξ.1
/-- Any measure carrying a canonical Gaussian process is a probability measure. -/
theorem isProbabilityMeasure (hξ : IsCanonicalGaussianProcess U P ξ) :
    IsProbabilityMeasure P := hξ.1.isProbabilityMeasure
/-- Marginal Gaussianity of `ξ Φ` for each `Φ ∈ U*`. -/
theorem hasGaussianLaw_eval (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : StrongDual ℝ U) :
    HasGaussianLaw (ξ Φ) P := hξ.1.hasGaussianLaw_eval Φ
/-- Integrability of `ξ Φ` for each `Φ ∈ U*`. -/
theorem integrable_eval (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : StrongDual ℝ U) :
    Integrable (ξ Φ) P := (hξ.hasGaussianLaw_eval Φ).integrable
/-- Square-integrability `MemLp (ξ Φ) 2 P` for each `Φ ∈ U*`. -/
theorem memLp_two_eval (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : StrongDual ℝ U) :
    MemLp (ξ Φ) 2 P := (hξ.hasGaussianLaw_eval Φ).memLp_two
/-- Zero-mean property `∫ ω, ξ Φ ω ∂P = 0`. -/
theorem integral_eq_zero (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : StrongDual ℝ U) :
    ∫ ω, ξ Φ ω ∂P = 0 := hξ.2.1 Φ
/-- Covariance identity `cov[ξ Φ, ξ Ψ; P] = Φ (𝒦 Ψ)`. -/
theorem covariance_eq (hξ : IsCanonicalGaussianProcess U P ξ) (Φ Ψ : StrongDual ℝ U) :
    cov[ξ Φ, ξ Ψ; P] = Φ (rkhsCovOp U Ψ) := hξ.2.2 Φ Ψ
/-- Variance identity `Var[ξ Φ; P] = Φ (𝒦 Φ)`. -/
theorem variance_eq (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : StrongDual ℝ U) :
    Var[ξ Φ; P] = Φ (rkhsCovOp U Φ) := by
  have := hξ.isProbabilityMeasure
  rw [← covariance_self (hξ.1.aemeasurable Φ), hξ.covariance_eq]
/-- Finite-dimensional observation vector `ω ↦ (ξ (Φ i) ω)_i` is jointly Gaussian. -/
theorem hasGaussianLaw_pi {n : ℕ} (hξ : IsCanonicalGaussianProcess U P ξ)
    (Φ : Fin n → StrongDual ℝ U) : HasGaussianLaw (fun ω i ↦ ξ (Φ i) ω) P := by
  let S : Finset (Fin n) := Finset.univ
  let L : (S → ℝ) →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) ⟨i, Finset.mem_univ i⟩
  exact ((hξ.1.comp_right Φ).hasGaussianLaw S).map L

end IsCanonicalGaussianProcess

/-! ### 3. Finite observation Gram matrix $\Theta$, posterior mean, and posterior covariance -/

section GramAndPosterior

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {n : ℕ}

/-- Finite linear observation Gram matrix `Θ_{i,j} = Φ_i (𝒦 Φ_j)`. -/
def gramMatrix (Φ : Fin n → StrongDual ℝ U) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Φ i (rkhsCovOp U (Φ j))
theorem gramMatrix_def (Φ : Fin n → StrongDual ℝ U) :
    gramMatrix Φ = Matrix.of fun i j ↦ Φ i (rkhsCovOp U (Φ j)) := by rfl
@[simp, grind =] theorem gramMatrix_apply (Φ : Fin n → StrongDual ℝ U) (i j : Fin n) :
    gramMatrix Φ i j = Φ i (rkhsCovOp U (Φ j)) := by rfl

/-- Identification of `gramMatrix Φ` with `Matrix.gram ℝ (𝒦 ∘ Φ)`. -/
theorem gramMatrix_eq_gram (Φ : Fin n → StrongDual ℝ U) :
    gramMatrix Φ = Matrix.gram ℝ (fun i ↦ rkhsCovOp U (Φ i)) := by ext i j; simp
/-- `gramMatrix Φ` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_gramMatrix (Φ : Fin n → StrongDual ℝ U) : (gramMatrix Φ).IsHermitian := by
  rw [gramMatrix_eq_gram]; exact Matrix.isHermitian_gram ℝ _
/-- Transpose symmetry `(gramMatrix Φ)ᵀ = gramMatrix Φ`. -/
@[simp, grind =] theorem gramMatrix_transpose (Φ : Fin n → StrongDual ℝ U) :
    (gramMatrix Φ)ᵀ = gramMatrix Φ := (isHermitian_gramMatrix Φ).eq
/-- Transpose symmetry of the nonsingular inverse `((gramMatrix Φ)⁻¹)ᵀ = (gramMatrix Φ)⁻¹`. -/
@[simp, grind =] theorem gramMatrix_inv_transpose (Φ : Fin n → StrongDual ℝ U) :
    ((gramMatrix Φ)⁻¹)ᵀ = (gramMatrix Φ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
/-- `gramMatrix Φ` is positive semidefinite for every `Φ : Fin n → StrongDual ℝ U`. -/
theorem posSemidef_gramMatrix (Φ : Fin n → StrongDual ℝ U) : (gramMatrix Φ).PosSemidef := by
  rw [gramMatrix_eq_gram]; exact Matrix.posSemidef_gram ℝ _
/-- `gramMatrix Φ` is positive definite if and only if `Φ` is linearly independent over `ℝ`. -/
theorem posDef_gramMatrix_iff_linearIndependent (Φ : Fin n → StrongDual ℝ U) :
    (gramMatrix Φ).PosDef ↔ LinearIndependent ℝ Φ := by
  rw [gramMatrix_eq_gram, Matrix.posDef_gram_iff_linearIndependent,
    linearIndependent_rkhsCovOp_comp_iff]
/-- Positive definiteness of `gramMatrix Φ` when `Φ` is linearly independent. -/
theorem posDef_gramMatrix_of_linearIndependent {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) : (gramMatrix Φ).PosDef :=
  (posDef_gramMatrix_iff_linearIndependent Φ).mpr hΦ
/-- Strict positivity of `(gramMatrix Φ).det` when `Φ` is linearly independent. -/
theorem det_gramMatrix_pos_of_linearIndependent {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) : 0 < (gramMatrix Φ).det :=
  (posDef_gramMatrix_of_linearIndependent hΦ).det_pos
/-- `gramMatrix Φ` is invertible (`IsUnit`) if and only if `Φ` is linearly independent. -/
theorem isUnit_gramMatrix_iff_linearIndependent (Φ : Fin n → StrongDual ℝ U) :
    IsUnit (gramMatrix Φ) ↔ LinearIndependent ℝ Φ := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, gramMatrix_eq_gram,
    Matrix.det_gram_ne_zero_iff_linearIndependent, linearIndependent_rkhsCovOp_comp_iff]
/-- Invertibility of `gramMatrix Φ` when `Φ` is linearly independent. -/
theorem isUnit_gramMatrix_of_linearIndependent {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) : IsUnit (gramMatrix Φ) :=
  (isUnit_gramMatrix_iff_linearIndependent Φ).mpr hΦ
/-- Right inverse identity `gramMatrix Φ * (gramMatrix Φ)⁻¹ = 1` under `LinearIndependent ℝ Φ`. -/
theorem gramMatrix_mul_inv {Φ : Fin n → StrongDual ℝ U} (hΦ : LinearIndependent ℝ Φ) :
    gramMatrix Φ * (gramMatrix Φ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (det_gramMatrix_pos_of_linearIndependent hΦ).ne'.isUnit
/-- Left inverse identity `(gramMatrix Φ)⁻¹ * gramMatrix Φ = 1` under `LinearIndependent ℝ Φ`. -/
theorem inv_mul_gramMatrix {Φ : Fin n → StrongDual ℝ U} (hΦ : LinearIndependent ℝ Φ) :
    (gramMatrix Φ)⁻¹ * gramMatrix Φ = 1 :=
  Matrix.nonsing_inv_mul _ (det_gramMatrix_pos_of_linearIndependent hΦ).ne'.isUnit

/-- Under `IsCanonicalGaussianProcess U P ξ`, `ω ↦ toLp 2 (fun i ↦ ξ (Φ i) ω)` has law
`multivariateGaussian 0 (gramMatrix Φ)`. -/
theorem IsCanonicalGaussianProcess.hasLaw_toLp_pi {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : Fin n → StrongDual ℝ U) :
    HasLaw (fun ω ↦ toLp 2 (fun i ↦ ξ (Φ i) ω))
      (ProbabilityTheory.multivariateGaussian 0 (gramMatrix Φ)) P := by
  have := hξ.isProbabilityMeasure
  have hgauss : HasGaussianLaw (fun ω ↦ toLp 2 (fun i ↦ ξ (Φ i) ω)) P :=
    (hξ.hasGaussianLaw_pi Φ).toLp_pi 2
  refine ⟨hgauss.aemeasurable, ?_⟩
  have : IsGaussian (P.map (fun ω ↦ toLp 2 (fun i ↦ ξ (Φ i) ω))) := hgauss.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_map hgauss.aemeasurable (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
      (Measurable.aestronglyMeasurable measurable_id), integral_id_multivariateGaussian]
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    change ∫ ω, eLp (fun i ↦ ξ (Φ i) ω) ∂P = 0
    rw [ContinuousLinearEquiv.integral_comp_comm]
    have hzero : (∫ ω, (fun i ↦ ξ (Φ i) ω) ∂P) = 0 := by
      ext i; rw [eval_integral fun j ↦ hξ.integrable_eval (Φ j), hξ.integral_eq_zero]; rfl
    rw [hzero, map_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
      covarianceBilin_multivariateGaussian (posSemidef_gramMatrix Φ),
      covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop)) hgauss.aemeasurable]
    have hproj (k : Fin n) : ((fun u : EuclideanSpace ℝ (Fin n) ↦
        ⟪(EuclideanSpace.basisFun (Fin n) ℝ).toBasis k, u⟫_ℝ) ∘
          fun ω ↦ toLp 2 (fun l ↦ ξ (Φ l) ω)) = ξ (Φ k) := by ext ω; simp [PiLp.inner_apply]
    rw [hproj i, hproj j, hξ.covariance_eq]; simp

/-- Posterior mean `L_d^M = ∑_i (Θ⁻¹ y)_i 𝒦(Φ_i) ∈ U` for observations `Φ` and data `y`. -/
def posteriorMean (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ) : U :=
  ∑ i : Fin n, ((gramMatrix Φ)⁻¹ *ᵥ y) i • rkhsCovOp U (Φ i)
theorem posteriorMean_def (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ) :
    posteriorMean Φ y = ∑ i : Fin n, ((gramMatrix Φ)⁻¹ *ᵥ y) i • rkhsCovOp U (Φ i) := by rfl
@[simp, grind =] theorem posteriorMean_zero (Φ : Fin n → StrongDual ℝ U) :
    posteriorMean Φ (0 : Fin n → ℝ) = 0 := by simp [posteriorMean_def]
theorem posteriorMean_add (Φ : Fin n → StrongDual ℝ U) (y₁ y₂ : Fin n → ℝ) :
    posteriorMean Φ (y₁ + y₂) = posteriorMean Φ y₁ + posteriorMean Φ y₂ := by
  simp only [posteriorMean_def, Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
theorem posteriorMean_smul (Φ : Fin n → StrongDual ℝ U) (c : ℝ) (y : Fin n → ℝ) :
    posteriorMean Φ (c • y) = c • posteriorMean Φ y := by
  simp only [posteriorMean_def, Matrix.mulVec_smul, Pi.smul_apply, smul_assoc, Finset.smul_sum]

/-- Continuous linear map `y ↦ posteriorMean Φ y` from `(Fin n → ℝ)` into `U`. -/
def posteriorMeanCLM (Φ : Fin n → StrongDual ℝ U) : (Fin n → ℝ) →L[ℝ] U :=
  ∑ i : Fin n, (∑ j : Fin n, ((gramMatrix Φ)⁻¹ i j) • ContinuousLinearMap.proj (R := ℝ) j).smulRight
    (rkhsCovOp U (Φ i))
theorem posteriorMeanCLM_def (Φ : Fin n → StrongDual ℝ U) : posteriorMeanCLM Φ = ∑ i : Fin n,
    (∑ j : Fin n, ((gramMatrix Φ)⁻¹ i j) • ContinuousLinearMap.proj (R := ℝ) j).smulRight
      (rkhsCovOp U (Φ i)) := by rfl
@[simp, grind =] theorem posteriorMeanCLM_apply (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ) :
    posteriorMeanCLM Φ y = posteriorMean Φ y := by
  simp [posteriorMeanCLM_def, posteriorMean_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Pointwise evaluation of `posteriorMean Φ y` in a real scalar RKHS `U` over `X`. -/
theorem posteriorMean_apply {X : Type*} [RKHS ℝ U X ℝ] (Φ : Fin n → StrongDual ℝ U)
    (y : Fin n → ℝ) (x : X) :
    posteriorMean Φ y x = ∑ i : Fin n, ((gramMatrix Φ)⁻¹ *ᵥ y) i * Φ i (RKHS.scalarKer U x) := by
  rw [← RKHS.eval_apply x (posteriorMean Φ y), posteriorMean_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, RKHS.eval_apply, rkhsCovOp_apply]

/-- Dual evaluation `ψ (posteriorMean Φ y) = (ψ 𝒦 Φᵀ) ⬝ᵥ (Θ⁻¹ y)`. -/
theorem apply_posteriorMean (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ) (ψ : StrongDual ℝ U) :
    ψ (posteriorMean Φ y) =
      dotProduct (fun i ↦ ψ (rkhsCovOp U (Φ i))) ((gramMatrix Φ)⁻¹ *ᵥ y) := by
  rw [posteriorMean_def, map_sum]; simp only [map_smul, smul_eq_mul, dotProduct, mul_comm]

/-- Posterior covariance bilinear functional
`ψ 𝒦_Φ φ = ψ (𝒦 φ) - (ψ 𝒦 Φᵀ) ⬝ᵥ (Θ⁻¹ (φ 𝒦 Φᵀ))` on `StrongDual ℝ U`. -/
def posteriorCovBilin (Φ : Fin n → StrongDual ℝ U) (ψ φ : StrongDual ℝ U) : ℝ :=
  ψ (rkhsCovOp U φ) -
    dotProduct (fun i ↦ ψ (rkhsCovOp U (Φ i))) ((gramMatrix Φ)⁻¹ *ᵥ fun i ↦ φ (rkhsCovOp U (Φ i)))
theorem posteriorCovBilin_def (Φ : Fin n → StrongDual ℝ U) (ψ φ : StrongDual ℝ U) :
    posteriorCovBilin Φ ψ φ = ψ (rkhsCovOp U φ) - dotProduct (fun i ↦ ψ (rkhsCovOp U (Φ i)))
      ((gramMatrix Φ)⁻¹ *ᵥ fun i ↦ φ (rkhsCovOp U (Φ i))) := by rfl

/-- Bounded linear posterior covariance operator `𝒦_Φ : StrongDual ℝ U →L[ℝ] U`. -/
def posteriorCovOp (Φ : Fin n → StrongDual ℝ U) : StrongDual ℝ U →L[ℝ] U :=
  (rkhsCovOp U).toContinuousLinearEquiv.toContinuousLinearMap - (posteriorMeanCLM Φ).comp
    (ContinuousLinearMap.pi fun j ↦
      (Φ j).comp (rkhsCovOp U).toContinuousLinearEquiv.toContinuousLinearMap)
theorem posteriorCovOp_def (Φ : Fin n → StrongDual ℝ U) : posteriorCovOp Φ =
    (rkhsCovOp U).toContinuousLinearEquiv.toContinuousLinearMap - (posteriorMeanCLM Φ).comp
      (ContinuousLinearMap.pi fun j ↦
        (Φ j).comp (rkhsCovOp U).toContinuousLinearEquiv.toContinuousLinearMap) := by rfl
/-- Explicit action `𝒦_Φ φ = 𝒦 φ - ∑_i (Θ⁻¹ (Φ 𝒦 φ))_i 𝒦(Φ_i)` of `posteriorCovOp`. -/
theorem posteriorCovOp_apply (Φ : Fin n → StrongDual ℝ U) (φ : StrongDual ℝ U) :
    posteriorCovOp Φ φ = rkhsCovOp U φ -
      ∑ i : Fin n, ((gramMatrix Φ)⁻¹ *ᵥ fun j ↦ Φ j (rkhsCovOp U φ)) i • rkhsCovOp U (Φ i) := by
  simp [posteriorCovOp_def, posteriorMean_def]
/-- Relation `posteriorCovOp Φ φ = rkhsCovOp U φ - posteriorMean Φ (fun j ↦ Φ j (rkhsCovOp U φ))`.
-/
theorem posteriorCovOp_eq_sub_posteriorMean (Φ : Fin n → StrongDual ℝ U) (φ : StrongDual ℝ U) :
    posteriorCovOp Φ φ = rkhsCovOp U φ - posteriorMean Φ (fun j ↦ Φ j (rkhsCovOp U φ)) := by
  rw [posteriorCovOp_apply, posteriorMean_def]
/-- Dual pairing `ψ (posteriorCovOp Φ φ) = posteriorCovBilin Φ ψ φ`. -/
@[simp, grind =] theorem apply_posteriorCovOp (Φ : Fin n → StrongDual ℝ U) (ψ φ : StrongDual ℝ U) :
    ψ (posteriorCovOp Φ φ) = posteriorCovBilin Φ ψ φ := by
  rw [posteriorCovOp_eq_sub_posteriorMean, map_sub, apply_posteriorMean, posteriorCovBilin_def]
  rw [show (fun j ↦ Φ j (rkhsCovOp U φ)) = fun j ↦ φ (rkhsCovOp U (Φ j)) from
    funext fun j ↦ apply_rkhsCovOp_comm φ (Φ j)]
/-- Symmetry `posteriorCovBilin Φ ψ φ = posteriorCovBilin Φ φ ψ` for any `Φ`. -/
theorem posteriorCovBilin_symm (Φ : Fin n → StrongDual ℝ U) (ψ φ : StrongDual ℝ U) :
    posteriorCovBilin Φ ψ φ = posteriorCovBilin Φ φ ψ := by
  rw [posteriorCovBilin_def, posteriorCovBilin_def, apply_rkhsCovOp_comm φ ψ]
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gramMatrix_inv_transpose,
    dotProduct_comm]

end GramAndPosterior

/-! ### 4. Orthogonal projection geometry and minimum-norm optimal recovery -/

section ObsKernel

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ}

/-- Joint observation nullspace `⋂_i ker(Φ_i) ≤ U`. -/
def obsKernel (Φ : Fin n → StrongDual ℝ U) : Submodule ℝ U :=
  ⨅ i : Fin n, LinearMap.ker (Φ i).toLinearMap
theorem obsKernel_def (Φ : Fin n → StrongDual ℝ U) :
    obsKernel Φ = ⨅ i : Fin n, LinearMap.ker (Φ i).toLinearMap := by rfl
@[simp, grind =] theorem mem_obsKernel_iff {Φ : Fin n → StrongDual ℝ U} {u : U} :
    u ∈ obsKernel Φ ↔ ∀ i, Φ i u = 0 := by simp [obsKernel_def]

end ObsKernel

section ProjectionHelper

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private theorem starProjection_congr {K₁ K₂ : Submodule ℝ U}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by subst h; rfl

end ProjectionHelper

section OptimalRecovery

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {n : ℕ}

/-- Finite-dimensional Riesz observation subspace `span_ℝ {𝒦(Φ_i) | i : Fin n} ≤ U`. -/
def obsSpan (Φ : Fin n → StrongDual ℝ U) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range fun i ↦ rkhsCovOp U (Φ i))
theorem obsSpan_def (Φ : Fin n → StrongDual ℝ U) :
    obsSpan Φ = Submodule.span ℝ (Set.range fun i ↦ rkhsCovOp U (Φ i)) := by rfl
/-- `obsSpan Φ` is finite-dimensional. -/
instance instFiniteDimensionalObsSpan (Φ : Fin n → StrongDual ℝ U) :
    FiniteDimensional ℝ (obsSpan Φ) := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
/-- `obsSpan Φ` is a complete subspace of `U`, hence admits an orthogonal projection. -/
instance instCompleteSpaceObsSpan (Φ : Fin n → StrongDual ℝ U) : CompleteSpace (obsSpan Φ) :=
  FiniteDimensional.completeSpace ℝ (obsSpan Φ)
theorem rkhsCovOp_mem_obsSpan (Φ : Fin n → StrongDual ℝ U) (i : Fin n) :
    rkhsCovOp U (Φ i) ∈ obsSpan Φ := Submodule.subset_span ⟨i, rfl⟩
theorem posteriorMean_mem_obsSpan (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ) :
    posteriorMean Φ y ∈ obsSpan Φ :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (rkhsCovOp_mem_obsSpan Φ i)
/-- Orthogonal-complement duality `(obsSpan Φ)ᗮ = obsKernel Φ`. -/
theorem obsSpan_orthogonal_eq_obsKernel (Φ : Fin n → StrongDual ℝ U) :
    (obsSpan Φ)ᗮ = obsKernel Φ := by
  ext u; rw [Submodule.mem_orthogonal, mem_obsKernel_iff]
  refine ⟨fun hu i ↦ ?_, fun hu v hv ↦ ?_⟩
  · rw [← inner_rkhsCovOp_left]; exact hu _ (rkhsCovOp_mem_obsSpan Φ i)
  · refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hv
    rcases hw with ⟨i, rfl⟩; rw [inner_rkhsCovOp_left, hu i]
/-- `obsKernel Φ` admits an orthogonal projection in `U`. -/
instance instHasOrthogonalProjectionObsKernel (Φ : Fin n → StrongDual ℝ U) :
    (obsKernel Φ).HasOrthogonalProjection := by
  rw [← obsSpan_orthogonal_eq_obsKernel]; infer_instance
/-- Double-orthogonal duality `(obsKernel Φ)ᗮ = obsSpan Φ`. -/
theorem obsKernel_orthogonal_eq_obsSpan (Φ : Fin n → StrongDual ℝ U) :
    (obsKernel Φ)ᗮ = obsSpan Φ := by
  rw [← obsSpan_orthogonal_eq_obsKernel]; exact (obsSpan Φ).orthogonal_orthogonal
/-- Projecting `u : U` onto `obsSpan Φ` preserves all observation functionals `Φ i`. -/
@[simp] theorem apply_starProjection_obsSpan (Φ : Fin n → StrongDual ℝ U) (u : U) (i : Fin n) :
    Φ i ((obsSpan Φ).starProjection u) = Φ i u := by
  have hmem : u - (obsSpan Φ).starProjection u ∈ obsKernel Φ := by
    rw [← obsSpan_orthogonal_eq_obsKernel]; exact Submodule.sub_starProjection_mem_orthogonal u
  have hi := (mem_obsKernel_iff.mp hmem) i
  rw [map_sub, sub_eq_zero] at hi; exact hi.symm
/-- Vectors with matching observations `Φ i u = Φ i v` have equal projections onto `obsSpan Φ`. -/
theorem starProjection_obsSpan_eq_of_forall_apply_eq (Φ : Fin n → StrongDual ℝ U) {u v : U}
    (h : ∀ i, Φ i u = Φ i v) : (obsSpan Φ).starProjection u = (obsSpan Φ).starProjection v := by
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply, Submodule.coe_eq_zero,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, obsSpan_orthogonal_eq_obsKernel,
    mem_obsKernel_iff]
  intro i; rw [map_sub, h i, sub_self]
/-- Canonical minimum-norm interpolant for general (possibly linearly dependent) observations `Φ`:
equals `(obsSpan Φ).starProjection u₀` when `{u : U | ∀ i, Φ i u = y i}` is nonempty (independent
of the witness `u₀`), and `0` when the constraint set is empty. -/
def minNormInterpolant (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ) : U :=
  have := Classical.propDecidable {u : U | ∀ i, Φ i u = y i}.Nonempty
  if h : {u : U | ∀ i, Φ i u = y i}.Nonempty then (obsSpan Φ).starProjection h.choose else 0
theorem minNormInterpolant_def (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ) :
    minNormInterpolant Φ y = (have := Classical.propDecidable {u : U | ∀ i, Φ i u = y i}.Nonempty
      if h : {u : U | ∀ i, Φ i u = y i}.Nonempty then (obsSpan Φ).starProjection h.choose
      else 0) := by rfl
/-- If `∀ i, Φ i u = y i`, then `minNormInterpolant Φ y = (obsSpan Φ).starProjection u`. -/
theorem minNormInterpolant_eq_starProjection (Φ : Fin n → StrongDual ℝ U) {y : Fin n → ℝ} {u : U}
    (hu : ∀ i, Φ i u = y i) : minNormInterpolant Φ y = (obsSpan Φ).starProjection u := by
  have hne : {v : U | ∀ i, Φ i v = y i}.Nonempty := ⟨u, hu⟩
  rw [minNormInterpolant_def]; simp only [hne, ↓reduceDIte]
  exact starProjection_obsSpan_eq_of_forall_apply_eq Φ fun i ↦ (hne.choose_spec i).trans (hu i).symm
@[simp] theorem minNormInterpolant_apply_self (Φ : Fin n → StrongDual ℝ U) (u : U) :
    minNormInterpolant Φ (fun i ↦ Φ i u) = (obsSpan Φ).starProjection u :=
  minNormInterpolant_eq_starProjection Φ fun _ ↦ rfl
theorem minNormInterpolant_mem_obsSpan (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ) :
    minNormInterpolant Φ y ∈ obsSpan Φ := by
  rw [minNormInterpolant_def]; split_ifs with h
  · exact Submodule.starProjection_apply_mem (obsSpan Φ) h.choose
  · exact Submodule.zero_mem _

/-- When `{u : U | ∀ i, Φ i u = y i}` is nonempty, `minNormInterpolant Φ y` interpolates `y`, lies
in `(obsKernel Φ)ᗮ`, and satisfies `‖u‖ ^ 2 = ‖u*‖ ^ 2 + ‖u - u*‖ ^ 2`. -/
theorem minNormInterpolant_spec (Φ : Fin n → StrongDual ℝ U) {y : Fin n → ℝ}
    (hA : {u : U | ∀ i, Φ i u = y i}.Nonempty) :
    (∀ i, Φ i (minNormInterpolant Φ y) = y i) ∧ minNormInterpolant Φ y ∈ (obsKernel Φ)ᗮ ∧
      ∀ u : U, (∀ i, Φ i u = y i) →
        ‖u‖ ^ 2 = ‖minNormInterpolant Φ y‖ ^ 2 + ‖u - minNormInterpolant Φ y‖ ^ 2 := by
  obtain ⟨u₀, hu₀⟩ := hA
  have heq := minNormInterpolant_eq_starProjection Φ hu₀
  refine ⟨fun i ↦ by rw [heq, apply_starProjection_obsSpan, hu₀],
    by rw [obsKernel_orthogonal_eq_obsSpan]; exact minNormInterpolant_mem_obsSpan Φ y,
    fun u hu ↦ ?_⟩
  have hortho : ⟪minNormInterpolant Φ y, u - minNormInterpolant Φ y⟫_ℝ = 0 := by
    rw [minNormInterpolant_eq_starProjection Φ hu, real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero u _ (Submodule.starProjection_apply_mem _ u)
  conv_lhs => rw [(add_sub_cancel (minNormInterpolant Φ y) u).symm]
  rw [norm_add_sq_real, hortho]; ring

/-- **General minimum-norm optimal recovery** (possibly linearly dependent `Φ`): whenever
`A := {u : U | ∀ i, Φ i u = y i}` is nonempty, `minNormInterpolant Φ y` is the unique element of
`A` minimizing `‖·‖` on `A`. -/
theorem existsUnique_min_norm_interpolant (Φ : Fin n → StrongDual ℝ U) {y : Fin n → ℝ}
    (hA : {u : U | ∀ i, Φ i u = y i}.Nonempty) :
    ∃! uStar : U, uStar ∈ {u : U | ∀ i, Φ i u = y i} ∧
      IsMinOn norm {u : U | ∀ i, Φ i u = y i} uStar := by
  obtain ⟨hinterp, _, hpyth⟩ := minNormInterpolant_spec Φ hA
  refine ⟨minNormInterpolant Φ y, ⟨hinterp, fun u hu ↦ ?_⟩, fun u ⟨huA, humin⟩ ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp ?_
    rw [hpyth u hu]; linarith [sq_nonneg ‖u - minNormInterpolant Φ y‖]
  · have hsq_le : ‖u‖ ^ 2 ≤ ‖minNormInterpolant Φ y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg u) (humin hinterp) 2
    have hsub : ‖u - minNormInterpolant Φ y‖ ^ 2 = 0 := by
      linarith [hpyth u huA, sq_nonneg ‖u - minNormInterpolant Φ y‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

section LinearIndependentPosterior

variable {Φ : Fin n → StrongDual ℝ U}

/-- **Exact interpolation**: under `LinearIndependent ℝ Φ`, `Φ i (posteriorMean Φ y) = y i`. -/
@[simp] theorem apply_posteriorMean_self (hΦ : LinearIndependent ℝ Φ) (y : Fin n → ℝ)
    (i : Fin n) : Φ i (posteriorMean Φ y) = y i := by
  rw [apply_posteriorMean]
  change (gramMatrix Φ *ᵥ ((gramMatrix Φ)⁻¹ *ᵥ y)) i = y i
  rw [Matrix.mulVec_mulVec, gramMatrix_mul_inv hΦ, Matrix.one_mulVec]

/-- Under `LinearIndependent ℝ Φ`, `minNormInterpolant Φ y` coincides with `posteriorMean Φ y`. -/
theorem minNormInterpolant_eq_posteriorMean (hΦ : LinearIndependent ℝ Φ) (y : Fin n → ℝ) :
    minNormInterpolant Φ y = posteriorMean Φ y := by
  rw [minNormInterpolant_eq_starProjection Φ (apply_posteriorMean_self hΦ y)]
  exact Submodule.starProjection_eq_self_iff.mpr (posteriorMean_mem_obsSpan Φ y)

/-- Under `LinearIndependent ℝ Φ`, `posteriorMean Φ (fun i ↦ Φ i u) = (obsSpan Φ).starProjection u`.
-/
theorem posteriorMean_apply_eq_starProjection (hΦ : LinearIndependent ℝ Φ) (u : U) :
    posteriorMean Φ (fun i ↦ Φ i u) = (obsSpan Φ).starProjection u := by
  rw [← minNormInterpolant_eq_posteriorMean hΦ, minNormInterpolant_apply_self]

/-- **Pythagorean optimal recovery identity**: under `LinearIndependent ℝ Φ`, every `u : U`
satisfying `∀ i, Φ i u = y i` obeys
`‖u‖ ^ 2 = ‖posteriorMean Φ y‖ ^ 2 + ‖u - posteriorMean Φ y‖ ^ 2`. -/
theorem norm_sq_eq_posteriorMean_add_sub (hΦ : LinearIndependent ℝ Φ) {y : Fin n → ℝ} {u : U}
    (hu : ∀ i, Φ i u = y i) :
    ‖u‖ ^ 2 = ‖posteriorMean Φ y‖ ^ 2 + ‖u - posteriorMean Φ y‖ ^ 2 := by
  simpa only [minNormInterpolant_eq_posteriorMean hΦ y] using
    (minNormInterpolant_spec Φ ⟨u, hu⟩).2.2 u hu

/-- **Unique minimum-norm recovery**: under `LinearIndependent ℝ Φ`, `posteriorMean Φ y` belongs to
`{u : U | ∀ i, Φ i u = y i}` and strictly minimizes `‖·‖` on that affine subspace. -/
theorem posteriorMean_unique_min_norm (hΦ : LinearIndependent ℝ Φ) (y : Fin n → ℝ) :
    (∀ i, Φ i (posteriorMean Φ y) = y i) ∧
      IsMinOn norm {u : U | ∀ i, Φ i u = y i} (posteriorMean Φ y) ∧
      ∀ u : U, (∀ i, Φ i u = y i) → (‖u‖ ≤ ‖posteriorMean Φ y‖ ↔ u = posteriorMean Φ y) := by
  refine ⟨apply_posteriorMean_self hΦ y, fun u hu ↦ ?_,
    fun u hu ↦ ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp ?_
    rw [norm_sq_eq_posteriorMean_add_sub hΦ hu]; linarith [sq_nonneg ‖u - posteriorMean Φ y‖]
  · have hsq_le : ‖u‖ ^ 2 ≤ ‖posteriorMean Φ y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hle 2
    have hsub : ‖u - posteriorMean Φ y‖ ^ 2 = 0 := by
      linarith [norm_sq_eq_posteriorMean_add_sub hΦ hu, sq_nonneg ‖u - posteriorMean Φ y‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
/-- Under `LinearIndependent ℝ Φ`, `posteriorCovOp Φ φ` equals the orthogonal projection of
`rkhsCovOp U φ` onto `obsKernel Φ = ⨅ i, ker (Φ i)`. -/
theorem posteriorCovOp_eq_starProjection_obsKernel (hΦ : LinearIndependent ℝ Φ)
    (φ : StrongDual ℝ U) : posteriorCovOp Φ φ = (obsKernel Φ).starProjection (rkhsCovOp U φ) := by
  rw [posteriorCovOp_eq_sub_posteriorMean, posteriorMean_apply_eq_starProjection hΦ,
    ← Submodule.starProjection_orthogonal_val,
    starProjection_congr (obsSpan_orthogonal_eq_obsKernel Φ)]
/-- Equivalent form of `posteriorCovOp_eq_starProjection_obsKernel` onto
`(span_ℝ (range (rkhsCovOp U ∘ Φ)))ᗮ`. -/
theorem posteriorCovOp_eq_starProjection_orthogonal_span (hΦ : LinearIndependent ℝ Φ)
    (φ : StrongDual ℝ U) : posteriorCovOp Φ φ =
      (Submodule.span ℝ (Set.range (rkhsCovOp U ∘ Φ)))ᗮ.starProjection (rkhsCovOp U φ) := by
  rw [posteriorCovOp_eq_starProjection_obsKernel hΦ,
    ← starProjection_congr (obsSpan_orthogonal_eq_obsKernel Φ)]; rfl
/-- Inner-product formula `posteriorCovBilin Φ ψ φ = ⟪posteriorCovOp Φ ψ, posteriorCovOp Φ φ⟫_ℝ`.
-/
theorem posteriorCovBilin_eq_inner_posteriorCovOp (hΦ : LinearIndependent ℝ Φ)
    (ψ φ : StrongDual ℝ U) :
    posteriorCovBilin Φ ψ φ = ⟪posteriorCovOp Φ ψ, posteriorCovOp Φ φ⟫_ℝ := by
  rw [← apply_posteriorCovOp, ← inner_rkhsCovOp_left,
    posteriorCovOp_eq_starProjection_obsKernel hΦ ψ,
    posteriorCovOp_eq_starProjection_obsKernel hΦ φ]
  conv_lhs =>
    rw [(add_sub_cancel ((obsKernel Φ).starProjection (rkhsCovOp U ψ)) (rkhsCovOp U ψ)).symm]
  rw [inner_add_left,
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _), add_zero]
/-- Diagonal norm-square formula `posteriorCovBilin Φ φ φ = ‖posteriorCovOp Φ φ‖ ^ 2`. -/
theorem posteriorCovBilin_self_eq_norm_sq (hΦ : LinearIndependent ℝ Φ) (φ : StrongDual ℝ U) :
    posteriorCovBilin Φ φ φ = ‖posteriorCovOp Φ φ‖ ^ 2 := by
  rw [posteriorCovBilin_eq_inner_posteriorCovOp hΦ, real_inner_self_eq_norm_sq]
/-- Nonnegativity `0 ≤ posteriorCovBilin Φ φ φ` under `LinearIndependent ℝ Φ`. -/
theorem posteriorCovBilin_self_nonneg (hΦ : LinearIndependent ℝ Φ) (φ : StrongDual ℝ U) :
    0 ≤ posteriorCovBilin Φ φ φ := by rw [posteriorCovBilin_self_eq_norm_sq hΦ]; exact sq_nonneg _
/-- Zero posterior covariance operator at every training functional: `posteriorCovOp Φ (Φ i) = 0`.
-/
@[simp] theorem posteriorCovOp_apply_self_eq_zero (hΦ : LinearIndependent ℝ Φ) (i : Fin n) :
    posteriorCovOp Φ (Φ i) = 0 := by
  rw [posteriorCovOp_eq_starProjection_obsKernel hΦ, Submodule.starProjection_apply,
    Submodule.coe_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff,
    obsKernel_orthogonal_eq_obsSpan]
  exact rkhsCovOp_mem_obsSpan Φ i
/-- Zero posterior uncertainty at training functionals: `posteriorCovBilin Φ (Φ i) (Φ i) = 0`. -/
@[simp] theorem posteriorCovBilin_self_apply_eq_zero (hΦ : LinearIndependent ℝ Φ) (i : Fin n) :
    posteriorCovBilin Φ (Φ i) (Φ i) = 0 := by
  rw [posteriorCovBilin_self_eq_norm_sq hΦ, posteriorCovOp_apply_self_eq_zero hΦ, norm_zero]
  norm_num
/-- Exact variance decomposition:
`φ (𝒦 φ) = posteriorCovBilin Φ φ φ + ‖posteriorMean Φ (fun i ↦ Φ i (𝒦 φ))‖ ^ 2`. -/
theorem apply_rkhsCovOp_eq_posteriorCovBilin_add_norm_sq (hΦ : LinearIndependent ℝ Φ)
    (φ : StrongDual ℝ U) : φ (rkhsCovOp U φ) =
      posteriorCovBilin Φ φ φ + ‖posteriorMean Φ (fun i ↦ Φ i (rkhsCovOp U φ))‖ ^ 2 := by
  have hpyth := norm_sq_eq_posteriorMean_add_sub hΦ (u := rkhsCovOp U φ) fun _ ↦ rfl
  rw [← inner_rkhsCovOp, real_inner_self_eq_norm_sq, hpyth, posteriorCovBilin_self_eq_norm_sq hΦ,
    posteriorCovOp_eq_sub_posteriorMean, add_comm]
/-- **Conditioning reduces variance**: `posteriorCovBilin Φ φ φ ≤ φ (rkhsCovOp U φ)`. -/
theorem posteriorCovBilin_self_le (hΦ : LinearIndependent ℝ Φ) (φ : StrongDual ℝ U) :
    posteriorCovBilin Φ φ φ ≤ φ (rkhsCovOp U φ) := by
  rw [apply_rkhsCovOp_eq_posteriorCovBilin_add_norm_sq hΦ]
  linarith [sq_nonneg ‖posteriorMean Φ (fun i ↦ Φ i (rkhsCovOp U φ))‖]
/-- Under `LinearIndependent ℝ Φ`, `posteriorCovBilin Φ` is a covariance kernel on `StrongDual ℝ U`.
-/
theorem isCovarianceKernel_posteriorCovBilin (hΦ : LinearIndependent ℝ Φ) :
    ProbabilityTheory.IsCovarianceKernel (posteriorCovBilin Φ) := by
  have heq : posteriorCovBilin Φ = fun ψ φ ↦ ⟪posteriorCovOp Φ ψ, posteriorCovOp Φ φ⟫_ℝ := by
    ext ψ φ; exact posteriorCovBilin_eq_inner_posteriorCovOp hΦ ψ φ
  exact heq ▸ ProbabilityTheory.isCovarianceKernel_inner (posteriorCovOp Φ)
end LinearIndependentPosterior
end OptimalRecovery

/-! ### 5. Probabilistic Gaussian conditioning and posterior uncertainty quantification -/

section ResidualDefs
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {n : ℕ}
  {Ω_prob : Type*}
/-- Regression weight vector `c_ψ = Θ⁻¹ (Φ 𝒦 ψ) ∈ ℝⁿ` of `ψ ∈ U*` onto observations `Φ`. -/
def posteriorWeights (Φ : Fin n → StrongDual ℝ U) (ψ : StrongDual ℝ U) : Fin n → ℝ :=
  (gramMatrix Φ)⁻¹ *ᵥ fun i ↦ Φ i (rkhsCovOp U ψ)
theorem posteriorWeights_def (Φ : Fin n → StrongDual ℝ U) (ψ : StrongDual ℝ U) :
    posteriorWeights Φ ψ = (gramMatrix Φ)⁻¹ *ᵥ fun i ↦ Φ i (rkhsCovOp U ψ) := by rfl
/-- Symmetry identity `ψ (posteriorMean Φ y) = ∑_i posteriorWeights Φ ψ i * y i`. -/
theorem apply_posteriorMean_eq_sum_posteriorWeights (Φ : Fin n → StrongDual ℝ U) (y : Fin n → ℝ)
    (ψ : StrongDual ℝ U) : ψ (posteriorMean Φ y) = ∑ i : Fin n, posteriorWeights Φ ψ i * y i := by
  rw [apply_posteriorMean, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    gramMatrix_inv_transpose, show (fun i ↦ ψ (rkhsCovOp U (Φ i))) =
      fun i ↦ Φ i (rkhsCovOp U ψ) from funext fun i ↦ apply_rkhsCovOp_comm (Φ i) ψ,
    ← posteriorWeights_def, dotProduct]
/-- Conditioning residual `R_ψ(ω) = ξ_ψ(ω) - ∑_i (c_ψ)_i ξ_{Φ_i}(ω)`. -/
def posteriorResidual (Φ : Fin n → StrongDual ℝ U) (ξ : StrongDual ℝ U → Ω_prob → ℝ)
    (ψ : StrongDual ℝ U) (ω : Ω_prob) : ℝ :=
  ξ ψ ω - ∑ i : Fin n, posteriorWeights Φ ψ i * ξ (Φ i) ω
theorem posteriorResidual_def (Φ : Fin n → StrongDual ℝ U) (ξ : StrongDual ℝ U → Ω_prob → ℝ)
    (ψ : StrongDual ℝ U) (ω : Ω_prob) :
    posteriorResidual Φ ξ ψ ω = ξ ψ ω - ∑ i : Fin n, posteriorWeights Φ ψ i * ξ (Φ i) ω := by rfl
/-- Exact pathwise conditioning decomposition
`ξ ψ ω = ψ (posteriorMean Φ (fun i ↦ ξ (Φ i) ω)) + posteriorResidual Φ ξ ψ ω`. -/
theorem eval_eq_apply_posteriorMean_add_posteriorResidual (Φ : Fin n → StrongDual ℝ U)
    (ξ : StrongDual ℝ U → Ω_prob → ℝ) (ψ : StrongDual ℝ U) (ω : Ω_prob) :
    ξ ψ ω = ψ (posteriorMean Φ (fun i ↦ ξ (Φ i) ω)) + posteriorResidual Φ ξ ψ ω := by
  rw [apply_posteriorMean_eq_sum_posteriorWeights, posteriorResidual_def, add_sub_cancel]
end ResidualDefs

section GaussianConditioning
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {n : ℕ}
  {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {P : Measure Ω_prob}
private theorem hasGaussianLaw_linearComb_and_obs {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : Fin n → StrongDual ℝ U) (ψ : StrongDual ℝ U)
    (w : Fin n → ℝ) : HasGaussianLaw
      (fun ω ↦ (fun _ : Unit ↦ ξ ψ ω - ∑ i : Fin n, w i * ξ (Φ i) ω, fun j : Fin n ↦ ξ (Φ j) ω))
      P := by
  classical
  let I : Finset (StrongDual ℝ U) := insert ψ (Finset.univ.image Φ)
  have hψ : ψ ∈ I := Finset.mem_insert_self ψ _
  have hΦI (i : Fin n) : Φ i ∈ I :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem Φ (Finset.mem_univ i))
  let L₁ : (I → ℝ) →L[ℝ] Unit → ℝ := ContinuousLinearMap.pi fun _ : Unit ↦
    ContinuousLinearMap.proj (R := ℝ) ⟨ψ, hψ⟩ -
      ∑ i : Fin n, w i • ContinuousLinearMap.proj (R := ℝ) ⟨Φ i, hΦI i⟩
  let L₂ : (I → ℝ) →L[ℝ] Fin n → ℝ :=
    ContinuousLinearMap.pi fun j : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) ⟨Φ j, hΦI j⟩
  have heq : (fun ω ↦ (fun _ : Unit ↦ ξ ψ ω - ∑ i : Fin n, w i * ξ (Φ i) ω,
      fun j : Fin n ↦ ξ (Φ j) ω)) = (L₁.prod L₂) ∘ fun ω ↦ I.restrict (ξ · ω) := by
    ext ω <;> simp [L₁, L₂, Finset.restrict_def]
  rw [heq]; exact (hξ.isGaussianProcess.hasGaussianLaw I).map (L₁.prod L₂)
/-- The entire residual family `(ψ, ω) ↦ posteriorResidual Φ ξ ψ ω` is a Gaussian process. -/
theorem isGaussianProcess_posteriorResidual {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : Fin n → StrongDual ℝ U) :
    ProbabilityTheory.IsGaussianProcess (posteriorResidual Φ ξ) P := by
  classical
  refine hξ.isGaussianProcess.of_isGaussianProcess fun ψ ↦ ?_
  let I : Finset (StrongDual ℝ U) := insert ψ (Finset.univ.image Φ)
  have hψ : ψ ∈ I := Finset.mem_insert_self ψ _
  have hΦI (i : Fin n) : Φ i ∈ I :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem Φ (Finset.mem_univ i))
  refine ⟨I, ContinuousLinearMap.proj (R := ℝ) ⟨ψ, hψ⟩ -
      ∑ i : Fin n, posteriorWeights Φ ψ i • ContinuousLinearMap.proj (R := ℝ) ⟨Φ i, hΦI i⟩,
    fun ω ↦ ?_⟩
  simp [posteriorResidual_def, Finset.restrict_def]
/-- Marginal Gaussianity `HasGaussianLaw (posteriorResidual Φ ξ ψ) P`. -/
theorem hasGaussianLaw_posteriorResidual {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : Fin n → StrongDual ℝ U) (ψ : StrongDual ℝ U) :
    HasGaussianLaw (posteriorResidual Φ ξ ψ) P :=
  (isGaussianProcess_posteriorResidual hξ Φ).hasGaussianLaw_eval ψ
/-- Zero expectation `∫ ω, posteriorResidual Φ ξ ψ ω ∂P = 0`. -/
theorem integral_posteriorResidual_eq_zero {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : Fin n → StrongDual ℝ U) (ψ : StrongDual ℝ U) :
    ∫ ω, posteriorResidual Φ ξ ψ ω ∂P = 0 := by
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, posteriorWeights Φ ψ i * ξ (Φ i) ω) P :=
    integrable_finsetSum _ fun i _ ↦ (hξ.integrable_eval (Φ i)).const_mul _
  simp_rw [posteriorResidual_def]
  rw [integral_sub (hξ.integrable_eval ψ) hsum_int, hξ.integral_eq_zero ψ,
    integral_finsetSum _ fun i _ ↦ (hξ.integrable_eval (Φ i)).const_mul _]
  simp [integral_const_mul, hξ.integral_eq_zero]
/-- Under `LinearIndependent ℝ Φ`, `posteriorResidual Φ ξ ψ` is uncorrelated with `ξ (Φ j)`. -/
theorem covariance_posteriorResidual_obs_eq_zero {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) (ψ : StrongDual ℝ U) (j : Fin n) :
    cov[posteriorResidual Φ ξ ψ, ξ (Φ j); P] = 0 := by
  have := hξ.isProbabilityMeasure
  have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin n, posteriorWeights Φ ψ i * ξ (Φ i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hξ.memLp_two_eval (Φ i)).const_mul _
  rw [funext (posteriorResidual_def Φ ξ ψ),
    covariance_fun_sub_left (hξ.memLp_two_eval ψ) hsum_lp (hξ.memLp_two_eval (Φ j)),
    covariance_fun_sum_left (fun i ↦ (hξ.memLp_two_eval (Φ i)).const_mul _)
      (hξ.memLp_two_eval (Φ j)), hξ.covariance_eq]
  have hterm : (∑ i : Fin n, cov[fun ω ↦ posteriorWeights Φ ψ i * ξ (Φ i) ω, ξ (Φ j); P]) =
      (gramMatrix Φ *ᵥ posteriorWeights Φ ψ) j := by
    simp only [mulVec, dotProduct, gramMatrix_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_const_mul_left, hξ.covariance_eq, apply_rkhsCovOp_comm (Φ j) (Φ i), mul_comm]
  rw [hterm, posteriorWeights_def, Matrix.mulVec_mulVec, gramMatrix_mul_inv hΦ, Matrix.one_mulVec,
    apply_rkhsCovOp_comm ψ (Φ j), sub_self]
/-- **Gaussian independence of residual and observations**: under `LinearIndependent ℝ Φ`,
`posteriorResidual Φ ξ ψ` is independent of `fun ω i ↦ ξ (Φ i) ω`. -/
theorem indepFun_posteriorResidual_obs {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) (ψ : StrongDual ℝ U) :
    IndepFun (posteriorResidual Φ ξ ψ) (fun ω i ↦ ξ (Φ i) ω) P := by
  have hind := HasGaussianLaw.indepFun_of_covariance_eval
    (hasGaussianLaw_linearComb_and_obs hξ Φ ψ (posteriorWeights Φ ψ)) fun _ j ↦ by
      rw [← funext (posteriorResidual_def Φ ξ ψ)]
      exact covariance_posteriorResidual_obs_eq_zero hξ hΦ ψ j
  exact hind.comp (measurable_pi_apply ()) measurable_id
/-- Pairwise independence of `posteriorResidual Φ ξ ψ` and each `ξ (Φ j)` via
`HasGaussianLaw.indepFun_of_covariance_eq_zero`. -/
theorem indepFun_posteriorResidual_single_obs {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) (ψ : StrongDual ℝ U) (j : Fin n) :
    IndepFun (posteriorResidual Φ ξ ψ) (ξ (Φ j)) P := by
  have hjoint := (hasGaussianLaw_linearComb_and_obs hξ Φ ψ (posteriorWeights Φ ψ)).map
    ((ContinuousLinearMap.proj (R := ℝ) ()).prodMap (ContinuousLinearMap.proj (R := ℝ) j))
  have heq : (((ContinuousLinearMap.proj (R := ℝ) ()).prodMap (ContinuousLinearMap.proj (R := ℝ) j))
      ∘ fun ω ↦ (fun _ : Unit ↦ ξ ψ ω - ∑ i : Fin n, posteriorWeights Φ ψ i * ξ (Φ i) ω,
        fun k : Fin n ↦ ξ (Φ k) ω)) = fun ω ↦ (posteriorResidual Φ ξ ψ ω, ξ (Φ j) ω) := by
    ext ω <;> simp [posteriorResidual_def]
  rw [heq] at hjoint
  exact HasGaussianLaw.indepFun_of_covariance_eq_zero hjoint
    (covariance_posteriorResidual_obs_eq_zero hξ hΦ ψ j)
/-- Posterior covariance identity `cov[posteriorResidual Φ ξ ψ, posteriorResidual Φ ξ φ; P] =
posteriorCovBilin Φ ψ φ` under `LinearIndependent ℝ Φ`. -/
theorem covariance_posteriorResidual {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) (ψ φ : StrongDual ℝ U) :
    cov[posteriorResidual Φ ξ ψ, posteriorResidual Φ ξ φ; P] = posteriorCovBilin Φ ψ φ := by
  have := hξ.isProbabilityMeasure
  have hRψ_lp : MemLp (posteriorResidual Φ ξ ψ) 2 P :=
    (hasGaussianLaw_posteriorResidual hξ Φ ψ).memLp_two
  have hsumφ_lp : MemLp (fun ω ↦ ∑ i : Fin n, posteriorWeights Φ φ i * ξ (Φ i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hξ.memLp_two_eval (Φ i)).const_mul _
  have hsumψ_lp : MemLp (fun ω ↦ ∑ i : Fin n, posteriorWeights Φ ψ i * ξ (Φ i) ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hξ.memLp_two_eval (Φ i)).const_mul _
  rw [funext (posteriorResidual_def Φ ξ φ),
    covariance_fun_sub_right hRψ_lp (hξ.memLp_two_eval φ) hsumφ_lp,
    covariance_fun_sum_right (fun i ↦ (hξ.memLp_two_eval (Φ i)).const_mul _) hRψ_lp]
  have hzero : (∑ i : Fin n,
      cov[posteriorResidual Φ ξ ψ, fun ω ↦ posteriorWeights Φ φ i * ξ (Φ i) ω; P]) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [covariance_const_mul_right, covariance_posteriorResidual_obs_eq_zero hξ hΦ ψ i, mul_zero]
  rw [hzero, sub_zero, funext (posteriorResidual_def Φ ξ ψ),
    covariance_fun_sub_left (hξ.memLp_two_eval ψ) hsumψ_lp (hξ.memLp_two_eval φ),
    covariance_fun_sum_left (fun i ↦ (hξ.memLp_two_eval (Φ i)).const_mul _)
      (hξ.memLp_two_eval φ), hξ.covariance_eq, posteriorCovBilin_def]
  congr 1
  have hsum_eq : (∑ i : Fin n, cov[fun ω ↦ posteriorWeights Φ ψ i * ξ (Φ i) ω, ξ φ; P]) =
      ∑ i : Fin n, posteriorWeights Φ ψ i * φ (rkhsCovOp U (Φ i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [covariance_const_mul_left, hξ.covariance_eq, apply_rkhsCovOp_comm φ (Φ i)]
  rw [hsum_eq, ← apply_posteriorMean_eq_sum_posteriorWeights, apply_posteriorMean]
/-- **Posterior variance identity**: `Var[posteriorResidual Φ ξ ψ; P] = posteriorCovBilin Φ ψ ψ`. -/
theorem variance_posteriorResidual {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) (ψ : StrongDual ℝ U) :
    Var[posteriorResidual Φ ξ ψ; P] = posteriorCovBilin Φ ψ ψ := by
  have := hξ.isProbabilityMeasure
  rw [← covariance_self (hasGaussianLaw_posteriorResidual hξ Φ ψ).aemeasurable,
    covariance_posteriorResidual hξ hΦ]
/-- **Posterior standard deviation formula**:
`√(Var[posteriorResidual Φ ξ ψ; P]) = √(posteriorCovBilin Φ ψ ψ)`. -/
theorem sqrt_variance_posteriorResidual {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) (ψ : StrongDual ℝ U) :
    Real.sqrt (Var[posteriorResidual Φ ξ ψ; P]) = Real.sqrt (posteriorCovBilin Φ ψ ψ) := by
  rw [variance_posteriorResidual hξ hΦ]

/-- **General Gaussian conditioning without linear independence**: for ANY finite family
`Φ : Fin n → StrongDual ℝ U` (even linearly dependent) and `ψ ∈ U*`, almost surely the observation
vector `fun i ↦ ξ (Φ i) ω` is realizable in `U`, and the conditional expectation of `ξ ψ` given
`comap (fun ω i ↦ ξ (Φ i) ω)` equals `fun ω ↦ ψ (minNormInterpolant Φ (fun i ↦ ξ (Φ i) ω))` a.e. -/
theorem condExp_eval_eq_apply_minNormInterpolant {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (Φ : Fin n → StrongDual ℝ U) (ψ : StrongDual ℝ U)
    (hψ_meas : Measurable (ξ ψ)) (hΦ_meas : ∀ i, Measurable (ξ (Φ i))) :
    (∀ᵐ ω ∂P, {u : U | ∀ i, Φ i u = ξ (Φ i) ω}.Nonempty) ∧
      (P[ξ ψ | MeasurableSpace.comap (fun ω i ↦ ξ (Φ i) ω) inferInstance] =ᵐ[P]
        fun ω ↦ ψ (minNormInterpolant Φ (fun i ↦ ξ (Φ i) ω))) := by
  have := hξ.isProbabilityMeasure
  let T : U →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv.toLinearMap.comp
      (LinearMap.pi fun i ↦ (Φ i).toLinearMap)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (LinearMap.range T)ᗮ
  have hW_zero (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ W) :
      ∀ᵐ ω ∂P, ∑ i : Fin n, v i * ξ (Φ i) ω = 0 := by
    have hv_dual : (∑ i : Fin n, v i • Φ i) = 0 := by
      ext u
      simpa [T, PiLp.inner_apply, mul_comm] using
        (Submodule.mem_orthogonal (LinearMap.range T) v).mp hv _ ⟨u, rfl⟩
    have hv_vec : (∑ i : Fin n, v i • rkhsCovOp U (Φ i)) = 0 := by
      simp_rw [← map_smul, ← map_sum, hv_dual, map_zero]
    let Z : Ω_prob → ℝ := fun ω ↦ ∑ i : Fin n, v i * ξ (Φ i) ω
    have hZ_int : ∫ ω, Z ω ∂P = 0 := by
      simp only [Z]; rw [integral_finsetSum _ fun i _ ↦ (hξ.integrable_eval (Φ i)).const_mul _]
      simp [integral_const_mul, hξ.integral_eq_zero]
    have hZ_var : Var[Z; P] = 0 := by
      change Var[fun ω ↦ ∑ i : Fin n, v i * ξ (Φ i) ω; P] = 0
      rw [variance_fun_sum fun i ↦ (hξ.memLp_two_eval (Φ i)).const_mul _]
      have hquad : (∑ i : Fin n, ∑ j : Fin n,
          cov[fun ω ↦ v i * ξ (Φ i) ω, fun ω ↦ v j * ξ (Φ j) ω; P]) =
          ‖∑ i : Fin n, v i • rkhsCovOp U (Φ i)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right, hξ.covariance_eq,
          real_inner_smul_left, real_inner_smul_right, inner_rkhsCovOp]
      simp [hquad, hv_vec]
    have hZ_lp : MemLp Z 2 P := memLp_finsetSum _ fun i _ ↦ (hξ.memLp_two_eval (Φ i)).const_mul _
    filter_upwards [ae_eq_integral_of_variance_eq_zero hZ_lp hZ_var] with ω hω
    simpa [hZ_int, Z] using hω
  let bW := stdOrthonormalBasis ℝ W
  have hae_realizable : ∀ᵐ ω ∂P, {u : U | ∀ i, Φ i u = ξ (Φ i) ω}.Nonempty := by
    have : CompleteSpace (LinearMap.range T) := FiniteDimensional.completeSpace ℝ _
    filter_upwards [ae_all_iff.mpr fun k ↦ hW_zero (bW k) (bW k).2] with ω hω
    let yLp : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i ↦ ξ (Φ i) ω)
    have hy_mem_orth : yLp ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      have hw_val : w = ∑ k, bW.repr ⟨w, hw⟩ k • (bW k : EuclideanSpace ℝ (Fin n)) := by
        simpa using congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩).symm
      rw [hw_val, sum_inner]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [real_inner_smul_left]
      have hk : ⟪(bW k : EuclideanSpace ℝ (Fin n)), yLp⟫_ℝ = 0 := by
        simpa [yLp, PiLp.inner_apply, mul_comm] using hω k
      rw [hk, mul_zero]
    rw [(LinearMap.range T).orthogonal_orthogonal] at hy_mem_orth
    rcases hy_mem_orth with ⟨u, hu⟩
    exact ⟨u, fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hu⟩
  have hmem_span : (obsSpan Φ).starProjection (rkhsCovOp U ψ) ∈
      LinearMap.range (Finsupp.linearCombination ℝ fun i : Fin n ↦ rkhsCovOp U (Φ i)) := by
    rw [Finsupp.range_linearCombination]
    exact Submodule.starProjection_apply_mem (obsSpan Φ) (rkhsCovOp U ψ)
  rcases hmem_span with ⟨w₀, hw₀⟩
  let w : Fin n → ℝ := fun i ↦ w₀ i
  have hw_proj : ∑ i : Fin n, w i • rkhsCovOp U (Φ i) =
      (obsSpan Φ).starProjection (rkhsCovOp U ψ) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, w] using hw₀
  let R : Ω_prob → ℝ := fun ω ↦ ξ ψ ω - ∑ i : Fin n, w i * ξ (Φ i) ω
  have hR_cov (j : Fin n) : cov[R, ξ (Φ j); P] = 0 := by
    have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin n, w i * ξ (Φ i) ω) 2 P :=
      memLp_finsetSum _ fun i _ ↦ (hξ.memLp_two_eval (Φ i)).const_mul _
    rw [covariance_fun_sub_left (hξ.memLp_two_eval ψ) hsum_lp (hξ.memLp_two_eval (Φ j)),
      covariance_fun_sum_left (fun i ↦ (hξ.memLp_two_eval (Φ i)).const_mul _)
        (hξ.memLp_two_eval (Φ j)), hξ.covariance_eq]
    have hterm : (∑ i : Fin n, cov[fun ω ↦ w i * ξ (Φ i) ω, ξ (Φ j); P]) =
        ⟪∑ i : Fin n, w i • rkhsCovOp U (Φ i), rkhsCovOp U (Φ j)⟫_ℝ := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [covariance_const_mul_left, hξ.covariance_eq, real_inner_smul_left, inner_rkhsCovOp]
    rw [hterm, hw_proj, ← inner_rkhsCovOp ψ (Φ j), ← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero _ _ (rkhsCovOp_mem_obsSpan Φ j)
  have hR_indep : IndepFun R (fun ω i ↦ ξ (Φ i) ω) P :=
    (HasGaussianLaw.indepFun_of_covariance_eval (hasGaussianLaw_linearComb_and_obs hξ Φ ψ w)
      fun _ j ↦ hR_cov j).comp (measurable_pi_apply ()) measurable_id
  let Y : Ω_prob → Fin n → ℝ := fun ω i ↦ ξ (Φ i) ω
  let M : Ω_prob → ℝ := fun ω ↦ ∑ i : Fin n, w i * Y ω i
  have hmY_le : MeasurableSpace.comap Y inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr hΦ_meas).comap_le
  have hmR_le : MeasurableSpace.comap R inferInstance ≤ mΩ :=
    (hψ_meas.sub (Finset.measurable_sum _ fun i _ ↦ (hΦ_meas i).const_mul _)).comap_le
  have hM_int : Integrable M P :=
    integrable_finsetSum _ fun i _ ↦ (hξ.integrable_eval (Φ i)).const_mul _
  have hR_mean : ∫ ω, R ω ∂P = 0 := by
    simp only [R]; rw [integral_sub (hξ.integrable_eval ψ) hM_int, hξ.integral_eq_zero ψ,
      integral_finsetSum _ fun i _ ↦ (hξ.integrable_eval (Φ i)).const_mul _]
    simp [integral_const_mul, hξ.integral_eq_zero]
  have hR_cond : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun _ ↦ 0 := by
    have hsm : StronglyMeasurable[MeasurableSpace.comap R inferInstance] R :=
      stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)
    simpa only [hR_mean] using MeasureTheory.condExp_indep_eq hmR_le hmY_le hsm hR_indep
  have hM_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] M :=
    (Continuous.stronglyMeasurable
      (by fun_prop : Continuous fun y : Fin n → ℝ ↦ ∑ i, w i * y i)).comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hdecomp : ξ ψ = M + R := funext fun ω ↦ by simp [M, R, Y]
  have hcond_M : P[ξ ψ | MeasurableSpace.comap Y inferInstance] =ᵐ[P] M := calc
    P[ξ ψ | MeasurableSpace.comap Y inferInstance] =
        P[M + R | MeasurableSpace.comap Y inferInstance] := by rw [hdecomp]
    _ =ᵐ[P] P[M | MeasurableSpace.comap Y inferInstance] +
        P[R | MeasurableSpace.comap Y inferInstance] :=
      condExp_add hM_int ((hξ.integrable_eval ψ).sub hM_int) _
    _ =ᵐ[P] M + fun _ ↦ 0 :=
      EventuallyEq.add (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmY_le hM_sm hM_int))
        hR_cond
    _ = M := by ext ω; simp
  refine ⟨hae_realizable, hcond_M.trans ?_⟩
  filter_upwards [hae_realizable] with ω ⟨u, hu⟩
  rw [minNormInterpolant_eq_starProjection Φ hu, ← inner_rkhsCovOp_left]
  have hselfadj : ⟪rkhsCovOp U ψ, (obsSpan Φ).starProjection u⟫_ℝ =
      ⟪(obsSpan Φ).starProjection (rkhsCovOp U ψ), u⟫_ℝ := by
    have h1 := Submodule.starProjection_inner_eq_zero (rkhsCovOp U ψ)
      ((obsSpan Φ).starProjection u) (Submodule.starProjection_apply_mem _ _)
    have h2 := Submodule.starProjection_inner_eq_zero u
      ((obsSpan Φ).starProjection (rkhsCovOp U ψ)) (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at h2
    exact h1.trans h2.symm
  rw [hselfadj, ← hw_proj, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, inner_rkhsCovOp_left, hu i]

/-- Under `LinearIndependent ℝ Φ` and measurable sample evaluations, the conditional expectation of
`ξ ψ` given `comap (fun ω i ↦ ξ (Φ i) ω)` equals
`fun ω ↦ ψ (posteriorMean Φ (fun i ↦ ξ (Φ i) ω))` almost everywhere. -/
theorem condExp_eval_eq_apply_posteriorMean {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) (ψ : StrongDual ℝ U) (hψ_meas : Measurable (ξ ψ))
    (hΦ_meas : ∀ i, Measurable (ξ (Φ i))) :
    P[ξ ψ | MeasurableSpace.comap (fun ω i ↦ ξ (Φ i) ω) inferInstance] =ᵐ[P]
      fun ω ↦ ψ (posteriorMean Φ (fun i ↦ ξ (Φ i) ω)) := by
  refine (condExp_eval_eq_apply_minNormInterpolant hξ Φ ψ hψ_meas hΦ_meas).2.trans ?_
  exact Eventually.of_forall fun ω ↦ by dsimp only; rw [minNormInterpolant_eq_posteriorMean hΦ]

end GaussianConditioning

/-! ### 6. Concrete nontrivial 2D SPD RKHS witness on `Fin 2` -/

section ConcreteWitness

/-- Concrete symmetric strictly positive-definite kernel `K = ((2, 1), (1, 2))` on `Fin 2`. -/
def finTwoSPDKernel (i j : Fin 2) : ℝ := if i = j then 2 else 1
theorem finTwoSPDKernel_def (i j : Fin 2) : finTwoSPDKernel i j = if i = j then 2 else 1 := by rfl
@[simp, grind =] theorem finTwoSPDKernel_self (i : Fin 2) : finTwoSPDKernel i i = 2 := by
  simp [finTwoSPDKernel_def]
theorem finTwoSPDKernel_zero_one : finTwoSPDKernel 0 1 = 1 := by norm_num [finTwoSPDKernel_def]
theorem finTwoSPDKernel_symm (i j : Fin 2) : finTwoSPDKernel i j = finTwoSPDKernel j i := by
  by_cases h : i = j <;> simp [finTwoSPDKernel_def, h, eq_comm]

private theorem posDef_finTwoSPDKernel : (Matrix.of finTwoSPDKernel).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsHermitian.ext fun i j ↦ by simpa using finTwoSPDKernel_symm j i, fun c hc ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  have hc0 : c i₀ ≠ 0 := hi₀
  have hsq_pos : 0 < c 0 ^ 2 + c 1 ^ 2 := by
    have h01 : i₀ = 0 ∨ i₀ = 1 := by omega
    rcases h01 with rfl | rfl <;> positivity
  have hexpand : star c ⬝ᵥ (Matrix.of finTwoSPDKernel *ᵥ c) =
      (c 0 + c 1) ^ 2 + (c 0 ^ 2 + c 1 ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      Matrix.of_apply, finTwoSPDKernel_self, finTwoSPDKernel_zero_one]
    rw [finTwoSPDKernel_symm 1 0, finTwoSPDKernel_zero_one]; ring
  rw [hexpand]; linarith [sq_nonneg (c 0 + c 1)]

/-- `finTwoSPDKernel` is strictly positive definite on `Fin 2`. -/
theorem isStrictlyPosDef_finTwoSPDKernel : Matrix.IsStrictlyPosDef finTwoSPDKernel :=
  Matrix.isStrictlyPosDef_iff.mpr
    ⟨posDef_finTwoSPDKernel.isHermitian, fun _ _ hx ↦ posDef_finTwoSPDKernel.submatrix hx⟩
/-- `Fact` instance registering operator-kernel positive semidefiniteness of `finTwoSPDKernel`. -/
instance instFactPosSemidefFinTwoSPDKernel :
    Fact (TauCeti.positiveDefiniteKernelOperator finTwoSPDKernel).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator isStrictlyPosDef_finTwoSPDKernel.posSemidef⟩
/-- Concrete 2D real scalar RKHS over `Fin 2` generated by `finTwoSPDKernel`. -/
abbrev FinTwoSPDRKHS : Type :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator finTwoSPDKernel)
@[grind =] theorem kernel_finTwoSPDRKHS (i j : Fin 2) :
    RKHS.kernel FinTwoSPDRKHS i j 1 = finTwoSPDKernel i j := by
  rw [RKHS.OfKernel.kernel_ofKernel]; simp

/-- Joint intended-domain verification on `FinTwoSPDRKHS` conditioning at node `0` with value `3`:
verifies linear independence of `Φ`, exact interpolation at `0`, nontrivial cross-node posterior
mean `3 / 2` at `1`, zero posterior variance at `0`, strictly positive yet strictly reduced
posterior variance `3 / 2 < 2` at `1`, and canonical Gaussian process independence and variance. -/
theorem finTwoSPDRKHS_joint_witness :
    let Φ : Fin 1 → StrongDual ℝ FinTwoSPDRKHS := fun _ ↦ RKHS.eval FinTwoSPDRKHS 0
    let y : Fin 1 → ℝ := fun _ ↦ 3
    let ψ₁ : StrongDual ℝ FinTwoSPDRKHS := RKHS.eval FinTwoSPDRKHS 1
    let ξ : StrongDual ℝ FinTwoSPDRKHS → (StrongDual ℝ FinTwoSPDRKHS → ℝ) → ℝ := fun φ ω ↦ ω φ
    LinearIndependent ℝ Φ ∧ posteriorMean Φ y 0 = 3 ∧ posteriorMean Φ y 1 = 3 / 2 ∧
      ‖posteriorMean Φ y‖ ^ 2 = 9 / 2 ∧ posteriorCovBilin Φ (Φ 0) (Φ 0) = 0 ∧
      posteriorCovBilin Φ ψ₁ ψ₁ = 3 / 2 ∧
      posteriorCovBilin Φ ψ₁ ψ₁ < ψ₁ (rkhsCovOp FinTwoSPDRKHS ψ₁) ∧
      IndepFun (posteriorResidual Φ ξ ψ₁) (fun ω i ↦ ξ (Φ i) ω) (canonicalGPLaw FinTwoSPDRKHS) ∧
      Var[posteriorResidual Φ ξ ψ₁; canonicalGPLaw FinTwoSPDRKHS] = 3 / 2 := by
  intro Φ y ψ₁ ξ
  have hinj : Function.Injective (fun _ : Fin 1 ↦ (0 : Fin 2)) := fun a b _ ↦ Subsingleton.elim a b
  have hΦ : LinearIndependent ℝ Φ := by
    have hspd : Matrix.IsStrictlyPosDef (fun i j : Fin 2 ↦ RKHS.kernel FinTwoSPDRKHS i j 1) := by
      simpa only [kernel_finTwoSPDRKHS] using isStrictlyPosDef_finTwoSPDKernel
    exact (isStrictlyPosDef_iff_linearIndependent_eval (U := FinTwoSPDRKHS)).mp hspd 1
      (fun _ ↦ 0) hinj
  have hprior0 : Φ 0 (rkhsCovOp FinTwoSPDRKHS (Φ 0)) = 2 := by simp [Φ]
  have hinv00 : (gramMatrix Φ)⁻¹ 0 0 = (2 : ℝ)⁻¹ := by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (gramMatrix_mul_inv hΦ)
    simp only [Matrix.mul_apply, Fin.sum_univ_one, gramMatrix_apply, hprior0,
      Matrix.one_apply_eq] at h00
    linarith
  have hc_y : ((gramMatrix Φ)⁻¹ *ᵥ y) 0 = 3 / 2 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hinv00]
    change (2 : ℝ)⁻¹ * 3 = 3 / 2; norm_num
  have hpm0 : posteriorMean Φ y 0 = 3 := by
    rw [← RKHS.eval_apply 0 (posteriorMean Φ y)]; exact apply_posteriorMean_self hΦ y 0
  have hpm1 : posteriorMean Φ y 1 = 3 / 2 := by
    rw [posteriorMean_apply, Fin.sum_univ_one, hc_y]
    have hk10 : Φ 0 (RKHS.scalarKer FinTwoSPDRKHS 1) = 1 := by simp [Φ, finTwoSPDKernel_zero_one]
    rw [hk10, mul_one]
  have hnorm_pm : ‖posteriorMean Φ y‖ ^ 2 = 9 / 2 := by
    rw [← real_inner_self_eq_norm_sq, posteriorMean_def, Fin.sum_univ_one, real_inner_smul_left,
      real_inner_smul_right, inner_rkhsCovOp, hc_y, hprior0]; norm_num
  have hprior1 : ψ₁ (rkhsCovOp FinTwoSPDRKHS ψ₁) = 2 := by simp [ψ₁]
  have hcross : ψ₁ (rkhsCovOp FinTwoSPDRKHS (Φ 0)) = 1 := by
    simp [ψ₁, Φ, finTwoSPDKernel_symm 1 0, finTwoSPDKernel_zero_one]
  have hcov1 : posteriorCovBilin Φ ψ₁ ψ₁ = 3 / 2 := by
    rw [posteriorCovBilin_def, hprior1, dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, hcross, hinv00]; norm_num
  have hgp := isCanonicalGaussianProcess_canonicalGPLaw FinTwoSPDRKHS
  refine ⟨hΦ, hpm0, hpm1, hnorm_pm, posteriorCovBilin_self_apply_eq_zero hΦ 0, hcov1, ?_,
    indepFun_posteriorResidual_obs hgp hΦ ψ₁, ?_⟩
  · rw [hcov1, hprior1]; norm_num
  · rw [variance_posteriorResidual hgp hΦ ψ₁, hcov1]

end ConcreteWitness

end Papers.arxiv_2407_07642
