module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, Hillary Fairbanks,
   "Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models",
   arXiv:2405.11179 (v1), https://arxiv.org/abs/2405.11179. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.Distributions.GaussianSum
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Hierarchical Sampling of Gaussian Random Fields via Mixed SPDE Discretization

This module formalizes Section 2.1 of Sohail Reddy and Hillary
Fairbanks, *Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models*
(`arXiv:2405.11179v1`), under standard Lean axioms:

1. **Whittle–Matérn SPDE scaling, exponential covariance, and $L^2$ white noise**
   (`\eqref{FracSPDE}`, `\eqref{SPDE}`, `\eqref{ExpCov}`): the unit-marginal-variance scaling
   factor `spdeScalingFactor`, its three-dimensional $\nu = 1/2$ reaction-diffusion evaluation
   $\sqrt{8 \pi \kappa}$, its spectral density identity with `Real.maternSpectralDensity` and unit
   total variance integral, the exponential covariance kernel `exponentialCovariance` bridged to
   `Real.maternCorrelation (1 / 2)`, and the $L^2$ white-noise generalized function
   `IsL2WhiteNoise` with zero mean, norm-squared variance, inner-product covariance, and concrete
   instantiation on `EuclideanSpace ℝ ι` under `ProbabilityTheory.stdGaussian`.
2. **Weak mixed reaction-diffusion SPDE** (`Problem 1`, `\eqref{SPDE:Mixed}`): the Hilbert-space
   mixed variational formulation `IsWeakMixedSPDESolution` on $R_h \times \Theta_h$, the flux-to-
   adjoint identity $\rho_h = -\mathrm{div}_h^* \theta_h$, coercivity of the reduced Schur
   bilinear form, and unconditional existence and uniqueness via Lax–Milgram for all
   $\kappa \neq 0$.
3. **Discrete finite-element saddle-point system and GRF sampler** (`\eqref{SPDE:Saddle}`): the
   block saddle-point matrix `spdeSaddleMatrix`, Schur-complement positive definiteness and block
   invertibility, the discrete sampler `spdeDiscreteSampler`, unique solution equivalence, and
   exact centered Gaussian laws for $W_h^{1/2} \xi_h \sim \mathcal{N}(0, W_h)$,
   $\mathcal{W}_h = W_h^{-1} \zeta_h \sim \mathcal{N}(0, W_h^{-1})$, and $\theta_h$.
4. **Multilevel / hierarchical white-noise and source-term decomposition** (`\eqref{MLDecomp}`,
   `\eqref{HLDecomp}`): the mass-weighted restriction operator `mgRestriction` ($\Pi = W_\ell^{-1}
   P^T W_L$), the $L^2$-orthogonal projection `l2ProjMatrix` ($\mathcal{Q}_L = P \Pi$), the
   conditioned white-noise decomposition `conditionedWhiteNoise`, all algebraic steps of the
   source-term decomposition `conditionedSourceTerm` and `conditionedSourceFromStdNormal`, the
   fundamental hierarchical covariance identity $\Pi^T W_\ell \Pi + (I - \Pi^T P^T) W_L
   (I - \Pi^T P^T)^T = W_L$, the exact Gaussian law $\widetilde{\zeta}_L \sim \mathcal{N}(0, W_L)$
   both from independent standard normals and recursively across nested levels, diagonal
   piecewise-constant mass matrix square roots, and a concrete two-level finite-element witness.

## Main declarations

- `Papers.arxiv_2405_11179.spdeScalingFactor`,
  `Papers.arxiv_2405_11179.spdeScalingFactor_three_one_half`,
  `Papers.arxiv_2405_11179.integral_spdeSpectralVariance_eq_one`,
  `Papers.arxiv_2405_11179.exponentialCovariance`,
  `Papers.arxiv_2405_11179.IsL2WhiteNoise`,
  `Papers.arxiv_2405_11179.isL2WhiteNoise_euclideanWhiteNoise`
- `Papers.arxiv_2405_11179.IsWeakMixedSPDESolution`,
  `Papers.arxiv_2405_11179.weakMixedScalarSolver`,
  `Papers.arxiv_2405_11179.weakMixedFluxSolver`,
  `Papers.arxiv_2405_11179.existsUnique_weakMixedSPDESolution`
- `Papers.arxiv_2405_11179.spdeSaddleMatrix`,
  `Papers.arxiv_2405_11179.spdeSchurMatrix`,
  `Papers.arxiv_2405_11179.isUnit_spdeSaddleMatrix`,
  `Papers.arxiv_2405_11179.spdeDiscreteSampler`,
  `Papers.arxiv_2405_11179.spdeSaddleMatrix_mulVec_iff_eq_sampler`,
  `Papers.arxiv_2405_11179.hasLaw_sourceFromStdGaussian`,
  `Papers.arxiv_2405_11179.hasLaw_discreteWhiteNoise`,
  `Papers.arxiv_2405_11179.hasLaw_spdeDiscreteSampler`
- `Papers.arxiv_2405_11179.mgRestriction`,
  `Papers.arxiv_2405_11179.l2ProjMatrix`,
  `Papers.arxiv_2405_11179.conditionedWhiteNoise`,
  `Papers.arxiv_2405_11179.conditionedSourceTerm`,
  `Papers.arxiv_2405_11179.conditionedSourceFromStdNormal`,
  `Papers.arxiv_2405_11179.hierarchicalSource_covariance_eq`,
  `Papers.arxiv_2405_11179.hasLaw_conditionedSourceTerm`,
  `Papers.arxiv_2405_11179.hasLaw_conditionedSourceFromStdNormal`,
  `Papers.arxiv_2405_11179.cfc_sqrt_diagonal`,
  `Papers.arxiv_2405_11179.hierarchical1D_joint_witness`

## Source correspondence

- `main.tex` (`arXiv:2405.11179v1`), `\label{subsec:MCMC:GRB}`
  (Section 2.1, lines 544–615):
  - `\label{Eq:FracSPDE}` (lines 546–556): `spdeScalingFactor`, `spdeScalingFactor_pos`,
    `spdeScalingFactor_sq_mul_rpow_eq_maternSpectralDensity`,
    `integral_spdeSpectralVariance_eq_one`, `IsL2WhiteNoise`, `euclideanWhiteNoise`,
    `isL2WhiteNoise_euclideanWhiteNoise`.
  - `\label{Eq:SPDE}`, `\label{Eq:ExpCov}`
    (lines 558–569): `spdeScalingFactor_three_one_half`, `exponentialCovariance`,
    `exponentialCovariance_eq_mul_maternCorrelation`.
  - Problem 1, `\label{Eq:SPDE:Mixed}` (lines 581–592): `IsWeakMixedSPDESolution`,
    `weakFlux_eq_neg_adjoint_iff`, `weakMixedSchurBilin`, `isCoercive_weakMixedSchurBilin`,
    `weakMixedScalarSolver`, `weakMixedFluxSolver`, `existsUnique_weakMixedSPDESolution`.
  - `\label{Eq:SPDE:Saddle}` (lines 594–598): `spdeSaddleMatrix`, `spdeSaddleRHS`,
    `spdeSaddleMatrix_mulVec_sumElim_eq_iff`, `spdeSchurMatrix`, `posDef_spdeSchurMatrix`,
    `isUnit_spdeSaddleMatrix`, `spdeDiscreteSampler`, `spdeDiscreteFlux`,
    `spdeSaddleMatrix_mulVec_iff_eq_sampler`, `hasLaw_sourceFromStdGaussian`,
    `hasLaw_discreteWhiteNoise`, `hasLaw_spdeDiscreteSampler`.
  - `\label{Eq:MLDecomp}`, `\label{Eq:HLDecomp}` (lines 600–614): `mgRestriction`,
    `mgRestriction_mul_prolongation`, `l2ProjMatrix`, `l2ProjMatrix_mulVec_eq_prolongation`,
    `conditionedWhiteNoise`, `conditionedSourceTerm`, `conditionedSourceFromStdNormal`,
    `mulVec_conditionedWhiteNoise_eq_add`, `mulVec_conditionedWhiteNoise_inv_eq_expanded`,
    `mulVec_conditionedWhiteNoise_inv_eq_conditionedSourceTerm`,
    `conditionedSourceFromStdNormal_ofLp`, `prolongation_transpose_mulVec_conditionedSourceTerm`,
    `hierarchicalSource_covariance_eq`, `hasLaw_conditionedSourceTerm`,
    `hasLaw_conditionedSourceFromStdNormal`, `cfc_sqrt_diagonal`, `hierarchical1D_joint_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11179

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators Matrix MatrixOrder NNReal

/-! ### Whittle–Matérn SPDE scaling, exponential covariance, and $L^2$ white noise -/

/-- Unit-marginal-variance scaling factor $g = (4\pi)^{d/4} \kappa^\nu
\sqrt{\Gamma(\nu + d/2) / \Gamma(\nu)}$ for the fractional Whittle–Matérn SPDE
$(\kappa^2 - \Delta)^{\alpha/2} \theta = g \mathcal{W}$ with $\alpha = \nu + d/2$. -/
def spdeScalingFactor (d : ℕ) (ν κ : ℝ) : ℝ :=
  (4 * Real.pi) ^ ((d : ℝ) / 4) * κ ^ ν *
    Real.sqrt (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν)

/-- Definitional expansion of `spdeScalingFactor`. -/
theorem spdeScalingFactor_def (d : ℕ) (ν κ : ℝ) :
    spdeScalingFactor d ν κ =
      (4 * Real.pi) ^ ((d : ℝ) / 4) * κ ^ ν *
        Real.sqrt (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν) := by rfl

/-- The Whittle–Matérn SPDE scaling factor is strictly positive for $\nu > 0$ and $\kappa > 0$. -/
theorem spdeScalingFactor_pos (d : ℕ) {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) :
    0 < spdeScalingFactor d ν κ := by
  rw [spdeScalingFactor_def]
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hΓα : 0 < Real.Gamma (ν + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hΓν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  positivity

/-- The Whittle–Matérn SPDE scaling factor is nonnegative for $\nu > 0$ and $\kappa \ge 0$. -/
theorem spdeScalingFactor_nonneg (d : ℕ) {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 ≤ κ) :
    0 ≤ spdeScalingFactor d ν κ := by
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · rw [spdeScalingFactor_def, Real.zero_rpow hν.ne', mul_zero, zero_mul]
  · exact (spdeScalingFactor_pos d hν hκ_pos).le

/-- In three spatial dimensions with smoothness $\nu = 1/2$, the integer-order reaction-diffusion
SPDE scaling factor simplifies to $g = \sqrt{8 \pi \kappa}$. -/
theorem spdeScalingFactor_three_one_half {κ : ℝ} (hκ : 0 ≤ κ) :
    spdeScalingFactor 3 (1 / 2) κ = Real.sqrt (8 * Real.pi * κ) := by
  have hlhs_nonneg : 0 ≤ spdeScalingFactor 3 (1 / 2) κ :=
    spdeScalingFactor_nonneg 3 (by norm_num) hκ
  rw [← Real.sqrt_sq hlhs_nonneg]
  congr 1
  rw [spdeScalingFactor_def]
  push_cast
  have hsum : (1 / 2 : ℝ) + 3 / 2 = 2 := by norm_num
  have hΓ2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hsum, hΓ2, Real.Gamma_one_half_eq]
  have h4pi_nonneg : 0 ≤ 4 * Real.pi := by positivity
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpow1 : ((4 * Real.pi) ^ ((3 : ℝ) / 4)) ^ 2 = (4 * Real.pi) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4pi_nonneg]; norm_num
  have hpow2 : (κ ^ (1 / 2 : ℝ)) ^ 2 = κ := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hκ]
  have hexp : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
  have hsqrt4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc
    ((4 * Real.pi) ^ ((3 : ℝ) / 4) * κ ^ (1 / 2 : ℝ) *
        Real.sqrt (1 / Real.sqrt Real.pi)) ^ 2
      = ((4 * Real.pi) ^ ((3 : ℝ) / 4)) ^ 2 * (κ ^ (1 / 2 : ℝ)) ^ 2 *
          (Real.sqrt (1 / Real.sqrt Real.pi)) ^ 2 := by ring
    _ = (4 * Real.pi) ^ ((3 : ℝ) / 2) * κ * (1 / Real.sqrt Real.pi) := by
          rw [hpow1, hpow2, Real.sq_sqrt (by positivity)]
    _ = (4 * Real.pi * Real.sqrt (4 * Real.pi)) * κ * (1 / Real.sqrt Real.pi) := by
          rw [hexp, Real.rpow_add (by positivity : 0 < 4 * Real.pi), Real.rpow_one,
            ← Real.sqrt_eq_rpow]
    _ = 8 * Real.pi * κ := by rw [hsqrt4]; field_simp [hsqrt_pi_pos.ne']; ring

/-- Spectral-density identity connecting `spdeScalingFactor` to `Real.maternSpectralDensity`:
$g^2 (\kappa^2 + \|\omega\|^2)^{-(\nu + d/2)} = (2\pi)^d S_{d,\nu,\kappa}(\omega)$. -/
theorem spdeScalingFactor_sq_mul_rpow_eq_maternSpectralDensity {E : Type*}
    [NormedAddCommGroup E] (d : ℕ) {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (ω : E) :
    spdeScalingFactor d ν κ ^ 2 * (κ ^ 2 + ‖ω‖ ^ 2) ^ (-(ν + (d : ℝ) / 2)) =
      (2 * Real.pi) ^ (d : ℝ) * Real.maternSpectralDensity d ν κ ω := by
  rw [spdeScalingFactor_def, Real.maternSpectralDensity_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hΓα : 0 < Real.Gamma (ν + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hΓν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have h4pi_sq : ((4 * Real.pi) ^ ((d : ℝ) / 4)) ^ 2 =
      2 ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) := by
    calc
      ((4 * Real.pi) ^ ((d : ℝ) / 4)) ^ 2
        = (4 * Real.pi) ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      _ = (4 : ℝ) ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) hpi_pos.le
      _ = 2 ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) := by
            congr 1
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
  have hκ_sq : (κ ^ ν) ^ 2 = κ ^ (2 * ν) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; congr 1; ring
  have h2pi_pow : (2 * Real.pi) ^ (d : ℝ) =
      2 ^ (d : ℝ) * (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2)) := by
    rw [Real.mul_rpow (by norm_num) hpi_pos.le, ← Real.rpow_add hpi_pos]; congr 2; ring
  have hpi_half_pos : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hpi_pos _
  have hdenom_pos : 0 < κ ^ 2 + ‖ω‖ ^ 2 := by positivity
  have hd_pos : 0 < (κ ^ 2 + ‖ω‖ ^ 2) ^ (ν + (d : ℝ) / 2) := Real.rpow_pos_of_pos hdenom_pos _
  calc
    ((4 * Real.pi) ^ ((d : ℝ) / 4) * κ ^ ν *
        Real.sqrt (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν)) ^ 2 *
        (κ ^ 2 + ‖ω‖ ^ 2) ^ (-(ν + (d : ℝ) / 2))
      = ((4 * Real.pi) ^ ((d : ℝ) / 4)) ^ 2 * (κ ^ ν) ^ 2 *
          (Real.sqrt (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν)) ^ 2 *
          (κ ^ 2 + ‖ω‖ ^ 2) ^ (-(ν + (d : ℝ) / 2)) := by ring
    _ = 2 ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) * κ ^ (2 * ν) *
          (Real.Gamma (ν + (d : ℝ) / 2) / Real.Gamma ν) *
          ((κ ^ 2 + ‖ω‖ ^ 2) ^ (ν + (d : ℝ) / 2))⁻¹ := by
          rw [h4pi_sq, hκ_sq, Real.sq_sqrt (by positivity), Real.rpow_neg hdenom_pos.le]
    _ = (2 * Real.pi) ^ (d : ℝ) *
          (Real.Gamma (ν + (d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ν) *
            (κ ^ (2 * ν) / (κ ^ 2 + ‖ω‖ ^ 2) ^ (ν + (d : ℝ) / 2))) := by
          rw [h2pi_pow]; field_simp [hΓν.ne', hpi_half_pos.ne', hd_pos.ne']

/-- Fourier-domain unit marginal variance identity: integrating the SPDE spectral density
$(2\pi)^{-d} g^2 (\kappa^2 + \|\omega\|^2)^{-(\nu + d/2)}$ over $\mathbb{R}^d$ yields $1$. -/
theorem integral_spdeSpectralVariance_eq_one (d : ℕ) {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) :
    ∫ ω : EuclideanSpace ℝ (Fin d),
      (2 * Real.pi) ^ (-(d : ℝ)) *
        (spdeScalingFactor d ν κ ^ 2 * (κ ^ 2 + ‖ω‖ ^ 2) ^ (-(ν + (d : ℝ) / 2))) = 1 := by
  have hcongr :
      (fun ω : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi) ^ (-(d : ℝ)) *
          (spdeScalingFactor d ν κ ^ 2 * (κ ^ 2 + ‖ω‖ ^ 2) ^ (-(ν + (d : ℝ) / 2)))) =
        fun ω ↦ Real.maternSpectralDensity d ν κ ω := by
    ext ω
    rw [spdeScalingFactor_sq_mul_rpow_eq_maternSpectralDensity d hν hκ ω, ← mul_assoc,
      ← Real.rpow_add (by positivity : 0 < 2 * Real.pi), neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hcongr]
  exact Real.integral_maternSpectralDensity_euclideanSpace d hν hκ

/-- Isotropic exponential covariance kernel
$\mathrm{cov}(x, y) = \sigma^2 \exp(-\kappa \|x - y\|)$ associated with the three-dimensional
integer-order reaction-diffusion SPDE ($\nu = 1/2$). -/
def exponentialCovariance {E : Type*} [SeminormedAddCommGroup E] (σ κ : ℝ) (x y : E) : ℝ :=
  σ ^ 2 * Real.exp (-κ * ‖x - y‖)

/-- Definitional expansion of `exponentialCovariance`. -/
theorem exponentialCovariance_def {E : Type*} [SeminormedAddCommGroup E] (σ κ : ℝ) (x y : E) :
    exponentialCovariance σ κ x y = σ ^ 2 * Real.exp (-κ * ‖x - y‖) := by rfl

/-- Along the diagonal $x = y$, `exponentialCovariance` evaluates to $\sigma^2$. -/
@[simp, grind =]
theorem exponentialCovariance_self {E : Type*} [SeminormedAddCommGroup E] (σ κ : ℝ) (x : E) :
    exponentialCovariance σ κ x x = σ ^ 2 := by
  rw [exponentialCovariance_def, sub_self, norm_zero, mul_zero, Real.exp_zero, mul_one]

/-- Symmetry of the exponential covariance kernel: $\mathrm{cov}(x, y) = \mathrm{cov}(y, x)$. -/
theorem exponentialCovariance_symm {E : Type*} [SeminormedAddCommGroup E] (σ κ : ℝ) (x y : E) :
    exponentialCovariance σ κ x y = exponentialCovariance σ κ y x := by
  rw [exponentialCovariance_def, exponentialCovariance_def, norm_sub_rev]

/-- Nonnegativity of `exponentialCovariance`. -/
theorem exponentialCovariance_nonneg {E : Type*} [SeminormedAddCommGroup E] (σ κ : ℝ) (x y : E) :
    0 ≤ exponentialCovariance σ κ x y := by
  rw [exponentialCovariance_def]; positivity

/-- Strict positivity of `exponentialCovariance` when $\sigma \neq 0$. -/
theorem exponentialCovariance_pos {E : Type*} [SeminormedAddCommGroup E] {σ : ℝ} (hσ : σ ≠ 0)
    (κ : ℝ) (x y : E) :
    0 < exponentialCovariance σ κ x y := by
  rw [exponentialCovariance_def]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  positivity

/-- Bridge to the canonical Matérn correlation family: for $\kappa > 0$, `exponentialCovariance`
equals $\sigma^2$ times `Real.maternCorrelation (1 / 2) κ (x - y)`. -/
theorem exponentialCovariance_eq_mul_maternCorrelation {E : Type*} [NormedAddCommGroup E]
    (σ : ℝ) {κ : ℝ} (hκ : 0 < κ) (x y : E) :
    exponentialCovariance σ κ x y = σ ^ 2 * Real.maternCorrelation (1 / 2) κ (x - y) := by
  rw [exponentialCovariance_def, Real.maternCorrelation_one_half hκ]

section WhiteNoise

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

/-- Predicate characterizing an $L^2$ white-noise generalized random field
$W : H \to (\Omega \to \mathbb{R})$ on a real inner product space $H$: for every test function
$\phi \in H$, the pairing $W(\phi)$ has centered Gaussian law $\mathcal{N}(0, \|\phi\|^2)$
under $P$. -/
def IsL2WhiteNoise (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) : Prop :=
  ∀ φ : H, HasLaw (W φ) (gaussianReal 0 (‖φ‖₊ ^ 2)) P

/-- Unapplied definitional form of `IsL2WhiteNoise`. -/
theorem isL2WhiteNoise_def :
    IsL2WhiteNoise (H := H) (Ω := Ω) =
      fun W P ↦ ∀ φ : H, HasLaw (W φ) (gaussianReal 0 (‖φ‖₊ ^ 2)) P := by rfl

/-- Characterization of `IsL2WhiteNoise`. -/
@[simp, grind =]
theorem isL2WhiteNoise_iff (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) :
    IsL2WhiteNoise W P ↔ ∀ φ : H, HasLaw (W φ) (gaussianReal 0 (‖φ‖₊ ^ 2)) P := by rfl

/-- Any measure supporting an $L^2$ white noise is automatically a probability measure. -/
theorem IsL2WhiteNoise.isProbabilityMeasure {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsL2WhiteNoise W P) : IsProbabilityMeasure P := by
  rw [isL2WhiteNoise_iff] at hW
  have h0 := hW 0
  refine ⟨?_⟩
  have huniv : (P.map (W 0)) Set.univ = 1 := by rw [h0.map_eq]; exact measure_univ
  rwa [Measure.map_apply_of_aemeasurable h0.aemeasurable MeasurableSet.univ,
    Set.preimage_univ] at huniv

/-- Every pairing $W(\phi)$ of an $L^2$ white noise belongs to $L^p(P)$ for all finite $p$. -/
theorem IsL2WhiteNoise.memLp {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsL2WhiteNoise W P) (φ : H) (p : ℝ≥0) :
    MemLp (W φ) p P := by
  rw [isL2WhiteNoise_iff] at hW
  have hlaw := hW φ
  have hid : MemLp (id : ℝ → ℝ) p (P.map (W φ)) := by
    rw [hlaw.map_eq]; exact memLp_id_gaussianReal p
  exact (memLp_map_measure_iff hid.aestronglyMeasurable hlaw.aemeasurable).mp hid

/-- Every pairing $W(\phi)$ of an $L^2$ white noise has zero expectation. -/
theorem IsL2WhiteNoise.integral_eq_zero {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsL2WhiteNoise W P) (φ : H) :
    ∫ ω, W φ ω ∂P = 0 := by
  rw [isL2WhiteNoise_iff] at hW
  have hlaw := hW φ
  change ∫ ω, (id : ℝ → ℝ) (W φ ω) ∂P = 0
  rw [← integral_map hlaw.aemeasurable measurable_id.aestronglyMeasurable, hlaw.map_eq]
  exact integral_id_gaussianReal

/-- Every pairing $W(\phi)$ of an $L^2$ white noise has variance $\|\phi\|^2$. -/
theorem IsL2WhiteNoise.variance_eq_norm_sq {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsL2WhiteNoise W P) (φ : H) :
    Var[W φ; P] = ‖φ‖ ^ 2 := by
  rw [isL2WhiteNoise_iff] at hW
  have hlaw := hW φ
  change Var[(id : ℝ → ℝ) ∘ W φ; P] = ‖φ‖ ^ 2
  rw [← variance_map aemeasurable_id hlaw.aemeasurable, hlaw.map_eq, variance_id_gaussianReal]
  simp [coe_nnNorm]

/-- Isometry of $L^2$ white noise: the covariance between $W(\phi)$ and $W(\psi)$ equals the inner
product $\langle \phi, \psi \rangle_{\mathbb{R}}$. -/
theorem IsL2WhiteNoise.covariance_eq_inner {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsL2WhiteNoise W P) (φ ψ : H) :
    cov[W φ, W ψ; P] = ⟪φ, ψ⟫_ℝ := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hadd : Var[W (φ + ψ); P] = Var[W φ; P] + 2 * cov[W φ, W ψ; P] + Var[W ψ; P] := by
    rw [map_add]; exact variance_add (hW.memLp φ 2) (hW.memLp ψ 2)
  rw [hW.variance_eq_norm_sq (φ + ψ), hW.variance_eq_norm_sq φ,
    hW.variance_eq_norm_sq ψ, norm_add_sq_real] at hadd
  linarith

end WhiteNoise

/-- Canonical finite-dimensional white-noise pairing $\phi \mapsto (\omega \mapsto \langle \omega,
\phi \rangle_{\mathbb{R}})$ on `EuclideanSpace ℝ ι`. -/
def euclideanWhiteNoise (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι →ₗ[ℝ] (EuclideanSpace ℝ ι → ℝ) where
  toFun φ ω := ⟪ω, φ⟫_ℝ
  map_add' φ ψ := by ext ω; exact inner_add_right ω φ ψ
  map_smul' c φ := by ext ω; exact inner_smul_right ω φ c

/-- Definitional expansion of `euclideanWhiteNoise`. -/
theorem euclideanWhiteNoise_def (ι : Type*) [Fintype ι] :
    (euclideanWhiteNoise ι : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) =
      fun φ ω ↦ ⟪ω, φ⟫_ℝ := by rfl

/-- Pointwise evaluation of `euclideanWhiteNoise`. -/
@[simp, grind =]
theorem euclideanWhiteNoise_apply {ι : Type*} [Fintype ι] (φ ω : EuclideanSpace ℝ ι) :
    euclideanWhiteNoise ι φ ω = ⟪ω, φ⟫_ℝ := by rfl

/-- Under `stdGaussian (EuclideanSpace ℝ ι)`, `euclideanWhiteNoise ι` is a genuine $L^2$ white
noise. -/
theorem isL2WhiteNoise_euclideanWhiteNoise (ι : Type*) [Fintype ι] :
    IsL2WhiteNoise (euclideanWhiteNoise ι) (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  rw [isL2WhiteNoise_iff]
  intro φ
  rw [← multivariateGaussian_zero_one]
  have heq : euclideanWhiteNoise ι φ = fun z : EuclideanSpace ℝ ι ↦ ⟪z, φ⟫_ℝ := by
    ext z; exact euclideanWhiteNoise_apply φ z
  have hmeas : Measurable (euclideanWhiteNoise ι φ) := by rw [heq]; fun_prop
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [heq, map_inner_right_multivariateGaussian (0 : EuclideanSpace ℝ ι) φ
    (Matrix.PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef), inner_zero_left]
  congr 1
  ext
  change φ.ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ φ.ofLp) = (↑(‖φ‖₊ ^ 2) : ℝ)
  rw [Matrix.one_mulVec, NNReal.coe_pow, coe_nnNorm, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-! ### Weak mixed formulation of the reaction-diffusion SPDE -/

section WeakMixedSPDE

variable {R_h Θ_h : Type*} [NormedAddCommGroup R_h] [InnerProductSpace ℝ R_h]
  [NormedAddCommGroup Θ_h] [InnerProductSpace ℝ Θ_h]

/-- Weak mixed variational formulation of the integer-order reaction-diffusion SPDE on real inner
product spaces $R_h \times \Theta_h$ with bounded divergence operator $\mathrm{div}_h : R_h \to
\Theta_h$, reaction parameter $\kappa$, scaling factor $g$, and white-noise source functional
$\zeta_h \in \Theta_h^*$:
$(\mathrm{div}_h \rho_h, q_h) - \kappa^2 (\theta_h, q_h) = -g \zeta_h(q_h)$ for all $q_h \in
\Theta_h$, and $(\rho_h, v_h) + (\mathrm{div}_h v_h, \theta_h) = 0$ for all $v_h \in R_h$.
(In the display equation of the source paper, the test-function quantifiers correspond to
$q_h \in \Theta_h$ for the scalar balance law and $v_h \in R_h$ for the constitutive flux
relation, matching the saddle-point block system immediately following it.) -/
def IsWeakMixedSPDESolution (divOp : R_h →L[ℝ] Θ_h) (κ g : ℝ)
    (ζ_h : StrongDual ℝ Θ_h) (ρ_h : R_h) (θ_h : Θ_h) : Prop :=
  (∀ q_h : Θ_h, ⟪divOp ρ_h, q_h⟫_ℝ - κ ^ 2 * ⟪θ_h, q_h⟫_ℝ = -g * ζ_h q_h) ∧
    (∀ v_h : R_h, ⟪ρ_h, v_h⟫_ℝ + ⟪divOp v_h, θ_h⟫_ℝ = 0)

/-- Unapplied definitional form of `IsWeakMixedSPDESolution`. -/
theorem isWeakMixedSPDESolution_def (divOp : R_h →L[ℝ] Θ_h) (κ g : ℝ) :
    IsWeakMixedSPDESolution divOp κ g =
      fun ζ_h ρ_h θ_h ↦
        (∀ q_h : Θ_h, ⟪divOp ρ_h, q_h⟫_ℝ - κ ^ 2 * ⟪θ_h, q_h⟫_ℝ = -g * ζ_h q_h) ∧
          (∀ v_h : R_h, ⟪ρ_h, v_h⟫_ℝ + ⟪divOp v_h, θ_h⟫_ℝ = 0) := by rfl

/-- Characterization of `IsWeakMixedSPDESolution`. -/
@[simp, grind =]
theorem isWeakMixedSPDESolution_iff (divOp : R_h →L[ℝ] Θ_h) (κ g : ℝ)
    (ζ_h : StrongDual ℝ Θ_h) (ρ_h : R_h) (θ_h : Θ_h) :
    IsWeakMixedSPDESolution divOp κ g ζ_h ρ_h θ_h ↔
      (∀ q_h : Θ_h, ⟪divOp ρ_h, q_h⟫_ℝ - κ ^ 2 * ⟪θ_h, q_h⟫_ℝ = -g * ζ_h q_h) ∧
        (∀ v_h : R_h, ⟪ρ_h, v_h⟫_ℝ + ⟪divOp v_h, θ_h⟫_ℝ = 0) := by rfl

section CompleteHilbert

variable [CompleteSpace R_h] [CompleteSpace Θ_h]

/-- On complete real Hilbert spaces, the weak constitutive relation $(\rho_h, v_h) +
(\mathrm{div}_h v_h, \theta_h) = 0$ for all $v_h \in R_h$ holds if and only if $\rho_h =
-\mathrm{div}_h^* \theta_h$ (weak discrete gradient under homogeneous normal-flux boundary
conditions). -/
theorem weakFlux_eq_neg_adjoint_iff (divOp : R_h →L[ℝ] Θ_h) (ρ_h : R_h) (θ_h : Θ_h) :
    (∀ v_h : R_h, ⟪ρ_h, v_h⟫_ℝ + ⟪divOp v_h, θ_h⟫_ℝ = 0) ↔ ρ_h = -divOp.adjoint θ_h := by
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro v_h
    have hv := h v_h
    rw [← ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (divOp.adjoint θ_h) v_h] at hv
    rw [inner_neg_left]
    linarith
  · rintro rfl v_h
    rw [inner_neg_left, real_inner_comm v_h (divOp.adjoint θ_h),
      ContinuousLinearMap.adjoint_inner_right]
    ring

/-- Reduced primal Schur bilinear form $b(\theta, q) = \langle \mathrm{div}_h
(\mathrm{div}_h^* \theta), q \rangle + \kappa^2 \langle \theta, q \rangle$ obtained on $\Theta_h$
by eliminating $\rho_h = -\mathrm{div}_h^* \theta_h$. -/
def weakMixedSchurBilin (divOp : R_h →L[ℝ] Θ_h) (κ : ℝ) : Θ_h →L[ℝ] Θ_h →L[ℝ] ℝ :=
  (innerSL ℝ).comp (divOp.comp divOp.adjoint + (κ ^ 2) • ContinuousLinearMap.id ℝ Θ_h)

/-- Definitional expansion of `weakMixedSchurBilin`. -/
theorem weakMixedSchurBilin_def (divOp : R_h →L[ℝ] Θ_h) (κ : ℝ) :
    weakMixedSchurBilin divOp κ =
      (innerSL ℝ).comp (divOp.comp divOp.adjoint + (κ ^ 2) • ContinuousLinearMap.id ℝ Θ_h) := by
  rfl

/-- Evaluation of `weakMixedSchurBilin` on $(\theta, q) \in \Theta_h \times \Theta_h$. -/
@[simp, grind =]
theorem weakMixedSchurBilin_apply (divOp : R_h →L[ℝ] Θ_h) (κ : ℝ) (θ q : Θ_h) :
    weakMixedSchurBilin divOp κ θ q =
      ⟪divOp (divOp.adjoint θ), q⟫_ℝ + κ ^ 2 * ⟪θ, q⟫_ℝ := by
  rw [weakMixedSchurBilin_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left]

/-- For every $\kappa \neq 0$, `weakMixedSchurBilin divOp κ` is coercive on $\Theta_h$ with
coercivity constant $\kappa^2 > 0$, without requiring an inf-sup condition on `divOp`. -/
theorem isCoercive_weakMixedSchurBilin (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0) :
    IsCoercive (weakMixedSchurBilin divOp κ) := by
  refine ⟨κ ^ 2, sq_pos_of_ne_zero hκ, fun θ ↦ ?_⟩
  rw [weakMixedSchurBilin_apply, ← ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ ‖divOp.adjoint θ‖ ^ 2 := sq_nonneg _
  linarith

/-- Continuous linear scalar solution operator $\Theta_h^* \to \Theta_h$ for the weak mixed SPDE
obtained via Lax–Milgram. -/
def weakMixedScalarSolver (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0) (g : ℝ) :
    StrongDual ℝ Θ_h →L[ℝ] Θ_h :=
  (isCoercive_weakMixedSchurBilin divOp hκ).solutionOfFunctional.comp
    (g • ContinuousLinearMap.id ℝ (StrongDual ℝ Θ_h))

/-- Continuous linear flux solution operator $\Theta_h^* \to R_h$ for the weak mixed SPDE. -/
def weakMixedFluxSolver (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0) (g : ℝ) :
    StrongDual ℝ Θ_h →L[ℝ] R_h :=
  (-divOp.adjoint).comp (weakMixedScalarSolver divOp hκ g)

/-- Definitional expansion of `weakMixedScalarSolver`. -/
theorem weakMixedScalarSolver_def (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0) (g : ℝ) :
    weakMixedScalarSolver divOp hκ g =
      (isCoercive_weakMixedSchurBilin divOp hκ).solutionOfFunctional.comp
        (g • ContinuousLinearMap.id ℝ (StrongDual ℝ Θ_h)) := by rfl

/-- Evaluation of `weakMixedScalarSolver`. -/
@[simp, grind =]
theorem weakMixedScalarSolver_apply (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0) (g : ℝ)
    (ζ_h : StrongDual ℝ Θ_h) :
    weakMixedScalarSolver divOp hκ g ζ_h =
      (isCoercive_weakMixedSchurBilin divOp hκ).solutionOfFunctional (g • ζ_h) := by rfl

/-- Definitional expansion of `weakMixedFluxSolver`. -/
theorem weakMixedFluxSolver_def (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0) (g : ℝ) :
    weakMixedFluxSolver divOp hκ g =
      (-divOp.adjoint).comp (weakMixedScalarSolver divOp hκ g) := by rfl

/-- Evaluation of `weakMixedFluxSolver`. -/
@[simp, grind =]
theorem weakMixedFluxSolver_apply (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0) (g : ℝ)
    (ζ_h : StrongDual ℝ Θ_h) :
    weakMixedFluxSolver divOp hκ g ζ_h =
      -divOp.adjoint (weakMixedScalarSolver divOp hκ g ζ_h) := by rfl

/-- A pair $(\rho_h, \theta_h)$ solves the weak mixed SPDE if and only if it equals
`(weakMixedFluxSolver divOp hκ g ζ_h, weakMixedScalarSolver divOp hκ g ζ_h)`. -/
theorem isWeakMixedSPDESolution_iff_eq_solver (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0)
    (g : ℝ) (ζ_h : StrongDual ℝ Θ_h) (ρ_h : R_h) (θ_h : Θ_h) :
    IsWeakMixedSPDESolution divOp κ g ζ_h ρ_h θ_h ↔
      ρ_h = weakMixedFluxSolver divOp hκ g ζ_h ∧
        θ_h = weakMixedScalarSolver divOp hκ g ζ_h := by
  rw [isWeakMixedSPDESolution_iff, weakFlux_eq_neg_adjoint_iff]
  constructor
  · rintro ⟨hscalar, rfl⟩
    have hθ : θ_h = weakMixedScalarSolver divOp hκ g ζ_h := by
      rw [weakMixedScalarSolver_apply]
      apply (isCoercive_weakMixedSchurBilin divOp hκ).eq_solutionOfFunctional
      intro q_h
      have hq := hscalar q_h
      rw [map_neg, inner_neg_left] at hq
      rw [weakMixedSchurBilin_apply, smul_apply, smul_eq_mul]
      linarith
    exact ⟨by rw [weakMixedFluxSolver_apply, hθ], hθ⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun q_h ↦ ?_, by rw [weakMixedFluxSolver_apply]⟩
    have hq := (isCoercive_weakMixedSchurBilin divOp hκ).apply_solutionOfFunctional_eq
      (g • ζ_h) q_h
    rw [weakMixedSchurBilin_apply, smul_apply, smul_eq_mul] at hq
    rw [weakMixedFluxSolver_apply, weakMixedScalarSolver_apply, map_neg, inner_neg_left]
    linarith

/-- Unconditional existence and uniqueness of the weak mixed reaction-diffusion SPDE solution on
any complete real Hilbert spaces $R_h \times \Theta_h$ for $\kappa \neq 0$. -/
theorem existsUnique_weakMixedSPDESolution (divOp : R_h →L[ℝ] Θ_h) {κ : ℝ} (hκ : κ ≠ 0)
    (g : ℝ) (ζ_h : StrongDual ℝ Θ_h) :
    ∃! p : R_h × Θ_h, IsWeakMixedSPDESolution divOp κ g ζ_h p.1 p.2 := by
  refine ⟨(weakMixedFluxSolver divOp hκ g ζ_h, weakMixedScalarSolver divOp hκ g ζ_h), ?_, ?_⟩
  · dsimp only
    rw [isWeakMixedSPDESolution_iff_eq_solver divOp hκ]
    exact ⟨rfl, rfl⟩
  · rintro ⟨ρ_h, θ_h⟩ hp
    dsimp only at hp
    rw [isWeakMixedSPDESolution_iff_eq_solver divOp hκ] at hp
    exact Prod.ext hp.1 hp.2

end CompleteHilbert

end WeakMixedSPDE

/-! ### Finite-element matrix saddle-point system and discrete GRF sampler -/

/-- Pushforward helper for centered multivariate Gaussian laws under rectangular matrix maps. -/
private theorem hasLaw_toEuclideanLin_multivariateGaussian_zero
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (L : Matrix κ ι ℝ)
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ L.toEuclideanLin (X ω)) (multivariateGaussian 0 (L * S * Lᵀ)) P := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := L.toEuclideanLin.toContinuousLinearMap
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x) :=
    T.continuous.measurable
  have hL : HasLaw (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x)
      (multivariateGaussian 0 (L * S * Lᵀ)) (multivariateGaussian 0 S) := by
    refine ⟨hmeas.aemeasurable, ?_⟩
    have hadd : (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x) =
        fun x ↦ L.toEuclideanLin x + 0 := by ext x i; simp
    rw [hadd, TauCeti.Probability.map_affine_multivariateGaussian 0 hS L 0, map_zero, add_zero]
  exact hL.comp hX

/-- Discrete finite-element saddle-point matrix
$\begin{bmatrix} M_h & B_h^T \\ B_h & -\kappa^2 W_h \end{bmatrix}$ for mixed reaction-diffusion
SPDE sampling, with Raviart–Thomas flux mass matrix $M_h$, discrete divergence matrix $B_h$, and
piecewise-constant scalar mass matrix $W_h$. -/
def spdeSaddleMatrix {ι κ : Type*} (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ)
    (W_h : Matrix κ κ ℝ) (κ_param : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks M_h B_hᵀ B_h (-(κ_param ^ 2) • W_h)

/-- Definitional expansion of `spdeSaddleMatrix`. -/
theorem spdeSaddleMatrix_def {ι κ : Type*} (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ)
    (W_h : Matrix κ κ ℝ) (κ_param : ℝ) :
    spdeSaddleMatrix M_h B_h W_h κ_param =
      Matrix.fromBlocks M_h B_hᵀ B_h (-(κ_param ^ 2) • W_h) := by rfl

/-- Entrywise evaluation of `spdeSaddleMatrix`. -/
@[simp, grind =]
theorem spdeSaddleMatrix_apply {ι κ : Type*} (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ)
    (W_h : Matrix κ κ ℝ) (κ_param : ℝ) (a b : ι ⊕ κ) :
    spdeSaddleMatrix M_h B_h W_h κ_param a b =
      Matrix.fromBlocks M_h B_hᵀ B_h (-(κ_param ^ 2) • W_h) a b := by rfl

/-- Right-hand side block vector $\begin{bmatrix} 0 \\ -g \zeta_h \end{bmatrix}$ of the discrete
SPDE saddle-point system. -/
def spdeSaddleRHS {ι κ : Type*} (g : ℝ) (ζ_h : κ → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim (0 : ι → ℝ) ((-g) • ζ_h)

/-- Definitional expansion of `spdeSaddleRHS`. -/
theorem spdeSaddleRHS_def {ι κ : Type*} (g : ℝ) (ζ_h : κ → ℝ) :
    spdeSaddleRHS (ι := ι) g ζ_h = Sum.elim (0 : ι → ℝ) ((-g) • ζ_h) := by rfl

/-- Entrywise evaluation of `spdeSaddleRHS`. -/
@[simp, grind =]
theorem spdeSaddleRHS_apply {ι κ : Type*} (g : ℝ) (ζ_h : κ → ℝ) (x : ι ⊕ κ) :
    spdeSaddleRHS (ι := ι) g ζ_h x = Sum.elim (0 : ι → ℝ) ((-g) • ζ_h) x := by rfl

/-- Block-matrix equivalence: `spdeSaddleMatrix *ᵥ Sum.elim ρ_h θ_h = spdeSaddleRHS g ζ_h` holds
if and only if the coupled flux and scalar equations $M_h \rho_h + B_h^T \theta_h = 0$ and
$B_h \rho_h - \kappa^2 W_h \theta_h = -g \zeta_h$ both hold. -/
theorem spdeSaddleMatrix_mulVec_sumElim_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ) (κ_param g : ℝ)
    (ρ_h : ι → ℝ) (θ_h ζ_h : κ → ℝ) :
    spdeSaddleMatrix M_h B_h W_h κ_param *ᵥ Sum.elim ρ_h θ_h = spdeSaddleRHS g ζ_h ↔
      M_h *ᵥ ρ_h + B_hᵀ *ᵥ θ_h = 0 ∧
        B_h *ᵥ ρ_h - κ_param ^ 2 • (W_h *ᵥ θ_h) = (-g) • ζ_h := by
  rw [spdeSaddleMatrix_def, spdeSaddleRHS_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hneg : (-(κ_param ^ 2) • W_h) *ᵥ θ_h = -(κ_param ^ 2 • (W_h *ᵥ θ_h)) := by
    rw [Matrix.smul_mulVec, neg_smul]
  rw [hneg, ← sub_eq_add_neg]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun (congrArg (fun f ↦ f ∘ Sum.inl) h) i,
      funext fun j ↦ congrFun (congrArg (fun f ↦ f ∘ Sum.inr) h) j⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- Negated $(2, 2)$ Schur complement matrix $S_h = \kappa^2 W_h + B_h M_h^{-1} B_h^T$ of
`spdeSaddleMatrix`. -/
def spdeSchurMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] (M_h : Matrix ι ι ℝ)
    (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ) (κ_param : ℝ) : Matrix κ κ ℝ :=
  κ_param ^ 2 • W_h + B_h * M_h⁻¹ * B_hᵀ

/-- Definitional expansion of `spdeSchurMatrix`. -/
theorem spdeSchurMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] (M_h : Matrix ι ι ℝ)
    (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ) (κ_param : ℝ) :
    spdeSchurMatrix M_h B_h W_h κ_param = κ_param ^ 2 • W_h + B_h * M_h⁻¹ * B_hᵀ := by rfl

/-- Entrywise evaluation of `spdeSchurMatrix`. -/
@[simp, grind =]
theorem spdeSchurMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] (M_h : Matrix ι ι ℝ)
    (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ) (κ_param : ℝ) (i j : κ) :
    spdeSchurMatrix M_h B_h W_h κ_param i j =
      (κ_param ^ 2 • W_h + B_h * M_h⁻¹ * B_hᵀ) i j := by rfl

/-- When $M_h$ and $W_h$ are symmetric positive definite and $\kappa \neq 0$, the Schur complement
matrix $\kappa^2 W_h + B_h M_h^{-1} B_h^T$ is symmetric positive definite. -/
theorem posDef_spdeSchurMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {M_h : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ} {W_h : Matrix κ κ ℝ} {κ_param : ℝ}
    (hM : M_h.PosDef) (hW : W_h.PosDef) (hκ : κ_param ≠ 0) :
    (spdeSchurMatrix M_h B_h W_h κ_param).PosDef := by
  rw [spdeSchurMatrix_def]
  have h1 : (κ_param ^ 2 • W_h).PosDef := hW.smul (sq_pos_of_ne_zero hκ)
  have h2 : (B_h * M_h⁻¹ * B_hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.inv.posSemidef.mul_mul_conjTranspose_same B_h
  exact h1.add_posSemidef h2

section SaddlePointInvertible

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- When $M_h$ and $W_h$ are symmetric positive definite and $\kappa \neq 0$, the full discrete
saddle-point matrix `spdeSaddleMatrix M_h B_h W_h κ_param` is invertible (`IsUnit`). -/
theorem isUnit_spdeSaddleMatrix {M_h : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ} {W_h : Matrix κ κ ℝ}
    {κ_param : ℝ} (hM : M_h.PosDef) (hW : W_h.PosDef) (hκ : κ_param ≠ 0) :
    IsUnit (spdeSaddleMatrix M_h B_h W_h κ_param) := by
  rw [spdeSaddleMatrix_def]
  let _ : Invertible M_h := hM.isUnit.invertible
  rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv M_h]
  have hschur : -(κ_param ^ 2) • W_h - B_h * M_h⁻¹ * B_hᵀ =
      -spdeSchurMatrix M_h B_h W_h κ_param := by
    rw [spdeSchurMatrix_def, neg_smul, sub_eq_add_neg, ← neg_add]
  rw [hschur]
  exact (posDef_spdeSchurMatrix hM hW hκ).isUnit.neg

/-- Matrix representation $g (\kappa^2 W_h + B_h M_h^{-1} B_h^T)^{-1}$ of the discrete SPDE
sampler $\mathcal{S}_h : \zeta_h \mapsto \theta_h$. -/
def spdeSamplerMatrix (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ)
    (κ_param g : ℝ) : Matrix κ κ ℝ :=
  g • (spdeSchurMatrix M_h B_h W_h κ_param)⁻¹

/-- Definitional expansion of `spdeSamplerMatrix`. -/
theorem spdeSamplerMatrix_def (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ)
    (κ_param g : ℝ) :
    spdeSamplerMatrix M_h B_h W_h κ_param g = g • (spdeSchurMatrix M_h B_h W_h κ_param)⁻¹ := by
  rfl

/-- Entrywise evaluation of `spdeSamplerMatrix`. -/
@[simp, grind =]
theorem spdeSamplerMatrix_apply (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ)
    (κ_param g : ℝ) (i j : κ) :
    spdeSamplerMatrix M_h B_h W_h κ_param g i j =
      (g • (spdeSchurMatrix M_h B_h W_h κ_param)⁻¹) i j := by rfl

/-- Discrete SPDE sampler $\mathcal{S}_h : \zeta_h \mapsto \theta_h$ on `EuclideanSpace ℝ κ`,
mapping source realizations $\zeta_h$ to finite-element GRF coefficients $\theta_h$. -/
def spdeDiscreteSampler (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ)
    (κ_param g : ℝ) : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ :=
  (spdeSamplerMatrix M_h B_h W_h κ_param g).toEuclideanLin

/-- Definitional expansion of `spdeDiscreteSampler`. -/
theorem spdeDiscreteSampler_def (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ)
    (κ_param g : ℝ) :
    spdeDiscreteSampler M_h B_h W_h κ_param g =
      (spdeSamplerMatrix M_h B_h W_h κ_param g).toEuclideanLin := by rfl

/-- Evaluation of `spdeDiscreteSampler`. -/
@[simp, grind =]
theorem spdeDiscreteSampler_apply (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (W_h : Matrix κ κ ℝ)
    (κ_param g : ℝ) (ζ_h : EuclideanSpace ℝ κ) :
    spdeDiscreteSampler M_h B_h W_h κ_param g ζ_h =
      (spdeSamplerMatrix M_h B_h W_h κ_param g).toEuclideanLin ζ_h := by rfl

end SaddlePointInvertible

/-- Discrete Raviart–Thomas flux reconstruction $\rho_h = -M_h^{-1} B_h^T \theta_h$ from scalar
coefficients $\theta_h$. -/
def spdeDiscreteFlux {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (θ_h : κ → ℝ) : ι → ℝ :=
  -(M_h⁻¹ *ᵥ (B_hᵀ *ᵥ θ_h))

/-- Definitional expansion of `spdeDiscreteFlux`. -/
theorem spdeDiscreteFlux_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (θ_h : κ → ℝ) :
    spdeDiscreteFlux M_h B_h θ_h = -(M_h⁻¹ *ᵥ (B_hᵀ *ᵥ θ_h)) := by rfl

/-- Coordinatewise evaluation of `spdeDiscreteFlux`. -/
@[simp, grind =]
theorem spdeDiscreteFlux_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) (θ_h : κ → ℝ) (i : ι) :
    spdeDiscreteFlux M_h B_h θ_h i = -(M_h⁻¹ *ᵥ (B_hᵀ *ᵥ θ_h)) i := by rfl

/-- Exact Schur-complement solution formula and uniqueness for the discrete SPDE saddle-point
system: when $M_h$ and $W_h$ are positive definite and $\kappa \neq 0$, a block vector
`Sum.elim ρ_h θ_h` solves `spdeSaddleMatrix *ᵥ Sum.elim ρ_h θ_h = spdeSaddleRHS g ζ_h` if and only
if $\theta_h = \mathcal{S}_h(\zeta_h)$ and $\rho_h = -M_h^{-1} B_h^T \theta_h$. -/
theorem spdeSaddleMatrix_mulVec_iff_eq_sampler {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M_h : Matrix ι ι ℝ} {B_h : Matrix κ ι ℝ}
    {W_h : Matrix κ κ ℝ} {κ_param : ℝ} (hM : M_h.PosDef) (hW : W_h.PosDef) (hκ : κ_param ≠ 0)
    (g : ℝ) (ζ_h : EuclideanSpace ℝ κ) (ρ_h : ι → ℝ) (θ_h : κ → ℝ) :
    spdeSaddleMatrix M_h B_h W_h κ_param *ᵥ Sum.elim ρ_h θ_h = spdeSaddleRHS g ζ_h.ofLp ↔
      θ_h = (spdeDiscreteSampler M_h B_h W_h κ_param g ζ_h).ofLp ∧
        ρ_h = spdeDiscreteFlux M_h B_h θ_h := by
  rw [spdeSaddleMatrix_mulVec_sumElim_eq_iff, spdeDiscreteSampler_apply, spdeSamplerMatrix_def,
    spdeDiscreteFlux_def]
  have hMu : IsUnit M_h.det := (Matrix.isUnit_iff_isUnit_det M_h).mp hM.isUnit
  let S := spdeSchurMatrix M_h B_h W_h κ_param
  have hSu : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (posDef_spdeSchurMatrix hM hW hκ).isUnit
  have hflux_iff : M_h *ᵥ ρ_h + B_hᵀ *ᵥ θ_h = 0 ↔ ρ_h = -(M_h⁻¹ *ᵥ (B_hᵀ *ᵥ θ_h)) := by
    rw [add_eq_zero_iff_eq_neg]
    constructor
    · intro h
      calc
        ρ_h = (M_h⁻¹ * M_h) *ᵥ ρ_h := by rw [Matrix.nonsing_inv_mul _ hMu, Matrix.one_mulVec]
        _ = M_h⁻¹ *ᵥ (M_h *ᵥ ρ_h) := by rw [← Matrix.mulVec_mulVec]
        _ = -(M_h⁻¹ *ᵥ (B_hᵀ *ᵥ θ_h)) := by rw [h, Matrix.mulVec_neg]
    · rintro rfl
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu,
        Matrix.one_mulVec]
  have hsampler_ofLp : ((g • S⁻¹).toEuclideanLin ζ_h).ofLp = g • (S⁻¹ *ᵥ ζ_h.ofLp) := by
    ext j; simp [Matrix.toLpLin_apply]
  have hsub :
      B_h *ᵥ -(M_h⁻¹ *ᵥ (B_hᵀ *ᵥ θ_h)) - κ_param ^ 2 • (W_h *ᵥ θ_h) = -(S *ᵥ θ_h) := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    ext j
    simp [S, spdeSchurMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]
    ring
  rw [hflux_iff, hsampler_ofLp]
  constructor
  · rintro ⟨rfl, h2⟩
    refine ⟨?_, rfl⟩
    rw [hsub, neg_smul, neg_inj] at h2
    calc
      θ_h = (S⁻¹ * S) *ᵥ θ_h := by rw [Matrix.nonsing_inv_mul _ hSu, Matrix.one_mulVec]
      _ = S⁻¹ *ᵥ (S *ᵥ θ_h) := by rw [← Matrix.mulVec_mulVec]
      _ = g • (S⁻¹ *ᵥ ζ_h.ofLp) := by rw [h2, Matrix.mulVec_smul]
  · rintro ⟨hθ, rfl⟩
    refine ⟨rfl, ?_⟩
    have hSθ : S *ᵥ θ_h = g • ζ_h.ofLp := by
      rw [hθ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSu,
        Matrix.one_mulVec]
    rw [hsub, hSθ, neg_smul]

/-- Sampling $\zeta_h = W_h^{1/2} \xi_h$ from standard normal $\xi_h \sim \mathcal{N}(0, I)$
produces a centered Gaussian source vector with covariance $W_h$:
$\zeta_h \sim \mathcal{N}(0, W_h)$. -/
theorem hasLaw_sourceFromStdGaussian {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} (W_h : Matrix κ κ ℝ) {ξ_h : Ω → EuclideanSpace ℝ κ}
    (hξ : HasLaw ξ_h (stdGaussian (EuclideanSpace ℝ κ)) P) :
    HasLaw (fun ω ↦ (CFC.sqrt W_h).toEuclideanLin (ξ_h ω)) (multivariateGaussian 0 W_h) P := by
  have hsqrt : HasLaw (fun x : EuclideanSpace ℝ κ ↦ (CFC.sqrt W_h).toEuclideanLin x)
      (multivariateGaussian 0 W_h) (stdGaussian (EuclideanSpace ℝ κ)) := by
    let T := (CFC.sqrt W_h).toEuclideanLin.toContinuousLinearMap
    refine ⟨T.continuous.measurable.aemeasurable, ?_⟩
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt W_h]
    rfl
  exact hsqrt.comp hξ

/-- When $W_h$ is symmetric positive definite and $\zeta_h \sim \mathcal{N}(0, W_h)$, the discrete
white-noise vector $\mathcal{W}_h = W_h^{-1} \zeta_h$ has Gaussian law
$\mathcal{N}(0, W_h^{-1})$. -/
theorem hasLaw_discreteWhiteNoise {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} {W_h : Matrix κ κ ℝ} (hW : W_h.PosDef) {ζ_h : Ω → EuclideanSpace ℝ κ}
    (hζ : HasLaw ζ_h (multivariateGaussian 0 W_h) P) :
    HasLaw (fun ω ↦ W_h⁻¹.toEuclideanLin (ζ_h ω)) (multivariateGaussian 0 W_h⁻¹) P := by
  have hlaw := hasLaw_toEuclideanLin_multivariateGaussian_zero hW.posSemidef W_h⁻¹ hζ
  have hMu : IsUnit W_h.det := (Matrix.isUnit_iff_isUnit_det W_h).mp hW.isUnit
  have hsymm : W_hᵀ = W_h := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq
  have hcov : W_h⁻¹ * W_h * (W_h⁻¹)ᵀ = W_h⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ hMu, Matrix.one_mul, Matrix.transpose_nonsing_inv, hsymm]
  rwa [hcov] at hlaw

/-- When $W_h$ is positive semidefinite and $\zeta_h \sim \mathcal{N}(0, W_h)$, the discrete GRF
realization $\theta_h = \mathcal{S}_h(\zeta_h)$ has centered Gaussian law
$\mathcal{N}(0, \mathcal{S}_h W_h \mathcal{S}_h^T)$. -/
theorem hasLaw_spdeDiscreteSampler {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P : Measure Ω}
    (M_h : Matrix ι ι ℝ) (B_h : Matrix κ ι ℝ) {W_h : Matrix κ κ ℝ} (hW : W_h.PosSemidef)
    (κ_param g : ℝ) {ζ_h : Ω → EuclideanSpace ℝ κ}
    (hζ : HasLaw ζ_h (multivariateGaussian 0 W_h) P) :
    HasLaw (fun ω ↦ spdeDiscreteSampler M_h B_h W_h κ_param g (ζ_h ω))
      (multivariateGaussian 0
        (spdeSamplerMatrix M_h B_h W_h κ_param g * W_h *
          (spdeSamplerMatrix M_h B_h W_h κ_param g)ᵀ)) P := by
  simpa only [spdeDiscreteSampler_apply] using
    hasLaw_toEuclideanLin_multivariateGaussian_zero hW
      (spdeSamplerMatrix M_h B_h W_h κ_param g) hζ

/-! ### Multilevel / hierarchical white-noise and source-term decomposition -/

section RestrictionAndProjection

variable {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c] [Fintype κ_f]

/-- Multigrid mass-weighted restriction matrix $\Pi = W_\ell^{-1} P^T W_L$ mapping fine-level
scalar coefficients on $\Theta_L$ to coarse-level scalar coefficients on $\Theta_\ell$. -/
def mgRestriction (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ) (P : Matrix κ_f κ_c ℝ) :
    Matrix κ_c κ_f ℝ :=
  W_c⁻¹ * Pᵀ * W_f

/-- Definitional expansion of `mgRestriction`. -/
theorem mgRestriction_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    mgRestriction W_c W_f P = W_c⁻¹ * Pᵀ * W_f := by rfl

/-- Entrywise evaluation of `mgRestriction`. -/
@[simp, grind =]
theorem mgRestriction_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (i : κ_c) (j : κ_f) :
    mgRestriction W_c W_f P i j = (W_c⁻¹ * Pᵀ * W_f) i j := by rfl

/-- Transpose of `mgRestriction` when $W_c$ and $W_f$ are symmetric:
$\Pi^T = W_L P W_\ell^{-1}$. -/
theorem transpose_mgRestriction {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    (hWc : W_c.IsHermitian) (hWf : W_f.IsHermitian) (P : Matrix κ_f κ_c ℝ) :
    (mgRestriction W_c W_f P)ᵀ = W_f * P * W_c⁻¹ := by
  have hWc_symm : W_cᵀ = W_c := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hWc.eq
  have hWf_symm : W_fᵀ = W_f := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hWf.eq
  rw [mgRestriction_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hWc_symm, hWf_symm, Matrix.mul_assoc]

/-- Under nested $L^2$-mass compatibility $P^T W_L P = W_\ell$ with $W_\ell$ positive definite,
restriction followed by prolongation is the coarse identity: $\Pi P = I$. -/
theorem mgRestriction_mul_prolongation {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c) :
    mgRestriction W_c W_f P * P = 1 := by
  have hMu : IsUnit W_c.det := (Matrix.isUnit_iff_isUnit_det W_c).mp hWc.isUnit
  calc
    mgRestriction W_c W_f P * P = W_c⁻¹ * (Pᵀ * W_f * P) := by
      rw [mgRestriction_def]; simp only [Matrix.mul_assoc]
    _ = W_c⁻¹ * W_c := by rw [hcompat]
    _ = 1 := Matrix.nonsing_inv_mul _ hMu

/-- Discrete $L^2$-projection matrix $\mathcal{Q}_L = P \Pi$ onto the embedded coarse subspace
$P(\Theta_\ell) \subset \Theta_L$. -/
def l2ProjMatrix (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ) (P : Matrix κ_f κ_c ℝ) :
    Matrix κ_f κ_f ℝ :=
  P * mgRestriction W_c W_f P

/-- Definitional expansion of `l2ProjMatrix`. -/
theorem l2ProjMatrix_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    l2ProjMatrix W_c W_f P = P * mgRestriction W_c W_f P := by rfl

/-- Entrywise evaluation of `l2ProjMatrix`. -/
@[simp, grind =]
theorem l2ProjMatrix_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (i j : κ_f) :
    l2ProjMatrix W_c W_f P i j = (P * mgRestriction W_c W_f P) i j := by rfl

/-- Under nested mass compatibility $P^T W_L P = W_\ell$, $\mathcal{Q}_L = P \Pi$ is idempotent:
$\mathcal{Q}_L^2 = \mathcal{Q}_L$. -/
theorem l2ProjMatrix_mul_self {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c) :
    l2ProjMatrix W_c W_f P * l2ProjMatrix W_c W_f P = l2ProjMatrix W_c W_f P := by
  calc
    l2ProjMatrix W_c W_f P * l2ProjMatrix W_c W_f P
      = P * (mgRestriction W_c W_f P * P) * mgRestriction W_c W_f P := by
          rw [l2ProjMatrix_def]; simp only [Matrix.mul_assoc]
    _ = l2ProjMatrix W_c W_f P := by
          rw [mgRestriction_mul_prolongation hWc hcompat, Matrix.mul_one, ← l2ProjMatrix_def]

/-- Under nested mass compatibility, $\mathcal{Q}_L$ fixes prolonged coarse vectors:
$\mathcal{Q}_L P = P$. -/
theorem l2ProjMatrix_mul_prolongation {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c) :
    l2ProjMatrix W_c W_f P * P = P := by
  rw [l2ProjMatrix_def, Matrix.mul_assoc, mgRestriction_mul_prolongation hWc hcompat,
    Matrix.mul_one]

/-- Under nested mass compatibility, $\Pi \mathcal{Q}_L = \Pi$. -/
theorem mgRestriction_mul_l2ProjMatrix {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c) :
    mgRestriction W_c W_f P * l2ProjMatrix W_c W_f P = mgRestriction W_c W_f P := by
  rw [l2ProjMatrix_def, ← Matrix.mul_assoc, mgRestriction_mul_prolongation hWc hcompat,
    Matrix.one_mul]

/-- The projection $\mathcal{Q}_L$ is self-adjoint with respect to the fine-level $L^2$ mass inner
product: $W_L \mathcal{Q}_L = \mathcal{Q}_L^T W_L$. -/
theorem mul_l2ProjMatrix_eq_transpose_mul {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    (hWc : W_c.IsHermitian) (hWf : W_f.IsHermitian) (P : Matrix κ_f κ_c ℝ) :
    W_f * l2ProjMatrix W_c W_f P = (l2ProjMatrix W_c W_f P)ᵀ * W_f := by
  rw [l2ProjMatrix_def, Matrix.transpose_mul, transpose_mgRestriction hWc hWf P,
    mgRestriction_def]
  simp only [Matrix.mul_assoc]

/-- Whenever a fine-level representation $\mathcal{W}_\ell^L$ restricts to $\mathcal{W}_\ell$ via
$\Pi \mathcal{W}_\ell^L = \mathcal{W}_\ell$, its $L^2$-projection
$\mathcal{Q}_L \mathcal{W}_\ell^L$ equals the prolonged coarse white noise
$P \mathcal{W}_\ell$. -/
theorem l2ProjMatrix_mulVec_eq_prolongation (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) {𝒲_c_L : κ_f → ℝ} {𝒲_c : κ_c → ℝ}
    (hres : mgRestriction W_c W_f P *ᵥ 𝒲_c_L = 𝒲_c) :
    l2ProjMatrix W_c W_f P *ᵥ 𝒲_c_L = P *ᵥ 𝒲_c := by
  rw [l2ProjMatrix_def, ← Matrix.mulVec_mulVec, hres]

end RestrictionAndProjection

section ConditionedDecompositions

variable {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c] [Fintype κ_f] [DecidableEq κ_f]

/-- The complement $(I - \mathcal{Q}_L) v$ is $W_L$-orthogonal to every prolonged coarse vector
$P u$: $(P u)^T W_L (I - \mathcal{Q}_L) v = 0$. -/
theorem dotProduct_prolongation_complement_eq_zero {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) (u : κ_c → ℝ) (v : κ_f → ℝ) :
    (P *ᵥ u) ⬝ᵥ (W_f *ᵥ ((1 - l2ProjMatrix W_c W_f P) *ᵥ v)) = 0 := by
  have hmat : Pᵀ * W_f * (1 - l2ProjMatrix W_c W_f P) = 0 := by
    have hMu : IsUnit W_c.det := (Matrix.isUnit_iff_isUnit_det W_c).mp hWc.isUnit
    rw [Matrix.mul_sub, Matrix.mul_one, l2ProjMatrix_def, mgRestriction_def]
    have hassoc :
        Pᵀ * W_f * (P * (W_c⁻¹ * Pᵀ * W_f)) = (Pᵀ * W_f * P) * W_c⁻¹ * Pᵀ * W_f := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hcompat, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mul, sub_self]
  calc
    (P *ᵥ u) ⬝ᵥ (W_f *ᵥ ((1 - l2ProjMatrix W_c W_f P) *ᵥ v))
      = (u ᵥ* Pᵀ) ⬝ᵥ (W_f *ᵥ ((1 - l2ProjMatrix W_c W_f P) *ᵥ v)) := by
          rw [← Matrix.vecMul_transpose]
    _ = u ⬝ᵥ (Pᵀ *ᵥ (W_f *ᵥ ((1 - l2ProjMatrix W_c W_f P) *ᵥ v))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ ((Pᵀ * W_f * (1 - l2ProjMatrix W_c W_f P)) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by rw [hmat, Matrix.zero_mulVec, dotProduct_zero]

/-- Hierarchical fine-level white-noise decomposition conditioned on the coarse white noise:
$\widetilde{\mathcal{W}}_L = P \mathcal{W}_\ell + (I - \mathcal{Q}_L) \mathcal{W}_L$. -/
def conditionedWhiteNoise (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (𝒲_c : κ_c → ℝ) (𝒲_f : κ_f → ℝ) : κ_f → ℝ :=
  P *ᵥ 𝒲_c + (1 - l2ProjMatrix W_c W_f P) *ᵥ 𝒲_f

/-- Definitional expansion of `conditionedWhiteNoise`. -/
theorem conditionedWhiteNoise_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (𝒲_c : κ_c → ℝ) (𝒲_f : κ_f → ℝ) :
    conditionedWhiteNoise W_c W_f P 𝒲_c 𝒲_f =
      P *ᵥ 𝒲_c + (1 - l2ProjMatrix W_c W_f P) *ᵥ 𝒲_f := by rfl

/-- Coordinatewise evaluation of `conditionedWhiteNoise`. -/
@[simp, grind =]
theorem conditionedWhiteNoise_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (𝒲_c : κ_c → ℝ) (𝒲_f : κ_f → ℝ) (i : κ_f) :
    conditionedWhiteNoise W_c W_f P 𝒲_c 𝒲_f i =
      (P *ᵥ 𝒲_c) i + ((1 - l2ProjMatrix W_c W_f P) *ᵥ 𝒲_f) i := by rfl

/-- Conditioning consistency: under nested mass compatibility, restricting
`conditionedWhiteNoise W_c W_f P 𝒲_c 𝒲_f` back to the coarse level recovers `𝒲_c` identically. -/
theorem mgRestriction_mulVec_conditionedWhiteNoise {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) (𝒲_c : κ_c → ℝ) (𝒲_f : κ_f → ℝ) :
    mgRestriction W_c W_f P *ᵥ conditionedWhiteNoise W_c W_f P 𝒲_c 𝒲_f = 𝒲_c := by
  rw [conditionedWhiteNoise_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    mgRestriction_mul_prolongation hWc hcompat, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_sub, Matrix.mul_one, mgRestriction_mul_l2ProjMatrix hWc hcompat, sub_self,
    Matrix.zero_mulVec, add_zero]

/-- Hierarchical fine-level source-term decomposition
$\widetilde{\zeta}_L = \Pi^T \zeta_\ell + (I - \Pi^T P^T) \zeta_L$. -/
def conditionedSourceTerm (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ζ_c : κ_c → ℝ) (ζ_f : κ_f → ℝ) : κ_f → ℝ :=
  (mgRestriction W_c W_f P)ᵀ *ᵥ ζ_c + (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) *ᵥ ζ_f

/-- Definitional expansion of `conditionedSourceTerm`. -/
theorem conditionedSourceTerm_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ζ_c : κ_c → ℝ) (ζ_f : κ_f → ℝ) :
    conditionedSourceTerm W_c W_f P ζ_c ζ_f =
      (mgRestriction W_c W_f P)ᵀ *ᵥ ζ_c + (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) *ᵥ ζ_f := by rfl

/-- Coordinatewise evaluation of `conditionedSourceTerm`. -/
@[simp, grind =]
theorem conditionedSourceTerm_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ζ_c : κ_c → ℝ) (ζ_f : κ_f → ℝ) (i : κ_f) :
    conditionedSourceTerm W_c W_f P ζ_c ζ_f i =
      ((mgRestriction W_c W_f P)ᵀ *ᵥ ζ_c) i +
        ((1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) *ᵥ ζ_f) i := by rfl

/-- Standard-normal form $\widetilde{\zeta}_L = \Pi^T W_\ell^{1/2} \xi_\ell +
(I - \Pi^T P^T) W_L^{1/2} \xi_L$ of the conditioned source term on `EuclideanSpace ℝ κ_f`. -/
def conditionedSourceFromStdNormal (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ξ_c : EuclideanSpace ℝ κ_c) (ξ_f : EuclideanSpace ℝ κ_f) :
    EuclideanSpace ℝ κ_f :=
  ((mgRestriction W_c W_f P)ᵀ * CFC.sqrt W_c).toEuclideanLin ξ_c +
    ((1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) * CFC.sqrt W_f).toEuclideanLin ξ_f

/-- Definitional expansion of `conditionedSourceFromStdNormal`. -/
theorem conditionedSourceFromStdNormal_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ξ_c : EuclideanSpace ℝ κ_c) (ξ_f : EuclideanSpace ℝ κ_f) :
    conditionedSourceFromStdNormal W_c W_f P ξ_c ξ_f =
      ((mgRestriction W_c W_f P)ᵀ * CFC.sqrt W_c).toEuclideanLin ξ_c +
        ((1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) * CFC.sqrt W_f).toEuclideanLin ξ_f := by rfl

/-- Coordinatewise evaluation of `conditionedSourceFromStdNormal`. -/
@[simp, grind =]
theorem conditionedSourceFromStdNormal_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ξ_c : EuclideanSpace ℝ κ_c) (ξ_f : EuclideanSpace ℝ κ_f) (i : κ_f) :
    conditionedSourceFromStdNormal W_c W_f P ξ_c ξ_f i =
      (((mgRestriction W_c W_f P)ᵀ * CFC.sqrt W_c).toEuclideanLin ξ_c) i +
        (((1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) * CFC.sqrt W_f).toEuclideanLin ξ_f) i := by rfl

/-- First algebraic step of the hierarchical source decomposition:
$W_L \widetilde{\mathcal{W}}_L = W_L P \mathcal{W}_\ell + W_L (I - \mathcal{Q}_L) \mathcal{W}_L$.
-/
theorem mulVec_conditionedWhiteNoise_eq_add (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (𝒲_c : κ_c → ℝ) (𝒲_f : κ_f → ℝ) :
    W_f *ᵥ conditionedWhiteNoise W_c W_f P 𝒲_c 𝒲_f =
      (W_f * P) *ᵥ 𝒲_c + (W_f * (1 - l2ProjMatrix W_c W_f P)) *ᵥ 𝒲_f := by
  rw [conditionedWhiteNoise_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Second algebraic step of the hierarchical source decomposition: substituting
$\mathcal{W}_\ell = W_\ell^{-1} \zeta_\ell$ and $\mathcal{W}_L = W_L^{-1} \zeta_L$ gives
$W_L P W_\ell^{-1} \zeta_\ell + W_L (I - P W_\ell^{-1} P^T W_L) W_L^{-1} \zeta_L$. -/
theorem mulVec_conditionedWhiteNoise_inv_eq_expanded (W_c : Matrix κ_c κ_c ℝ)
    (W_f : Matrix κ_f κ_f ℝ) (P : Matrix κ_f κ_c ℝ) (ζ_c : κ_c → ℝ) (ζ_f : κ_f → ℝ) :
    W_f *ᵥ conditionedWhiteNoise W_c W_f P (W_c⁻¹ *ᵥ ζ_c) (W_f⁻¹ *ᵥ ζ_f) =
      (W_f * P * W_c⁻¹) *ᵥ ζ_c +
        (W_f * (1 - P * W_c⁻¹ * Pᵀ * W_f) * W_f⁻¹) *ᵥ ζ_f := by
  rw [mulVec_conditionedWhiteNoise_eq_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    l2ProjMatrix_def, mgRestriction_def]
  simp only [Matrix.mul_assoc]

/-- Third algebraic step of the hierarchical source decomposition: when $W_\ell$ is symmetric and
$W_L$ is symmetric positive definite, $W_L \widetilde{\mathcal{W}}_L$ simplifies to
$\Pi^T \zeta_\ell + (I - \Pi^T P^T) \zeta_L = \text{conditionedSourceTerm}$. -/
theorem mulVec_conditionedWhiteNoise_inv_eq_conditionedSourceTerm {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} (hWc : W_c.IsHermitian) (hWf : W_f.PosDef)
    (P : Matrix κ_f κ_c ℝ) (ζ_c : κ_c → ℝ) (ζ_f : κ_f → ℝ) :
    W_f *ᵥ conditionedWhiteNoise W_c W_f P (W_c⁻¹ *ᵥ ζ_c) (W_f⁻¹ *ᵥ ζ_f) =
      conditionedSourceTerm W_c W_f P ζ_c ζ_f := by
  rw [mulVec_conditionedWhiteNoise_inv_eq_expanded, conditionedSourceTerm_def,
    transpose_mgRestriction hWc hWf.isHermitian P]
  congr 1; congr 1
  have hMu : IsUnit W_f.det := (Matrix.isUnit_iff_isUnit_det W_f).mp hWf.isUnit
  calc
    W_f * (1 - P * W_c⁻¹ * Pᵀ * W_f) * W_f⁻¹
      = W_f * W_f⁻¹ - W_f * P * W_c⁻¹ * Pᵀ * (W_f * W_f⁻¹) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    _ = 1 - W_f * P * W_c⁻¹ * Pᵀ := by rw [Matrix.mul_nonsing_inv _ hMu, Matrix.mul_one]

/-- Fourth algebraic step of the hierarchical source decomposition: substituting
$\zeta_\ell = W_\ell^{1/2} \xi_\ell$ and $\zeta_L = W_L^{1/2} \xi_L$ into `conditionedSourceTerm`
yields `conditionedSourceFromStdNormal`. -/
theorem conditionedSourceFromStdNormal_ofLp (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ξ_c : EuclideanSpace ℝ κ_c) (ξ_f : EuclideanSpace ℝ κ_f) :
    (conditionedSourceFromStdNormal W_c W_f P ξ_c ξ_f).ofLp =
      conditionedSourceTerm W_c W_f P (CFC.sqrt W_c *ᵥ ξ_c.ofLp) (CFC.sqrt W_f *ᵥ ξ_f.ofLp) := by
  ext i
  change conditionedSourceFromStdNormal W_c W_f P ξ_c ξ_f i =
    conditionedSourceTerm W_c W_f P (CFC.sqrt W_c *ᵥ ξ_c.ofLp) (CFC.sqrt W_f *ᵥ ξ_f.ofLp) i
  rw [conditionedSourceFromStdNormal_apply, conditionedSourceTerm_apply,
    Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Dual coarse consistency of `conditionedSourceTerm`: under nested mass compatibility,
$P^T \widetilde{\zeta}_L = \zeta_\ell$. -/
theorem prolongation_transpose_mulVec_conditionedSourceTerm {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) (ζ_c : κ_c → ℝ) (ζ_f : κ_f → ℝ) :
    Pᵀ *ᵥ conditionedSourceTerm W_c W_f P ζ_c ζ_f = ζ_c := by
  have hPR : Pᵀ * (mgRestriction W_c W_f P)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, mgRestriction_mul_prolongation hWc hcompat, Matrix.transpose_one]
  rw [conditionedSourceTerm_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, hPR, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPR, Matrix.one_mul,
    sub_self, Matrix.zero_mulVec, add_zero]

/-- Fundamental hierarchical covariance identity: when $W_\ell$ is positive definite, $W_L$ is
symmetric, and $P^T W_L P = W_\ell$, the coarse and complement source covariances sum to $W_L$:
$\Pi^T W_\ell \Pi + (I - \Pi^T P^T) W_L (I - \Pi^T P^T)^T = W_L$. -/
theorem hierarchicalSource_covariance_eq {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hWf : W_f.IsHermitian)
    (hcompat : Pᵀ * W_f * P = W_c) :
    (mgRestriction W_c W_f P)ᵀ * W_c * mgRestriction W_c W_f P +
        (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) * W_f *
          (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ)ᵀ = W_f := by
  have hMu : IsUnit W_c.det := (Matrix.isUnit_iff_isUnit_det W_c).mp hWc.isUnit
  let R_mg := mgRestriction W_c W_f P
  let Q_tr := R_mgᵀ * Pᵀ
  have hR_tr : R_mgᵀ = W_f * P * W_c⁻¹ := transpose_mgRestriction hWc.isHermitian hWf P
  have hterm1 : R_mgᵀ * W_c * R_mg = Q_tr * W_f := by
    calc
      R_mgᵀ * W_c * R_mg = (W_f * P * W_c⁻¹) * W_c * (W_c⁻¹ * Pᵀ * W_f) := by
        rw [hR_tr, show R_mg = W_c⁻¹ * Pᵀ * W_f from mgRestriction_def W_c W_f P]
      _ = W_f * P * (W_c⁻¹ * W_c) * W_c⁻¹ * Pᵀ * W_f := by simp only [Matrix.mul_assoc]
      _ = W_f * P * W_c⁻¹ * Pᵀ * W_f := by rw [Matrix.nonsing_inv_mul _ hMu, Matrix.mul_one]
      _ = Q_tr * W_f := by dsimp [Q_tr]; rw [hR_tr, Matrix.mul_assoc]
  have hQ_eq : Q_tr = (l2ProjMatrix W_c W_f P)ᵀ := by
    dsimp [Q_tr, R_mg]; rw [l2ProjMatrix_def, Matrix.transpose_mul]
  have hQW_symm : W_f * Q_trᵀ = Q_tr * W_f := by
    rw [hQ_eq, Matrix.transpose_transpose,
      mul_l2ProjMatrix_eq_transpose_mul hWc.isHermitian hWf P]
  have hQ_idem : Q_tr * Q_tr = Q_tr := by
    rw [hQ_eq, ← Matrix.transpose_mul, l2ProjMatrix_mul_self hWc hcompat]
  have hterm2 : (1 - Q_tr) * W_f * (1 - Q_tr)ᵀ = W_f - Q_tr * W_f := by
    calc
      (1 - Q_tr) * W_f * (1 - Q_tr)ᵀ
        = (W_f - Q_tr * W_f) * (1 - Q_trᵀ) := by
            rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul]
      _ = (W_f - Q_tr * W_f) - (W_f * Q_trᵀ - Q_tr * (W_f * Q_trᵀ)) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc Q_tr W_f Q_trᵀ]
      _ = (W_f - Q_tr * W_f) - (Q_tr * W_f - (Q_tr * Q_tr) * W_f) := by
            rw [hQW_symm, ← Matrix.mul_assoc Q_tr Q_tr W_f]
      _ = W_f - Q_tr * W_f := by
            rw [hQ_idem]; abel
  change R_mgᵀ * W_c * R_mg + (1 - Q_tr) * W_f * (1 - Q_tr)ᵀ = W_f
  rw [hterm1, hterm2, add_sub_cancel]

/-- Recursive hierarchical Gaussian invariance across levels: if a coarse source $\zeta_\ell \sim
\mathcal{N}(0, W_\ell)$ (for instance, already conditioned on coarser levels) is independent of an
unconditioned fine source $\zeta_L \sim \mathcal{N}(0, W_L)$, then `conditionedSourceTerm`
produces $\widetilde{\zeta}_L \sim \mathcal{N}(0, W_L)$. -/
theorem hasLaw_conditionedSourceTerm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ}
    (hWc : W_c.PosDef) (hWf : W_f.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    {ζ_c : Ω → EuclideanSpace ℝ κ_c} {ζ_f : Ω → EuclideanSpace ℝ κ_f}
    (hζc : HasLaw ζ_c (multivariateGaussian 0 W_c) μ)
    (hζf : HasLaw ζ_f (multivariateGaussian 0 W_f) μ)
    (hindep : IndepFun ζ_c ζ_f μ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (conditionedSourceTerm W_c W_f P (ζ_c ω).ofLp (ζ_f ω).ofLp))
      (multivariateGaussian 0 W_f) μ := by
  let B_c : Matrix κ_f κ_c ℝ := (mgRestriction W_c W_f P)ᵀ
  let B_f : Matrix κ_f κ_f ℝ := 1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ
  have hlaw_c := hasLaw_toEuclideanLin_multivariateGaussian_zero hWc.posSemidef B_c hζc
  have hlaw_f := hasLaw_toEuclideanLin_multivariateGaussian_zero hWf.posSemidef B_f hζf
  have hpsd_c : (B_c * W_c * B_cᵀ).PosSemidef := posSemidef_mul_mul_transpose hWc.posSemidef B_c
  have hpsd_f : (B_f * W_f * B_fᵀ).PosSemidef := posSemidef_mul_mul_transpose hWf.posSemidef B_f
  have hindep' :
      IndepFun (fun ω ↦ B_c.toEuclideanLin (ζ_c ω))
        (fun ω ↦ B_f.toEuclideanLin (ζ_f ω)) μ :=
    hindep.comp B_c.toEuclideanLin.toContinuousLinearMap.continuous.measurable
      B_f.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hsum := hindep'.hasLaw_add_multivariateGaussian_zero hlaw_c hlaw_f hpsd_c hpsd_f
  have hcov : B_c * W_c * B_cᵀ + B_f * W_f * B_fᵀ = W_f := by
    dsimp [B_c, B_f]
    rw [Matrix.transpose_transpose]
    exact hierarchicalSource_covariance_eq hWc hWf.isHermitian hcompat
  rw [hcov] at hsum
  have hfun :
      (fun ω ↦ WithLp.toLp 2 (conditionedSourceTerm W_c W_f P (ζ_c ω).ofLp (ζ_f ω).ofLp)) =
        (fun ω ↦ B_c.toEuclideanLin (ζ_c ω)) + (fun ω ↦ B_f.toEuclideanLin (ζ_f ω)) := by
    ext ω i
    change conditionedSourceTerm W_c W_f P (ζ_c ω).ofLp (ζ_f ω).ofLp i =
      (B_c.toEuclideanLin (ζ_c ω)) i + (B_f.toEuclideanLin (ζ_f ω)) i
    rw [conditionedSourceTerm_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  rw [hfun]
  exact hsum

/-- Exact Gaussian distribution of the hierarchical source decomposition from independent standard
normal vectors: if $\xi_\ell \sim \mathcal{N}(0, I)$ and $\xi_L \sim \mathcal{N}(0, I)$ are
independent, then $\widetilde{\zeta}_L = \Pi^T W_\ell^{1/2} \xi_\ell + (I - \Pi^T P^T) W_L^{1/2}
\xi_L$ has law $\mathcal{N}(0, W_L)$. -/
theorem hasLaw_conditionedSourceFromStdNormal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ}
    (hWc : W_c.PosDef) (hWf : W_f.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    {ξ_c : Ω → EuclideanSpace ℝ κ_c} {ξ_f : Ω → EuclideanSpace ℝ κ_f}
    (hξc : HasLaw ξ_c (stdGaussian (EuclideanSpace ℝ κ_c)) μ)
    (hξf : HasLaw ξ_f (stdGaussian (EuclideanSpace ℝ κ_f)) μ)
    (hindep : IndepFun ξ_c ξ_f μ) :
    HasLaw (fun ω ↦ conditionedSourceFromStdNormal W_c W_f P (ξ_c ω) (ξ_f ω))
      (multivariateGaussian 0 W_f) μ := by
  have hζc := hasLaw_sourceFromStdGaussian W_c hξc
  have hζf := hasLaw_sourceFromStdGaussian W_f hξf
  have hindep_ζ :
      IndepFun (fun ω ↦ (CFC.sqrt W_c).toEuclideanLin (ξ_c ω))
        (fun ω ↦ (CFC.sqrt W_f).toEuclideanLin (ξ_f ω)) μ :=
    hindep.comp (CFC.sqrt W_c).toEuclideanLin.toContinuousLinearMap.continuous.measurable
      (CFC.sqrt W_f).toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hlaw := hasLaw_conditionedSourceTerm hWc hWf hcompat hζc hζf hindep_ζ
  have hfun :
      (fun ω ↦ conditionedSourceFromStdNormal W_c W_f P (ξ_c ω) (ξ_f ω)) =
        fun ω ↦ WithLp.toLp 2 (conditionedSourceTerm W_c W_f P
          ((CFC.sqrt W_c).toEuclideanLin (ξ_c ω)).ofLp
          ((CFC.sqrt W_f).toEuclideanLin (ξ_f ω)).ofLp) := by
    ext ω i
    have h1 := congrFun (conditionedSourceFromStdNormal_ofLp W_c W_f P (ξ_c ω) (ξ_f ω)) i
    exact h1
  rw [hfun]
  exact hlaw

end ConditionedDecompositions

/-- For piecewise-constant finite elements, a diagonal mass matrix `Matrix.diagonal w` with
nonnegative cell weights has matrix square root `Matrix.diagonal (Real.sqrt ∘ w)`. -/
theorem cfc_sqrt_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] {w : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    CFC.sqrt (Matrix.diagonal w) = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) := by
  have hsq :
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (w i)) = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hw i)
  have hnonneg : (0 : Matrix κ κ ℝ) ≤ Matrix.diagonal (fun i ↦ Real.sqrt (w i)) :=
    Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (w i))
  exact CFC.sqrt_unique hsq hnonneg

/-! ### Concrete two-level finite-element hierarchy witness -/

section ConcreteHierarchyWitness

/-- Coarse-level piecewise-constant mass matrix $W_\ell = \frac{1}{2} I_2$ on a two-cell partition
of $[0, 1]$. -/
def coarseMass1D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun _ ↦ (1 / 2 : ℝ)

/-- Definitional expansion of `coarseMass1D`. -/
theorem coarseMass1D_def :
    coarseMass1D = Matrix.diagonal fun _ ↦ (1 / 2 : ℝ) := by rfl

/-- Fine-level piecewise-constant mass matrix $W_L = \frac{1}{4} I_4$ on a uniform four-cell
refinement of $[0, 1]$. -/
def fineMass1D : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun _ ↦ (1 / 4 : ℝ)

/-- Definitional expansion of `fineMass1D`. -/
theorem fineMass1D_def :
    fineMass1D = Matrix.diagonal fun _ ↦ (1 / 4 : ℝ) := by rfl

/-- Prolongation matrix $P : \mathbb{R}^2 \to \mathbb{R}^4$ embedding two coarse
piecewise-constant cells into four fine cells by pairing $\{0, 1\} \mapsto 0$ and
$\{2, 3\} \mapsto 1$. -/
def prolongation1D : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val / 2 = j.val then 1 else 0

/-- Definitional expansion of `prolongation1D`. -/
theorem prolongation1D_def :
    prolongation1D = Matrix.of fun i j ↦ if i.val / 2 = j.val then 1 else 0 := by rfl

/-- Interior-face flux mass matrix $M_L = I_3$ on the four-cell 1D mixed mesh (with homogeneous
normal-flux boundary conditions at the two endpoints). -/
def fluxMass1D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun _ ↦ (1 : ℝ)

/-- Discrete divergence matrix $B_L \in \mathbb{R}^{4 \times 3}$ mapping the three interior face
fluxes to cellwise divergences on the four fine cells. -/
def divMatrix1D : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then 1 else if i.val = j.val + 1 then -1 else 0

/-- Positive definiteness of `coarseMass1D`. -/
theorem posDef_coarseMass1D : coarseMass1D.PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ by norm_num

/-- Positive definiteness of `fineMass1D`. -/
theorem posDef_fineMass1D : fineMass1D.PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ by norm_num

/-- Positive definiteness of `fluxMass1D`. -/
theorem posDef_fluxMass1D : fluxMass1D.PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ by norm_num

/-- Exact nested $L^2$-mass compatibility $P^T W_L P = W_\ell$ on the two-level 1D mesh. -/
theorem compat_prolongation1D :
    prolongation1Dᵀ * fineMass1D * prolongation1D = coarseMass1D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prolongation1D, fineMass1D, coarseMass1D, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

/-- Joint non-vacuity theorem instantiating the discrete SPDE saddle-point solver and hierarchical
Gaussian decomposition simultaneously on a genuine two-level finite-element mesh. -/
theorem hierarchical1D_joint_witness :
    coarseMass1D.PosDef ∧
      fineMass1D.PosDef ∧
      fluxMass1D.PosDef ∧
      prolongation1Dᵀ * fineMass1D * prolongation1D = coarseMass1D ∧
      mgRestriction coarseMass1D fineMass1D prolongation1D * prolongation1D = 1 ∧
      IsUnit (spdeSaddleMatrix fluxMass1D divMatrix1D fineMass1D 1) ∧
      HasLaw
        (fun ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) ↦
          conditionedSourceFromStdNormal coarseMass1D fineMass1D prolongation1D ω.1 ω.2)
        (multivariateGaussian 0 fineMass1D)
        ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin 4)))) := by
  refine ⟨posDef_coarseMass1D, posDef_fineMass1D, posDef_fluxMass1D, compat_prolongation1D,
    mgRestriction_mul_prolongation posDef_coarseMass1D compat_prolongation1D,
    isUnit_spdeSaddleMatrix posDef_fluxMass1D posDef_fineMass1D one_ne_zero, ?_⟩
  let μ_c := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let μ_f := stdGaussian (EuclideanSpace ℝ (Fin 4))
  have hξc : HasLaw Prod.fst μ_c (μ_c.prod μ_f) :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp [μ_f])⟩
  have hξf : HasLaw Prod.snd μ_f (μ_c.prod μ_f) :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp [μ_c])⟩
  have hindep :
      IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4) → _)
        Prod.snd (μ_c.prod μ_f) :=
    indepFun_prod measurable_id measurable_id
  exact hasLaw_conditionedSourceFromStdNormal posDef_coarseMass1D posDef_fineMass1D
    compat_prolongation1D hξc hξf hindep

end ConcreteHierarchyWitness

end Papers.arxiv_2405_11179
