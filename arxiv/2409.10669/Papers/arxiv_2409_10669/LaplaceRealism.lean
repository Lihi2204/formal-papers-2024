module

/- Source paper attribution (adapted work):
   Adapted from: Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling,
   Xilin Zhou, and Marco Pavone, "Realistic Extreme Behavior Generation for Improved AV Testing",
   arXiv:2409.10669 (v1), https://arxiv.org/abs/2409.10669v1. Copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.Analysis.Matrix.WeightedNorm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Probability-Density Risk Contours and Laplace-Approximated Gaussian Weight Beliefs

This module formalizes the probability-density realism envelopes ("risk contours") and the
second-order Laplace approximation of maximum a posteriori (MAP) parameter posteriors from
Sections III-B, IV-A, and the Appendix of Dyro et al. (`arXiv:2409.10669v1`):

1. **Superlevel probability-density envelopes**: `Papers.arxiv_2409_10669.densityEnvelope` and
   `Papers.arxiv_2409_10669.strictDensityEnvelope`, representing the superlevel feasibility regions
   $\{\theta \mid p(\theta) \ge c\}$ and $\{\theta \mid p(\theta) > c\}$ separating realistic from
   unrealistic behavior parameterizations at a density threshold $c$.
2. **Second-order Laplace loss expansion at an optimum**: `laplaceQuadLoss` on
   `EuclideanSpace ℝ (Fin n)`, vanishing of the first-order Fréchet and gradient linear terms at a
   stationary point or local minimum, the second-order Peano Taylor theorem
   (`Papers.arxiv_2409_10669.taylor_two_isLittleO_of_fderiv_eq_zero` and
   `laplaceQuadLoss_isLittleO_of_isLocalMin`), symmetry and positive semidefiniteness
   of `Optimization.hessianMatrix` at a $C^2$ local minimum, and exactness of the second-order
   expansion with zero remainder on quadratic losses.
3. **Gaussian belief distribution $\mathcal{N}(\theta^\star, H^{-1})$ and risk-contour ellipsoids**:
   `Papers.arxiv_2409_10669.gaussianNegLogPosterior` built on
   `TauCeti.Probability.multivariateGaussianPDFReal`, the measure-density bridge to
   `ProbabilityTheory.multivariateGaussian`, the exact quadratic negative log-posterior identity
   (`Papers.arxiv_2409_10669.gaussianNegLogPosterior_eq_add_quad`) and closed-form mode value
   (`gaussianNegLogPosterior_self`), uniqueness of the MAP mode $\theta^\star$, and
   characterization of Gaussian risk-contour envelopes as convex, compact $H$-ellipsoids.
4. **Anisotropic `Fin 2` witness**: `Papers.arxiv_2409_10669.exists_laplaceRealism_witness_fin_two`
   instantiating the theory on `EuclideanSpace ℝ (Fin 2)` with non-scalar positive-definite Hessian
   `Matrix.diagonal ![4, 1]` and nonzero mode $\theta^\star$, separating equal-norm perturbations
   along low-curvature and high-curvature eigendirections across a risk-contour threshold.

## Main declarations

* `Papers.arxiv_2409_10669.densityEnvelope`, `Papers.arxiv_2409_10669.densityEnvelope_def`,
  `Papers.arxiv_2409_10669.mem_densityEnvelope_iff`, `Papers.arxiv_2409_10669.densityEnvelope_anti`,
  `Papers.arxiv_2409_10669.mem_densityEnvelope_self`: superlevel density envelope
  $\{ \theta \mid c \le p(\theta) \}$.
* `strictDensityEnvelope`, `strictDensityEnvelope_def`,
  `Papers.arxiv_2409_10669.mem_strictDensityEnvelope_iff`,
  `strictDensityEnvelope_subset_densityEnvelope`: strict superlevel density envelope.
* `Papers.arxiv_2409_10669.laplaceQuadLoss`, `Papers.arxiv_2409_10669.laplaceQuadLoss_def`,
  `laplaceQuadLoss_self`, `laplaceQuadLoss_sub_self_eq`: second-order
  Laplace quadratic loss model $\ell_0 + \frac{1}{2}\langle \Delta\theta, H \Delta\theta \rangle$.
* `Papers.arxiv_2409_10669.fderiv_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2409_10669.fderiv_sub_eq_zero_of_fderiv_eq_zero`,
  `Papers.arxiv_2409_10669.inner_gradient_sub_eq_fderiv`,
  `Papers.arxiv_2409_10669.inner_gradient_sub_eq_zero_of_fderiv_eq_zero`,
  `Papers.arxiv_2409_10669.inner_gradient_sub_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2409_10669.secondOrderTaylorPoly_eq_of_fderiv_eq_zero`,
  `secondOrderTaylorPoly_gradient_eq_of_fderiv_eq_zero`: vanishing linear term at
  stationarity and local optimality.
* `Papers.arxiv_2409_10669.taylor_two_isLittleO_of_fderiv_eq_zero`,
  `laplaceQuadLoss_isLittleO_of_isLocalMin`: second-order Peano Taylor remainder
  $o(\|\theta - \theta^\star\|^2)$ at a stationary point or local minimum.
* `fderiv_two_symm`, `fderiv_two_self_nonneg_of_isLocalMin`,
  `Papers.arxiv_2409_10669.inner_toEuclideanLin_hessianMatrix`,
  `hessianMatrix_posSemidef_of_isLocalMin`: Hessian symmetry, inner-product bilinear
  bridge, and positive semidefiniteness of `Optimization.hessianMatrix` at a $C^2$ local minimum.
* `hasFDerivAt_laplaceQuadLoss`, `fderiv_laplaceQuadLoss`,
  `fderiv_laplaceQuadLoss_self`, `fderiv_two_laplaceQuadLoss`,
  `hessianMatrix_laplaceQuadLoss`, `hessianMatrix_laplaceQuadLoss_self`,
  `Papers.arxiv_2409_10669.laplaceQuadLoss_sub_secondOrderTaylor_eq_zero`,
  `isLocalMin_laplaceQuadLoss_of_posSemidef`: exactness on symmetric quadratic losses.
* `gaussianNegLogPosterior`, `gaussianNegLogPosterior_def`,
  `Papers.arxiv_2409_10669.posDef_inv_of_posDef`, `Papers.arxiv_2409_10669.inv_inv_of_posDef`,
  `Papers.arxiv_2409_10669.multivariateGaussianPDFReal_inv_pos`,
  `Papers.arxiv_2409_10669.multivariateGaussian_inv_eq_withDensity`,
  `Papers.arxiv_2409_10669.multivariateGaussianPDFReal_inv_eq_mul_exp`,
  `Papers.arxiv_2409_10669.gaussianNegLogPosterior_eq_add_quad`,
  `Papers.arxiv_2409_10669.gaussianNegLogPosterior_eq_laplaceQuadLoss`,
  `Papers.arxiv_2409_10669.gaussianNegLogPosterior_self`,
  `Papers.arxiv_2409_10669.multivariateGaussianPDFReal_inv_le_self`,
  `Papers.arxiv_2409_10669.multivariateGaussianPDFReal_inv_eq_self_iff`: Gaussian posterior
  $\mathcal{N}(\theta^\star, H^{-1})$, exact quadratic negative log-density, and unique MAP mode.
* `Papers.arxiv_2409_10669.mem_densityEnvelope_multivariateGaussianPDFReal_inv_iff`,
  `Papers.arxiv_2409_10669.nonempty_densityEnvelope_multivariateGaussianPDFReal_inv_iff`,
  `Papers.arxiv_2409_10669.mem_densityEnvelope_multivariateGaussianPDFReal_inv_of_quad_le`,
  `Papers.arxiv_2409_10669.convex_densityEnvelope_multivariateGaussianPDFReal_inv`,
  `Papers.arxiv_2409_10669.isCompact_densityEnvelope_multivariateGaussianPDFReal_inv`: ellipsoidal
  characterization, quadratic sublevel inclusion, convexity, and compactness of Gaussian risk
  contours.
* `Papers.arxiv_2409_10669.exists_laplaceRealism_witness_fin_two`: concrete `Fin 2` non-vacuity and
  anisotropic contour-separation witness.

## Source correspondence

* `sections/03_problem.tex` (Section III-B, `\label{fig:risk-contour}`):
  `Papers.arxiv_2409_10669.densityEnvelope`, `Papers.arxiv_2409_10669.strictDensityEnvelope`,
  `densityEnvelope_anti`, `strictDensityEnvelope_subset_densityEnvelope`.
* `sections/04_approach.tex` (Section IV-A, Equation (1)):
  `Papers.arxiv_2409_10669.laplaceQuadLoss`, `Papers.arxiv_2409_10669.fderiv_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2409_10669.fderiv_sub_eq_zero_of_fderiv_eq_zero`,
  `Papers.arxiv_2409_10669.inner_gradient_sub_eq_zero_of_fderiv_eq_zero`,
  `Papers.arxiv_2409_10669.secondOrderTaylorPoly_eq_of_fderiv_eq_zero`,
  `Papers.arxiv_2409_10669.taylor_two_isLittleO_of_fderiv_eq_zero`,
  `Papers.arxiv_2409_10669.laplaceQuadLoss_isLittleO_of_isLocalMin`,
  `Papers.arxiv_2409_10669.fderiv_laplaceQuadLoss_self`,
  `Papers.arxiv_2409_10669.hessianMatrix_laplaceQuadLoss_self`,
  `Papers.arxiv_2409_10669.laplaceQuadLoss_sub_secondOrderTaylor_eq_zero`.
* `sections/20_appendix.tex` (Appendix, `\label{sec:appendix-sketching}`, positive semidefiniteness
  of the Laplace Hessian): `Papers.arxiv_2409_10669.fderiv_two_symm`,
  `Papers.arxiv_2409_10669.fderiv_two_self_nonneg_of_isLocalMin`,
  `Papers.arxiv_2409_10669.inner_toEuclideanLin_hessianMatrix`,
  `Papers.arxiv_2409_10669.hessianMatrix_posSemidef_of_isLocalMin`.
* `sections/04_approach.tex` (Section IV-A, Equations (2)–(3)):
  `gaussianNegLogPosterior`, `multivariateGaussianPDFReal_inv_pos`,
  `Papers.arxiv_2409_10669.multivariateGaussian_inv_eq_withDensity`,
  `Papers.arxiv_2409_10669.gaussianNegLogPosterior_eq_add_quad`,
  `Papers.arxiv_2409_10669.gaussianNegLogPosterior_eq_laplaceQuadLoss`,
  `Papers.arxiv_2409_10669.gaussianNegLogPosterior_self`,
  `Papers.arxiv_2409_10669.multivariateGaussianPDFReal_inv_le_self`,
  `Papers.arxiv_2409_10669.multivariateGaussianPDFReal_inv_eq_self_iff`,
  `Papers.arxiv_2409_10669.mem_densityEnvelope_multivariateGaussianPDFReal_inv_iff`,
  `Papers.arxiv_2409_10669.mem_densityEnvelope_multivariateGaussianPDFReal_inv_of_quad_le`,
  `Papers.arxiv_2409_10669.convex_densityEnvelope_multivariateGaussianPDFReal_inv`,
  `Papers.arxiv_2409_10669.isCompact_densityEnvelope_multivariateGaussianPDFReal_inv`.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open Optimization (hessianMatrix hessianMatrix_isSymm hessianMatrix_apply
  fderiv_fderiv_eq_dotProduct_mulVec)
open scoped Topology RealInnerProductSpace Gradient ContDiff Matrix

namespace Papers.arxiv_2409_10669

/-! ### 1. Superlevel probability-density ("risk contour") envelopes -/

section DensityEnvelopes

variable {α : Type*}

/-- The superlevel probability-density ("risk contour") envelope `{θ | c ≤ p θ}` of a real-valued
density `p : α → ℝ` at threshold `c : ℝ`. -/
def densityEnvelope (p : α → ℝ) (c : ℝ) : Set α :=
  {θ | c ≤ p θ}

/-- Definitional unfolding of `Optimization.densityEnvelope`. -/
theorem densityEnvelope_def (p : α → ℝ) (c : ℝ) :
    densityEnvelope p c = {θ | c ≤ p θ} := by
  rw [densityEnvelope]

@[simp, grind =]
theorem mem_densityEnvelope_iff {p : α → ℝ} {c : ℝ} {θ : α} :
    θ ∈ densityEnvelope p c ↔ c ≤ p θ := by
  rw [densityEnvelope_def]
  rfl

/-- Higher density thresholds yield smaller (nested) superlevel realism envelopes. -/
theorem densityEnvelope_anti (p : α → ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    densityEnvelope p c₂ ⊆ densityEnvelope p c₁ :=
  fun _ hθ ↦ mem_densityEnvelope_iff.mpr (hc.trans (mem_densityEnvelope_iff.mp hθ))

/-- Every point `θ` belongs to the superlevel envelope at its own density value `p θ`. -/
theorem mem_densityEnvelope_self (p : α → ℝ) (θ : α) :
    θ ∈ densityEnvelope p (p θ) :=
  mem_densityEnvelope_iff.mpr le_rfl

/-- The strict superlevel probability-density envelope `{θ | c < p θ}` of `p : α → ℝ` at threshold
`c : ℝ`. -/
def strictDensityEnvelope (p : α → ℝ) (c : ℝ) : Set α :=
  {θ | c < p θ}

/-- Definitional unfolding of `Optimization.strictDensityEnvelope`. -/
theorem strictDensityEnvelope_def (p : α → ℝ) (c : ℝ) :
    strictDensityEnvelope p c = {θ | c < p θ} := by
  rw [strictDensityEnvelope]

@[simp, grind =]
theorem mem_strictDensityEnvelope_iff {p : α → ℝ} {c : ℝ} {θ : α} :
    θ ∈ strictDensityEnvelope p c ↔ c < p θ := by
  rw [strictDensityEnvelope_def]
  rfl

/-- Every strict superlevel density envelope is contained in the corresponding closed superlevel
density envelope at the same threshold `c`. -/
theorem strictDensityEnvelope_subset_densityEnvelope (p : α → ℝ) (c : ℝ) :
    strictDensityEnvelope p c ⊆ densityEnvelope p c :=
  fun _ hθ ↦ mem_densityEnvelope_iff.mpr (mem_strictDensityEnvelope_iff.mp hθ).le

end DensityEnvelopes

/-! ### 2. Second-order Laplace loss expansion at an optimum -/

section LaplaceLossExpansion

variable {n : ℕ}

private lemma inner_toEuclideanLin_eq_dot (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M u v

private lemma inner_toEuclideanLin_symm {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, H.toEuclideanLin v⟫_ℝ = ⟪H.toEuclideanLin u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, real_inner_comm, inner_toEuclideanLin_eq_dot,
    Matrix.dotProduct_mulVec, ← hH.eq, Matrix.vecMul_transpose, dotProduct_comm, hH.eq]

/-- Second-order Laplace quadratic loss approximation around a reference parameter `θStar` with
baseline value `ℓ₀` and curvature matrix `H`:
`ℓ₀ + (1 / 2) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ`. -/
noncomputable def laplaceQuadLoss (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ℓ₀ + (1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ

/-- Definitional unfolding of `Optimization.laplaceQuadLoss`. -/
theorem laplaceQuadLoss_def (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    laplaceQuadLoss ℓ₀ θStar H θ =
      ℓ₀ + (1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ := by
  rw [laplaceQuadLoss]

@[simp, grind =]
theorem laplaceQuadLoss_self (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) :
    laplaceQuadLoss ℓ₀ θStar H θStar = ℓ₀ := by
  simp [laplaceQuadLoss_def]

/-- Increment of `Optimization.laplaceQuadLoss` from its expansion center `θStar`. -/
theorem laplaceQuadLoss_sub_self_eq (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    laplaceQuadLoss ℓ₀ θStar H θ - laplaceQuadLoss ℓ₀ θStar H θStar =
      (1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ := by
  rw [laplaceQuadLoss_self, laplaceQuadLoss_def, add_sub_cancel_left]

/-- First-order Fermat stationarity on `EuclideanSpace ℝ (Fin n)`: at a local minimum `θStar` of
`ℓ`, the Fréchet derivative `fderiv ℝ ℓ θStar` vanishes. -/
theorem fderiv_eq_zero_of_isLocalMin {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMin ℓ θStar) :
    fderiv ℝ ℓ θStar = 0 :=
  hmin.fderiv_eq_zero

/-- At a stationary point `fderiv ℝ ℓ θStar = 0`, the directional linear increment
`fderiv ℝ ℓ θStar (θ - θStar)` vanishes identically for every parameter `θ`. -/
theorem fderiv_sub_eq_zero_of_fderiv_eq_zero {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (h0 : fderiv ℝ ℓ θStar = 0)
    (θ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ ℓ θStar (θ - θStar) = 0 := by
  rw [h0, zero_apply]

/-- Riesz representation of the linear Taylor term at a differentiable point `θStar`:
`⟪gradient ℓ θStar, θ - θStar⟫_ℝ = fderiv ℝ ℓ θStar (θ - θStar)`. -/
theorem inner_gradient_sub_eq_fderiv {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ ℓ θStar)
    (θ : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient ℓ θStar, θ - θStar⟫_ℝ = fderiv ℝ ℓ θStar (θ - θStar) := by
  rw [hdiff.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply]

/-- If `ℓ` is differentiable at `θStar` with `fderiv ℝ ℓ θStar = 0`, the inner product
`⟪gradient ℓ θStar, θ - θStar⟫_ℝ` vanishes for every `θ`. -/
theorem inner_gradient_sub_eq_zero_of_fderiv_eq_zero {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ ℓ θStar)
    (h0 : fderiv ℝ ℓ θStar = 0) (θ : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient ℓ θStar, θ - θStar⟫_ℝ = 0 := by
  rw [inner_gradient_sub_eq_fderiv hdiff, fderiv_sub_eq_zero_of_fderiv_eq_zero h0]

/-- At a differentiable local minimum `θStar` of `ℓ`, the linear gradient term
`⟪gradient ℓ θStar, θ - θStar⟫_ℝ` vanishes for every `θ`. -/
theorem inner_gradient_sub_eq_zero_of_isLocalMin {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ ℓ θStar)
    (hmin : IsLocalMin ℓ θStar) (θ : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient ℓ θStar, θ - θStar⟫_ℝ = 0 :=
  inner_gradient_sub_eq_zero_of_fderiv_eq_zero hdiff (fderiv_eq_zero_of_isLocalMin hmin) θ

/-- When `fderiv ℝ ℓ θStar = 0`, the full second-order Fréchet Taylor polynomial at `θStar`
reduces identically to `ℓ θStar + (1 / 2) * fderiv ℝ (fderiv ℝ ℓ) θStar (θ - θStar) (θ - θStar)`. -/
theorem secondOrderTaylorPoly_eq_of_fderiv_eq_zero {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (h0 : fderiv ℝ ℓ θStar = 0)
    (θ : EuclideanSpace ℝ (Fin n)) :
    ℓ θStar + fderiv ℝ ℓ θStar (θ - θStar) +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ℓ) θStar (θ - θStar) (θ - θStar) =
      ℓ θStar + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ℓ) θStar (θ - θStar) (θ - θStar) := by
  rw [fderiv_sub_eq_zero_of_fderiv_eq_zero h0, add_zero]

/-- Gradient form of the second-order Taylor polynomial reduction at a differentiable stationary
point `θStar`. -/
theorem secondOrderTaylorPoly_gradient_eq_of_fderiv_eq_zero {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ ℓ θStar)
    (h0 : fderiv ℝ ℓ θStar = 0) (θ : EuclideanSpace ℝ (Fin n)) :
    ℓ θStar + ⟪gradient ℓ θStar, θ - θStar⟫_ℝ +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ℓ) θStar (θ - θStar) (θ - θStar) =
      ℓ θStar + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ℓ) θStar (θ - θStar) (θ - θStar) := by
  rw [inner_gradient_sub_eq_zero_of_fderiv_eq_zero hdiff h0, add_zero]

/-- **Second-order Peano Taylor expansion at a stationary point**: if `ℓ` is $C^2$ at `θStar` and
`fderiv ℝ ℓ θStar = 0`, then
`ℓ θ - (ℓ θStar + (1 / 2) * D²ℓ(θStar)(θ - θStar, θ - θStar)) = o(‖θ - θStar‖ ^ 2)` as
`θ → θStar`. -/
theorem taylor_two_isLittleO_of_fderiv_eq_zero {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hℓ : ContDiffAt ℝ 2 ℓ θStar)
    (h0 : fderiv ℝ ℓ θStar = 0) :
    (fun θ ↦ ℓ θ - (ℓ θStar +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ℓ) θStar (θ - θStar) (θ - θStar))) =o[𝓝 θStar]
      (fun θ ↦ ‖θ - θStar‖ ^ 2) := by
  obtain ⟨r₁, hr₁, hr₁_c2⟩ := Metric.eventually_nhds_iff.mp (hℓ.eventually (by simp))
  have hContOn : ContDiffOn ℝ 2 ℓ (Metric.ball θStar r₁) :=
    fun z hz ↦ (hr₁_c2 hz).contDiffWithinAt
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ ℓ)) θStar :=
    ((hℓ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r₂, hr₂, hr₂_osc⟩ := Metric.continuousAt_iff.mp hcont2 (2 * ε) (by positivity)
  refine Metric.eventually_nhds_iff.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, fun θ hθ ↦ ?_⟩
  set h := θ - θStar
  have hh_lt : ‖h‖ < min r₁ r₂ := by simpa only [dist_eq_norm, h] using hθ
  have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (θStar + t • h) θStar ≤ ‖h‖ := fun t ht ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg h) ht.2
  have hseg : segment ℝ θStar (θStar + h) ⊆ Metric.ball θStar r₁ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hb1 : b ≤ 1 := by linarith
    have hz : a • θStar + b • (θStar + h) = θStar + b • h := by
      calc a • θStar + b • (θStar + h) = (a + b) • θStar + b • h := by module
        _ = θStar + b • h := by rw [hab, one_smul]
    rw [hz, Metric.mem_ball]
    exact (hseg_ball b ⟨hb, hb1⟩).trans_lt (hh_lt.trans_le (min_le_left r₁ r₂))
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ ℓ) (θStar + t • h) - fderiv ℝ (fderiv ℝ ℓ) θStar‖ ≤ 2 * ε := by
    intro t ht
    have hlt := (hseg_ball t ht).trans_lt (hh_lt.trans_le (min_le_right r₁ r₂))
    have hspec := hr₂_osc hlt
    rw [dist_eq_norm] at hspec
    exact hspec.le
  have hrem := ContDiff.norm_taylorRemainder2_le_of_contDiffOn
    Metric.isOpen_ball hContOn hseg hM
  have heq : ContDiff.taylorRemainder2 ℓ θStar h =
      ℓ θ - (ℓ θStar + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ℓ) θStar h h) := by
    rw [ContDiff.taylorRemainder2_def, show θStar + h = θ from add_sub_cancel θStar θ,
      fderiv_sub_eq_zero_of_fderiv_eq_zero h0, sub_zero, smul_eq_mul]
    ring
  rw [heq] at hrem
  calc ‖ℓ θ - (ℓ θStar + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ℓ) θStar h h)‖
      ≤ (1 / 2 : ℝ) * (2 * ε) * ‖h‖ ^ 2 := hrem
    _ = ε * ‖‖h‖ ^ 2‖ := by rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]; ring

/-- Symmetry of the second Fréchet derivative on `EuclideanSpace ℝ (Fin n)` at a $C^2$ point. -/
theorem fderiv_two_symm {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hℓ : ContDiffAt ℝ 2 ℓ θStar)
    (u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ ℓ) θStar u v = fderiv ℝ (fderiv ℝ ℓ) θStar v u :=
  hℓ.isSymmSndFDerivAt (by norm_num) u v

/-- Second-order necessary optimality condition on `EuclideanSpace ℝ (Fin n)`: if `ℓ` is $C^2$ at a
local minimum `θStar`, then `0 ≤ fderiv ℝ (fderiv ℝ ℓ) θStar v v` for every direction `v`. -/
theorem fderiv_two_self_nonneg_of_isLocalMin {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hℓ : ContDiffAt ℝ 2 ℓ θStar)
    (hmin : IsLocalMin ℓ θStar) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fderiv ℝ (fderiv ℝ ℓ) θStar v v := by
  have hle := ContDiff.fderiv_two_le_of_isLocalMin hℓ
    (contDiffAt_const (c := (0 : ℝ))) (by simpa only [sub_zero] using hmin) v
  have hzero : fderiv ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))) θStar = 0 := by
    have h1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 := by
      ext z w; simp
    rw [h1]; simp
  simpa only [hzero, zero_apply] using hle

/-- Euclidean inner-product bilinear form of `Optimization.hessianMatrix`:
`⟪u, (hessianMatrix ℓ θStar).toEuclideanLin v⟫_ℝ = fderiv ℝ (fderiv ℝ ℓ) θStar u v`. -/
@[simp, grind =]
theorem inner_toEuclideanLin_hessianMatrix (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (θStar u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (hessianMatrix ℓ θStar).toEuclideanLin v⟫_ℝ = fderiv ℝ (fderiv ℝ ℓ) θStar u v := by
  rw [inner_toEuclideanLin_eq_dot, fderiv_fderiv_eq_dotProduct_mulVec]

/-- At a $C^2$ local minimum `θStar` of `ℓ`, the canonical Laplace Hessian matrix
`Optimization.hessianMatrix ℓ θStar` is positive semidefinite. -/
theorem hessianMatrix_posSemidef_of_isLocalMin {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hℓ : ContDiffAt ℝ 2 ℓ θStar)
    (hmin : IsLocalMin ℓ θStar) :
    (hessianMatrix ℓ θStar).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (hessianMatrix ℓ θStar).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hessianMatrix_isSymm hℓ
  refine ⟨hHerm, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv : star x ⬝ᵥ (hessianMatrix ℓ θStar *ᵥ x) =
      fderiv ℝ (fderiv ℝ ℓ) θStar v v := by
    rw [star_trivial, ← fderiv_fderiv_eq_dotProduct_mulVec ℓ θStar v v]
  rw [hv]
  exact fderiv_two_self_nonneg_of_isLocalMin hℓ hmin v

/-- At a $C^2$ local minimum `θStar`, `Optimization.laplaceQuadLoss` with `hessianMatrix ℓ θStar`
approximates `ℓ` to second order:
`ℓ θ - laplaceQuadLoss (ℓ θStar) θStar (hessianMatrix ℓ θStar) θ = o(‖θ - θStar‖ ^ 2)`. -/
theorem laplaceQuadLoss_isLittleO_of_isLocalMin {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin n)} (hℓ : ContDiffAt ℝ 2 ℓ θStar)
    (hmin : IsLocalMin ℓ θStar) :
    (fun θ ↦ ℓ θ - laplaceQuadLoss (ℓ θStar) θStar (hessianMatrix ℓ θStar) θ) =o[𝓝 θStar]
      (fun θ ↦ ‖θ - θStar‖ ^ 2) := by
  simpa only [laplaceQuadLoss_def, inner_toEuclideanLin_hessianMatrix] using
    taylor_two_isLittleO_of_fderiv_eq_zero hℓ (fderiv_eq_zero_of_isLocalMin hmin)

/-- Pointwise Fréchet derivative of `Optimization.laplaceQuadLoss` for a symmetric matrix `H`. -/
theorem hasFDerivAt_laplaceQuadLoss (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (θ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (laplaceQuadLoss ℓ₀ θStar H)
      (innerSL ℝ (H.toEuclideanLin (θ - θStar))) θ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) θ).sub_const θStar
  have hLsub := L.hasFDerivAt.comp θ hsub
  have hquad := hsub.inner ℝ hLsub
  have hhalf := (hquad.const_mul (1 / 2 : ℝ)).const_add ℓ₀
  have hfun : (fun x ↦ ℓ₀ + (1 / 2 : ℝ) * ⟪id x - θStar, (L ∘ fun x ↦ id x - θStar) x⟫_ℝ) =
      laplaceQuadLoss ℓ₀ θStar H := by
    funext x
    simp [laplaceQuadLoss_def, L, Matrix.toEuclideanCLM_apply]
  rw [hfun] at hhalf
  refine hhalf.congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, Function.comp_apply,
    id_eq, L, Matrix.toEuclideanCLM_apply, smul_eq_mul]
  rw [inner_toEuclideanLin_symm hH (θ - θStar) w, real_inner_comm w (H.toEuclideanLin (θ - θStar))]
  ring

/-- Fréchet derivative formula for `Optimization.laplaceQuadLoss` when `H.IsSymm`. -/
theorem fderiv_laplaceQuadLoss (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (θ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (laplaceQuadLoss ℓ₀ θStar H) θ = innerSL ℝ (H.toEuclideanLin (θ - θStar)) :=
  (hasFDerivAt_laplaceQuadLoss ℓ₀ θStar hH θ).fderiv

/-- Exact stationarity of `Optimization.laplaceQuadLoss` at its expansion center `θStar` when
`H.IsSymm`. -/
@[simp]
theorem fderiv_laplaceQuadLoss_self (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    fderiv ℝ (laplaceQuadLoss ℓ₀ θStar H) θStar = 0 := by
  rw [fderiv_laplaceQuadLoss ℓ₀ θStar hH θStar, sub_self, map_zero, map_zero]

/-- Second Fréchet derivative of `Optimization.laplaceQuadLoss` when `H.IsSymm`. -/
theorem fderiv_two_laplaceQuadLoss (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (θ u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (laplaceQuadLoss ℓ₀ θStar H)) θ u v = ⟪u, H.toEuclideanLin v⟫_ℝ := by
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (innerSL ℝ).toContinuousLinearMap.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) H)
  have hB := B.hasFDerivAt.comp θ ((hasFDerivAt_id θ).sub_const θStar)
  have hfd_eq : fderiv ℝ (laplaceQuadLoss ℓ₀ θStar H) =
      B ∘ fun z ↦ id z - θStar := by
    ext z w
    simp [fderiv_laplaceQuadLoss ℓ₀ θStar hH z, B, Matrix.toEuclideanCLM_apply]
  rw [hfd_eq, hB.fderiv]
  simp only [B, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_apply,
    Matrix.toEuclideanCLM_apply]
  exact (inner_toEuclideanLin_symm hH u v).symm

/-- For a symmetric matrix `H`, the Hessian matrix of `Optimization.laplaceQuadLoss ℓ₀ θStar H` at
every point `θ` recovers `H` identically. -/
theorem hessianMatrix_laplaceQuadLoss (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (θ : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (laplaceQuadLoss ℓ₀ θStar H) θ = H := by
  ext j k
  rw [hessianMatrix_apply, fderiv_two_laplaceQuadLoss ℓ₀ θStar hH,
    inner_toEuclideanLin_eq_dot]
  simp [EuclideanSpace.single]

/-- At the expansion center `θStar`, `hessianMatrix (laplaceQuadLoss ℓ₀ θStar H) θStar = H`
whenever `H.IsSymm`. -/
@[simp]
theorem hessianMatrix_laplaceQuadLoss_self (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    hessianMatrix (laplaceQuadLoss ℓ₀ θStar H) θStar = H :=
  hessianMatrix_laplaceQuadLoss ℓ₀ θStar hH θStar

/-- Exactness of the second-order Taylor expansion on `Optimization.laplaceQuadLoss` when
`H.IsSymm`: the second-order Taylor remainder vanishes identically at every parameter `θ`. -/
theorem laplaceQuadLoss_sub_secondOrderTaylor_eq_zero (ℓ₀ : ℝ)
    (θStar : EuclideanSpace ℝ (Fin n)) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (θ : EuclideanSpace ℝ (Fin n)) :
    laplaceQuadLoss ℓ₀ θStar H θ -
      (laplaceQuadLoss ℓ₀ θStar H θStar +
        fderiv ℝ (laplaceQuadLoss ℓ₀ θStar H) θStar (θ - θStar) +
        (1 / 2 : ℝ) *
          fderiv ℝ (fderiv ℝ (laplaceQuadLoss ℓ₀ θStar H)) θStar (θ - θStar) (θ - θStar)) = 0 := by
  rw [laplaceQuadLoss_self, fderiv_laplaceQuadLoss_self ℓ₀ θStar hH,
    zero_apply, add_zero, fderiv_two_laplaceQuadLoss ℓ₀ θStar hH,
    laplaceQuadLoss_def, sub_self]

/-- When `H` is positive semidefinite, `θStar` is a global (hence local) minimum of
`Optimization.laplaceQuadLoss ℓ₀ θStar H`. -/
theorem isLocalMin_laplaceQuadLoss_of_posSemidef (ℓ₀ : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef) :
    IsLocalMin (laplaceQuadLoss ℓ₀ θStar H) θStar := by
  refine Filter.Eventually.of_forall fun θ ↦ ?_
  rw [laplaceQuadLoss_self, laplaceQuadLoss_def, inner_toEuclideanLin_eq_dot]
  have hnn : 0 ≤ (θ - θStar).ofLp ⬝ᵥ (H *ᵥ (θ - θStar).ofLp) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (θ - θStar).ofLp
  linarith

end LaplaceLossExpansion

/-! ### 3. Gaussian belief distribution `𝒩(θStar, H⁻¹)` and negative log-posterior -/

section GaussianPosterior

variable {n : ℕ}

/-- The negative log-posterior `-log p(θ)` under the Laplace Gaussian weight belief
`θ ∼ 𝒩(θStar, H⁻¹)` with density `TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹`. -/
noncomputable def gaussianNegLogPosterior (θStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.log (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θ)

/-- Definitional unfolding of `Optimization.gaussianNegLogPosterior`. -/
theorem gaussianNegLogPosterior_def (θStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    gaussianNegLogPosterior θStar H θ =
      -Real.log (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θ) := by
  rw [gaussianNegLogPosterior]

/-- If the precision (Hessian) matrix `H` is positive definite, then the Laplace covariance `H⁻¹`
is positive definite. -/
theorem posDef_inv_of_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    H⁻¹.PosDef :=
  hH.inv

/-- If `H` is positive definite, the precision of the covariance `H⁻¹` recovers `(H⁻¹)⁻¹ = H`. -/
theorem inv_inv_of_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    H⁻¹⁻¹ = H :=
  Matrix.nonsing_inv_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne')

/-- For positive-definite `H`, the Laplace Gaussian density
`TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θ` is strictly positive everywhere. -/
theorem multivariateGaussianPDFReal_inv_pos {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (θStar θ : EuclideanSpace ℝ (Fin n)) :
    0 < TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θ :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hH.inv.det_pos θStar θ

/-- Measure-theoretic bridge: when `H` is positive definite, the Gaussian parameter belief measure
`ProbabilityTheory.multivariateGaussian θStar H⁻¹` is Lebesgue measure weighted by
`TauCeti.Probability.multivariateGaussianPDF θStar H⁻¹`. -/
theorem multivariateGaussian_inv_eq_withDensity {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussian θStar H⁻¹ =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF θStar H⁻¹) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity hH.inv θStar

/-- Multiplicative factorization of the Laplace Gaussian density relative to its mode value at
`θStar` when `H` is positive definite:
`p(θ) = p(θStar) * exp(-(1 / 2) * ⟪θ - θStar, H (θ - θStar)⟫_ℝ)`. -/
theorem multivariateGaussianPDFReal_inv_eq_mul_exp {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (θStar θ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θ =
      TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar *
        Real.exp (-(1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ) := by
  have hpdf := congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def θStar H⁻¹)
  rw [hpdf θ, hpdf θStar, inv_inv_of_posDef hH]
  simp only [sub_self, map_zero, inner_zero_left, neg_zero, zero_div, Real.exp_zero, mul_one]
  congr 2
  ring

/-- **Exact quadratic negative log-posterior identity**: for `H.PosDef`,
`gaussianNegLogPosterior θStar H θ` equals
`gaussianNegLogPosterior θStar H θStar + (1 / 2) * ⟪θ - θStar, H (θ - θStar)⟫_ℝ`. -/
theorem gaussianNegLogPosterior_eq_add_quad {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (θStar θ : EuclideanSpace ℝ (Fin n)) :
    gaussianNegLogPosterior θStar H θ =
      gaussianNegLogPosterior θStar H θStar +
        (1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ := by
  have hp₀ : 0 < TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar :=
    multivariateGaussianPDFReal_inv_pos hH θStar θStar
  rw [gaussianNegLogPosterior_def, gaussianNegLogPosterior_def,
    multivariateGaussianPDFReal_inv_eq_mul_exp hH θStar θ,
    Real.log_mul hp₀.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Identification of `Optimization.gaussianNegLogPosterior` with `Optimization.laplaceQuadLoss`
centered at `θStar` when `H.PosDef`. -/
theorem gaussianNegLogPosterior_eq_laplaceQuadLoss {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (θStar θ : EuclideanSpace ℝ (Fin n)) :
    gaussianNegLogPosterior θStar H θ =
      laplaceQuadLoss (gaussianNegLogPosterior θStar H θStar) θStar H θ := by
  rw [gaussianNegLogPosterior_eq_add_quad hH, laplaceQuadLoss_def]

/-- Closed-form normalization value of `Optimization.gaussianNegLogPosterior` at the mode `θStar`:
`(n / 2) * log (2π) - (1 / 2) * log (det H)` for `H.PosDef`. -/
theorem gaussianNegLogPosterior_self {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (θStar : EuclideanSpace ℝ (Fin n)) :
    gaussianNegLogPosterior θStar H θStar =
      (n : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log H.det := by
  have hpdf0 := congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def θStar H⁻¹) θStar
  simp only [Fintype.card_fin, sub_self, map_zero, inner_zero_left, neg_zero, zero_div,
    Real.exp_zero, mul_one] at hpdf0
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet_inv : H⁻¹.det = H.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hdet_inv_pos : 0 < H⁻¹.det := hH.inv.det_pos
  have hp1 : (2 * Real.pi) ^ (-(n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
  have hp2 : H⁻¹.det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdet_inv_pos _).ne'
  rw [gaussianNegLogPosterior_def, hpdf0, Real.log_mul hp1 hp2,
    Real.log_rpow h2pi, Real.log_rpow hdet_inv_pos, hdet_inv, Real.log_inv]
  ring

/-- Global mode upper bound: for `H.PosDef`, the Gaussian belief density attains its global maximum
at `θStar`. -/
theorem multivariateGaussianPDFReal_inv_le_self {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (θStar θ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θ ≤
      TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar := by
  rw [multivariateGaussianPDFReal_inv_eq_mul_exp hH θStar θ]
  have hp₀ : 0 ≤ TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar :=
    (multivariateGaussianPDFReal_inv_pos hH θStar θStar).le
  have hquad_nn : 0 ≤ ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (θ - θStar).ofLp
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  exact mul_le_of_le_one_right hp₀ hexp_le

/-- Uniqueness of the MAP mode: for `H.PosDef`, the Gaussian belief density equals its mode value
at `θStar` if and only if `θ = θStar`. -/
theorem multivariateGaussianPDFReal_inv_eq_self_iff {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (θStar θ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θ =
      TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar ↔ θ = θStar := by
  refine ⟨fun heq ↦ ?_, fun hθ ↦ hθ ▸ rfl⟩
  have hp₀ : 0 < TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar :=
    multivariateGaussianPDFReal_inv_pos hH θStar θStar
  rw [multivariateGaussianPDFReal_inv_eq_mul_exp hH θStar θ] at heq
  have hexp1 : Real.exp (-(1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ) = 1 :=
    mul_left_cancel₀ hp₀.ne' (heq.trans (mul_one _).symm)
  have hquad0 : ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ = 0 := by
    rw [Real.exp_eq_one_iff] at hexp1
    linarith
  by_contra hne
  have hpos : 0 < ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot]
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos fun hzero ↦
      hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 hzero))
  linarith

/-- **Risk-contour ellipsoid characterization**: for `H.PosDef` and `0 < c`, membership in the
superlevel probability-density envelope at threshold `c` is equivalent to the quadratic ellipsoid
bound `(1 / 2) * ⟪θ - θStar, H (θ - θStar)⟫_ℝ ≤ log (p(θStar) / c)`. -/
theorem mem_densityEnvelope_multivariateGaussianPDFReal_inv_iff {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (θStar : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (θ : EuclideanSpace ℝ (Fin n)) :
    θ ∈ densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c ↔
      (1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ ≤
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar / c) := by
  set p₀ := TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar
  have hp₀ : 0 < p₀ := multivariateGaussianPDFReal_inv_pos hH θStar θStar
  set q := (1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ
  rw [mem_densityEnvelope_iff, multivariateGaussianPDFReal_inv_eq_mul_exp hH θStar θ,
    show -(1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ = -q by ring,
    Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos q), mul_comm,
    ← le_div_iff₀ hc, ← Real.le_log_iff_exp_le (div_pos hp₀ hc)]

/-- For `H.PosDef`, the Gaussian superlevel risk-contour envelope at threshold `c` is nonempty if
and only if `c ≤ p(θStar)`. -/
theorem nonempty_densityEnvelope_multivariateGaussianPDFReal_inv_iff
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (θStar : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    (densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c).Nonempty ↔
      c ≤ TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar :=
  ⟨fun ⟨θ, hθ⟩ ↦ hθ.trans (multivariateGaussianPDFReal_inv_le_self hH θStar θ),
    fun hc ↦ ⟨θStar, hc⟩⟩

/-- **Quadratic-bound risk-contour certificate**: for `H.PosDef` and any bound `B : ℝ`, if
`(1 / 2) * ⟪θ - θStar, H (θ - θStar)⟫_ℝ ≤ B`, then `θ` lies in the superlevel density envelope at
threshold `p(θStar) * exp(-B)`. -/
theorem mem_densityEnvelope_multivariateGaussianPDFReal_inv_of_quad_le
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (θStar : EuclideanSpace ℝ (Fin n))
    {B : ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hB : (1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ ≤ B) :
    θ ∈ densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹)
      (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar * Real.exp (-B)) := by
  rw [mem_densityEnvelope_iff, multivariateGaussianPDFReal_inv_eq_mul_exp hH θStar θ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (multivariateGaussianPDFReal_inv_pos hH θStar θStar).le

private lemma densityEnvelope_eq_weightedClosedBall_of_mem_Ioc
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (θStar : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 < c)
    (hc_le : c ≤ TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar) :
    densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c =
      Matrix.weightedClosedBall H θStar
        (Real.sqrt (2 *
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar / c))) := by
  set R := Real.log (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar / c)
  have hR_nn : 0 ≤ R := Real.log_nonneg ((one_le_div hc).mpr hc_le)
  ext θ
  rw [mem_densityEnvelope_multivariateGaussianPDFReal_inv_iff hH θStar hc θ,
    Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_comm, Matrix.weightedDist_def]
  have hquad_eq : ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ =
      Matrix.weightedNorm H (θ - θStar) ^ 2 :=
    (Matrix.weightedNorm_sq_of_posSemidef hH.posSemidef (θ - θStar)).symm
  rw [hquad_eq]
  constructor
  · intro hle
    rw [← Real.sqrt_sq (Matrix.weightedNorm_nonneg H (θ - θStar))]
    exact Real.sqrt_le_sqrt (by linarith)
  · intro hle
    have hsq : Matrix.weightedNorm H (θ - θStar) ^ 2 ≤ 2 * R := by
      have hmul := mul_self_le_mul_self (Matrix.weightedNorm_nonneg H (θ - θStar)) hle
      simpa only [sq, Real.mul_self_sqrt (by positivity : 0 ≤ 2 * R)] using hmul
    linarith

/-- Convexity of the Gaussian superlevel risk-contour envelope at every threshold `c : ℝ` when
`H.PosDef`. -/
theorem convex_densityEnvelope_multivariateGaussianPDFReal_inv
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (θStar : EuclideanSpace ℝ (Fin n))
    (c : ℝ) :
    Convex ℝ (densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c) := by
  rcases le_or_gt c 0 with hc0 | hc0
  · have huniv :
        densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c =
          Set.univ :=
      Set.eq_univ_iff_forall.mpr fun θ ↦
        hc0.trans (multivariateGaussianPDFReal_inv_pos hH θStar θ).le
    rw [huniv]
    exact convex_univ
  · rcases le_or_gt c (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar) with
      hcle | hcgt
    · rw [densityEnvelope_eq_weightedClosedBall_of_mem_Ioc hH θStar hc0 hcle]
      exact Matrix.convex_weightedClosedBall_of_posSemidef hH.posSemidef θStar _
    · have hempty :
          densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦
          (hcgt.trans_le (hθ.trans (multivariateGaussianPDFReal_inv_le_self hH θStar θ))).false
      rw [hempty]
      exact convex_empty

/-- Compactness of the Gaussian superlevel risk-contour envelope at every positive threshold
`0 < c` when `H.PosDef`. -/
theorem isCompact_densityEnvelope_multivariateGaussianPDFReal_inv
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) (θStar : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 < c) :
    IsCompact (densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c) := by
  rcases le_or_gt c (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar) with
    hcle | hcgt
  · rw [densityEnvelope_eq_weightedClosedBall_of_mem_Ioc hH θStar hc hcle]
    exact Matrix.isCompact_weightedClosedBall_of_posDef hH θStar _
  · have hempty :
        densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦
        (hcgt.trans_le (hθ.trans (multivariateGaussianPDFReal_inv_le_self hH θStar θ))).false
    rw [hempty]
    exact isCompact_empty

end GaussianPosterior

/-! ### 4. Concrete `Fin 2` non-vacuity and anisotropic risk-contour witness -/

section FinTwoWitness

/-- Concrete non-vacuity and anisotropic separation witness on `EuclideanSpace ℝ (Fin 2)` with
nonzero MAP mode `θStar` and non-scalar positive-definite Hessian `H = Matrix.diagonal ![4, 1]`:
two unit-norm perturbations `θ₁, θ₂` (`‖θ₁ - θStar‖ = ‖θ₂ - θStar‖ = 1`) along the low-curvature
and high-curvature eigendirections are separated by the Gaussian risk contour at a strictly
positive threshold `c`, while `gaussianNegLogPosterior θStar H` attains a local minimum at `θStar`
with vanishing derivative and Hessian equal to `H`. -/
theorem exists_laplaceRealism_witness_fin_two :
    ∃ (θStar θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)) (H : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ),
      θStar ≠ 0 ∧
      H = Matrix.diagonal ![4, 1] ∧
      H.PosDef ∧
      H 0 0 ≠ H 1 1 ∧
      IsLocalMin (gaussianNegLogPosterior θStar H) θStar ∧
      fderiv ℝ (gaussianNegLogPosterior θStar H) θStar = 0 ∧
      hessianMatrix (gaussianNegLogPosterior θStar H) θStar = H ∧
      0 < c ∧
      Convex ℝ (densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c) ∧
      IsCompact (densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c) ∧
      ‖θ₁ - θStar‖ = ‖θ₂ - θStar‖ ∧
      θ₁ ∈ strictDensityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c ∧
      θ₂ ∉ densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c := by
  let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let θ₁ : EuclideanSpace ℝ (Fin 2) := θStar + e₁
  let θ₂ : EuclideanSpace ℝ (Fin 2) := θStar + e₀
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let p₀ : ℝ := TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar
  have hp₀ : 0 < p₀ := multivariateGaussianPDFReal_inv_pos hH θStar θStar
  let c : ℝ := p₀ * Real.exp (-1)
  have hc : 0 < c := mul_pos hp₀ (Real.exp_pos (-1))
  have hθStar_ne : θStar ≠ 0 := by
    intro hzero
    have h0 : θStar.ofLp 0 = 0 := congr_fun (congr_arg WithLp.ofLp hzero) 0
    norm_num [θStar] at h0
  have hH_aniso : H 0 0 ≠ H 1 1 := by simp [H]
  have hℓ_eq : gaussianNegLogPosterior θStar H =
      laplaceQuadLoss (gaussianNegLogPosterior θStar H θStar) θStar H :=
    funext fun θ ↦ gaussianNegLogPosterior_eq_laplaceQuadLoss hH θStar θ
  have hmin : IsLocalMin (gaussianNegLogPosterior θStar H) θStar := by
    rw [hℓ_eq]
    exact isLocalMin_laplaceQuadLoss_of_posSemidef _ θStar hH.posSemidef
  have hfderiv : fderiv ℝ (gaussianNegLogPosterior θStar H) θStar = 0 :=
    fderiv_eq_zero_of_isLocalMin hmin
  have hhess : hessianMatrix (gaussianNegLogPosterior θStar H) θStar = H := by
    rw [hℓ_eq]
    have hHsymm : H.IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hH.isHermitian.eq
    exact hessianMatrix_laplaceQuadLoss_self _ θStar hHsymm
  have hnorm_eq : ‖θ₁ - θStar‖ = ‖θ₂ - θStar‖ := by
    simp [θ₁, θ₂, e₀, e₁]
  have hquad₁ : ⟪θ₁ - θStar, H.toEuclideanLin (θ₁ - θStar)⟫_ℝ = 1 := by
    rw [show θ₁ - θStar = e₁ from add_sub_cancel_left θStar e₁, inner_toEuclideanLin_eq_dot]
    simp [e₁, H, EuclideanSpace.single, dotProduct]
  have hquad₂ : ⟪θ₂ - θStar, H.toEuclideanLin (θ₂ - θStar)⟫_ℝ = 4 := by
    rw [show θ₂ - θStar = e₀ from add_sub_cancel_left θStar e₀, inner_toEuclideanLin_eq_dot]
    simp [e₀, H, EuclideanSpace.single, dotProduct]
  have hmem₁ :
      θ₁ ∈ strictDensityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c := by
    rw [mem_strictDensityEnvelope_iff, multivariateGaussianPDFReal_inv_eq_mul_exp hH θStar θ₁,
      hquad₁]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) hp₀
  have hnotmem₂ :
      θ₂ ∉ densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹) c := by
    rw [mem_densityEnvelope_iff, multivariateGaussianPDFReal_inv_eq_mul_exp hH θStar θ₂, hquad₂]
    intro hle
    have hexp_le : Real.exp (-1) ≤ Real.exp (-(1 / 2 : ℝ) * 4) :=
      le_of_mul_le_mul_left hle hp₀
    have hlin := Real.exp_le_exp.mp hexp_le
    norm_num at hlin
  exact ⟨θStar, θ₁, θ₂, H, c, hθStar_ne, rfl, hH, hH_aniso, hmin, hfderiv, hhess, hc,
    convex_densityEnvelope_multivariateGaussianPDFReal_inv hH θStar c,
    isCompact_densityEnvelope_multivariateGaussianPDFReal_inv hH θStar hc,
    hnorm_eq, hmem₁, hnotmem₂⟩

end FinTwoWitness

end Papers.arxiv_2409_10669
