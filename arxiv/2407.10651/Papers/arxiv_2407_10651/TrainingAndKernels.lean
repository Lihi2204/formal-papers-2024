module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca Audone, Francesco Della Santa,
   Emma Perracchione, Sandra Pieraccini, "A Recipe for Learning Variably Scaled Kernels via
   Discontinuous Neural Networks", arXiv:2407.10651v2, https://arxiv.org/abs/2407.10651v2, DOI:
   https://doi.org/10.1016/j.cam.2025.116653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2407_10651.DiscontinuousLayers
public import Papers.arxiv_2407_10651.VariablyScaledKernels

import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic

/-!
# $\delta$NN-VSK Training Loss, Benchmark Kernels, and Discrete Grid Metrics

This module formalizes the parametric training framework, radial kernel regularity and strict
positive definiteness, rescaled-target VSK identity, synthetic benchmark functions, and discrete
evaluation metrics from Subsections 3.2 and 4.1 of G. Audone, F. Della Santa, E. Perracchione, and
S. Pieraccini, *A Recipe for Learning Variably Scaled Kernels via Discontinuous Neural Networks*
(`arXiv:2407.10651v2`):

1. **Paired $\delta$NN-VSK model, training loss, global minima, and post-training coefficient
   update (`VariablyScaledKernel`)**:
   the paired model `vskPairedModel`, parametric VSK approximants `vskParamApprox` and
   `vskScalarParamApprox`, empirical interpolation training losses `vskTrainingLoss` and
   `vskScalarTrainingLoss`, the nodal double-sum expansion `vskTrainingLoss_eq_sum_sq`,
   nonnegativity, exact-interpolation zero-loss characterizations, existence and equivalence of
   global minimizers on `Set.univ` (`isMinOn_vskTrainingLoss_univ_iff` and
   `isMinOn_vskTrainingLoss_univ_iff_coeffs`), the post-training linear-system update
   `vskPostTrainingUpdate_optimal`, and its instantiation on the Appendix A residual $\delta$NN
   `DiscontinuousNeuralNetwork.appendixAScalingParam`.
2. **Gaussian and Matérn-$C^2$ radial kernels and rescaled-target identity
   (`VariablyScaledKernel`)**:
   radial profiles `gaussianRbfProfile` and `maternC2RbfProfile`, global $C^\infty$ smoothness
   of the Gaussian kernel `contDiff_radialKernel_gaussianRbfProfile`, continuity of the Matérn-$C^2$
   kernel `continuous_radialKernel_maternC2RbfProfile` via its exact bridge to
   `Real.maternCorrelation (3 / 2)`, unconditional strict positive definiteness of both kernels and
   their restrictions on every finite-dimensional real inner product space `E` and on `augDomain`,
   and the rescaled-target VSK formulas `vskScalarKernel_radialKernelOn_mul` and
   `vskScalarKernel_radialKernelOn_mul_sq`.
3. **Synthetic benchmark functions and discrete MAE / MSE metrics (`VariablyScaledKernel`)**:
   the unit square `unitSquare2D`, the three 2D benchmark functions `syntheticTestF1` (formalizing
   the exact displayed sum of exponential terms in Section 4.1 of `arXiv:2407.10651v2`),
   `syntheticTestF2`, and `syntheticTestF3`, global $C^\infty$ smoothness of `syntheticTestF1`,
   non-continuity of `syntheticTestF2` and `syntheticTestF3` on `unitSquare2D`, discrete evaluation
   metrics `gridMAE` and `gridMSE` bridged to `NeuralNetwork.meanAbsError` and
   `NumericalAnalysis.rootMeanSquareError`, exact-zero characterizations, and the Cauchy--Schwarz
   comparison `gridMAE_sq_le_gridMSE`.

## Main declarations

* `VariablyScaledKernel.vskPairedModel`, `VariablyScaledKernel.vskParamApprox`,
  `VariablyScaledKernel.vskScalarParamApprox`, `VariablyScaledKernel.vskTrainingLoss`,
  `VariablyScaledKernel.vskScalarTrainingLoss`, `VariablyScaledKernel.vskTrainingLoss_eq_sum_sq`,
  `VariablyScaledKernel.vskTrainingLoss_eq_zero_iff`,
  `VariablyScaledKernel.vskTrainingLoss_eq_zero_iff_interpolates`,
  `VariablyScaledKernel.exists_vskTrainingLoss_eq_zero`,
  `VariablyScaledKernel.isMinOn_vskTrainingLoss_univ_iff`,
  `VariablyScaledKernel.isMinOn_vskTrainingLoss_univ_iff_coeffs`,
  `VariablyScaledKernel.vskPostTrainingUpdate_optimal`,
  `VariablyScaledKernel.vskScalarPostTrainingUpdate_optimal`,
  `VariablyScaledKernel.appendixA_postTrainingUpdate_optimal`.
* `VariablyScaledKernel.gaussianRbfProfile`, `VariablyScaledKernel.maternC2RbfProfile`,
  `VariablyScaledKernel.contDiff_radialKernel_gaussianRbfProfile`,
  `VariablyScaledKernel.isStrictlyPosDef_radialKernel_gaussianRbfProfile`,
  `VariablyScaledKernel.isStrictlyPosDef_radialKernelOn_gaussianRbfProfile`,
  `VariablyScaledKernel.radialKernel_maternC2RbfProfile_eq_maternCorrelation`,
  `VariablyScaledKernel.continuous_radialKernel_maternC2RbfProfile`,
  `VariablyScaledKernel.isStrictlyPosDef_radialKernel_maternC2RbfProfile`,
  `VariablyScaledKernel.isStrictlyPosDef_radialKernelOn_maternC2RbfProfile`,
  `VariablyScaledKernel.vskScalarKernel_radialKernelOn_mul`,
  `VariablyScaledKernel.vskScalarKernel_radialKernelOn_mul_sq`.
* `VariablyScaledKernel.unitSquare2D`, `VariablyScaledKernel.syntheticTestF1`,
  `VariablyScaledKernel.syntheticTestF2`, `VariablyScaledKernel.syntheticTestF3`,
  `VariablyScaledKernel.contDiff_syntheticTestF1`,
  `VariablyScaledKernel.not_continuousOn_syntheticTestF2_unitSquare`,
  `VariablyScaledKernel.not_continuousOn_syntheticTestF3_unitSquare`,
  `VariablyScaledKernel.gridMAE`, `VariablyScaledKernel.gridMSE`,
  `VariablyScaledKernel.gridMAE_eq_meanAbsError`,
  `VariablyScaledKernel.gridMSE_eq_rootMeanSquareError_sq`,
  `VariablyScaledKernel.gridMAE_eq_zero_iff`, `VariablyScaledKernel.gridMSE_eq_zero_iff`,
  `VariablyScaledKernel.gridMAE_sq_le_gridMSE`.

## Source correspondence

Corresponds to `arXiv:2407.10651v2` (declarations live in
`Papers.arxiv_2407_10651.VariablyScaledKernel`):
- Section 3.2 (Eq. (10), Remark 3.2):
  `vskPairedModel`, `vskParamApprox`, `vskScalarParamApprox`, `vskTrainingLoss`,
  `vskScalarTrainingLoss`, `vskTrainingLoss_eq_sum_sq`, `vskScalarTrainingLoss_eq_sum_sq`,
  `vskTrainingLoss_eq_zero_iff`, `vskTrainingLoss_eq_zero_iff_interpolates`,
  `exists_vskTrainingLoss_eq_zero`, `isMinOn_vskTrainingLoss_univ_iff`,
  `isMinOn_vskTrainingLoss_univ_iff_coeffs`, `vskPostTrainingUpdate_optimal`,
  `vskScalarPostTrainingUpdate_optimal`, `appendixA_postTrainingUpdate_optimal`.
- Section 4.1:
  `unitSquare2D`, `syntheticTestF1`, `syntheticTestF2`, `syntheticTestF3`,
  `contDiff_syntheticTestF1`, `not_continuousOn_syntheticTestF2_unitSquare`,
  `not_continuousOn_syntheticTestF3_unitSquare`, `gridMAE`, `gridMSE`,
  `gridMAE_eq_meanAbsError`, `gridMSE_eq_rootMeanSquareError_sq`, `gridMAE_eq_zero_iff`,
  `gridMSE_eq_zero_iff`, `gridMAE_sq_le_gridMSE`, `gaussianRbfProfile`, `maternC2RbfProfile`,
  `contDiff_radialKernel_gaussianRbfProfile`, `isStrictlyPosDef_radialKernel_gaussianRbfProfile`,
  `isStrictlyPosDef_radialKernelOn_gaussianRbfProfile`,
  `radialKernel_maternC2RbfProfile_eq_maternCorrelation`,
  `continuous_radialKernel_maternC2RbfProfile`,
  `isStrictlyPosDef_radialKernel_maternC2RbfProfile`,
  `isStrictlyPosDef_radialKernelOn_maternC2RbfProfile`,
  `vskScalarKernel_radialKernelOn_mul`, `vskScalarKernel_radialKernelOn_mul_sq`.
-/

@[expose] public section

open Matrix Set Function Filter
open scoped ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2407_10651.VariablyScaledKernel

/-! ### 1. Paired $\delta$NN-VSK Model, Training Loss, Global Minima, and Remark 3.2 -/

section PairedModelAndLoss

/-- Paired $\delta$NN-VSK model $\mathcal{M}_{\theta, \eta}(x) = (\bar{f}_\theta(x), c_\eta)$
combining a parametric scaling function $\bar{f}_\theta : \Omega \to \Sigma$ and a parametric
interpolation coefficient map $c_\eta \in \mathbb{R}^n$. -/
def vskPairedModel {Θ Η Ω S : Type*} {n : ℕ}
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (θ : Θ) (η : Η) (x : Ω) : S × (Fin n → ℝ) :=
  (fBarParam θ x, cParam η)

/-- Definitional unfolding of `vskPairedModel`. -/
theorem vskPairedModel_def {Θ Η Ω S : Type*} {n : ℕ}
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (θ : Θ) (η : Η) (x : Ω) :
    vskPairedModel fBarParam cParam θ η x = (fBarParam θ x, cParam η) := rfl

@[simp, grind =]
theorem vskPairedModel_apply {Θ Η Ω S : Type*} {n : ℕ}
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (θ : Θ) (η : Η) (x : Ω) :
    vskPairedModel fBarParam cParam θ η x = (fBarParam θ x, cParam η) := rfl

section ParamApprox

variable {d m n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin m))}

/-- Parametric VSK expansion $\sum_{k=0}^{n-1} c_k \kappa_{\bar{f}}(z, x_k)$ with arbitrary
coefficient vector $c \in \mathbb{R}^n$. -/
def vskParamApprox (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    (x : Fin n → Ω) (c : Fin n → ℝ) (z : Ω) : ℝ :=
  ∑ k : Fin n, c k * vskKernel κ fBar z (x k)

/-- Definitional unfolding of `vskParamApprox`. -/
theorem vskParamApprox_def (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    (x : Fin n → Ω) (c : Fin n → ℝ) (z : Ω) :
    vskParamApprox κ fBar x c z = ∑ k : Fin n, c k * vskKernel κ fBar z (x k) := rfl

@[simp, grind =]
theorem vskParamApprox_apply (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    (x : Fin n → Ω) (c : Fin n → ℝ) (z : Ω) :
    vskParamApprox κ fBar x c z = ∑ k : Fin n, c k * vskKernel κ fBar z (x k) := rfl

/-- Evaluating `vskParamApprox` at the exact VSK coefficient vector `vskCoeffs κ fBar x f`
recovers the VSK interpolant `vskInterpolant κ fBar x f`. -/
@[simp]
theorem vskParamApprox_vskCoeffs (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    (x : Fin n → Ω) (f : Ω → ℝ) :
    vskParamApprox κ fBar x (vskCoeffs κ fBar x f) = vskInterpolant κ fBar x f := by
  ext z
  rw [vskParamApprox_def, vskInterpolant_apply]
  simp only [vskKernel_apply]

/-- Evaluation of `vskParamApprox` at a collocation node $x_i$ equals the $i$-th entry of
$\mathsf{K}_{\bar{f}} c$. -/
theorem vskParamApprox_apply_node (κ : augDomain Ω S → augDomain Ω S → ℝ) (fBar : Ω → S)
    (x : Fin n → Ω) (c : Fin n → ℝ) (i : Fin n) :
    vskParamApprox κ fBar x c (x i) = (vskCollocMatrix κ fBar x *ᵥ c) i := by
  rw [vskParamApprox_def]
  change (∑ k : Fin n, c k * vskKernel κ fBar (x i) (x k)) =
    ∑ k : Fin n, vskCollocMatrix κ fBar x i k * c k
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vskKernel_apply, vskCollocMatrix_apply, mul_comm]

/-- Scalar ($m = 1$, $\Sigma = \mathbb{R}$) parametric VSK expansion
$\sum_{k=0}^{n-1} c_k \kappa_{\bar{f}}(z, x_k)$ for $\bar{f} : \Omega \to \mathbb{R}$. -/
noncomputable def vskScalarParamApprox
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) (x : Fin n → Ω) (c : Fin n → ℝ) (z : Ω) : ℝ :=
  ∑ k : Fin n, c k * vskScalarKernel κ fBar z (x k)

/-- Definitional unfolding of `vskScalarParamApprox`. -/
theorem vskScalarParamApprox_def
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) (x : Fin n → Ω) (c : Fin n → ℝ) (z : Ω) :
    vskScalarParamApprox κ fBar x c z = ∑ k : Fin n, c k * vskScalarKernel κ fBar z (x k) := rfl

@[simp, grind =]
theorem vskScalarParamApprox_apply
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) (x : Fin n → Ω) (c : Fin n → ℝ) (z : Ω) :
    vskScalarParamApprox κ fBar x c z = ∑ k : Fin n, c k * vskScalarKernel κ fBar z (x k) := rfl

/-- Bridge equating `vskScalarParamApprox` with `vskParamApprox` along `scalarToEuclid1`. -/
theorem vskScalarParamApprox_eq_vskParamApprox
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) (x : Fin n → Ω) (c : Fin n → ℝ) :
    vskScalarParamApprox κ fBar x c =
      vskParamApprox κ (fun w ↦ ⟨scalarToEuclid1 (fBar w), trivial⟩) x c := rfl

/-- Evaluating `vskScalarParamApprox` at `vskScalarCoeffs κ fBar x f` recovers
`vskScalarInterpolant κ fBar x f`. -/
@[simp]
theorem vskScalarParamApprox_vskScalarCoeffs
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) (x : Fin n → Ω) (f : Ω → ℝ) :
    vskScalarParamApprox κ fBar x (vskScalarCoeffs κ fBar x f) =
      vskScalarInterpolant κ fBar x f := by
  ext z
  rw [vskScalarParamApprox_def, vskScalarInterpolant_apply]
  simp only [vskScalarKernel_apply]

/-- Evaluation of `vskScalarParamApprox` at a collocation node $x_i$ equals the $i$-th entry of
the scalar VSK collocation product $\mathsf{K}_{\bar{f}} c$. -/
theorem vskScalarParamApprox_apply_node
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBar : Ω → ℝ) (x : Fin n → Ω) (c : Fin n → ℝ) (i : Fin n) :
    vskScalarParamApprox κ fBar x c (x i) = (vskScalarCollocMatrix κ fBar x *ᵥ c) i := by
  rw [vskScalarParamApprox_eq_vskParamApprox, vskParamApprox_apply_node,
    vskScalarCollocMatrix_eq_vskCollocMatrix]

end ParamApprox

section TrainingLoss

variable {Θ Η : Type*} {d m n : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin m))}

/-- Empirical $\delta$NN-VSK interpolation training loss
$\ell_{X_n}(\theta, \eta) = \frac{1}{n} \|\boldsymbol{f} - \mathsf{K}_{\bar{f}_\theta}
c_\eta\|_2^2$ on nodes $x : \mathrm{Fin}\,n \to \Omega$. -/
noncomputable def vskTrainingLoss (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) : ℝ :=
  (1 / (n : ℝ)) *
    ‖WithLp.toLp 2
      (fun i : Fin n ↦ f (x i) - (vskCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i)‖ ^ 2

/-- Definitional unfolding of `vskTrainingLoss`. -/
theorem vskTrainingLoss_def (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskTrainingLoss κ fBarParam cParam x f θ η =
      (1 / (n : ℝ)) *
        ‖WithLp.toLp 2
          (fun i : Fin n ↦ f (x i) - (vskCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i)‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem vskTrainingLoss_apply (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskTrainingLoss κ fBarParam cParam x f θ η =
      (1 / (n : ℝ)) *
        ‖WithLp.toLp 2
          (fun i : Fin n ↦ f (x i) - (vskCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i)‖ ^ 2 :=
  rfl

/-- Nonnegativity of `vskTrainingLoss`. -/
theorem vskTrainingLoss_nonneg (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    0 ≤ vskTrainingLoss κ fBarParam cParam x f θ η := by
  rw [vskTrainingLoss_def]
  positivity

/-- Totalized zero-node degeneration: when `n = 0`, `vskTrainingLoss` vanishes identically. -/
theorem vskTrainingLoss_zero_nodes (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin 0 → ℝ)
    (x : Fin 0 → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskTrainingLoss κ fBarParam cParam x f θ η = 0 := by
  rw [vskTrainingLoss_def]
  simp

/-- Exact nodal double-sum expansion of the $\delta$NN-VSK training loss:
$\ell_{X_n}(\theta, \eta) = \frac{1}{n} \sum_{i=0}^{n-1} \bigl(f(x_i) - \sum_{k=0}^{n-1}
c_k(\eta) \kappa((x_i, \bar{f}_\theta(x_i)), (x_k, \bar{f}_\theta(x_k)))\bigr)^2$. -/
theorem vskTrainingLoss_eq_sum_sq (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskTrainingLoss κ fBarParam cParam x f θ η =
      (1 / (n : ℝ)) *
        ∑ i : Fin n,
          (f (x i) -
            ∑ k : Fin n, cParam η k *
              κ (vskGraph (fBarParam θ) (x i)) (vskGraph (fBarParam θ) (x k))) ^ 2 := by
  rw [vskTrainingLoss_def, EuclideanSpace.real_norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (vskCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i =
      ∑ k : Fin n,
        cParam η k * κ (vskGraph (fBarParam θ) (x i)) (vskGraph (fBarParam θ) (x k)) := by
    change (∑ k : Fin n, vskCollocMatrix κ (fBarParam θ) x i k * cParam η k) = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [vskCollocMatrix_apply, mul_comm]
  change (f (x i) - (vskCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i) ^ 2 = _
  rw [hrow]

/-- For `0 < n`, `vskTrainingLoss` vanishes if and only if the linear collocation system
$\mathsf{K}_{\bar{f}_\theta} c_\eta = \boldsymbol{f}$ holds. -/
theorem vskTrainingLoss_eq_zero_iff (hn : 0 < n) (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskTrainingLoss κ fBarParam cParam x f θ η = 0 ↔
      vskCollocMatrix κ (fBarParam θ) x *ᵥ cParam η = fun i ↦ f (x i) := by
  have hinv_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [vskTrainingLoss_def, mul_eq_zero, or_iff_right hinv_ne, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h0
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h0
    change f (x i) - (vskCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i = 0 at hi
    exact (sub_eq_zero.mp hi).symm
  · intro hsys
    ext i
    change f (x i) - (vskCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i = 0
    rw [hsys, sub_self]

/-- For `0 < n`, `vskTrainingLoss` vanishes if and only if the parametric VSK expansion
`vskParamApprox κ (fBarParam θ) x (cParam η)` interpolates `f` at every node $x_i$. -/
theorem vskTrainingLoss_eq_zero_iff_interpolates (hn : 0 < n)
    (κ : augDomain Ω S → augDomain Ω S → ℝ)
    (fBarParam : Θ → Ω → S) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskTrainingLoss κ fBarParam cParam x f θ η = 0 ↔
      ∀ i : Fin n, vskParamApprox κ (fBarParam θ) x (cParam η) (x i) = f (x i) := by
  rw [vskTrainingLoss_eq_zero_iff hn, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [vskParamApprox_apply_node]

/-- Existence of zero-loss parameters: for `0 < n`, strictly positive-definite $\kappa$,
injective nodes $x$, and surjective coefficient parameterization `cParam`, every scaling parameter
$\theta \in \Theta$ admits $\eta \in \mathrm{H}$ with zero training loss. -/
theorem exists_vskTrainingLoss_eq_zero (hn : 0 < n)
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    (fBarParam : Θ → Ω → S) {cParam : Η → Fin n → ℝ} (hc : Function.Surjective cParam)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (θ : Θ) :
    ∃ η : Η, vskTrainingLoss κ fBarParam cParam x f θ η = 0 := by
  obtain ⟨η, hη⟩ := hc (vskCoeffs κ (fBarParam θ) x f)
  refine ⟨η, (vskTrainingLoss_eq_zero_iff hn κ fBarParam cParam x f θ η).mpr ?_⟩
  rw [hη]
  exact vskCollocMatrix_mulVec_vskCoeffs hκ (fBarParam θ) hx f

/-- Global-minimum zero-loss characterization: under `0 < n`, strict positive definiteness of
$\kappa$, injective nodes $x$, and surjective `cParam`, a parameter pair $(\theta, \eta)$ is a
global minimizer of `vskTrainingLoss` on `Set.univ` if and only if the loss vanishes at
$(\theta, \eta)$. -/
theorem isMinOn_vskTrainingLoss_univ_iff (hn : 0 < n)
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    (fBarParam : Θ → Ω → S) {cParam : Η → Fin n → ℝ} (hc : Function.Surjective cParam)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    IsMinOn (Function.uncurry (vskTrainingLoss κ fBarParam cParam x f)) Set.univ (θ, η) ↔
      vskTrainingLoss κ fBarParam cParam x f θ η = 0 := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    obtain ⟨η', hη'⟩ := exists_vskTrainingLoss_eq_zero hn hκ fBarParam hc hx f θ
    have hle := hmin (θ, η')
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hη'] at hle
    exact le_antisymm hle (vskTrainingLoss_nonneg κ fBarParam cParam x f θ η)
  · intro hzero ⟨θ', η'⟩
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hzero]
    exact vskTrainingLoss_nonneg κ fBarParam cParam x f θ' η'

/-- Coefficient characterization of global minima: under `0 < n`, strict positive definiteness of
$\kappa$, injective nodes $x$, and surjective `cParam`, $(\theta, \eta)$ is a global minimizer of
`vskTrainingLoss` if and only if $c_\eta = \mathsf{K}_{\bar{f}_\theta}^{-1} \boldsymbol{f}$. -/
theorem isMinOn_vskTrainingLoss_univ_iff_coeffs (hn : 0 < n)
    {κ : augDomain Ω S → augDomain Ω S → ℝ} (hκ : Matrix.IsStrictlyPosDef κ)
    (fBarParam : Θ → Ω → S) {cParam : Η → Fin n → ℝ} (hc : Function.Surjective cParam)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    IsMinOn (Function.uncurry (vskTrainingLoss κ fBarParam cParam x f)) Set.univ (θ, η) ↔
      cParam η = vskCoeffs κ (fBarParam θ) x f := by
  rw [isMinOn_vskTrainingLoss_univ_iff hn hκ fBarParam hc hx f θ η,
    vskTrainingLoss_eq_zero_iff hn, eq_vskCoeffs_iff hκ (fBarParam θ) hx f]

/-- Post-training coefficient update: for any trained scaling parameter $\theta^{\mathrm{fin}}$,
solving $\boldsymbol{c} = \mathsf{K}_{\bar{f}_{\theta^{\mathrm{fin}}}}^{-1} \boldsymbol{f}$
achieves zero training loss, is a global minimizer over $\Theta \times \mathbb{R}^n$, and
satisfies exact nodal interpolation at all nodes $x_i$. -/
theorem vskPostTrainingUpdate_optimal {κ : augDomain Ω S → augDomain Ω S → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → S) {x : Fin n → Ω}
    (hx : Function.Injective x) (f : Ω → ℝ) (θ_fin : Θ) :
    let c_upd := vskCoeffs κ (fBarParam θ_fin) x f
    vskTrainingLoss κ fBarParam id x f θ_fin c_upd = 0 ∧
      IsMinOn (Function.uncurry (vskTrainingLoss κ fBarParam id x f)) Set.univ (θ_fin, c_upd) ∧
      ∀ i : Fin n, vskParamApprox κ (fBarParam θ_fin) x c_upd (x i) = f (x i) := by
  intro c_upd
  have hzero : vskTrainingLoss κ fBarParam id x f θ_fin c_upd = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact vskTrainingLoss_zero_nodes κ fBarParam id x f θ_fin c_upd
    · rw [vskTrainingLoss_eq_zero_iff hn]
      exact vskCollocMatrix_mulVec_vskCoeffs hκ (fBarParam θ_fin) hx f
  refine ⟨hzero, ?_, fun i ↦ ?_⟩
  · rw [isMinOn_univ_iff]
    intro ⟨θ', c'⟩
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hzero]
    exact vskTrainingLoss_nonneg κ fBarParam id x f θ' c'
  · rw [show c_upd = vskCoeffs κ (fBarParam θ_fin) x f from rfl, vskParamApprox_vskCoeffs]
    exact vskInterpolant_apply_node hκ (fBarParam θ_fin) hx f i

end TrainingLoss

section ScalarTrainingLoss

variable {Θ Η : Type*} {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Scalar ($m = 1$, $\Sigma = \mathbb{R}$) empirical $\delta$NN-VSK training loss
$\ell_{X_n}(\theta, \eta) = \frac{1}{n} \|\boldsymbol{f} - \mathsf{K}_{\bar{f}_\theta}
c_\eta\|_2^2$ for scalar scaling functions $\bar{f}_\theta : \Omega \to \mathbb{R}$. -/
noncomputable def vskScalarTrainingLoss
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) : ℝ :=
  (1 / (n : ℝ)) *
    ‖WithLp.toLp 2
      (fun i : Fin n ↦ f (x i) - (vskScalarCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i)‖ ^ 2

/-- Definitional unfolding of `vskScalarTrainingLoss`. -/
theorem vskScalarTrainingLoss_def
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskScalarTrainingLoss κ fBarParam cParam x f θ η =
      (1 / (n : ℝ)) *
        ‖WithLp.toLp 2
          (fun i : Fin n ↦
            f (x i) - (vskScalarCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i)‖ ^ 2 := rfl

@[simp, grind =]
theorem vskScalarTrainingLoss_apply
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskScalarTrainingLoss κ fBarParam cParam x f θ η =
      (1 / (n : ℝ)) *
        ‖WithLp.toLp 2
          (fun i : Fin n ↦
            f (x i) - (vskScalarCollocMatrix κ (fBarParam θ) x *ᵥ cParam η) i)‖ ^ 2 := rfl

/-- Bridge equating `vskScalarTrainingLoss` with `vskTrainingLoss` along `scalarToEuclid1`. -/
theorem vskScalarTrainingLoss_eq_vskTrainingLoss
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskScalarTrainingLoss κ fBarParam cParam x f θ η =
      vskTrainingLoss κ (fun t z ↦ ⟨scalarToEuclid1 (fBarParam t z), trivial⟩)
        cParam x f θ η := rfl

private lemma uncurry_vskScalarTrainingLoss
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ) (x : Fin n → Ω) (f : Ω → ℝ) :
    Function.uncurry (vskScalarTrainingLoss κ fBarParam cParam x f) =
      Function.uncurry
        (vskTrainingLoss κ (fun t z ↦ ⟨scalarToEuclid1 (fBarParam t z), trivial⟩)
          cParam x f) := by
  ext ⟨θ, η⟩
  exact vskScalarTrainingLoss_eq_vskTrainingLoss κ fBarParam cParam x f θ η

/-- Nonnegativity of `vskScalarTrainingLoss`. -/
theorem vskScalarTrainingLoss_nonneg
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    0 ≤ vskScalarTrainingLoss κ fBarParam cParam x f θ η := by
  rw [vskScalarTrainingLoss_eq_vskTrainingLoss]
  exact vskTrainingLoss_nonneg κ _ cParam x f θ η

/-- Exact nodal double-sum expansion of `vskScalarTrainingLoss`. -/
theorem vskScalarTrainingLoss_eq_sum_sq
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskScalarTrainingLoss κ fBarParam cParam x f θ η =
      (1 / (n : ℝ)) *
        ∑ i : Fin n,
          (f (x i) -
            ∑ k : Fin n,
              cParam η k *
                κ (vskScalarGraph (fBarParam θ) (x i))
                  (vskScalarGraph (fBarParam θ) (x k))) ^ 2 := by
  rw [vskScalarTrainingLoss_eq_vskTrainingLoss, vskTrainingLoss_eq_sum_sq]
  rfl

/-- For `0 < n`, `vskScalarTrainingLoss` vanishes if and only if the scalar VSK linear system
$\mathsf{K}_{\bar{f}_\theta} c_\eta = \boldsymbol{f}$ holds. -/
theorem vskScalarTrainingLoss_eq_zero_iff (hn : 0 < n)
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskScalarTrainingLoss κ fBarParam cParam x f θ η = 0 ↔
      vskScalarCollocMatrix κ (fBarParam θ) x *ᵥ cParam η = fun i ↦ f (x i) := by
  rw [vskScalarTrainingLoss_eq_vskTrainingLoss, vskScalarCollocMatrix_eq_vskCollocMatrix]
  exact vskTrainingLoss_eq_zero_iff hn κ _ cParam x f θ η

/-- For `0 < n`, `vskScalarTrainingLoss` vanishes if and only if `vskScalarParamApprox`
interpolates `f` at every node $x_i$. -/
theorem vskScalarTrainingLoss_eq_zero_iff_interpolates (hn : 0 < n)
    (κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ)
    (fBarParam : Θ → Ω → ℝ) (cParam : Η → Fin n → ℝ)
    (x : Fin n → Ω) (f : Ω → ℝ) (θ : Θ) (η : Η) :
    vskScalarTrainingLoss κ fBarParam cParam x f θ η = 0 ↔
      ∀ i : Fin n, vskScalarParamApprox κ (fBarParam θ) x (cParam η) (x i) = f (x i) := by
  rw [vskScalarTrainingLoss_eq_vskTrainingLoss, vskScalarParamApprox_eq_vskParamApprox]
  exact vskTrainingLoss_eq_zero_iff_interpolates hn κ _ cParam x f θ η

/-- Existence of zero-loss parameters for `vskScalarTrainingLoss`. -/
theorem exists_vskScalarTrainingLoss_eq_zero (hn : 0 < n)
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) {cParam : Η → Fin n → ℝ}
    (hc : Function.Surjective cParam) {x : Fin n → Ω} (hx : Function.Injective x)
    (f : Ω → ℝ) (θ : Θ) :
    ∃ η : Η, vskScalarTrainingLoss κ fBarParam cParam x f θ η = 0 := by
  simp_rw [vskScalarTrainingLoss_eq_vskTrainingLoss]
  exact exists_vskTrainingLoss_eq_zero hn hκ _ hc hx f θ

/-- Global-minimum zero-loss characterization for `vskScalarTrainingLoss`. -/
theorem isMinOn_vskScalarTrainingLoss_univ_iff (hn : 0 < n)
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) {cParam : Η → Fin n → ℝ}
    (hc : Function.Surjective cParam) {x : Fin n → Ω} (hx : Function.Injective x)
    (f : Ω → ℝ) (θ : Θ) (η : Η) :
    IsMinOn (Function.uncurry (vskScalarTrainingLoss κ fBarParam cParam x f)) Set.univ (θ, η) ↔
      vskScalarTrainingLoss κ fBarParam cParam x f θ η = 0 := by
  rw [uncurry_vskScalarTrainingLoss, vskScalarTrainingLoss_eq_vskTrainingLoss]
  exact isMinOn_vskTrainingLoss_univ_iff hn hκ _ hc hx f θ η

/-- Coefficient characterization of global minima for `vskScalarTrainingLoss`. -/
theorem isMinOn_vskScalarTrainingLoss_univ_iff_coeffs (hn : 0 < n)
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) {cParam : Η → Fin n → ℝ}
    (hc : Function.Surjective cParam) {x : Fin n → Ω} (hx : Function.Injective x)
    (f : Ω → ℝ) (θ : Θ) (η : Η) :
    IsMinOn (Function.uncurry (vskScalarTrainingLoss κ fBarParam cParam x f)) Set.univ (θ, η) ↔
      cParam η = vskScalarCoeffs κ (fBarParam θ) x f := by
  rw [uncurry_vskScalarTrainingLoss, vskScalarCoeffs_eq_vskCoeffs]
  exact isMinOn_vskTrainingLoss_univ_iff_coeffs hn hκ _ hc hx f θ η

/-- Scalar post-training coefficient update: for any trained scaling parameter
$\theta^{\mathrm{fin}}$, `c_upd := vskScalarCoeffs κ (fBarParam θ_fin) x f` achieves zero loss,
is a global minimizer, and yields exact nodal interpolation. -/
theorem vskScalarPostTrainingUpdate_optimal
    {κ : augDomain (m := 1) Ω Set.univ → augDomain (m := 1) Ω Set.univ → ℝ}
    (hκ : Matrix.IsStrictlyPosDef κ) (fBarParam : Θ → Ω → ℝ) {x : Fin n → Ω}
    (hx : Function.Injective x) (f : Ω → ℝ) (θ_fin : Θ) :
    let c_upd := vskScalarCoeffs κ (fBarParam θ_fin) x f
    vskScalarTrainingLoss κ fBarParam id x f θ_fin c_upd = 0 ∧
      IsMinOn (Function.uncurry (vskScalarTrainingLoss κ fBarParam id x f))
        Set.univ (θ_fin, c_upd) ∧
      ∀ i : Fin n, vskScalarParamApprox κ (fBarParam θ_fin) x c_upd (x i) = f (x i) := by
  intro c_upd
  rw [vskScalarTrainingLoss_eq_vskTrainingLoss, uncurry_vskScalarTrainingLoss,
    vskScalarParamApprox_eq_vskParamApprox]
  have hc_eq : c_upd =
      vskCoeffs κ (fun z ↦ ⟨scalarToEuclid1 (fBarParam θ_fin z), trivial⟩) x f :=
    vskScalarCoeffs_eq_vskCoeffs κ (fBarParam θ_fin) x f
  have hopt := vskPostTrainingUpdate_optimal hκ
    (fun t z ↦ ⟨scalarToEuclid1 (fBarParam t z), trivial⟩) hx f θ_fin
  rw [← hc_eq] at hopt
  exact hopt

end ScalarTrainingLoss

end PairedModelAndLoss

/-! ### 2. Gaussian and Matérn-$C^2$ Radial Kernels and Rescaled-Target VSK Identity -/

section RadialProfilesAndKernels

/-- Gaussian radial basis profile $\phi(r) = \exp(-r^2)$. -/
noncomputable def gaussianRbfProfile (r : ℝ) : ℝ := Real.exp (-(r ^ 2))

/-- Definitional unfolding of `gaussianRbfProfile`. -/
theorem gaussianRbfProfile_def (r : ℝ) :
    gaussianRbfProfile r = Real.exp (-(r ^ 2)) := rfl

@[simp, grind =]
theorem gaussianRbfProfile_apply (r : ℝ) :
    gaussianRbfProfile r = Real.exp (-(r ^ 2)) := rfl

/-- Matérn-$C^2$ radial basis profile $\phi(r) = \exp(-r)(1 + r)$. -/
noncomputable def maternC2RbfProfile (r : ℝ) : ℝ := Real.exp (-r) * (1 + r)

/-- Definitional unfolding of `maternC2RbfProfile`. -/
theorem maternC2RbfProfile_def (r : ℝ) :
    maternC2RbfProfile r = Real.exp (-r) * (1 + r) := rfl

@[simp, grind =]
theorem maternC2RbfProfile_apply (r : ℝ) :
    maternC2RbfProfile r = Real.exp (-r) * (1 + r) := rfl

/-- Continuity of `gaussianRbfProfile`. -/
theorem continuous_gaussianRbfProfile : Continuous gaussianRbfProfile := by
  rw [funext gaussianRbfProfile_def]
  exact Real.continuous_exp.comp (continuous_pow 2).neg

/-- Smoothness ($C^\infty$) of `gaussianRbfProfile`. -/
theorem contDiff_gaussianRbfProfile : ContDiff ℝ ⊤ gaussianRbfProfile := by
  rw [funext gaussianRbfProfile_def]
  exact ((contDiff_id.pow 2).neg).exp

/-- Continuity of `maternC2RbfProfile`. -/
theorem continuous_maternC2RbfProfile : Continuous maternC2RbfProfile := by
  rw [funext maternC2RbfProfile_def]
  exact (Real.continuous_exp.comp continuous_neg).mul (continuous_const.add continuous_id)

/-- Smoothness ($C^\infty$) of `maternC2RbfProfile` as a univariate profile on $\mathbb{R}$. -/
theorem contDiff_maternC2RbfProfile : ContDiff ℝ ⊤ maternC2RbfProfile := by
  rw [funext maternC2RbfProfile_def]
  exact (contDiff_id.neg.exp).mul (contDiff_const.add contDiff_id)

/-- Closed form of the Gaussian radial kernel:
$\kappa_\varepsilon(x, z) = \exp(-\varepsilon^2 \|x - z\|^2)$. -/
theorem radialKernel_gaussianRbfProfile_eq {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) (x z : E) :
    radialKernel gaussianRbfProfile ε x z = Real.exp (-ε ^ 2 * ‖x - z‖ ^ 2) := by
  rw [radialKernel_def, gaussianRbfProfile_apply, mul_pow, neg_mul]

/-- Closed form of the Matérn-$C^2$ radial kernel:
$\kappa_\varepsilon(x, z) = \exp(-\varepsilon \|x - z\|)(1 + \varepsilon \|x - z\|)$. -/
theorem radialKernel_maternC2RbfProfile_eq {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) (x z : E) :
    radialKernel maternC2RbfProfile ε x z =
      Real.exp (-ε * ‖x - z‖) * (1 + ε * ‖x - z‖) := by
  rw [radialKernel_def, maternC2RbfProfile_apply, neg_mul]

/-- Joint $C^\infty$ smoothness of the Gaussian radial kernel on $E \times E$ for any real inner
product space `E`. -/
theorem contDiff_radialKernel_gaussianRbfProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ε : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (radialKernel gaussianRbfProfile ε (E := E))) := by
  have hfun : Function.uncurry (radialKernel gaussianRbfProfile ε (E := E)) =
      fun p : E × E ↦ Real.exp (-ε ^ 2 * ⟪p.1 - p.2, p.1 - p.2⟫_ℝ) := by
    ext p
    rw [Function.uncurry_apply_pair, radialKernel_gaussianRbfProfile_eq, real_inner_self_eq_norm_sq]
  rw [hfun]
  have hdiff : ContDiff ℝ ⊤ (fun p : E × E ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
  exact ((hdiff.inner ℝ hdiff).const_smul (-ε ^ 2)).exp

private lemma isStrictlyPosDef_of_isStrictlyCPD_bot {X : Type*} {Φ : X → X → ℝ}
    (hΦ : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (X → ℝ)) Φ) :
    Matrix.IsStrictlyPosDef Φ := by
  rw [Matrix.isStrictlyPosDef_iff_sum_pos]
  refine ⟨fun x y ↦ by simpa using hΦ.symm x y, fun n x hx c hc ↦ ?_⟩
  cases n with
  | zero => exact (hc (Subsingleton.elim c 0)).elim
  | succ N =>
    have hpos := (Matrix.isStrictlyCPD_iff.mp hΦ).2 N x hx c hc (by simp)
    refine hpos.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [RCLike.conj_to_real]
    ring

/-- Strict positive definiteness of the Gaussian radial kernel
`radialKernel gaussianRbfProfile ε` on every finite-dimensional real inner product space `E` for
every `0 < ε`. -/
theorem isStrictlyPosDef_radialKernel_gaussianRbfProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDef (radialKernel gaussianRbfProfile ε (E := E)) := by
  have hcpd : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (E → ℝ))
      (RadialBasis.gaussianKernel (ε ^ 2) (E := E)) :=
    RadialBasis.isStrictlyCPD_bot_gaussianKernel (sq_pos_of_pos hε)
  have hspd := isStrictlyPosDef_of_isStrictlyCPD_bot hcpd
  have heq : (RadialBasis.gaussianKernel (ε ^ 2) (E := E)) =
      radialKernel gaussianRbfProfile ε (E := E) := by
    ext x z
    rw [RadialBasis.gaussianKernel_def, radialKernel_gaussianRbfProfile_eq]
  exact heq ▸ hspd

/-- Strict positive definiteness of the restricted Gaussian radial kernel
`radialKernelOn S gaussianRbfProfile ε` on any subset `S` of a finite-dimensional real inner
product space `E` for every `0 < ε`. -/
theorem isStrictlyPosDef_radialKernelOn_gaussianRbfProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Set E) {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDef (radialKernelOn S gaussianRbfProfile ε) := by
  have hsub : (radialKernelOn S gaussianRbfProfile ε) =
      fun u v : S ↦ radialKernel gaussianRbfProfile ε u.1 v.1 := by
    ext u v
    rw [radialKernelOn_def]
  exact hsub ▸ (isStrictlyPosDef_radialKernel_gaussianRbfProfile (E := E) hε).comp_injective
    Subtype.val_injective

/-- Strict positive definiteness of `radialKernelOn (augDomain Ω S) gaussianRbfProfile ε` for
`0 < ε`. -/
theorem isStrictlyPosDef_radialKernelOn_gaussianRbfProfile_augDomain {d m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin m)))
    {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDef (radialKernelOn (augDomain Ω S) gaussianRbfProfile ε) := by
  have : FiniteDimensional ℝ (AugSpace d m) :=
    (augSpaceEquiv d m).symm.toLinearEquiv.finiteDimensional
  exact isStrictlyPosDef_radialKernelOn_gaussianRbfProfile (augDomain Ω S) hε

/-- Exact identification of the Matérn-$C^2$ radial kernel with `Real.maternCorrelation (3 / 2)`
for `0 < ε`. -/
theorem radialKernel_maternC2RbfProfile_eq_maternCorrelation {E : Type*} [NormedAddCommGroup E]
    {ε : ℝ} (hε : 0 < ε) (x z : E) :
    radialKernel maternC2RbfProfile ε x z = Real.maternCorrelation (3 / 2) ε (x - z) := by
  rw [radialKernel_maternC2RbfProfile_eq, Real.maternCorrelation_three_halves hε, mul_comm]

/-- Joint continuity of the Matérn-$C^2$ radial kernel on $E \times E$. -/
theorem continuous_radialKernel_maternC2RbfProfile {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) :
    Continuous (Function.uncurry (radialKernel maternC2RbfProfile ε (E := E))) :=
  continuous_radialKernel continuous_maternC2RbfProfile ε

/-- Strict positive definiteness of the Matérn-$C^2$ radial kernel
`radialKernel maternC2RbfProfile ε` on every finite-dimensional real inner product space `E` for
every `0 < ε`. -/
theorem isStrictlyPosDef_radialKernel_maternC2RbfProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDef (radialKernel maternC2RbfProfile ε (E := E)) := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hν : (0 : ℝ) < 3 / 2 := by norm_num
  have hpd : TauCeti.IsPositiveDefiniteSub (fun h : V ↦ (Real.maternCorrelation (3 / 2) ε h : ℂ)) :=
    Real.isPositiveDefiniteSub_maternCorrelation hν hε
  have hcont : Continuous (fun h : V ↦ (Real.maternCorrelation (3 / 2) ε h : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_maternCorrelation hν hε)
  have hint : MeasureTheory.Integrable (fun h : V ↦ (Real.maternCorrelation (3 / 2) ε h : ℂ)) :=
    (Real.integrable_maternCorrelation hν hε).ofReal
  have hne : ∃ v : V, (Real.maternCorrelation (3 / 2) ε v : ℂ) ≠ 0 := by
    refine ⟨0, ?_⟩
    simp [Real.maternCorrelation_zero]
  have hspd_sub := hpd.isStrictlyPositiveDefiniteSub_of_integrable hcont hint hne
  have hspd_c : Matrix.IsStrictlyPosDef
      (fun x z : V ↦ (Real.maternCorrelation (3 / 2) ε (x - z) : ℂ)) :=
    TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hspd_sub
  have hspd_r : Matrix.IsStrictlyPosDef
      (fun x z : V ↦ Real.maternCorrelation (3 / 2) ε (x - z)) :=
    (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp hspd_c
  let e : E ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ E).repr
  have hpull : Matrix.IsStrictlyPosDef
      (fun x z : E ↦ Real.maternCorrelation (3 / 2) ε (e x - e z)) :=
    hspd_r.comp_injective e.injective
  have heq : (fun x z : E ↦ Real.maternCorrelation (3 / 2) ε (e x - e z)) =
      radialKernel maternC2RbfProfile ε (E := E) := by
    ext x z
    rw [← radialKernel_maternC2RbfProfile_eq_maternCorrelation hε,
      radialKernel_maternC2RbfProfile_eq, radialKernel_maternC2RbfProfile_eq, ← map_sub, e.norm_map]
  exact heq ▸ hpull

/-- Strict positive definiteness of the restricted Matérn-$C^2$ radial kernel
`radialKernelOn S maternC2RbfProfile ε` on any subset `S` of a finite-dimensional real inner
product space `E` for every `0 < ε`. -/
theorem isStrictlyPosDef_radialKernelOn_maternC2RbfProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Set E) {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDef (radialKernelOn S maternC2RbfProfile ε) := by
  have hsub : (radialKernelOn S maternC2RbfProfile ε) =
      fun u v : S ↦ radialKernel maternC2RbfProfile ε u.1 v.1 := by
    ext u v
    rw [radialKernelOn_def]
  exact hsub ▸ (isStrictlyPosDef_radialKernel_maternC2RbfProfile (E := E) hε).comp_injective
    Subtype.val_injective

/-- Strict positive definiteness of `radialKernelOn (augDomain Ω S) maternC2RbfProfile ε` for
`0 < ε`. -/
theorem isStrictlyPosDef_radialKernelOn_maternC2RbfProfile_augDomain {d m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin m)))
    {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDef (radialKernelOn (augDomain Ω S) maternC2RbfProfile ε) := by
  have : FiniteDimensional ℝ (AugSpace d m) :=
    (augSpaceEquiv d m).symm.toLinearEquiv.finiteDimensional
  exact isStrictlyPosDef_radialKernelOn_maternC2RbfProfile (augDomain Ω S) hε

/-- Rescaled-target VSK formula $\kappa_{\gamma f}(x, z) = \phi\bigl(\varepsilon \sqrt{\sum_k
(x^{(k)} - z^{(k)})^2 + (\gamma(x) f(x) - \gamma(z) f(z))^2}\bigr)$. -/
theorem vskScalarKernel_radialKernelOn_mul {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (ϕ : ℝ → ℝ) (ε : ℝ)
    (f : Ω → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ) (x z : Ω) :
    vskScalarKernel (radialKernelOn _ ϕ ε) (fun p ↦ γ p.1 * f p) x z =
      ϕ (ε * √((∑ k : Fin d, (x.1 k - z.1 k) ^ 2) + (γ x.1 * f x - γ z.1 * f z) ^ 2)) := by
  rw [vskScalarKernel_apply, radialKernelOn_apply, radialKernel_def]
  congr 2
  rw [← Real.sqrt_sq (norm_nonneg _), norm_vskScalarGraph_sub_sq, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Rescaled-target VSK formula with $\varepsilon^2$ absorbed inside the square root (for
`0 ≤ ε`): $\kappa_{\gamma f}(x, z) = \phi\bigl(\sqrt{\sum_k \varepsilon^2 (x^{(k)} - z^{(k)})^2 +
\varepsilon^2 (\gamma(x) f(x) - \gamma(z) f(z))^2}\bigr)$. -/
theorem vskScalarKernel_radialKernelOn_mul_sq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (ϕ : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (f : Ω → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ) (x z : Ω) :
    vskScalarKernel (radialKernelOn _ ϕ ε) (fun p ↦ γ p.1 * f p) x z =
      ϕ (√((∑ k : Fin d, ε ^ 2 * (x.1 k - z.1 k) ^ 2) +
        ε ^ 2 * (γ x.1 * f x - γ z.1 * f z) ^ 2)) := by
  rw [vskScalarKernel_radialKernelOn_mul]
  congr 1
  nth_rw 1 [← Real.sqrt_sq hε]
  rw [← Real.sqrt_mul (sq_nonneg ε), mul_add, Finset.mul_sum]

end RadialProfilesAndKernels

section AppendixASpecialization

/-- Instantiation of the post-training coefficient update on the planar residual $\delta$NN scaling
family `DiscontinuousNeuralNetwork.appendixAScalingParam` with the Matérn-$C^2$ radial kernel on
`Ω ⊆ ℝ²`. -/
theorem appendixA_postTrainingUpdate_optimal {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) {ε : ℝ} (hε : 0 < ε)
    {x : Fin n → Ω} (hx : Function.Injective x) (f : Ω → ℝ)
    (θ_fin : Fin (DiscontinuousNeuralNetwork.ResidualDeltaNet.paramDim 2 128 16 1) → ℝ) :
    let κ := radialKernelOn (augDomain Ω (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
      maternC2RbfProfile ε
    let fBarParam := fun θ (p : Ω) ↦ DiscontinuousNeuralNetwork.appendixAScalingParam θ p.1
    let c_upd := vskScalarCoeffs κ (fBarParam θ_fin) x f
    vskScalarTrainingLoss κ fBarParam id x f θ_fin c_upd = 0 ∧
      IsMinOn (Function.uncurry (vskScalarTrainingLoss κ fBarParam id x f))
        Set.univ (θ_fin, c_upd) ∧
      ∀ i : Fin n, vskScalarParamApprox κ (fBarParam θ_fin) x c_upd (x i) = f (x i) :=
  vskScalarPostTrainingUpdate_optimal
    (isStrictlyPosDef_radialKernelOn_maternC2RbfProfile_augDomain Ω Set.univ hε) _ hx f θ_fin

end AppendixASpecialization

/-! ### 3. Synthetic Benchmark Functions and Discrete Evaluation Metrics -/

section SyntheticBenchmarks

/-- The two-dimensional unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}

/-- Definitional unfolding of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1} := rfl

@[simp, grind =]
theorem mem_unitSquare2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare2D ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 := Iff.rfl

/-- Smooth synthetic planar benchmark function $f_1 : \mathbb{R}^2 \to \mathbb{R}$ given by a sum of
four Gaussian-like exponential terms. -/
noncomputable def syntheticTestF1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-((9 * x 0 - 2) ^ 2 + (9 * x 1 - 2) ^ 2) / 4) +
    (3 / 4 : ℝ) * Real.exp (-(9 * x 0 + 1) ^ 2 / 49 - (9 * x 1 + 1) / 10) +
    (3 / 4 : ℝ) * Real.exp (-((9 * x 0 - 2) ^ 2 + (9 * x 1 - 2) ^ 2) / 4) +
    (3 / 4 : ℝ) * Real.exp (-(9 * x 0 + 1) ^ 2 / 49 - (9 * x 1 + 1) / 10)

/-- Definitional unfolding of `syntheticTestF1`. -/
theorem syntheticTestF1_def (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticTestF1 x =
      (3 / 4 : ℝ) * Real.exp (-((9 * x 0 - 2) ^ 2 + (9 * x 1 - 2) ^ 2) / 4) +
        (3 / 4 : ℝ) * Real.exp (-(9 * x 0 + 1) ^ 2 / 49 - (9 * x 1 + 1) / 10) +
        (3 / 4 : ℝ) * Real.exp (-((9 * x 0 - 2) ^ 2 + (9 * x 1 - 2) ^ 2) / 4) +
        (3 / 4 : ℝ) * Real.exp (-(9 * x 0 + 1) ^ 2 / 49 - (9 * x 1 + 1) / 10) := rfl

@[simp, grind =]
theorem syntheticTestF1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticTestF1 x =
      (3 / 4 : ℝ) * Real.exp (-((9 * x 0 - 2) ^ 2 + (9 * x 1 - 2) ^ 2) / 4) +
        (3 / 4 : ℝ) * Real.exp (-(9 * x 0 + 1) ^ 2 / 49 - (9 * x 1 + 1) / 10) +
        (3 / 4 : ℝ) * Real.exp (-((9 * x 0 - 2) ^ 2 + (9 * x 1 - 2) ^ 2) / 4) +
        (3 / 4 : ℝ) * Real.exp (-(9 * x 0 + 1) ^ 2 / 49 - (9 * x 1 + 1) / 10) := rfl

/-- Global $C^\infty$ smoothness of `syntheticTestF1`. -/
theorem contDiff_syntheticTestF1 : ContDiff ℝ ⊤ syntheticTestF1 := by
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have ht1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (3 / 4 : ℝ) * Real.exp (-((9 * x 0 - 2) ^ 2 + (9 * x 1 - 2) ^ 2) / 4)) := by
    refine contDiff_const.mul (ContDiff.exp ?_)
    exact (((((contDiff_const.mul h0).sub contDiff_const).pow 2).add
      (((contDiff_const.mul h1).sub contDiff_const).pow 2)).neg).div_const 4
  have ht2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (3 / 4 : ℝ) * Real.exp (-(9 * x 0 + 1) ^ 2 / 49 - (9 * x 1 + 1) / 10)) := by
    refine contDiff_const.mul (ContDiff.exp ?_)
    exact (((((contDiff_const.mul h0).add contDiff_const).pow 2).neg).div_const 49).sub
      (((contDiff_const.mul h1).add contDiff_const).div_const 10)
  rw [funext syntheticTestF1_def]
  exact ((ht1.add ht2).add ht1).add ht2

/-- Global continuity of `syntheticTestF1`. -/
theorem continuous_syntheticTestF1 : Continuous syntheticTestF1 :=
  contDiff_syntheticTestF1.continuous

/-- Piecewise smooth synthetic planar benchmark function $f_2 : \mathbb{R}^2 \to \mathbb{R}$ with a
jump discontinuity along the circle $\|x - (1/2, 1/2)\|_2^2 = 2 / 25$. -/
noncomputable def syntheticTestF2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if (2 / 25 : ℝ) ≤ ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ^ 2 then
    -Real.exp (-(x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2)
  else
    Real.sin (x 0) + 4 * Real.sin (x 1)

/-- Definitional unfolding of `syntheticTestF2`. -/
theorem syntheticTestF2_def (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticTestF2 x =
      if (2 / 25 : ℝ) ≤ ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ^ 2 then
        -Real.exp (-(x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2)
      else
        Real.sin (x 0) + 4 * Real.sin (x 1) := rfl

@[simp, grind =]
theorem syntheticTestF2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticTestF2 x =
      if (2 / 25 : ℝ) ≤ ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ^ 2 then
        -Real.exp (-(x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2)
      else
        Real.sin (x 0) + 4 * Real.sin (x 1) := rfl

/-- `syntheticTestF2` is discontinuous on the unit square `[0, 1]²`. -/
theorem not_continuousOn_syntheticTestF2_unitSquare :
    ¬ ContinuousOn syntheticTestF2 unitSquare2D := by
  intro hcont
  let r : ℝ := √(2 / 25 : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 / 25 := Real.sq_sqrt (by norm_num)
  have hr_lt : r < 1 / 2 := by
    have hsq_lt : r ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [hr_sq]; norm_num
    nlinarith
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1 / 2 + t, 1 / 2]
  let p₀ : EuclideanSpace ℝ (Fin 2) := γ r
  have hp₀_mem : p₀ ∈ unitSquare2D := by
    rw [mem_unitSquare2D_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [p₀, γ] <;> linarith
  have hp₀_norm : ‖p₀ - c‖ ^ 2 = 2 / 25 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [p₀, γ, c, hr_sq]
  have hp₀_val : syntheticTestF2 p₀ = -Real.exp (-2 / 25) := by
    rw [syntheticTestF2_def]
    split_ifs with hle
    · simp [p₀, γ, hr_sq]
      ring_nf
    · exact absurd hp₀_norm.ge hle
  have hγ_cont : Continuous γ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous fun t : ℝ ↦ 1 / 2 + t; fun_prop
    · change Continuous fun _ : ℝ ↦ (1 / 2 : ℝ); fun_prop
  have hγ_maps : ∀ᶠ t in 𝓝[<] r, γ t ∈ unitSquare2D := by
    filter_upwards [Ioo_mem_nhdsLT hr_pos] with t ht
    rw [mem_unitSquare2D_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [γ] <;> linarith [ht.1, ht.2]
  have hγ_tendsto : Filter.Tendsto γ (𝓝[<] r) (𝓝[unitSquare2D] p₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hγ_maps⟩
  have hlim_neg : Filter.Tendsto (syntheticTestF2 ∘ γ) (𝓝[<] r) (𝓝 (-Real.exp (-2 / 25))) :=
    hp₀_val ▸ (hcont p₀ hp₀_mem).tendsto.comp hγ_tendsto
  have hγ_eval : ∀ t ∈ Set.Ioo 0 r,
      syntheticTestF2 (γ t) = Real.sin (1 / 2 + t) + 4 * Real.sin (1 / 2) := fun t ht ↦ by
    have hnorm_lt : ‖γ t - c‖ ^ 2 < 2 / 25 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (1 / 2 + t - 1 / 2) ^ 2 + (1 / 2 - 1 / 2) ^ 2 < 2 / 25
      rw [add_sub_cancel_left, sub_self, zero_pow two_ne_zero, add_zero, ← hr_sq]
      exact sq_lt_sq' (by linarith [ht.1, ht.2]) ht.2
    rw [syntheticTestF2_def]
    split_ifs with hle
    · exact absurd hnorm_lt (not_lt.mpr hle)
    · simp [γ]
  have hlim_pos : Filter.Tendsto (syntheticTestF2 ∘ γ) (𝓝[<] r)
      (𝓝 (Real.sin (1 / 2 + r) + 4 * Real.sin (1 / 2))) := by
    have hc : Continuous fun t : ℝ ↦ Real.sin (1 / 2 + t) + 4 * Real.sin (1 / 2) := by fun_prop
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr_pos] with t ht using (hγ_eval t ht).symm
  have heq := tendsto_nhds_unique hlim_neg hlim_pos
  have hsin1 : 0 < Real.sin (1 / 2 + r) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
  have hsin2 : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hexp_neg : -Real.exp (-2 / 25) < 0 := neg_lt_zero.mpr (Real.exp_pos _)
  linarith

/-- Three-region piecewise sinusoidal synthetic planar benchmark function
$f_3 : \mathbb{R}^2 \to \mathbb{R}$ with jump discontinuities across the curves $x_2 = e^{x_1}$ and
$x_2 = e^{x_1} - 1$. -/
noncomputable def syntheticTestF3 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if Real.exp (x 0) ≤ x 1 then
    Real.sin ((2 / 5 : ℝ) * Real.pi * (x 0 + x 1))
  else if x 1 < Real.exp (x 0) - 1 then
    Real.sin ((7 / 10 : ℝ) * Real.pi * (x 0 + x 1)) - 4
  else
    Real.sin (Real.pi * (x 0 + x 1)) + 4

/-- Definitional unfolding of `syntheticTestF3`. -/
theorem syntheticTestF3_def (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticTestF3 x =
      if Real.exp (x 0) ≤ x 1 then
        Real.sin ((2 / 5 : ℝ) * Real.pi * (x 0 + x 1))
      else if x 1 < Real.exp (x 0) - 1 then
        Real.sin ((7 / 10 : ℝ) * Real.pi * (x 0 + x 1)) - 4
      else
        Real.sin (Real.pi * (x 0 + x 1)) + 4 := rfl

@[simp, grind =]
theorem syntheticTestF3_apply (x : EuclideanSpace ℝ (Fin 2)) :
    syntheticTestF3 x =
      if Real.exp (x 0) ≤ x 1 then
        Real.sin ((2 / 5 : ℝ) * Real.pi * (x 0 + x 1))
      else if x 1 < Real.exp (x 0) - 1 then
        Real.sin ((7 / 10 : ℝ) * Real.pi * (x 0 + x 1)) - 4
      else
        Real.sin (Real.pi * (x 0 + x 1)) + 4 := rfl

/-- `syntheticTestF3` is discontinuous on the unit square `[0, 1]²`. -/
theorem not_continuousOn_syntheticTestF3_unitSquare :
    ¬ ContinuousOn syntheticTestF3 unitSquare2D := by
  intro hcont
  let x₀ : ℝ := Real.log (3 / 2)
  have hx₀_nonneg : 0 ≤ x₀ := Real.log_nonneg (by norm_num)
  have hx₀_le : x₀ ≤ 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hlt : (3 / 2 : ℝ) < Real.exp 1 := by linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr hlt.le
  have hexp_x₀ : Real.exp x₀ = 3 / 2 := Real.exp_log (by norm_num)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![x₀, 1 / 2 - t]
  let p₀ : EuclideanSpace ℝ (Fin 2) := γ 0
  have hp₀_mem : p₀ ∈ unitSquare2D := by
    rw [mem_unitSquare2D_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [p₀, γ] <;> linarith
  have hp₀_val : syntheticTestF3 p₀ = Real.sin (Real.pi * (x₀ + 1 / 2)) + 4 := by
    have hp₀_c0 : p₀ 0 = x₀ := by simp [p₀, γ]
    have hp₀_c1 : p₀ 1 = 1 / 2 := by simp [p₀, γ]
    rw [syntheticTestF3_def, hp₀_c0, hp₀_c1, hexp_x₀]
    split_ifs <;> linarith
  have hp₀_ge : 3 ≤ syntheticTestF3 p₀ := by
    rw [hp₀_val]
    linarith [Real.neg_one_le_sin (Real.pi * (x₀ + 1 / 2))]
  have hγ_cont : Continuous γ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous fun _ : ℝ ↦ x₀; fun_prop
    · change Continuous fun t : ℝ ↦ 1 / 2 - t; fun_prop
  have hγ_maps : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ unitSquare2D := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [mem_unitSquare2D_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [γ] <;> linarith [ht.1, ht.2]
  have hγ_tendsto : Filter.Tendsto γ (𝓝[>] 0) (𝓝[unitSquare2D] p₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hγ_maps⟩
  have hlim : Filter.Tendsto (syntheticTestF3 ∘ γ) (𝓝[>] 0) (𝓝 (syntheticTestF3 p₀)) :=
    (hcont p₀ hp₀_mem).tendsto.comp hγ_tendsto
  have hle_neg3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), syntheticTestF3 (γ t) ≤ -3 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have h0 : γ t 0 = x₀ := by simp [γ]
    have h1 : γ t 1 = 1 / 2 - t := by simp [γ]
    rw [syntheticTestF3_def, h0, h1, hexp_x₀]
    split_ifs with hge hlt
    · linarith [ht.1]
    · linarith [Real.sin_le_one ((7 / 10 : ℝ) * Real.pi * (x₀ + (1 / 2 - t)))]
    · exfalso; apply hlt; linarith [ht.1]
  have hp₀_le : syntheticTestF3 p₀ ≤ -3 := le_of_tendsto hlim hle_neg3
  linarith

end SyntheticBenchmarks

section GridMetrics

/-- Discrete Mean Absolute Error (MAE) on an evaluation grid $\Xi : \mathrm{Fin}\,N \to X$:
$\mathrm{MAE}(P) = \frac{1}{N} \sum_{k=0}^{N-1} |f(\Xi_k) - P(\Xi_k)|$. -/
noncomputable def gridMAE {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, |f (Ξ k) - P (Ξ k)|

/-- Definitional unfolding of `gridMAE`. -/
theorem gridMAE_def {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMAE Ξ f P = (1 / (N : ℝ)) * ∑ k : Fin N, |f (Ξ k) - P (Ξ k)| := rfl

@[simp, grind =]
theorem gridMAE_apply {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMAE Ξ f P = (1 / (N : ℝ)) * ∑ k : Fin N, |f (Ξ k) - P (Ξ k)| := rfl

/-- Discrete Mean Squared Error (MSE) on an evaluation grid $\Xi : \mathrm{Fin}\,N \to X$:
$\mathrm{MSE}(P) = \frac{1}{N} \sum_{k=0}^{N-1} (f(\Xi_k) - P(\Xi_k))^2$. -/
noncomputable def gridMSE {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, (f (Ξ k) - P (Ξ k)) ^ 2

/-- Definitional unfolding of `gridMSE`. -/
theorem gridMSE_def {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMSE Ξ f P = (1 / (N : ℝ)) * ∑ k : Fin N, (f (Ξ k) - P (Ξ k)) ^ 2 := rfl

@[simp, grind =]
theorem gridMSE_apply {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMSE Ξ f P = (1 / (N : ℝ)) * ∑ k : Fin N, (f (Ξ k) - P (Ξ k)) ^ 2 := rfl

/-- Exact bridge between `gridMAE` and `NeuralNetwork.meanAbsError`. -/
theorem gridMAE_eq_meanAbsError {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMAE Ξ f P = NeuralNetwork.meanAbsError (f ∘ Ξ) (P ∘ Ξ) := by
  rw [gridMAE_def, NeuralNetwork.meanAbsError_def, Fintype.card_fin, one_div, mul_comm,
    div_eq_mul_inv]
  rfl

/-- Exact bridge between `gridMSE` and `NumericalAnalysis.rootMeanSquareError ^ 2`. -/
theorem gridMSE_eq_rootMeanSquareError_sq {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMSE Ξ f P = NumericalAnalysis.rootMeanSquareError (f ∘ Ξ) (P ∘ Ξ) ^ 2 := by
  rw [gridMSE_def, NumericalAnalysis.rootMeanSquareError_sq, Fintype.card_fin, one_div, mul_comm,
    div_eq_mul_inv]
  rfl

/-- Nonnegativity of `gridMAE`. -/
theorem gridMAE_nonneg {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    0 ≤ gridMAE Ξ f P := by
  rw [gridMAE_eq_meanAbsError]
  exact NeuralNetwork.meanAbsError_nonneg (f ∘ Ξ) (P ∘ Ξ)

/-- Nonnegativity of `gridMSE`. -/
theorem gridMSE_nonneg {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    0 ≤ gridMSE Ξ f P := by
  rw [gridMSE_eq_rootMeanSquareError_sq]
  exact sq_nonneg _

/-- For `0 < N`, `gridMAE Ξ f P = 0` if and only if $f$ and $P$ agree at all grid points $\Xi_k$. -/
theorem gridMAE_eq_zero_iff {X : Type*} {N : ℕ} (hN : 0 < N) (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMAE Ξ f P = 0 ↔ ∀ k : Fin N, f (Ξ k) = P (Ξ k) := by
  have hinv : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [gridMAE_def, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- For `0 < N`, `gridMSE Ξ f P = 0` if and only if $f$ and $P$ agree at all grid points $\Xi_k$. -/
theorem gridMSE_eq_zero_iff {X : Type*} {N : ℕ} (hN : 0 < N) (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMSE Ξ f P = 0 ↔ ∀ k : Fin N, f (Ξ k) = P (Ξ k) := by
  have hinv : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [gridMSE_def, mul_eq_zero, or_iff_right hinv,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Cauchy--Schwarz / Jensen comparison between discrete MAE and MSE:
`gridMAE Ξ f P ^ 2 ≤ gridMSE Ξ f P` for every grid size `N`. -/
theorem gridMAE_sq_le_gridMSE {X : Type*} {N : ℕ} (Ξ : Fin N → X) (f P : X → ℝ) :
    gridMAE Ξ f P ^ 2 ≤ gridMSE Ξ f P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [gridMAE_eq_meanAbsError, gridMSE_eq_rootMeanSquareError_sq]
    exact pow_le_pow_left₀ (NeuralNetwork.meanAbsError_nonneg _ _)
      (NeuralNetwork.meanAbsError_le_rootMeanSquareError _ _) 2

end GridMetrics

end Papers.arxiv_2407_10651.VariablyScaledKernel

end
