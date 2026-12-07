module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Rathore, Weimu Lei, Zachary
   Frangella, Lu Lu, Madeleine Udell, "Challenges in Training PINNs: A Loss Landscape
   Perspective", arXiv:2402.01868 (v2), https://arxiv.org/abs/2402.01868. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for PINN Loss Landscapes and Gradient-Damped Newton Descent

This module defines the shared mathematical objects used across the formalization of
`arXiv:2402.01868v2`:

1. **PINN objectives and error metrics**: empirical and population PINN nonlinear least-squares
   objectives (`pinnEmpiricalLoss`, `pinnWeightedEmpiricalLoss`, `pinnPopulationLoss`), condensed
   least-squares objective (`leastSquaresLoss`), stacked residual-boundary map (`stackResidualBc`),
   and relative $\ell_2$ error (`l2RelativeError`).
2. **Differential-geometric and matrix operators**: Jacobian matrix (`jacobianMatrix`), neural
   tangent kernel (`ntkMatrix`), Gauss-Newton matrix (`gaussNewtonMatrix`), empirical and
   population residual/boundary Gauss-Newton matrices (`empiricalResGN`, `empiricalBcGN`,
   `populationResGN`), Hessian matrix (`hessianMatrix`), and damped Hessian (`dampedHessian`).
3. **Landscape conditions and local geometry**: global minimizer set (`minimizerSet`),
   interpolation assumption (`SatisfiesInterpolation`), pointwise and NTK $\mu$-$\mathrm{P\L}^\star$
   conditions (`IsPLStarOn`, `IsNTKPLStarOn`), condition number (`plConditionNumber`),
   matrix-weighted quadratic norms (`weightedNormSq`, `weightedNorm`), local ellipsoid
   (`localEllipsoid`), and smoothness/Lipschitz regularity parameters (`gdRadius`, `regBoundM`,
   `epsLoc`, `localRho`).
4. **Gradient-Damped Newton Descent (Algorithm 1)**: gradient descent iterates (`gdStep`, `gdIter`),
   damped Newton iterates (`dampedNewtonStep`, `dampedNewtonIter`), and two-phase GDND output
   (`gdndOutput`).

## Main declarations

- `Papers.arxiv_2402_01868.pinnEmpiricalLoss`,
  `Papers.arxiv_2402_01868.pinnWeightedEmpiricalLoss`,
  `Papers.arxiv_2402_01868.pinnPopulationLoss`,
  `Papers.arxiv_2402_01868.leastSquaresLoss`,
  `Papers.arxiv_2402_01868.l2RelativeError`
- `Papers.arxiv_2402_01868.jacobianMatrix`,
  `Papers.arxiv_2402_01868.ntkMatrix`,
  `Papers.arxiv_2402_01868.gaussNewtonMatrix`,
  `Papers.arxiv_2402_01868.hessianMatrix`,
  `Papers.arxiv_2402_01868.dampedHessian`
- `Papers.arxiv_2402_01868.SatisfiesInterpolation`,
  `Papers.arxiv_2402_01868.IsPLStarOn`,
  `Papers.arxiv_2402_01868.IsNTKPLStarOn`,
  `Papers.arxiv_2402_01868.plConditionNumber`,
  `Papers.arxiv_2402_01868.localEllipsoid`
- `Papers.arxiv_2402_01868.gdIter`,
  `Papers.arxiv_2402_01868.dampedNewtonIter`,
  `Papers.arxiv_2402_01868.gdndOutput`

## Source correspondence

- `sections/problem_setup.tex` (`\label{eq:gen_pde}`, L2RE):
  `pinnEmpiricalLoss`, `l2RelativeError`.
- `sections/theory.tex`: `gdIter`, `dampedNewtonIter`, `gdndOutput`, `minimizerSet`,
  `SatisfiesInterpolation`, `IsPLStarOn`, `plConditionNumber`.
- `sections/appendix_theory.tex` (Appendices F.1 and G.1-G.3): `pinnWeightedEmpiricalLoss`,
  `pinnPopulationLoss`, `stackResidualBc`, `leastSquaresLoss`, `jacobianMatrix`, `ntkMatrix`,
  `gaussNewtonMatrix`, `empiricalResGN`, `empiricalBcGN`, `populationResGN`, `hessianMatrix`,
  `dampedHessian`, `weightedNorm`, `localEllipsoid`, `gdRadius`, `regBoundM`, `epsLoc`, `localRho`.

## Formalization Notes

None in this module (both the fixed-target `IsPLStarOn` of Definition 7.2 and the uniform NTK
lower-bound predicate `IsNTKPLStarOn` of Liu, Zhu, and Belkin (2022) invoked in Appendices F.4 and
G.3 are defined explicitly; see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01868

open Finset MeasureTheory Matrix Metric Set
open scoped Gradient MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. PINN Objectives, Stacked Residual Maps, and L2 Relative Error -/

/-- General empirical PINN objective
$L(w) = \frac{1}{2 n_{\mathrm{res}}} \sum_i r_{\mathrm{res}}(i, w)^2
+ \frac{1}{2 n_{\mathrm{bc}}} \sum_j r_{\mathrm{bc}}(j, w)^2$
over parameter space `EuclideanSpace ℝ (Fin p)`. -/
def pinnEmpiricalLoss {p nres nbc : ℕ}
    (resTerm : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ)
    (bcTerm : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (2 * (nres : ℝ))) * (∑ i : Fin nres, (resTerm i w) ^ 2) +
    (1 / (2 * (nbc : ℝ))) * (∑ j : Fin nbc, (bcTerm j w) ^ 2)

theorem pinnEmpiricalLoss_def {p nres nbc : ℕ}
    (resTerm : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ)
    (bcTerm : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    pinnEmpiricalLoss resTerm bcTerm w =
      (1 / (2 * (nres : ℝ))) * (∑ i : Fin nres, (resTerm i w) ^ 2) +
        (1 / (2 * (nbc : ℝ))) * (∑ j : Fin nbc, (bcTerm j w) ^ 2) := by rfl

/-- Weighted Dirichlet empirical PINN objective
$L(w) = \frac{1}{2 n_{\mathrm{res}}} \sum_i ((\mathcal{D} u)(x_r^i; w) - f_i)^2
+ \frac{\lambda}{2 n_{\mathrm{bc}}} \sum_j (u(x_b^j; w) - g_j)^2$. -/
def pinnWeightedEmpiricalLoss {p nres nbc : ℕ} (lam : ℝ)
    (duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ) (fVal : Fin nres → ℝ)
    (uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ) (gVal : Fin nbc → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (2 * (nres : ℝ))) * (∑ i : Fin nres, (duVal i w - fVal i) ^ 2) +
    (lam / (2 * (nbc : ℝ))) * (∑ j : Fin nbc, (uBcVal j w - gVal j) ^ 2)

theorem pinnWeightedEmpiricalLoss_def {p nres nbc : ℕ} (lam : ℝ)
    (duVal : Fin nres → EuclideanSpace ℝ (Fin p) → ℝ) (fVal : Fin nres → ℝ)
    (uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ) (gVal : Fin nbc → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    pinnWeightedEmpiricalLoss lam duVal fVal uBcVal gVal w =
      (1 / (2 * (nres : ℝ))) * (∑ i : Fin nres, (duVal i w - fVal i) ^ 2) +
        (lam / (2 * (nbc : ℝ))) * (∑ j : Fin nbc, (uBcVal j w - gVal j) ^ 2) := by rfl

/-- Population PINN objective
$L_\infty(w) = \frac{1}{2}\int (\mathcal{D}[u(\cdot; w)](x) - f(x))^2 \, d\mu(x)
+ \frac{\lambda}{2}\int (u(x; w) - g(x))^2 \, d\sigma(x)$. -/
def pinnPopulationLoss {p : ℕ} {Ω Bdry : Type*} [MeasurableSpace Ω] [MeasurableSpace Bdry]
    (μ : Measure Ω) (σ : Measure Bdry) (lam : ℝ)
    (du : EuclideanSpace ℝ (Fin p) → Ω → ℝ) (f : Ω → ℝ)
    (uBc : EuclideanSpace ℝ (Fin p) → Bdry → ℝ) (g : Bdry → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * (∫ x, (du w x - f x) ^ 2 ∂μ) +
    (lam / 2) * (∫ y, (uBc w y - g y) ^ 2 ∂σ)

theorem pinnPopulationLoss_def {p : ℕ} {Ω Bdry : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Bdry] (μ : Measure Ω) (σ : Measure Bdry) (lam : ℝ)
    (du : EuclideanSpace ℝ (Fin p) → Ω → ℝ) (f : Ω → ℝ)
    (uBc : EuclideanSpace ℝ (Fin p) → Bdry → ℝ) (g : Bdry → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    pinnPopulationLoss μ σ lam du f uBc g w =
      (1 / 2 : ℝ) * (∫ x, (du w x - f x) ^ 2 ∂μ) +
        (lam / 2) * (∫ y, (uBc w y - g y) ^ 2 ∂σ) := by rfl

/-- Condensed nonlinear least-squares loss $L(w) = \frac{1}{2}\|\mathcal{F}(w) - y\|_2^2$. -/
def leastSquaresLoss {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖F w - y‖ ^ 2

theorem leastSquaresLoss_def {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ (Fin p)) :
    leastSquaresLoss F y w = (1 / 2 : ℝ) * ‖F w - y‖ ^ 2 := by rfl

@[simp]
theorem leastSquaresLoss_nonneg {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ (Fin p)) :
    0 ≤ leastSquaresLoss F y w := by
  have hsq : 0 ≤ ‖F w - y‖ ^ 2 := sq_nonneg _
  linarith [leastSquaresLoss_def F y w]

@[simp]
theorem leastSquaresLoss_eq_zero_iff {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ (Fin p)) :
    leastSquaresLoss F y w = 0 ↔ F w = y := by
  rw [leastSquaresLoss_def, mul_eq_zero]
  simp [sub_eq_zero]

/-- Stacking of two Euclidean-valued maps $\mathcal{F}_{\mathrm{res}}$ and
$\mathcal{F}_{\mathrm{bc}}$ into `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
def stackResidualBc {p : ℕ} {ι₁ ι₂ : Type*}
    (Fres : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₁)
    (Fbc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₂)
    (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
  WithLp.toLp 2 (Sum.elim (Fres w).ofLp (Fbc w).ofLp)

theorem stackResidualBc_def {p : ℕ} {ι₁ ι₂ : Type*}
    (Fres : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₁)
    (Fbc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₂)
    (w : EuclideanSpace ℝ (Fin p)) :
    stackResidualBc Fres Fbc w = WithLp.toLp 2 (Sum.elim (Fres w).ofLp (Fbc w).ofLp) := by rfl

@[simp]
theorem stackResidualBc_inl {p : ℕ} {ι₁ ι₂ : Type*}
    (Fres : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₁)
    (Fbc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₂)
    (w : EuclideanSpace ℝ (Fin p)) (i : ι₁) :
    (stackResidualBc Fres Fbc w).ofLp (Sum.inl i) = (Fres w).ofLp i := by rfl

@[simp]
theorem stackResidualBc_inr {p : ℕ} {ι₁ ι₂ : Type*}
    (Fres : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₁)
    (Fbc : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι₂)
    (w : EuclideanSpace ℝ (Fin p)) (j : ι₂) :
    (stackResidualBc Fres Fbc w).ofLp (Sum.inr j) = (Fbc w).ofLp j := by rfl

/-- Relative $\ell_2$ error $\mathrm{L2RE}(y, y') = \sqrt{\|y - y'\|_2^2 / \|y'\|_2^2}$
between prediction vector `y` and ground-truth vector `y'`. -/
def l2RelativeError {ι : Type*} [Fintype ι] (y y' : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (‖y - y'‖ ^ 2 / ‖y'‖ ^ 2)

theorem l2RelativeError_def {ι : Type*} [Fintype ι] (y y' : EuclideanSpace ℝ ι) :
    l2RelativeError y y' = Real.sqrt (‖y - y'‖ ^ 2 / ‖y'‖ ^ 2) := by rfl

@[simp]
theorem l2RelativeError_self {ι : Type*} [Fintype ι] (y' : EuclideanSpace ℝ ι) :
    l2RelativeError y' y' = 0 := by
  simp [l2RelativeError_def]

/-! ### 2. Jacobian, Neural Tangent Kernel, Gauss-Newton, and Hessian Matrices -/

/-- The `ι × Fin p` Jacobian matrix $J_{\mathcal{F}}(w)$ of a map
`F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι` in the standard orthonormal bases. -/
def jacobianMatrix {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) : Matrix ι (Fin p) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    (EuclideanSpace.basisFun ι ℝ).toBasis (fderiv ℝ F w).toLinearMap

theorem jacobianMatrix_def {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) :
    jacobianMatrix F w =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis (fderiv ℝ F w).toLinearMap := by rfl

/-- The `ι × ι` neural tangent kernel matrix
$K_{\mathcal{F}}(w) = J_{\mathcal{F}}(w) J_{\mathcal{F}}(w)^T$. -/
def ntkMatrix {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) : Matrix ι ι ℝ :=
  jacobianMatrix F w * (jacobianMatrix F w)ᵀ

theorem ntkMatrix_def {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) :
    ntkMatrix F w = jacobianMatrix F w * (jacobianMatrix F w)ᵀ := by rfl

/-- The neural tangent kernel matrix is always positive semidefinite. -/
theorem ntkMatrix_posSemidef {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) :
    (ntkMatrix F w).PosSemidef := by
  simpa [ntkMatrix_def] using Matrix.posSemidef_self_mul_conjTranspose (jacobianMatrix F w)

/-- The neural tangent kernel matrix is always symmetric/Hermitian. -/
theorem ntkMatrix_isHermitian {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) :
    (ntkMatrix F w).IsHermitian :=
  (ntkMatrix_posSemidef F w).isHermitian

/-- The `Fin p × Fin p` Gauss-Newton matrix $G(w) = J_{\mathcal{F}}(w)^T J_{\mathcal{F}}(w)$. -/
def gaussNewtonMatrix {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (jacobianMatrix F w)ᵀ * jacobianMatrix F w

theorem gaussNewtonMatrix_def {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) :
    gaussNewtonMatrix F w = (jacobianMatrix F w)ᵀ * jacobianMatrix F w := by rfl

/-- The Gauss-Newton matrix is always positive semidefinite. -/
theorem gaussNewtonMatrix_posSemidef {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) :
    (gaussNewtonMatrix F w).PosSemidef := by
  simpa [gaussNewtonMatrix_def] using Matrix.posSemidef_conjTranspose_mul_self (jacobianMatrix F w)

/-- The Gauss-Newton matrix is always symmetric/Hermitian. -/
theorem gaussNewtonMatrix_isHermitian {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ (Fin p)) :
    (gaussNewtonMatrix F w).IsHermitian :=
  (gaussNewtonMatrix_posSemidef F w).isHermitian

/-- Empirical residual Gauss-Newton matrix
$G_r(w) = \frac{1}{n_{\mathrm{res}}} \sum_{i=1}^{n_{\mathrm{res}}} v_i(w) v_i(w)^T$, where
`dGradU i` represents $\mathcal{D}[\nabla_w u(x_r^i; w)] \in \mathbb{R}^p$. -/
def empiricalResGN {p nres : ℕ} (dGradU : Fin nres → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / (nres : ℝ)) • ∑ i : Fin nres, Matrix.vecMulVec (dGradU i) (dGradU i)

theorem empiricalResGN_def {p nres : ℕ} (dGradU : Fin nres → Fin p → ℝ) :
    empiricalResGN dGradU =
      (1 / (nres : ℝ)) • ∑ i : Fin nres, Matrix.vecMulVec (dGradU i) (dGradU i) := by rfl

/-- Empirical boundary Gauss-Newton matrix
$G_b(w) = \frac{\lambda}{n_{\mathrm{bc}}} \sum_{j=1}^{n_{\mathrm{bc}}} g_j(w) g_j(w)^T$. -/
def empiricalBcGN {p nbc : ℕ} (lam : ℝ) (gradUBc : Fin nbc → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (lam / (nbc : ℝ)) • ∑ j : Fin nbc, Matrix.vecMulVec (gradUBc j) (gradUBc j)

theorem empiricalBcGN_def {p nbc : ℕ} (lam : ℝ) (gradUBc : Fin nbc → Fin p → ℝ) :
    empiricalBcGN lam gradUBc =
      (lam / (nbc : ℝ)) • ∑ j : Fin nbc, Matrix.vecMulVec (gradUBc j) (gradUBc j) := by rfl

/-- Population residual Gauss-Newton matrix
$G_\infty(w) = \int_\Omega \mathcal{D}[\nabla_w u(x; w)]
\mathcal{D}[\nabla_w u(x; w)]^T \, d\mu(x)$. -/
def populationResGN {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (dGradU : Ω → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ x, dGradU x i * dGradU x j ∂μ

theorem populationResGN_def {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (dGradU : Ω → Fin p → ℝ) :
    populationResGN μ dGradU = Matrix.of fun i j ↦ ∫ x, dGradU x i * dGradU x j ∂μ := by rfl

@[simp]
theorem populationResGN_apply {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (dGradU : Ω → Fin p → ℝ) (i j : Fin p) :
    populationResGN μ dGradU i j = ∫ x, dGradU x i * dGradU x j ∂μ := by rfl

/-- The `Fin p × Fin p` Hessian matrix $H_L(w)$ of `L : EuclideanSpace ℝ (Fin p) → ℝ` with respect
to the standard orthonormal basis, extracted from `TauCeti.hessianOperator`. -/
def hessianMatrix {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin p) ℝ).toBasis (TauCeti.hessianOperator L w).toLinearMap

theorem hessianMatrix_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    hessianMatrix L w =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
        (TauCeti.hessianOperator L w).toLinearMap := by rfl

/-- Damped Hessian matrix $H_L(w) + \gamma I_p$. -/
def dampedHessian {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (γ : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  hessianMatrix L w + γ • (1 : Matrix (Fin p) (Fin p) ℝ)

theorem dampedHessian_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (γ : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    dampedHessian L γ w = hessianMatrix L w + γ • (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

/-! ### 3. Interpolation, PŁ* Conditions, Condition Number, and Local Ellipsoids -/

/-- Set of global minimizers
$\mathcal{W}_\star = \{w_\star \in \mathbb{R}^p \mid \forall w, L(w_\star) \le L(w)\}$. -/
def minimizerSet {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {w_star | ∀ w, L w_star ≤ L w}

theorem minimizerSet_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) :
    minimizerSet L = {w_star | ∀ w, L w_star ≤ L w} := by rfl

@[simp]
theorem mem_minimizerSet_iff {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin p)} :
    w_star ∈ minimizerSet L ↔ ∀ w, L w_star ≤ L w := by rfl

/-- **Assumption 7.1 (Interpolation)**: every global minimizer $w_\star \in \mathcal{W}_\star$
achieves zero training loss $L(w_\star) = 0$. -/
def SatisfiesInterpolation {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  ∀ w_star ∈ minimizerSet L, L w_star = 0

theorem satisfiesInterpolation_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) :
    SatisfiesInterpolation L = (∀ w_star ∈ minimizerSet L, L w_star = 0) := by rfl

@[simp]
theorem satisfiesInterpolation_iff {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ} :
    SatisfiesInterpolation L ↔ ∀ w_star ∈ minimizerSet L, L w_star = 0 := by rfl

/-- **Definition 7.2 ($\mu$-$\mathrm{P\L}^\star$ condition)**: on a subset
$\mathcal{S} \subseteq \mathbb{R}^p$, $0 < \mu$ and $L(w) \le \|\nabla L(w)\|^2 / (2\mu)$ for all
$w \in \mathcal{S}$. -/
def IsPLStarOn {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (μ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) : Prop :=
  0 < μ ∧ ∀ w ∈ S, L w ≤ ‖∇ L w‖ ^ 2 / (2 * μ)

theorem isPLStarOn_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (μ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) :
    IsPLStarOn L μ S = (0 < μ ∧ ∀ w ∈ S, L w ≤ ‖∇ L w‖ ^ 2 / (2 * μ)) := by rfl

@[simp]
theorem isPLStarOn_iff {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ} {μ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin p))} :
    IsPLStarOn L μ S ↔ 0 < μ ∧ ∀ w ∈ S, L w ≤ ‖∇ L w‖ ^ 2 / (2 * μ) := by rfl

/-- Uniform tangent-kernel $\mu$-$\mathrm{P\L}^\star$ condition of Liu, Zhu, and Belkin (2022):
$0 < \mu$ and $K_{\mathcal{F}}(w) \succeq \mu I$ (equivalently
$\lambda_{\min}(K_{\mathcal{F}}(w)) \ge \mu$) for every $w \in \mathcal{S}$. -/
def IsNTKPLStarOn {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι) (μ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) : Prop :=
  0 < μ ∧ ∀ w ∈ S, (ntkMatrix F w - μ • (1 : Matrix ι ι ℝ)).PosSemidef

theorem isNTKPLStarOn_def {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι) (μ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) :
    IsNTKPLStarOn F μ S =
      (0 < μ ∧ ∀ w ∈ S, (ntkMatrix F w - μ • (1 : Matrix ι ι ℝ)).PosSemidef) := by rfl

@[simp]
theorem isNTKPLStarOn_iff {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {μ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin p))} :
    IsNTKPLStarOn F μ S ↔
      0 < μ ∧ ∀ w ∈ S, (ntkMatrix F w - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by rfl

/-- **Definition 7.3 (Condition number for $\mathrm{P\L}^\star$ loss functions)**:
$\kappa_L(\mathcal{S}) = (\sup_{w \in \mathcal{S}} \|H_L(w)\|) / \mu$, where $\|H_L(w)\|$ is the
Euclidean spectral operator norm. -/
def plConditionNumber {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (μ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) : ℝ :=
  sSup ((fun w ↦ ‖hessianMatrix L w‖) '' S) / μ

theorem plConditionNumber_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (μ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin p))) :
    plConditionNumber L μ S = sSup ((fun w ↦ ‖hessianMatrix L w‖) '' S) / μ := by rfl

/-- Squared quadratic form $\|v\|_P^2 = v^T P v$ associated with a `Fin p × Fin p` matrix `P`. -/
def weightedNormSq {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  v.ofLp ⬝ᵥ (P *ᵥ v.ofLp)

theorem weightedNormSq_def {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    weightedNormSq P v = v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) := by rfl

@[simp]
theorem weightedNormSq_zero {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) :
    weightedNormSq P 0 = 0 := by
  simp [weightedNormSq_def]

/-- Matrix-weighted seminorm/norm $\|v\|_P = \sqrt{v^T P v}$. -/
def weightedNorm {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.sqrt (weightedNormSq P v)

theorem weightedNorm_def {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    weightedNorm P v = Real.sqrt (weightedNormSq P v) := by rfl

@[simp]
theorem weightedNorm_zero {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) :
    weightedNorm P 0 = 0 := by
  simp [weightedNorm_def]

@[simp]
theorem weightedNorm_nonneg {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    0 ≤ weightedNorm P v :=
  Real.sqrt_nonneg _

/-- Local ellipsoid
$\mathcal{N}_r(w_\star) =
  \{w \in \mathbb{R}^p \mid \|w - w_\star\|_{H_L(w_\star) + \mu I} \le r\}$. -/
def localEllipsoid {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (μ : ℝ)
    (w_star : EuclideanSpace ℝ (Fin p)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {w | weightedNorm (dampedHessian L μ w_star) (w - w_star) ≤ r}

theorem localEllipsoid_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (μ : ℝ)
    (w_star : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    localEllipsoid L μ w_star r =
      {w | weightedNorm (dampedHessian L μ w_star) (w - w_star) ≤ r} := by rfl

@[simp]
theorem mem_localEllipsoid_iff {p : ℕ} {L : EuclideanSpace ℝ (Fin p) → ℝ} {μ : ℝ}
    {w_star : EuclideanSpace ℝ (Fin p)} {r : ℝ} {w : EuclideanSpace ℝ (Fin p)} :
    w ∈ localEllipsoid L μ w_star r ↔
      weightedNorm (dampedHessian L μ w_star) (w - w_star) ≤ r := by rfl

/-- Gradient-descent confinement radius $R = 2\sqrt{2 \beta_L L(w_0)} / \mu$ from Theorem G.2. -/
def gdRadius (βL μ lossInit : ℝ) : ℝ :=
  2 * Real.sqrt (2 * βL * lossInit) / μ

theorem gdRadius_def (βL μ lossInit : ℝ) :
    gdRadius βL μ lossInit = 2 * Real.sqrt (2 * βL * lossInit) / μ := by rfl

/-- Combined regularity constant $M = \max\{\mathcal{L}_{H_L}, \mathcal{L}_{J_{\mathcal{F}}},
\mathcal{L}_{\mathcal{F}} \mathcal{L}_{J_{\mathcal{F}}}, 1\}$ from Appendix G.2. -/
def regBoundM (lipHess lipJac lipF : ℝ) : ℝ :=
  max (max lipHess lipJac) (max (lipF * lipJac) 1)

theorem regBoundM_def (lipHess lipJac lipF : ℝ) :
    regBoundM lipHess lipJac lipF = max (max lipHess lipJac) (max (lipF * lipJac) 1) := by rfl

/-- The combined regularity bound `regBoundM` is always at least `1`. -/
theorem one_le_regBoundM (lipHess lipJac lipF : ℝ) :
    1 ≤ regBoundM lipHess lipJac lipF :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Local Damped-Newton neighborhood radius
$\varepsilon_{\mathrm{loc}} = \varepsilon \mu^{3/2} / (4 M)$. -/
def epsLoc (ε μ M : ℝ) : ℝ :=
  ε * μ ^ ((3 : ℝ) / 2) / (4 * M)

theorem epsLoc_def (ε μ M : ℝ) :
    epsLoc ε μ M = ε * μ ^ ((3 : ℝ) / 2) / (4 * M) := by rfl

/-- Target warm-start radius $\rho = \min\{\varepsilon_{\mathrm{loc}} / (19 \sqrt{\beta_L / \mu}),
\sqrt{\mu} R, R\}$ from Corollary G.4. -/
def localRho (eps_loc βL μ R : ℝ) : ℝ :=
  min (eps_loc / (19 * Real.sqrt (βL / μ))) (min (Real.sqrt μ * R) R)

theorem localRho_def (eps_loc βL μ R : ℝ) :
    localRho eps_loc βL μ R =
      min (eps_loc / (19 * Real.sqrt (βL / μ))) (min (Real.sqrt μ * R) R) := by rfl

/-- **Assumption G.1 (`assp:loss_reg`)**: $\mathcal{F}$ is globally
$\mathcal{L}_{\mathcal{F}}$-Lipschitz and $L$ has $\beta_L$-Lipschitz gradient on
`EuclideanSpace ℝ (Fin p)`. -/
def HasLossRegularity {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (L : EuclideanSpace ℝ (Fin p) → ℝ) (lipF βL : ℝ) : Prop :=
  0 ≤ lipF ∧ 0 < βL ∧
    (∀ w w', ‖F w - F w'‖ ≤ lipF * ‖w - w'‖) ∧
    (∀ w, DifferentiableAt ℝ L w) ∧
    (∀ w w', ‖∇ L w - ∇ L w'‖ ≤ βL * ‖w - w'‖)

theorem hasLossRegularity_def {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι)
    (L : EuclideanSpace ℝ (Fin p) → ℝ) (lipF βL : ℝ) :
    HasLossRegularity F L lipF βL =
      (0 ≤ lipF ∧ 0 < βL ∧
        (∀ w w', ‖F w - F w'‖ ≤ lipF * ‖w - w'‖) ∧
        (∀ w, DifferentiableAt ℝ L w) ∧
        (∀ w w', ‖∇ L w - ∇ L w'‖ ≤ βL * ‖w - w'‖)) := by rfl

/-! ### 4. Gradient-Damped Newton Descent (Algorithm 1, `alg-GDND`) -/

/-- One gradient-descent step $w - \eta \nabla L(w)$. -/
def gdStep {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  w - η • ∇ L w

theorem gdStep_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    gdStep L η w = w - η • ∇ L w := by rfl

/-- Phase I of Algorithm 1 (`alg-GDND`): $k$-step gradient descent iteration starting from `w₀`. -/
def gdIter {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => w₀
  | k + 1 => gdStep L η (gdIter L η w₀ k)

@[simp]
theorem gdIter_zero {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin p)) :
    gdIter L η w₀ 0 = w₀ := by rfl

@[simp]
theorem gdIter_succ {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (η : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    gdIter L η w₀ (k + 1) = gdStep L η (gdIter L η w₀ k) := by rfl

/-- One damped-Newton step
$\tilde w - \eta_{\mathrm{DN}} (H_L(\tilde w) + \gamma I)^{-1} \nabla L(\tilde w)$. -/
def dampedNewtonStep {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (ηDN γ : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  w - ηDN • WithLp.toLp 2 ((dampedHessian L γ w)⁻¹ *ᵥ (∇ L w).ofLp)

theorem dampedNewtonStep_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (ηDN γ : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    dampedNewtonStep L ηDN γ w =
      w - ηDN • WithLp.toLp 2 ((dampedHessian L γ w)⁻¹ *ᵥ (∇ L w).ofLp) := by rfl

/-- Phase II of Algorithm 1 (`alg-GDND`): $k$-step damped Newton iteration starting from `wLoc`. -/
def dampedNewtonIter {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (ηDN γ : ℝ)
    (wLoc : EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => wLoc
  | k + 1 => dampedNewtonStep L ηDN γ (dampedNewtonIter L ηDN γ wLoc k)

@[simp]
theorem dampedNewtonIter_zero {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (ηDN γ : ℝ)
    (wLoc : EuclideanSpace ℝ (Fin p)) :
    dampedNewtonIter L ηDN γ wLoc 0 = wLoc := by rfl

@[simp]
theorem dampedNewtonIter_succ {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ) (ηDN γ : ℝ)
    (wLoc : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    dampedNewtonIter L ηDN γ wLoc (k + 1) =
      dampedNewtonStep L ηDN γ (dampedNewtonIter L ηDN γ wLoc k) := by rfl

/-- Full Gradient-Damped Newton Descent (`alg-GDND`): runs `kGD` steps of gradient descent with
learning rate `ηGD`, followed by `kDN` steps of damped Newton with learning rate `ηDN` and
damping parameter `γ`. -/
def gdndOutput {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (kGD : ℕ) (ηGD : ℝ) (kDN : ℕ) (ηDN γ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  dampedNewtonIter L ηDN γ (gdIter L ηGD w₀ kGD) kDN

theorem gdndOutput_def {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (kGD : ℕ) (ηGD : ℝ) (kDN : ℕ) (ηDN γ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin p)) :
    gdndOutput L kGD ηGD kDN ηDN γ w₀ =
      dampedNewtonIter L ηDN γ (gdIter L ηGD w₀ kGD) kDN := by rfl

end Papers.arxiv_2402_01868
