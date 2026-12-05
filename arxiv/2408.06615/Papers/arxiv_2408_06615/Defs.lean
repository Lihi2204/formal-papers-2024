module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Distributions.HilbertGaussian
public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
public import TauCeti.Probability.Distributions.Mixture.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Gaussian Mixture Taylor Approximations of Risk Measures

Core definitions and algebraic/measure-theoretic interfaces for D. Luo, J. Chen, P. Chen, and
O. Ghattas, *Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
Gaussian random field inputs* (`arXiv:2408.06615v1`), built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` Gaussian, mixture, operator-trace, total-variation, and risk-measure carriers.

## Main declarations

* `Papers.«arxiv-2408.06615».linearTaylorApprox`, `Papers.«arxiv-2408.06615».quadTaylorApprox`:
  first- and second-order Hilbert-space Taylor approximations of a quantity of interest $Q$.
* `Papers.«arxiv-2408.06615».covPrecondHessian`, `Papers.«arxiv-2408.06615».matrixPrecondHessian`:
  covariance-preconditioned Hessian operators $\mathcal{C}^{1/2} H \mathcal{C}^{1/2}$.
* `Papers.«arxiv-2408.06615».pdeLagrangian`, `Papers.«arxiv-2408.06615».pdeHessianLagrangian`:
  first- and second-order PDE-constrained Lagrangian functionals $\mathcal{L}(u, m, v)$ and
  $\mathcal{L}_H(u, m, v, \hat{u}, \hat{m}, \hat{v})$.
* `Papers.«arxiv-2408.06615».mixtureTaylorMean`, `Papers.«arxiv-2408.06615».linearMixtureMean`,
  `Papers.«arxiv-2408.06615».quadMixtureMean`, `Papers.«arxiv-2408.06615».mixtureTaylorVar`,
  `Papers.«arxiv-2408.06615».mixtureTaylorCVaRObj`, `Papers.«arxiv-2408.06615».mixtureTaylorCVaR`,
  `Papers.«arxiv-2408.06615».saaCVaRObj`, `Papers.«arxiv-2408.06615».saaCVaR`,
  `Papers.«arxiv-2408.06615».saaCVaRObjLiteral`, `Papers.«arxiv-2408.06615».saaCVaRLiteral`,
  `Papers.«arxiv-2408.06615».mixtureSaaCVaRObj`, `Papers.«arxiv-2408.06615».mixtureSaaCVaR`:
  Gaussian mixture Taylor estimators and sample-average approximation (SAA) CVaR estimators.
* `Papers.«arxiv-2408.06615».lowRankQuadTaylorApprox`,
  `Papers.«arxiv-2408.06615».lowRankQuadSampleRV`,
  `Papers.«arxiv-2408.06615».lowRankQuadSampleRVLiteral`: low-rank quadratic Taylor approximation
  and its standard-normal sampling representation (repaired and literal source forms).
* `Papers.«arxiv-2408.06615».unifGridMean`, `Papers.«arxiv-2408.06615».unifGridStdDev`,
  `Papers.«arxiv-2408.06615».unifGridVar`, `Papers.«arxiv-2408.06615».unifGridWeights`,
  `Papers.«arxiv-2408.06615».unifGridMixture`, `Papers.«arxiv-2408.06615».unifGridMixturePDFReal`:
  constructive one-dimensional midpoint Gaussian mixture on $(-L, L)$ with uniform component
  standard deviation $\sigma_N = N^{-p}$.
* `Papers.«arxiv-2408.06615».dirDecompMeanPhi`, `Papers.«arxiv-2408.06615».dirDecompCovPhi`,
  `Papers.«arxiv-2408.06615».pseudoEigenvalue`, `Papers.«arxiv-2408.06615».dirDecompMeanPsi`,
  `Papers.«arxiv-2408.06615».dirDecompCovPsi`, `Papers.«arxiv-2408.06615».dirDecompMixturePhi`,
  `Papers.«arxiv-2408.06615».hilbertDirDecompMean`, `Papers.«arxiv-2408.06615».hilbertDirDecompCov`:
  one-directional Gaussian mixture decompositions along Karhunen–Loève and arbitrary directions.
* `Papers.«arxiv-2408.06615».kleTensorWeights`, `Papers.«arxiv-2408.06615».kleTensorMean`,
  `Papers.«arxiv-2408.06615».kleTensorCov`, `Papers.«arxiv-2408.06615».kleTensorMixture`,
  `Papers.«arxiv-2408.06615».replaceMixtureComponent`: multi-direction tensor-product Karhunen–Loève
  Gaussian mixtures and single-component recursive mixture replacement.

## Source correspondence

* `taylorgm_main.tex` Sections 2–5 (`\label{sec:forward_uq}`, `\label{sec:taylorgm}`,
  `\label{sec:gm}`, `\label{sec:analysis}`), `appendix_low_rank_quad.tex`
  (`\label{sec:appendix_sampling}`), and `appendix_proofs.tex` (`\label{appendix:proofs}`) of
  `arXiv:2408.06615v1`.

## Formalization notes

* In `taylorgm_main.tex` Section 3.1.1 (lines 320–324) and `appendix_low_rank_quad.tex` lines 69
  and 73–75, the low-rank quadratic sampling expression omits the square on $\langle g, \phi_j
  \rangle_{\mathcal{M}}$ inside the residual variance radical (derived with the square at
  `appendix_low_rank_quad.tex` line 63) and omits the factor $1/2$ on $\lambda_j y_j^2$ (derived
  with $1/2$ at `appendix_low_rank_quad.tex` line 46). Both the repaired form `lowRankQuadSampleRV`
  and the literal form `lowRankQuadSampleRVLiteral` are defined here.
* In `taylorgm_main.tex` Section 3.1.1 (line 332), the single-Gaussian quadratic SAA CVaR display
  omits $(1 - \alpha)^{-1}$ multiplying the sample excess-loss average; both `saaCVaRObj` and
  `saaCVaRObjLiteral` are defined here. See `Papers/arxiv-2408.06615/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### Section 2: Taylor approximations and PDE Lagrangian on Hilbert spaces -/

section HilbertTaylor

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- First-order (linear) Taylor approximation $Q_{\mathrm{lin}}(m) = Q(\bar{m}) +
\langle g, m - \bar{m} \rangle_{\mathcal{M}}$ of a quantity of interest $Q : M \to \mathbb{R}$
expanded at $\bar{m}$ with gradient vector $g \in M$. -/
def linearTaylorApprox (Q : M → ℝ) (mBar g m : M) : ℝ :=
  Q mBar + ⟪g, m - mBar⟫

theorem linearTaylorApprox_def (Q : M → ℝ) (mBar g : M) :
    linearTaylorApprox Q mBar g = fun m ↦ Q mBar + ⟪g, m - mBar⟫ := by rfl

@[simp, grind =]
theorem linearTaylorApprox_apply (Q : M → ℝ) (mBar g m : M) :
    linearTaylorApprox Q mBar g m = Q mBar + ⟪g, m - mBar⟫ := by rfl

/-- Evaluating the linear Taylor approximation at the expansion point $\bar{m}$ recovers
$Q(\bar{m})$. -/
theorem linearTaylorApprox_self (Q : M → ℝ) (mBar g : M) :
    linearTaylorApprox Q mBar g mBar = Q mBar := by
  simp [linearTaylorApprox_apply]

/-- Second-order (quadratic) Taylor approximation
$Q_{\mathrm{quad}}(m) = Q(\bar{m}) + \langle g, m - \bar{m} \rangle_{\mathcal{M}} +
\frac{1}{2}\langle H_2(m - \bar{m}), m - \bar{m} \rangle_{\mathcal{M}}$ expanded at $\bar{m}$ with
gradient $g \in M$ and Hessian operator $H_2 : M \to_L[\mathbb{R}] M$. -/
def quadTaylorApprox (Q : M → ℝ) (mBar g : M) (H2 : M →L[ℝ] M) (m : M) : ℝ :=
  Q mBar + ⟪g, m - mBar⟫ + (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫

theorem quadTaylorApprox_def (Q : M → ℝ) (mBar g : M) (H2 : M →L[ℝ] M) :
    quadTaylorApprox Q mBar g H2 =
      fun m ↦ Q mBar + ⟪g, m - mBar⟫ + (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫ := by rfl

@[simp, grind =]
theorem quadTaylorApprox_apply (Q : M → ℝ) (mBar g : M) (H2 : M →L[ℝ] M) (m : M) :
    quadTaylorApprox Q mBar g H2 m =
      Q mBar + ⟪g, m - mBar⟫ + (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫ := by rfl

/-- Evaluating the quadratic Taylor approximation at the expansion point $\bar{m}$ recovers
$Q(\bar{m})$. -/
theorem quadTaylorApprox_self (Q : M → ℝ) (mBar g : M) (H2 : M →L[ℝ] M) :
    quadTaylorApprox Q mBar g H2 mBar = Q mBar := by
  simp [quadTaylorApprox_apply]

/-- When the Hessian operator is zero, the quadratic Taylor approximation reduces to the linear
Taylor approximation. -/
theorem quadTaylorApprox_zero_hessian (Q : M → ℝ) (mBar g m : M) :
    quadTaylorApprox Q mBar g 0 m = linearTaylorApprox Q mBar g m := by
  simp [quadTaylorApprox_apply, linearTaylorApprox_apply]

/-- Covariance-preconditioned Hessian operator $\mathcal{H} = \mathcal{C}^{1/2} H_2
\mathcal{C}^{1/2}$ on a Hilbert space $M$, given a square-root operator `Csqrt` and Hessian
operator `H2`. -/
def covPrecondHessian (Csqrt H2 : M →L[ℝ] M) : M →L[ℝ] M :=
  Csqrt ∘L H2 ∘L Csqrt

theorem covPrecondHessian_def (Csqrt H2 : M →L[ℝ] M) :
    covPrecondHessian Csqrt H2 = Csqrt ∘L H2 ∘L Csqrt := by rfl

@[simp, grind =]
theorem covPrecondHessian_apply (Csqrt H2 : M →L[ℝ] M) (x : M) :
    covPrecondHessian Csqrt H2 x = Csqrt (H2 (Csqrt x)) := by rfl

/-- Finite-dimensional covariance-preconditioned Hessian matrix
$\mathcal{H} = \mathcal{C}^{1/2} H_2 \mathcal{C}^{1/2}$ using the positive semidefinite matrix
square root `CFC.sqrt C`. -/
def matrixPrecondHessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C H2 : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt C * H2 * CFC.sqrt C

theorem matrixPrecondHessian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C H2 : Matrix ι ι ℝ) :
    matrixPrecondHessian C H2 = CFC.sqrt C * H2 * CFC.sqrt C := by rfl

@[simp, grind =]
theorem matrixPrecondHessian_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C H2 : Matrix ι ι ℝ) (i j : ι) :
    matrixPrecondHessian C H2 i j = (CFC.sqrt C * H2 * CFC.sqrt C) i j := by rfl

end HilbertTaylor

section PdeLagrangian

variable {U M V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- PDE-constrained Lagrangian functional $\mathcal{L}(u, m, v) = q(u, m) + \langle \mathcal{R}(u,
m), v \rangle_V$ for state $u \in U$, parameter $m \in M$, and adjoint variable $v \in V$. -/
def pdeLagrangian (q : U → M → ℝ) (R : U → M → V) (u : U) (m : M) (v : V) : ℝ :=
  q u m + ⟪R u m, v⟫

theorem pdeLagrangian_def (q : U → M → ℝ) (R : U → M → V) :
    pdeLagrangian q R = fun u m v ↦ q u m + ⟪R u m, v⟫ := by rfl

@[simp, grind =]
theorem pdeLagrangian_apply (q : U → M → ℝ) (R : U → M → V) (u : U) (m : M) (v : V) :
    pdeLagrangian q R u m v = q u m + ⟪R u m, v⟫ := by rfl

/-- Second-order PDE-constrained Hessian Lagrangian functional
$\mathcal{L}_H(u, m, v, \hat{u}, \hat{m}, \hat{v}) = D_u \mathcal{L}(u, m, v)(\hat{u}) +
D_v \mathcal{L}(u, m, v)(\hat{v}) + D_m \mathcal{L}(u, m, v)(\hat{m})$ for state $u \in U$,
parameter $m \in M$, adjoint variable $v \in V$, incremental state $\hat{u} \in U$, parameter
direction $\hat{m} \in M$, and incremental adjoint variable $\hat{v} \in V$. -/
def pdeHessianLagrangian [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (q : U → M → ℝ) (R : U → M → V) (u : U) (m : M) (v : V)
    (u_hat : U) (m_hat : M) (v_hat : V) : ℝ :=
  fderiv ℝ (fun u' ↦ pdeLagrangian q R u' m v) u u_hat +
    fderiv ℝ (fun v' ↦ pdeLagrangian q R u m v') v v_hat +
    fderiv ℝ (fun m' ↦ pdeLagrangian q R u m' v) m m_hat

theorem pdeHessianLagrangian_def [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (q : U → M → ℝ) (R : U → M → V) :
    pdeHessianLagrangian q R = fun u m v u_hat m_hat v_hat ↦
      fderiv ℝ (fun u' ↦ pdeLagrangian q R u' m v) u u_hat +
        fderiv ℝ (fun v' ↦ pdeLagrangian q R u m v') v v_hat +
        fderiv ℝ (fun m' ↦ pdeLagrangian q R u m' v) m m_hat := by rfl

@[simp, grind =]
theorem pdeHessianLagrangian_apply [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    (q : U → M → ℝ) (R : U → M → V) (u : U) (m : M) (v : V)
    (u_hat : U) (m_hat : M) (v_hat : V) :
    pdeHessianLagrangian q R u m v u_hat m_hat v_hat =
      fderiv ℝ (fun u' ↦ pdeLagrangian q R u' m v) u u_hat +
        fderiv ℝ (fun v' ↦ pdeLagrangian q R u m v') v v_hat +
        fderiv ℝ (fun m' ↦ pdeLagrangian q R u m' v) m m_hat := by rfl

end PdeLagrangian

/-! ### Section 3: Mixture Taylor estimators for mean, variance, CVaR, and low-rank sampling -/

section MixtureEstimators

variable {κ E M : Type*} [Fintype κ] [MeasurableSpace E]

/-- General $s$-th order Gaussian mixture Taylor expectation estimator
$\widehat{Q}_{s,\mathrm{GM}} = \sum_i w_i \mathbb{E}_{\nu_i}[Q_{s,i}]$. -/
def mixtureTaylorMean (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) (Qs : κ → E → ℝ) : ℝ :=
  ∑ i, (p.weights i : ℝ) * ∫ m, Qs i m ∂ν i

theorem mixtureTaylorMean_def (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) (Qs : κ → E → ℝ) :
    mixtureTaylorMean p ν Qs = ∑ i, (p.weights i : ℝ) * ∫ m, Qs i m ∂ν i := by rfl

/-- Analytic linear Gaussian mixture Taylor expectation estimator
$\widehat{Q}_{\mathrm{lin},\mathrm{GM}} = \sum_i w_i Q(\bar{m}_i)$. -/
def linearMixtureMean (p : StdSimplex ℝ≥0 κ) (Q : M → ℝ) (mBar : κ → M) : ℝ :=
  ∑ i, (p.weights i : ℝ) * Q (mBar i)

theorem linearMixtureMean_def (p : StdSimplex ℝ≥0 κ) (Q : M → ℝ) (mBar : κ → M) :
    linearMixtureMean p Q mBar = ∑ i, (p.weights i : ℝ) * Q (mBar i) := by rfl

/-- Analytic quadratic Gaussian mixture Taylor expectation estimator
$\widehat{Q}_{\mathrm{quad},\mathrm{GM}} = \sum_i w_i (Q(\bar{m}_i) + \frac{1}{2}\mathrm{Tr}
(\mathcal{H}_i))$. -/
def quadMixtureMean (p : StdSimplex ℝ≥0 κ) (Q : M → ℝ) (mBar : κ → M) (trH : κ → ℝ) : ℝ :=
  ∑ i, (p.weights i : ℝ) * (Q (mBar i) + (1 / 2 : ℝ) * trH i)

theorem quadMixtureMean_def (p : StdSimplex ℝ≥0 κ) (Q : M → ℝ) (mBar : κ → M) (trH : κ → ℝ) :
    quadMixtureMean p Q mBar trH =
      ∑ i, (p.weights i : ℝ) * (Q (mBar i) + (1 / 2 : ℝ) * trH i) := by rfl

/-- General $s$-th order Gaussian mixture Taylor variance estimator
$\widehat{V}_{s,\mathrm{GM}} = \sum_i w_i \mathbb{E}_{\nu_i}[Q_{s,i}^2] -
\widehat{Q}_{s,\mathrm{GM}}^2$. -/
def mixtureTaylorVar (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) (Qs : κ → E → ℝ) : ℝ :=
  (∑ i, (p.weights i : ℝ) * ∫ m, (Qs i m) ^ 2 ∂ν i) - (mixtureTaylorMean p ν Qs) ^ 2

theorem mixtureTaylorVar_def (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) (Qs : κ → E → ℝ) :
    mixtureTaylorVar p ν Qs =
      (∑ i, (p.weights i : ℝ) * ∫ m, (Qs i m) ^ 2 ∂ν i) - (mixtureTaylorMean p ν Qs) ^ 2 := by rfl

/-- Rockafellar–Uryasev variational objective for the $s$-th order Gaussian mixture Taylor CVaR
estimator: $g(t) = t + \frac{1}{1-\alpha} \sum_i w_i \mathbb{E}_{\nu_i}[(Q_{s,i} - t)^+]$. -/
def mixtureTaylorCVaRObj (α : ℝ) (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    (Qs : κ → E → ℝ) (t : ℝ) : ℝ :=
  t + (1 - α)⁻¹ * ∑ i, (p.weights i : ℝ) * ∫ m, max (Qs i m - t) 0 ∂ν i

theorem mixtureTaylorCVaRObj_def (α : ℝ) (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    (Qs : κ → E → ℝ) :
    mixtureTaylorCVaRObj α p ν Qs =
      fun t ↦ t + (1 - α)⁻¹ * ∑ i, (p.weights i : ℝ) * ∫ m, max (Qs i m - t) 0 ∂ν i := by rfl

@[simp, grind =]
theorem mixtureTaylorCVaRObj_apply (α : ℝ) (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    (Qs : κ → E → ℝ) (t : ℝ) :
    mixtureTaylorCVaRObj α p ν Qs t =
      t + (1 - α)⁻¹ * ∑ i, (p.weights i : ℝ) * ∫ m, max (Qs i m - t) 0 ∂ν i := by rfl

/-- Gaussian mixture Taylor CVaR estimator $(\widehat{C}_\alpha)_{s,\mathrm{GM}} =
\inf_{t \in \mathbb{R}} g(t)$ of order $s$. -/
def mixtureTaylorCVaR (α : ℝ) (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    (Qs : κ → E → ℝ) : ℝ :=
  sInf (Set.range (mixtureTaylorCVaRObj α p ν Qs))

theorem mixtureTaylorCVaR_def (α : ℝ) (p : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    (Qs : κ → E → ℝ) :
    mixtureTaylorCVaR α p ν Qs = sInf (Set.range (mixtureTaylorCVaRObj α p ν Qs)) := by rfl

end MixtureEstimators

section EmpiricalSAA

/-- Single-Gaussian Rockafellar–Uryasev sample-average approximation (SAA) CVaR objective
$g_M(t) = t + (1 - \alpha)^{-1} M^{-1} \sum_{j=1}^M (q_j - t)^+$ for $M$ scalar samples
$q : \mathrm{Fin}\, M \to \mathbb{R}$ and confidence level $\alpha \in (0, 1)$. -/
def saaCVaRObj {M : ℕ} (α : ℝ) (q : Fin M → ℝ) (t : ℝ) : ℝ :=
  t + (1 - α)⁻¹ * ((M : ℝ)⁻¹ * ∑ j : Fin M, max (q j - t) 0)

theorem saaCVaRObj_def {M : ℕ} (α : ℝ) (q : Fin M → ℝ) :
    saaCVaRObj α q = fun t ↦ t + (1 - α)⁻¹ * ((M : ℝ)⁻¹ * ∑ j : Fin M, max (q j - t) 0) := by
  rfl

@[simp, grind =]
theorem saaCVaRObj_apply {M : ℕ} (α : ℝ) (q : Fin M → ℝ) (t : ℝ) :
    saaCVaRObj α q t = t + (1 - α)⁻¹ * ((M : ℝ)⁻¹ * ∑ j : Fin M, max (q j - t) 0) := by
  rfl

/-- Single-Gaussian SAA CVaR estimator
$(\widehat{C}_\alpha)_{\mathrm{quad}} = \inf_{t \in \mathbb{R}} g_M(t)$ for samples
$q : \mathrm{Fin}\, M \to \mathbb{R}$. -/
def saaCVaR {M : ℕ} (α : ℝ) (q : Fin M → ℝ) : ℝ :=
  sInf (Set.range (saaCVaRObj α q))

theorem saaCVaR_def {M : ℕ} (α : ℝ) (q : Fin M → ℝ) :
    saaCVaR α q = sInf (Set.range (saaCVaRObj α q)) := by rfl

/-- Literal source objective $t + M^{-1} \sum_{j=1}^M (q_j - t)^+$ printed in Section 3.1.1
(`taylorgm_main.tex:332`), omitting the factor $(1 - \alpha)^{-1}$. -/
def saaCVaRObjLiteral {M : ℕ} (q : Fin M → ℝ) (t : ℝ) : ℝ :=
  t + (M : ℝ)⁻¹ * ∑ j : Fin M, max (q j - t) 0

theorem saaCVaRObjLiteral_def {M : ℕ} (q : Fin M → ℝ) :
    saaCVaRObjLiteral q = fun t ↦ t + (M : ℝ)⁻¹ * ∑ j : Fin M, max (q j - t) 0 := by rfl

@[simp, grind =]
theorem saaCVaRObjLiteral_apply {M : ℕ} (q : Fin M → ℝ) (t : ℝ) :
    saaCVaRObjLiteral q t = t + (M : ℝ)⁻¹ * ∑ j : Fin M, max (q j - t) 0 := by rfl

/-- Literal infimum $\inf_{t \in \mathbb{R}} (t + M^{-1} \sum_{j=1}^M (q_j - t)^+)$ of
`saaCVaRObjLiteral`. -/
def saaCVaRLiteral {M : ℕ} (q : Fin M → ℝ) : ℝ :=
  sInf (Set.range (saaCVaRObjLiteral q))

theorem saaCVaRLiteral_def {M : ℕ} (q : Fin M → ℝ) :
    saaCVaRLiteral q = sInf (Set.range (saaCVaRObjLiteral q)) := by rfl

/-- Gaussian mixture quadratic SAA CVaR objective
$t + (1 - \alpha)^{-1} \sum_{i} w_i M_i^{-1} \sum_{j=1}^{M_i} (q_{i,j} - t)^+$
matching Section 3.1.2 (`taylorgm_main.tex:381–385`). -/
def mixtureSaaCVaRObj {κ : Type*} [Fintype κ] (α : ℝ) (p : StdSimplex ℝ≥0 κ) (M : κ → ℕ)
    (q : ∀ i : κ, Fin (M i) → ℝ) (t : ℝ) : ℝ :=
  t + (1 - α)⁻¹ * ∑ i : κ,
    (p.weights i : ℝ) * ((M i : ℝ)⁻¹ * ∑ j : Fin (M i), max (q i j - t) 0)

theorem mixtureSaaCVaRObj_def {κ : Type*} [Fintype κ] (α : ℝ) (p : StdSimplex ℝ≥0 κ) (M : κ → ℕ)
    (q : ∀ i : κ, Fin (M i) → ℝ) :
    mixtureSaaCVaRObj α p M q = fun t ↦
      t + (1 - α)⁻¹ * ∑ i : κ,
        (p.weights i : ℝ) * ((M i : ℝ)⁻¹ * ∑ j : Fin (M i), max (q i j - t) 0) := by rfl

@[simp, grind =]
theorem mixtureSaaCVaRObj_apply {κ : Type*} [Fintype κ] (α : ℝ) (p : StdSimplex ℝ≥0 κ) (M : κ → ℕ)
    (q : ∀ i : κ, Fin (M i) → ℝ) (t : ℝ) :
    mixtureSaaCVaRObj α p M q t =
      t + (1 - α)⁻¹ * ∑ i : κ,
        (p.weights i : ℝ) * ((M i : ℝ)⁻¹ * ∑ j : Fin (M i), max (q i j - t) 0) := by rfl

/-- Gaussian mixture quadratic SAA CVaR estimator
$(\widehat{C}_\alpha)_{\mathrm{quad},\mathrm{GM}} =
\inf_{t \in \mathbb{R}} \text{mixtureSaaCVaRObj}$. -/
def mixtureSaaCVaR {κ : Type*} [Fintype κ] (α : ℝ) (p : StdSimplex ℝ≥0 κ) (M : κ → ℕ)
    (q : ∀ i : κ, Fin (M i) → ℝ) : ℝ :=
  sInf (Set.range (mixtureSaaCVaRObj α p M q))

theorem mixtureSaaCVaR_def {κ : Type*} [Fintype κ] (α : ℝ) (p : StdSimplex ℝ≥0 κ) (M : κ → ℕ)
    (q : ∀ i : κ, Fin (M i) → ℝ) :
    mixtureSaaCVaR α p M q = sInf (Set.range (mixtureSaaCVaRObj α p M q)) := by rfl

end EmpiricalSAA

section LowRankQuad

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {rH : ℕ}

/-- Low-rank quadratic Taylor approximation on $\mathbb{R}^n$:
$Q_{\mathrm{quad},\mathrm{LR}}(m) = Q(\bar{m}) + \langle g, m - \bar{m} \rangle +
\frac{1}{2} \sum_{j=1}^{r_{\mathcal{H}}} \lambda_j \langle \mathcal{C}^{-1}\phi_j, m - \bar{m}
\rangle^2$. -/
def lowRankQuadTaylorApprox
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) (m : EuclideanSpace ℝ ι) : ℝ :=
  Q mBar + ⟪g, m - mBar⟫ +
    (1 / 2 : ℝ) * ∑ j : Fin rH, lam j * ⟪Matrix.toEuclideanLin C⁻¹ (φ j), m - mBar⟫ ^ 2

theorem lowRankQuadTaylorApprox_def
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) :
    lowRankQuadTaylorApprox Q mBar g C lam φ = fun m ↦
      Q mBar + ⟪g, m - mBar⟫ +
        (1 / 2 : ℝ) * ∑ j : Fin rH, lam j * ⟪Matrix.toEuclideanLin C⁻¹ (φ j), m - mBar⟫ ^ 2 := by
  rfl

@[simp, grind =]
theorem lowRankQuadTaylorApprox_apply
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) (m : EuclideanSpace ℝ ι) :
    lowRankQuadTaylorApprox Q mBar g C lam φ m =
      Q mBar + ⟪g, m - mBar⟫ +
        (1 / 2 : ℝ) * ∑ j : Fin rH, lam j * ⟪Matrix.toEuclideanLin C⁻¹ (φ j), m - mBar⟫ ^ 2 := by
  rfl

/-- Dimension-reduced standard-normal sampling representation of the low-rank quadratic Taylor
approximation:
$Q(\bar{m}) + (\langle g, \mathcal{C} g \rangle - \sum_j \langle g, \phi_j \rangle^2)^{1/2} y_0 +
\sum_j (\langle g, \phi_j \rangle y_j + \frac{1}{2} \lambda_j y_j^2)$ for
$y = (y_0, y_1, \dots, y_{r_{\mathcal{H}}}) \in \mathbb{R}^{r_{\mathcal{H}} + 1}$. -/
def lowRankQuadSampleRV
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) (y : Fin (rH + 1) → ℝ) : ℝ :=
  Q mBar + √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫ ^ 2) * y 0 +
    ∑ j : Fin rH, (⟪g, φ j⟫ * y j.succ + (1 / 2 : ℝ) * lam j * (y j.succ) ^ 2)

theorem lowRankQuadSampleRV_def
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) :
    lowRankQuadSampleRV Q mBar g C lam φ = fun y ↦
      Q mBar + √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫ ^ 2) * y 0 +
        ∑ j : Fin rH, (⟪g, φ j⟫ * y j.succ + (1 / 2 : ℝ) * lam j * (y j.succ) ^ 2) := by rfl

@[simp, grind =]
theorem lowRankQuadSampleRV_apply
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) (y : Fin (rH + 1) → ℝ) :
    lowRankQuadSampleRV Q mBar g C lam φ y =
      Q mBar + √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫ ^ 2) * y 0 +
        ∑ j : Fin rH, (⟪g, φ j⟫ * y j.succ + (1 / 2 : ℝ) * lam j * (y j.succ) ^ 2) := by rfl

/-- Unsquared-residual and unhalved-quadratic variant
$Q(\bar{m}) + (\langle g, \mathcal{C} g \rangle - \sum_j \langle g, \phi_j \rangle)^{1/2} y_0 +
\sum_j (\langle g, \phi_j \rangle y_j + \lambda_j y_j^2)$ on
$\mathbb{R}^{r_{\mathcal{H}} + 1}$, used to formalize counterexamples to the un-repaired
low-rank sampling expression. -/
def lowRankQuadSampleRVLiteral
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) (y : Fin (rH + 1) → ℝ) : ℝ :=
  Q mBar + √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫) * y 0 +
    ∑ j : Fin rH, (⟪g, φ j⟫ * y j.succ + lam j * (y j.succ) ^ 2)

theorem lowRankQuadSampleRVLiteral_def
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) :
    lowRankQuadSampleRVLiteral Q mBar g C lam φ = fun y ↦
      Q mBar + √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫) * y 0 +
        ∑ j : Fin rH, (⟪g, φ j⟫ * y j.succ + lam j * (y j.succ) ^ 2) := by rfl

@[simp, grind =]
theorem lowRankQuadSampleRVLiteral_apply
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rH → ℝ) (φ : Fin rH → EuclideanSpace ℝ ι) (y : Fin (rH + 1) → ℝ) :
    lowRankQuadSampleRVLiteral Q mBar g C lam φ y =
      Q mBar + √(⟪g, Matrix.toEuclideanLin C g⟫ - ∑ j : Fin rH, ⟪g, φ j⟫) * y 0 +
        ∑ j : Fin rH, (⟪g, φ j⟫ * y j.succ + lam j * (y j.succ) ^ 2) := by rfl

end LowRankQuad

/-! ### Section 4.1 & Appendix B: Constructive 1D midpoint Gaussian mixture -/

section UnivariateGridMixture

/-- Midpoint component means $\mu_N^k = -L - \frac{L}{N} + \frac{2L}{N}(k + 1)$ ($k \in
\mathrm{Fin}\,N$, corresponding to 1-indexed $k_{\mathrm{src}} = k + 1 \in \{1, \dots, N\}$) on
$(-L, L)$. -/
def unifGridMean (L : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  -L - L / (N : ℝ) + (2 * L / (N : ℝ)) * ((k : ℕ) + 1 : ℝ)

theorem unifGridMean_def (L : ℝ) (N : ℕ) :
    unifGridMean L N =
      fun k : Fin N ↦ -L - L / (N : ℝ) + (2 * L / (N : ℝ)) * ((k : ℕ) + 1 : ℝ) := by rfl

@[simp, grind =]
theorem unifGridMean_apply (L : ℝ) (N : ℕ) (k : Fin N) :
    unifGridMean L N k = -L - L / (N : ℝ) + (2 * L / (N : ℝ)) * ((k : ℕ) + 1 : ℝ) := by rfl

/-- Midpoint representation $\mu_N^k = -L + \frac{(2k + 1)L}{N}$ of the $k$-th grid mean. -/
theorem unifGridMean_eq_midpoint (L : ℝ) (N : ℕ) (k : Fin N) :
    unifGridMean L N k = -L + (2 * (k : ℝ) + 1) * L / (N : ℝ) := by
  rw [unifGridMean_apply]
  ring

/-- Every grid mean $\mu_N^k$ lies strictly inside the open interval $(-L, L)$ for $L > 0$. -/
theorem abs_unifGridMean_lt {L : ℝ} (hL : 0 < L) {N : ℕ} (k : Fin N) :
    |unifGridMean L N k| < L := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos k).ne')
  have hk0 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hkN : 2 * (k : ℝ) + 1 < 2 * (N : ℝ) := by
    have hklt : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    linarith
  rw [unifGridMean_eq_midpoint, abs_lt]
  constructor
  · have hpos : 0 < (2 * (k : ℝ) + 1) * L / (N : ℝ) := by positivity
    linarith
  · have hlt : (2 * (k : ℝ) + 1) * L / (N : ℝ) < 2 * L := by
      rw [div_lt_iff₀ hN]
      nlinarith
    linarith

/-- Uniform component standard deviation $\sigma_N = N^{-p}$ for $p \in (0, 1)$. -/
def unifGridStdDev (p : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-p)

theorem unifGridStdDev_def (p : ℝ) (N : ℕ) :
    unifGridStdDev p N = (N : ℝ) ^ (-p) := by rfl

@[simp, grind =]
theorem unifGridStdDev_apply (p : ℝ) (N : ℕ) :
    unifGridStdDev p N = (N : ℝ) ^ (-p) := by rfl

/-- Uniform component variance $\sigma_N^2 = (N^{-p})^2 \in \mathbb{R}_{\ge 0}$. -/
def unifGridVar (p : ℝ) (N : ℕ) : ℝ≥0 :=
  ⟨(unifGridStdDev p N) ^ 2, sq_nonneg _⟩

theorem unifGridVar_def (p : ℝ) (N : ℕ) :
    unifGridVar p N = ⟨(unifGridStdDev p N) ^ 2, sq_nonneg _⟩ := by rfl

@[simp, grind =]
theorem coe_unifGridVar (p : ℝ) (N : ℕ) :
    ((unifGridVar p N : ℝ≥0) : ℝ) = (unifGridStdDev p N) ^ 2 := by rfl

private lemma sum_gaussianPDFReal_unifGridMean_pos (L : ℝ) (N : ℕ) [NeZero N] :
    0 < ∑ k : Fin N, gaussianPDFReal 0 1 (unifGridMean L N k) := by
  have h0 : Fin.mk 0 (Nat.pos_of_neZero N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  exact Finset.sum_pos (fun k _ ↦ gaussianPDFReal_pos 0 1 (unifGridMean L N k) one_ne_zero)
    ⟨⟨0, Nat.pos_of_neZero N⟩, h0⟩

/-- Normalized standard-normal density weights
$w_N^k = \pi_0(\mu_N^k) / \sum_{j=1}^N \pi_0(\mu_N^j)$ as an element of
`StdSimplex ℝ≥0 (Fin N)`. -/
def unifGridWeights (L : ℝ) (N : ℕ) [NeZero N] : StdSimplex ℝ≥0 (Fin N) where
  weights := Finsupp.equivFunOnFinite.symm fun k : Fin N ↦
    Real.toNNReal (gaussianPDFReal 0 1 (unifGridMean L N k) /
      ∑ j : Fin N, gaussianPDFReal 0 1 (unifGridMean L N j))
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.equivFunOnFinite_symm_sum]
    ext
    push_cast
    have hnn : ∀ k : Fin N,
        0 ≤ gaussianPDFReal 0 1 (unifGridMean L N k) /
          ∑ j : Fin N, gaussianPDFReal 0 1 (unifGridMean L N j) := fun k ↦
      div_nonneg (gaussianPDFReal_nonneg 0 1 _) (sum_gaussianPDFReal_unifGridMean_pos L N).le
    simp_rw [Real.coe_toNNReal _ (hnn _)]
    rw [← Finset.sum_div, div_self (sum_gaussianPDFReal_unifGridMean_pos L N).ne']

@[simp, grind =]
theorem coe_unifGridWeights_apply (L : ℝ) (N : ℕ) [NeZero N] (k : Fin N) :
    ((unifGridWeights L N).weights k : ℝ) =
      gaussianPDFReal 0 1 (unifGridMean L N k) /
        ∑ j : Fin N, gaussianPDFReal 0 1 (unifGridMean L N j) := by
  unfold unifGridWeights
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  exact Real.coe_toNNReal _
    (div_nonneg (gaussianPDFReal_nonneg 0 1 _) (sum_gaussianPDFReal_unifGridMean_pos L N).le)

/-- Every grid component weight $w_N^k$ is strictly positive. -/
theorem unifGridWeights_pos (L : ℝ) (N : ℕ) [NeZero N] (k : Fin N) :
    0 < (unifGridWeights L N).weights k := by
  rw [← NNReal.coe_pos, coe_unifGridWeights_apply]
  exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (sum_gaussianPDFReal_unifGridMean_pos L N)

/-- Constructive $N$-component 1D Gaussian mixture $\nu_{0,N} = \sum_{k=1}^N w_N^k
\mathcal{N}(\mu_N^k, \sigma_N^2)$ approximating $\mathcal{N}(0, 1)$. -/
def unifGridMixture (L p : ℝ) (N : ℕ) [NeZero N] : Measure ℝ :=
  TauCeti.Probability.gaussianMixtureMeasure
    (unifGridWeights L N) (unifGridMean L N) (fun _ ↦ unifGridVar p N)

theorem unifGridMixture_def (L p : ℝ) (N : ℕ) [NeZero N] :
    unifGridMixture L p N =
      TauCeti.Probability.gaussianMixtureMeasure
        (unifGridWeights L N) (unifGridMean L N) (fun _ ↦ unifGridVar p N) := by rfl

/-- The constructive 1D midpoint Gaussian mixture `unifGridMixture L p N` is a probability
measure. -/
instance instIsProbabilityMeasureUnifGridMixture (L p : ℝ) (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (unifGridMixture L p N) := by
  rw [unifGridMixture_def]
  infer_instance

/-- Real probability density function $\pi_N(x)$ of `unifGridMixture L p N`. -/
def unifGridMixturePDFReal (L p : ℝ) (N : ℕ) [NeZero N] (x : ℝ) : ℝ :=
  TauCeti.Probability.gaussianMixturePDFReal
    (unifGridWeights L N) (unifGridMean L N) (fun _ ↦ unifGridVar p N) x

theorem unifGridMixturePDFReal_def (L p : ℝ) (N : ℕ) [NeZero N] :
    unifGridMixturePDFReal L p N =
      TauCeti.Probability.gaussianMixturePDFReal
        (unifGridWeights L N) (unifGridMean L N) (fun _ ↦ unifGridVar p N) := by rfl

@[simp, grind =]
theorem unifGridMixturePDFReal_apply (L p : ℝ) (N : ℕ) [NeZero N] (x : ℝ) :
    unifGridMixturePDFReal L p N x =
      (∑ k : Fin N,
          gaussianPDFReal 0 1 (unifGridMean L N k) *
            gaussianPDFReal (unifGridMean L N k) (unifGridVar p N) x) /
        ∑ j : Fin N, gaussianPDFReal 0 1 (unifGridMean L N j) := by
  simp only [unifGridMixturePDFReal, TauCeti.Probability.gaussianMixturePDFReal_def,
    coe_unifGridWeights_apply, div_mul_eq_mul_div, Finset.sum_div]

end UnivariateGridMixture

/-! ### Section 4.2–4.4: Single-direction, multi-direction KLE, and recursive mixtures -/

section SingleDirectionEuclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Component mean $\bar{m}_i = \bar{m} + \mu_i \mathcal{C}^{1/2} \varphi$ for a 1D mixture
decomposition along white-noise direction $\varphi \in \mathbb{R}^n$. -/
def dirDecompMeanPhi (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (φ : EuclideanSpace ℝ ι) (μ_i : ℝ) : EuclideanSpace ℝ ι :=
  mBar + μ_i • Matrix.toEuclideanLin (CFC.sqrt C) φ

theorem dirDecompMeanPhi_def (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (φ : EuclideanSpace ℝ ι) :
    dirDecompMeanPhi mBar C φ = fun μ_i ↦ mBar + μ_i • Matrix.toEuclideanLin (CFC.sqrt C) φ := by
  rfl

@[simp, grind =]
theorem dirDecompMeanPhi_apply (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (φ : EuclideanSpace ℝ ι) (μ_i : ℝ) :
    dirDecompMeanPhi mBar C φ μ_i = mBar + μ_i • Matrix.toEuclideanLin (CFC.sqrt C) φ := by rfl

/-- Component covariance $\mathcal{C}_i = \mathcal{C}^{1/2}(I + (\sigma_i^2 - 1)\varphi \otimes
\varphi)\mathcal{C}^{1/2}$ for a 1D mixture decomposition along white-noise direction $\varphi$. -/
def dirDecompCovPhi (C : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι) (σ_i : ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt C * (1 + (σ_i ^ 2 - 1) • Matrix.vecMulVec φ.ofLp φ.ofLp) * CFC.sqrt C

theorem dirDecompCovPhi_def (C : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι) :
    dirDecompCovPhi C φ = fun σ_i ↦
      CFC.sqrt C * (1 + (σ_i ^ 2 - 1) • Matrix.vecMulVec φ.ofLp φ.ofLp) * CFC.sqrt C := by rfl

@[simp, grind =]
theorem dirDecompCovPhi_apply (C : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι) (σ_i : ℝ) :
    dirDecompCovPhi C φ σ_i =
      CFC.sqrt C * (1 + (σ_i ^ 2 - 1) • Matrix.vecMulVec φ.ofLp φ.ofLp) * CFC.sqrt C := by rfl

/-- Directional variance scale (pseudo-eigenvalue)
$\lambda_\psi = \langle \psi, \mathcal{C}^{-1}\psi \rangle^{-1}$ along alignment direction
$\psi \in \mathbb{R}^n$. -/
def pseudoEigenvalue (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) : ℝ :=
  (⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫)⁻¹

theorem pseudoEigenvalue_def (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) :
    pseudoEigenvalue C ψ = (⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫)⁻¹ := by rfl

@[simp, grind =]
theorem pseudoEigenvalue_apply (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) :
    pseudoEigenvalue C ψ = (⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫)⁻¹ := by rfl

/-- Component mean $\bar{m}_i = \bar{m} + \mu_i \sqrt{\lambda_\psi}\, \psi$ parameterized directly
by alignment direction $\psi$ without $\mathcal{C}^{1/2}$. -/
def dirDecompMeanPsi (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (ψ : EuclideanSpace ℝ ι) (μ_i : ℝ) : EuclideanSpace ℝ ι :=
  mBar + (μ_i * √(pseudoEigenvalue C ψ)) • ψ

theorem dirDecompMeanPsi_def (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (ψ : EuclideanSpace ℝ ι) :
    dirDecompMeanPsi mBar C ψ = fun μ_i ↦ mBar + (μ_i * √(pseudoEigenvalue C ψ)) • ψ := by rfl

@[simp, grind =]
theorem dirDecompMeanPsi_apply (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (ψ : EuclideanSpace ℝ ι) (μ_i : ℝ) :
    dirDecompMeanPsi mBar C ψ μ_i = mBar + (μ_i * √(pseudoEigenvalue C ψ)) • ψ := by rfl

/-- Component covariance $\mathcal{C}_i = \mathcal{C} + (\sigma_i^2 - 1)\lambda_\psi \psi \otimes
\psi$ parameterized directly by alignment direction $\psi$ without $\mathcal{C}^{1/2}$. -/
def dirDecompCovPsi (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) (σ_i : ℝ) : Matrix ι ι ℝ :=
  C + ((σ_i ^ 2 - 1) * pseudoEigenvalue C ψ) • Matrix.vecMulVec ψ.ofLp ψ.ofLp

theorem dirDecompCovPsi_def (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) :
    dirDecompCovPsi C ψ = fun σ_i ↦
      C + ((σ_i ^ 2 - 1) * pseudoEigenvalue C ψ) • Matrix.vecMulVec ψ.ofLp ψ.ofLp := by rfl

@[simp, grind =]
theorem dirDecompCovPsi_apply (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι) (σ_i : ℝ) :
    dirDecompCovPsi C ψ σ_i =
      C + ((σ_i ^ 2 - 1) * pseudoEigenvalue C ψ) • Matrix.vecMulVec ψ.ofLp ψ.ofLp := by rfl

/-- Multivariate Gaussian mixture $\nu_{\mathrm{mix}} = \sum_i w_i \mathcal{N}(\bar{m}_i,
\mathcal{C}_i)$ constructed along direction $\psi = \mathcal{C}^{1/2}\varphi$. -/
def dirDecompMixturePhi {κ : Type*} [Fintype κ] (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (φ : EuclideanSpace ℝ ι) (w : StdSimplex ℝ≥0 κ) (μ σ : κ → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure w
    (fun i ↦ dirDecompMeanPhi mBar C φ (μ i))
    (fun i ↦ dirDecompCovPhi C φ (σ i))

theorem dirDecompMixturePhi_def {κ : Type*} [Fintype κ] (mBar : EuclideanSpace ℝ ι)
    (C : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι) (w : StdSimplex ℝ≥0 κ) (μ σ : κ → ℝ) :
    dirDecompMixturePhi mBar C φ w μ σ =
      TauCeti.Probability.multivariateGaussianMixtureMeasure w
        (fun i ↦ dirDecompMeanPhi mBar C φ (μ i))
        (fun i ↦ dirDecompCovPhi C φ (σ i)) := by rfl

/-- Every single-direction Gaussian mixture `dirDecompMixturePhi` is a probability measure. -/
instance instIsProbabilityMeasureDirDecompMixturePhi {κ : Type*} [Fintype κ]
    (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (φ : EuclideanSpace ℝ ι)
    (w : StdSimplex ℝ≥0 κ) (μ σ : κ → ℝ) :
    IsProbabilityMeasure (dirDecompMixturePhi mBar C φ w μ σ) := by
  rw [dirDecompMixturePhi_def]
  infer_instance

end SingleDirectionEuclidean

section HilbertAndTensorDecompositions

/-- Hilbert-space component mean $\bar{m}_i = \bar{m} + \mu_i \sqrt{\lambda}\, \psi$ for a
single-direction Gaussian measure decomposition. -/
def hilbertDirDecompMean {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (mBar ψ : M) (lam μ_i : ℝ) : M :=
  mBar + (μ_i * √lam) • ψ

theorem hilbertDirDecompMean_def {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (mBar ψ : M) (lam : ℝ) :
    hilbertDirDecompMean mBar ψ lam = fun μ_i ↦ mBar + (μ_i * √lam) • ψ := by rfl

@[simp, grind =]
theorem hilbertDirDecompMean_apply {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (mBar ψ : M) (lam μ_i : ℝ) :
    hilbertDirDecompMean mBar ψ lam μ_i = mBar + (μ_i * √lam) • ψ := by rfl

/-- Hilbert-space component covariance operator $\mathcal{C}_i = \mathcal{C} + (\sigma_i^2 - 1)
\lambda \, (\psi \otimes \psi)$ using `InnerProductSpace.rankOne ℝ ψ ψ` (`x ↦ ⟪ψ, x⟫ • ψ`). -/
def hilbertDirDecompCov {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (C : M →L[ℝ] M) (ψ : M) (lam σ_i : ℝ) : M →L[ℝ] M :=
  C + ((σ_i ^ 2 - 1) * lam) • InnerProductSpace.rankOne ℝ ψ ψ

theorem hilbertDirDecompCov_def {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (C : M →L[ℝ] M) (ψ : M) (lam : ℝ) :
    hilbertDirDecompCov C ψ lam =
      fun σ_i ↦ C + ((σ_i ^ 2 - 1) * lam) • InnerProductSpace.rankOne ℝ ψ ψ := by rfl

@[simp, grind =]
theorem hilbertDirDecompCov_apply {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (C : M →L[ℝ] M) (ψ : M) (lam σ_i : ℝ) (x : M) :
    hilbertDirDecompCov C ψ lam σ_i x = C x + ((σ_i ^ 2 - 1) * lam * ⟪ψ, x⟫) • ψ := by
  simp [hilbertDirDecompCov, InnerProductSpace.rankOne_apply, mul_smul]

/-- Tensor-product simplex weights $w_{\boldsymbol{i}} = \prod_{k=1}^{r_K} w_{i_k}^{(k)}$ over
multi-indices $\boldsymbol{i} \in \prod_k \kappa_k$ for multi-direction KLE decompositions. -/
def kleTensorWeights {rK : ℕ} {κ : Fin rK → Type*} [∀ k, Fintype (κ k)]
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k)) : StdSimplex ℝ≥0 (∀ k : Fin rK, κ k) where
  weights := Finsupp.equivFunOnFinite.symm fun idx ↦ ∏ k : Fin rK, (w k).weights (idx k)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.equivFunOnFinite_symm_sum, ← Fintype.prod_sum]
    simp

@[simp, grind =]
theorem kleTensorWeights_apply {rK : ℕ} {κ : Fin rK → Type*} [∀ k, Fintype (κ k)]
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k)) (idx : ∀ k : Fin rK, κ k) :
    (kleTensorWeights w).weights idx = ∏ k : Fin rK, (w k).weights (idx k) := by
  unfold kleTensorWeights
  simp only [Finsupp.coe_equivFunOnFinite_symm]

/-- Tensor-product KLE component mean
$\bar{m}_{\boldsymbol{i}} = \bar{m} + \sum_{k=1}^{r_K} \mu_{i_k}^{(k)} \sqrt{\lambda_k}\,
\varphi_k$. -/
def kleTensorMean {ι : Type*} {rK : ℕ} {κ : Fin rK → Type*}
    (mBar : EuclideanSpace ℝ ι) (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (μ : ∀ k : Fin rK, κ k → ℝ) (idx : ∀ k : Fin rK, κ k) : EuclideanSpace ℝ ι :=
  mBar + ∑ k : Fin rK, (μ k (idx k) * √(lam k)) • φ k

theorem kleTensorMean_def {ι : Type*} {rK : ℕ} {κ : Fin rK → Type*}
    (mBar : EuclideanSpace ℝ ι) (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (μ : ∀ k : Fin rK, κ k → ℝ) :
    kleTensorMean mBar lam φ μ =
      fun idx ↦ mBar + ∑ k : Fin rK, (μ k (idx k) * √(lam k)) • φ k := by rfl

@[simp, grind =]
theorem kleTensorMean_apply {ι : Type*} {rK : ℕ} {κ : Fin rK → Type*}
    (mBar : EuclideanSpace ℝ ι) (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (μ : ∀ k : Fin rK, κ k → ℝ) (idx : ∀ k : Fin rK, κ k) :
    kleTensorMean mBar lam φ μ idx =
      mBar + ∑ k : Fin rK, (μ k (idx k) * √(lam k)) • φ k := by rfl

/-- Tensor-product KLE component covariance
$\mathcal{C}_{\boldsymbol{i}} = \mathcal{C} + \sum_{k=1}^{r_K} (\sigma_{i_k}^2 - 1)\lambda_k
\varphi_k \otimes \varphi_k$. -/
def kleTensorCov {ι : Type*} {rK : ℕ} {κ : Fin rK → Type*}
    (C : Matrix ι ι ℝ) (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (σ : ∀ k : Fin rK, κ k → ℝ) (idx : ∀ k : Fin rK, κ k) : Matrix ι ι ℝ :=
  C + ∑ k : Fin rK,
    (((σ k (idx k)) ^ 2 - 1) * lam k) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp

theorem kleTensorCov_def {ι : Type*} {rK : ℕ} {κ : Fin rK → Type*}
    (C : Matrix ι ι ℝ) (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (σ : ∀ k : Fin rK, κ k → ℝ) :
    kleTensorCov C lam φ σ = fun idx ↦
      C + ∑ k : Fin rK,
        (((σ k (idx k)) ^ 2 - 1) * lam k) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp := by rfl

@[simp, grind =]
theorem kleTensorCov_apply {ι : Type*} {rK : ℕ} {κ : Fin rK → Type*}
    (C : Matrix ι ι ℝ) (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (σ : ∀ k : Fin rK, κ k → ℝ) (idx : ∀ k : Fin rK, κ k) :
    kleTensorCov C lam φ σ idx =
      C + ∑ k : Fin rK,
        (((σ k (idx k)) ^ 2 - 1) * lam k) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp := by rfl

/-- Tensor-product multivariate Gaussian mixture along $r_K$ Karhunen–Loève modes. -/
def kleTensorMixture {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rK : ℕ} {κ : Fin rK → Type*} [∀ k, Fintype (κ k)]
    (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k))
    (μ σ : ∀ k : Fin rK, κ k → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure
    (kleTensorWeights w) (kleTensorMean mBar lam φ μ) (kleTensorCov C lam φ σ)

theorem kleTensorMixture_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rK : ℕ} {κ : Fin rK → Type*} [∀ k, Fintype (κ k)]
    (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k))
    (μ σ : ∀ k : Fin rK, κ k → ℝ) :
    kleTensorMixture mBar C lam φ w μ σ =
      TauCeti.Probability.multivariateGaussianMixtureMeasure
        (kleTensorWeights w) (kleTensorMean mBar lam φ μ) (kleTensorCov C lam φ σ) := by rfl

/-- Every tensor-product KLE Gaussian mixture `kleTensorMixture` is a probability measure. -/
instance instIsProbabilityMeasureKleTensorMixture {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rK : ℕ} {κ : Fin rK → Type*} [∀ k, Fintype (κ k)]
    (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (lam : Fin rK → ℝ) (φ : Fin rK → EuclideanSpace ℝ ι)
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k)) (μ σ : ∀ k : Fin rK, κ k → ℝ) :
    IsProbabilityMeasure (kleTensorMixture mBar C lam φ w μ σ) := by
  rw [kleTensorMixture_def]
  infer_instance

/-- Single-component mixture replacement $\nu'_{\mathrm{mix}} = \sum_{i \neq i_0} w_i \nu_i +
w_{i_0} \nu_{\mathrm{sub}}$ obtained by replacing component $i_0$ of a finite mixture
$\sum_i w_i \nu_i$ by an approximating measure $\nu_{\mathrm{sub}}$. -/
def replaceMixtureComponent {κ E : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace E]
    (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) (i₀ : κ) (νSub : Measure E) : Measure E :=
  TauCeti.Probability.finiteMixtureMeasure w (Function.update ν i₀ νSub)

theorem replaceMixtureComponent_def {κ E : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace E]
    (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) (i₀ : κ) (νSub : Measure E) :
    replaceMixtureComponent w ν i₀ νSub =
      TauCeti.Probability.finiteMixtureMeasure w (Function.update ν i₀ νSub) := by rfl

/-- Replacing one component of a mixture of probability measures by a probability measure yields a
probability measure. -/
instance instIsProbabilityMeasureReplaceMixtureComponent {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace E] (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    [hν : ∀ i, IsProbabilityMeasure (ν i)] (i₀ : κ) (νSub : Measure E)
    [hSub : IsProbabilityMeasure νSub] :
    IsProbabilityMeasure (replaceMixtureComponent w ν i₀ νSub) := by
  have hupd : ∀ i, IsProbabilityMeasure (Function.update ν i₀ νSub i) := fun i ↦ by
    by_cases h : i = i₀
    · subst h; simpa using hSub
    · simpa [h] using hν i
  rw [replaceMixtureComponent_def]
  exact TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure (hK := hupd)

end HilbertAndTensorDecompositions

end Papers.arxiv_2408_06615
