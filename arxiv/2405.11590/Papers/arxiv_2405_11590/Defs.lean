module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v2), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Geometry.Manifold.Instances.Stiefel

/-!
# Core Definitions and Dynamical System Model for DRFGT (`arXiv:2405.11590v2`)

This module defines the geometric, analytical, network, and algorithmic objects for
Decentralized Retraction-Free Gradient Tracking (DRFGT) on the Stiefel manifold from
`arXiv:2405.11590v2` (`root.tex`, Sections 3 and 4):

## Main declarations

* `Papers.arxiv_2405_11590.safetyRegion`: the $\epsilon$-safety neighborhood
  $\mathrm{St}(d,r)^\epsilon =
  \{x \in \mathbb{R}^{d \times r} \mid \|x^\top x - I_r\|_{\mathrm{F}} \le \epsilon\}$.
* `Papers.arxiv_2405_11590.projStiefel`: polar / Frobenius metric projection onto the Stiefel
  manifold `Matrix.stiefelMatrixSet (Fin d) (Fin r)`.
* `Papers.arxiv_2405_11590.relGrad`, `quarticPenalty`, `quarticPenaltyGrad`, `landingField`:
  the relative Riemannian gradient $\mathrm{grad}\, f(x) = \mathrm{skew}(\nabla f(x) x^\top) x$,
  quartic orthogonality penalty $p(x) = \frac{1}{4}\|x^\top x - I_r\|_{\mathrm{F}}^2$, and
  landing field $\Lambda(x) = \mathrm{grad}\, f(x) + \lambda \nabla p(x)$.
* `Papers.arxiv_2405_11590.IsConnectedMixingNetwork`, `HasSmoothLocalObjectives`,
  `HasLocallyLipschitzHessian`, `HasLocalRiemannianPL`, `HasLocalBasinMinOn`: the network,
  Lipschitz smoothness, locally Lipschitz Hessian, local Riemannian Polyak-Łojasiewicz, and local
  basin minimality assumptions.
* `Papers.arxiv_2405_11590.meritAux`, `meritFunc`, `gammaLowerBound`, `meritRho`,
  `combinedLip`, `meritGradRatio`, `plMeritFactor`: the smooth Fletcher-type merit function
  $\mathcal{L}(x)$ and associated regularity constants.
* `Papers.arxiv_2405_11590.DRFGTState`, `drfgtStep`, `drfgtIter`, `DRFGTWarmState`,
  `drfgtWarmIter`, `safeStepSize`, `stabilityMatrix`, `localLinearMatrix`: the decentralized
  gradient-tracking iteration, stacked Kronecker operators, safe step size $\alpha_{\mathrm{safe}}$,
  and LTI transition matrices $\tilde{G}$ and $M$.

## Source correspondence

* Safety region (`root.tex:264-269`): `safetyRegion`.
* Technical assumptions (`root.tex:286-312`): `IsConnectedMixingNetwork`,
  `HasSmoothLocalObjectives`,
  `HasLocalRiemannianPL`.
* Smooth merit function (`root.tex:325-375`):
  `meritAux`, `meritFunc`, `gammaLowerBound`, `meritRho`, `combinedLip`.
* DRFGT algorithm and matrix updates (`root.tex:394-469`): `drfgtWarmIter`, `drfgtIter`,
  `stackMat`, `stackedMix`,
  `safeStepSize`.

## Formalization notes

See `Papers/arxiv_2405_11590/README.md#formalization-notes` for formalization notes on Algorithm 1's
warm-start step $k = 0 \to 1$, the coupled trajectory invariant in `prop:safe_dist`, local basin
minimality in `lem:descent_lemma` and `lem:bound_y_PL`, and the locally Lipschitz Hessian
condition (`HasLocallyLipschitzHessian`) required for smoothness of the merit function.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius Kronecker

/-! ### 1. Stiefel Manifold, Safety Region, and Polar Projection -/

/-- Column-vector view bridging `Matrix (Fin d) (Fin r) ℝ` to `Fin r → EuclideanSpace ℝ (Fin d)`
for compatibility with `TauCeti.stiefel`. -/
def matrixToFrame {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    Fin r → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ WithLp.toLp 2 (fun i ↦ x i j)

@[simp]
theorem matrixToFrame_apply {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) (i : Fin d) :
    (matrixToFrame x j).ofLp i = x i j := by rfl

theorem matrixToFrame_def {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    matrixToFrame x = fun j ↦ WithLp.toLp 2 (fun i ↦ x i j) := by rfl

/-- Membership in `Matrix.stiefelMatrixSet (Fin d) (Fin r)` coincides with membership of the column
frame in `TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) r`. -/
theorem mem_stiefelMatrixSet_iff_mem_tauCeti_stiefel {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ↔
      matrixToFrame x ∈ TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) r := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, TauCeti.mem_stiefel_iff,
    orthonormal_iff_ite]
  constructor
  · intro hx j₁ j₂
    have h := congr_fun (congr_fun hx j₁) j₂
    rw [PiLp.inner_apply]
    simpa [Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, mul_comm] using h
  · intro hx
    ext j₁ j₂
    have h := hx j₁ j₂
    rw [PiLp.inner_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, RCLike.inner_apply, mul_comm] using h

/-- The $\epsilon$-safety region $\mathrm{St}(d,r)^\epsilon =
\{x \in \mathbb{R}^{d \times r} \mid \|x^\top x - I_r\|_{\mathrm{F}} \le \epsilon\}$ around the
Stiefel manifold. -/
def safetyRegion (d r : ℕ) (ε : ℝ) : Set (Matrix (Fin d) (Fin r) ℝ) :=
  {x : Matrix (Fin d) (Fin r) ℝ | ‖xᵀ * x - 1‖ ≤ ε}

theorem safetyRegion_def (d r : ℕ) (ε : ℝ) :
    safetyRegion d r ε = {x : Matrix (Fin d) (Fin r) ℝ | ‖xᵀ * x - 1‖ ≤ ε} := by rfl

@[simp]
theorem mem_safetyRegion_iff {d r : ℕ} {ε : ℝ} {x : Matrix (Fin d) (Fin r) ℝ} :
    x ∈ safetyRegion d r ε ↔ ‖xᵀ * x - 1‖ ≤ ε := by rfl

/-- Every Stiefel matrix lies in `safetyRegion d r ε` for any nonnegative radius `0 ≤ ε`. -/
theorem stiefelMatrixSet_subset_safetyRegion {d r : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    Matrix.stiefelMatrixSet (Fin d) (Fin r) ⊆ safetyRegion d r ε := by
  intro x hx
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff] at hx
  simp [hx, hε]

/-- Monotonicity of `safetyRegion d r ε` in the safety margin `ε`. -/
theorem safetyRegion_mono {d r : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    safetyRegion d r ε₁ ⊆ safetyRegion d r ε₂ := by
  exact fun _ hx ↦ le_trans hx hε

/-- Polar factor projection $\mathrm{Proj}_{\mathrm{St}}(x)$ of $x \in \mathbb{R}^{d \times r}$,
realized via `LinearMap.polarFactor` on `EuclideanSpace` (which equals the unique Frobenius nearest
point on `Matrix.stiefelMatrixSet (Fin d) (Fin r)` whenever $\mathrm{rank}(x) = r$). -/
def projStiefel {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.toEuclideanLin.symm x.toEuclideanLin.polarFactor

theorem projStiefel_def {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    projStiefel x = Matrix.toEuclideanLin.symm x.toEuclideanLin.polarFactor := by rfl

/-! ### 2. Relative Gradient, Quartic Penalty, Landing Field, and Network Objective -/

/-- Relative Riemannian gradient $\mathrm{grad}\, g(x) = \mathrm{skew}(\nabla g(x) x^\top) x$
on $\mathbb{R}^{d \times r}$ with respect to the canonical Stiefel metric (omitting the scalar
factor $2$). -/
def relGrad {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  (gradient g x * xᵀ).skewPart * x

theorem relGrad_def {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    relGrad g x = (gradient g x * xᵀ).skewPart * x := by rfl

/-- Quartic orthogonality penalty $p(x) = \frac{1}{4}\|x^\top x - I_r\|_{\mathrm{F}}^2$. -/
def quarticPenalty {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (1 / 4 : ℝ) * ‖xᵀ * x - 1‖ ^ 2

theorem quarticPenalty_def {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    quarticPenalty x = (1 / 4 : ℝ) * ‖xᵀ * x - 1‖ ^ 2 := by rfl

@[simp]
theorem quarticPenalty_nonneg {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    0 ≤ quarticPenalty x := by
  rw [quarticPenalty_def]
  positivity

@[simp]
theorem quarticPenalty_eq_zero_of_mem_stiefel {d r : ℕ} {x : Matrix (Fin d) (Fin r) ℝ}
    (hx : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    quarticPenalty x = 0 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff] at hx
  simp [quarticPenalty_def, hx]

/-- Closed-form Euclidean gradient $\nabla p(x) = x(x^\top x - I_r)$ of `quarticPenalty`. -/
def quarticPenaltyGrad {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  x * (xᵀ * x - 1)

theorem quarticPenaltyGrad_def {d r : ℕ} (x : Matrix (Fin d) (Fin r) ℝ) :
    quarticPenaltyGrad x = x * (xᵀ * x - 1) := by rfl

@[simp]
theorem quarticPenaltyGrad_eq_zero_of_mem_stiefel {d r : ℕ} {x : Matrix (Fin d) (Fin r) ℝ}
    (hx : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    quarticPenaltyGrad x = 0 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff] at hx
  simp [quarticPenaltyGrad_def, hx]

/-- Retraction-free landing vector field
$\Lambda(x) = \mathrm{grad}\, g(x) + \lambda x(x^\top x - I_r)$. -/
def landingField {d r : ℕ} (lam : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  relGrad g x + lam • quarticPenaltyGrad x

theorem landingField_def {d r : ℕ} (lam : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    landingField lam g x = relGrad g x + lam • quarticPenaltyGrad x := by rfl

@[simp]
theorem landingField_on_stiefel {d r : ℕ} (lam : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    landingField lam g x = relGrad g x := by
  simp [landingField_def, hx]

/-- Global network objective $f(x) = \frac{1}{n}\sum_{i=1}^n f_i(x)$. -/
def globalObj {n d r : ℕ} (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f i x

theorem globalObj_def {n d r : ℕ} (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    globalObj f x = (1 / (n : ℝ)) * ∑ i : Fin n, f i x := by rfl

/-! ### 3. Subset Smoothness, Merit Function, and Technical Assumptions -/

/-- A scalar function $g$ is $K$-smooth on a subset $U \subseteq \mathbb{R}^{d \times r}$ if
$0 \le K$, $g$ is differentiable at every point of $U$, $\nabla g$ is $K$-Lipschitz on $U$, and $g$
satisfies the two-sided quadratic Taylor bound
$|g(y) - g(x) - \langle \nabla g(x), y - x \rangle| \le \frac{K}{2}\|y - x\|_{\mathrm{F}}^2$ for all
$x, y \in U$. -/
def IsSmoothOnWith {d r : ℕ} (K : ℝ) (U : Set (Matrix (Fin d) (Fin r) ℝ))
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : Prop :=
  0 ≤ K ∧
    (∀ x ∈ U, DifferentiableAt ℝ g x) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖gradient g x - gradient g y‖ ≤ K * ‖x - y‖) ∧
    (∀ x ∈ U, ∀ y ∈ U, |g y - g x - ⟪gradient g x, y - x⟫_ℝ| ≤ K / 2 * ‖y - x‖ ^ 2)

theorem isSmoothOnWith_def {d r : ℕ} (K : ℝ) (U : Set (Matrix (Fin d) (Fin r) ℝ))
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    IsSmoothOnWith K U g ↔
      0 ≤ K ∧
        (∀ x ∈ U, DifferentiableAt ℝ g x) ∧
        (∀ x ∈ U, ∀ y ∈ U, ‖gradient g x - gradient g y‖ ≤ K * ‖x - y‖) ∧
        (∀ x ∈ U, ∀ y ∈ U, |g y - g x - ⟪gradient g x, y - x⟫_ℝ| ≤ K / 2 * ‖y - x‖ ^ 2) := by
  rfl

/-- Canonical infimal smoothness modulus of $g$ on $U$. -/
def smoothConstOn {d r : ℕ} (U : Set (Matrix (Fin d) (Fin r) ℝ))
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  sInf {K : ℝ | IsSmoothOnWith K U g}

theorem smoothConstOn_def {d r : ℕ} (U : Set (Matrix (Fin d) (Fin r) ℝ))
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    smoothConstOn U g = sInf {K : ℝ | IsSmoothOnWith K U g} := by rfl

/-- Simultaneous $K$-Lipschitz continuity of a global vector field $F$ and family $F_i$ on $U$. -/
def IsJointLipOnWith {n d r : ℕ} (K : ℝ) (U : Set (Matrix (Fin d) (Fin r) ℝ))
    (F : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (Fi : Fin n → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ) : Prop :=
  0 ≤ K ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖F x - F y‖ ≤ K * ‖x - y‖) ∧
    (∀ i : Fin n, ∀ x ∈ U, ∀ y ∈ U, ‖Fi i x - Fi i y‖ ≤ K * ‖x - y‖)

theorem isJointLipOnWith_def {n d r : ℕ} (K : ℝ) (U : Set (Matrix (Fin d) (Fin r) ℝ))
    (F : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (Fi : Fin n → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ) :
    IsJointLipOnWith K U F Fi ↔
      0 ≤ K ∧
        (∀ x ∈ U, ∀ y ∈ U, ‖F x - F y‖ ≤ K * ‖x - y‖) ∧
        (∀ i : Fin n, ∀ x ∈ U, ∀ y ∈ U, ‖Fi i x - Fi i y‖ ≤ K * ‖x - y‖) := by
  rfl

/-- Canonical infimal joint Lipschitz modulus of $F$ and $(F_i)_{i \in \mathrm{Fin}\,n}$ on $U$. -/
def jointLipConstOn {n d r : ℕ} (U : Set (Matrix (Fin d) (Fin r) ℝ))
    (F : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (Fi : Fin n → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  sInf {K : ℝ | IsJointLipOnWith K U F Fi}

theorem jointLipConstOn_def {n d r : ℕ} (U : Set (Matrix (Fin d) (Fin r) ℝ))
    (F : Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ)
    (Fi : Fin n → Matrix (Fin d) (Fin r) ℝ → Matrix (Fin d) (Fin r) ℝ) :
    jointLipConstOn U F Fi = sInf {K : ℝ | IsJointLipOnWith K U F Fi} := by rfl

/-- Second largest singular value $\sigma_W$ of the $n \times n$ communication matrix $W$. -/
def mixingSecondSingularValue {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  W.singularValue 1

theorem mixingSecondSingularValue_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    mixingSecondSingularValue W = W.singularValue 1 := by rfl

/-- Network communication model: $\mathcal{G}$ is an undirected connected graph on $n$ agents, and
$W \in \mathbb{R}^{n \times n}$ is a symmetric doubly stochastic communication matrix respecting
the adjacency structure of $\mathcal{G}$ with second largest singular value $\sigma_W < 1$. -/
def IsConnectedMixingNetwork {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.Connected ∧
    W.IsSymm ∧
    W ∈ doublyStochastic ℝ (Fin n) ∧
    (∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → W i j = 0) ∧
    mixingSecondSingularValue W < 1

theorem isConnectedMixingNetwork_def {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) :
    IsConnectedMixingNetwork G W ↔
      G.Connected ∧
        W.IsSymm ∧
        W ∈ doublyStochastic ℝ (Fin n) ∧
        (∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → W i j = 0) ∧
        mixingSecondSingularValue W < 1 := by rfl

/-- Auxiliary normal-alignment term
$h(x) = -\frac{1}{2}\langle \mathrm{sym}(x^\top \nabla g(x)), x^\top x - I_r \rangle$ of the merit
function. -/
def meritAux {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ⟪(xᵀ * gradient g x).symPart, xᵀ * x - 1⟫_ℝ

theorem meritAux_def {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    meritAux g x = -(1 / 2 : ℝ) * ⟪(xᵀ * gradient g x).symPart, xᵀ * x - 1⟫_ℝ := by rfl

@[simp]
theorem meritAux_eq_zero_of_mem_stiefel {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    meritAux g x = 0 := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff] at hx
  simp [meritAux_def, hx]

/-- Smooth merit function $\mathcal{L}(x) = g(x) + h(x) + \gamma p(x)$. -/
def meritFunc {d r : ℕ} (γ : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  g x + meritAux g x + γ * quarticPenalty x

theorem meritFunc_def {d r : ℕ} (γ : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x : Matrix (Fin d) (Fin r) ℝ) :
    meritFunc γ g x = g x + meritAux g x + γ * quarticPenalty x := by rfl

@[simp]
theorem meritFunc_eq_on_stiefel {d r : ℕ} (γ : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    {x : Matrix (Fin d) (Fin r) ℝ} (hx : x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)) :
    meritFunc γ g x = g x := by
  simp [meritFunc_def, hx]

/-- Lipschitz smoothness assumption on local and global objectives (`assump:Lip`,
`root.tex:293-302`): each $f_i$ has $L$-Lipschitz Euclidean gradient ($0 < L$), relative gradients
on $\mathrm{St}(d,r)^\epsilon$ are bounded by $G \ge 0$, and the global objective
$f = \frac{1}{n}\sum_i f_i$ is $C^2$. -/
def HasSmoothLocalObjectives {n d r : ℕ} (L G ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) : Prop :=
  0 < L ∧
    0 ≤ G ∧
    (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradient (f i))) ∧
    ContDiff ℝ 2 (globalObj f) ∧
    (∀ i : Fin n, ∀ x ∈ safetyRegion d r ε, ‖relGrad (f i) x‖ ≤ G)

theorem hasSmoothLocalObjectives_def {n d r : ℕ} (L G ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) :
    HasSmoothLocalObjectives L G ε f ↔
      0 < L ∧
        0 ≤ G ∧
        (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradient (f i))) ∧
        ContDiff ℝ 2 (globalObj f) ∧
        (∀ i : Fin n, ∀ x ∈ safetyRegion d r ε, ‖relGrad (f i) x‖ ≤ G) := by rfl

/-- Local Lipschitz continuity of the Hessian $x \mapsto D(\nabla g)(x)$ on bounded sets
($C^{2,1}$ regularity) for $C^2$ functions $g$ with differentiable gradient, ensuring Lipschitz
smoothness of $g + h$ and the merit function $\mathcal{L}$ on $\mathrm{St}(d,r)^\epsilon$. -/
def HasLocallyLipschitzHessian {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ Differentiable ℝ (gradient g) ∧
    ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.closedBall (0 : Matrix (Fin d) (Fin r) ℝ) R,
      ∀ y ∈ Metric.closedBall (0 : Matrix (Fin d) (Fin r) ℝ) R,
      ∀ v : Matrix (Fin d) (Fin r) ℝ,
        ‖fderiv ℝ (gradient g) x v - fderiv ℝ (gradient g) y v‖ ≤ M * ‖x - y‖ * ‖v‖

theorem hasLocallyLipschitzHessian_def {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    HasLocallyLipschitzHessian g ↔
      ContDiff ℝ 2 g ∧ Differentiable ℝ (gradient g) ∧
        ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧
          ∀ x ∈ Metric.closedBall (0 : Matrix (Fin d) (Fin r) ℝ) R,
          ∀ y ∈ Metric.closedBall (0 : Matrix (Fin d) (Fin r) ℝ) R,
          ∀ v : Matrix (Fin d) (Fin r) ℝ,
            ‖fderiv ℝ (gradient g) x v - fderiv ℝ (gradient g) y v‖ ≤ M * ‖x - y‖ * ‖v‖ := by
  rfl

/-- Characterization of $\mathcal{S}$ as the nonempty set of all Stiefel local minimizers of $g$
attaining a common objective value $f_{\mathcal{S}}^*$. -/
def IsLocalMinSetWithValue {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (S : Set (Matrix (Fin d) (Fin r) ℝ)) (fStar : ℝ) : Prop :=
  S.Nonempty ∧
    S = {x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) |
      IsLocalMinOn g (Matrix.stiefelMatrixSet (Fin d) (Fin r)) x ∧ g x = fStar}

theorem isLocalMinSetWithValue_def {d r : ℕ} (g : Matrix (Fin d) (Fin r) ℝ → ℝ)
    (S : Set (Matrix (Fin d) (Fin r) ℝ)) (fStar : ℝ) :
    IsLocalMinSetWithValue g S fStar ↔
      S.Nonempty ∧
        S = {x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) |
          IsLocalMinOn g (Matrix.stiefelMatrixSet (Fin d) (Fin r)) x ∧ g x = fStar} := by rfl

/-- Local Riemannian Polyak-Łojasiewicz condition on
$\mathrm{St}(d,r) \cap \mathcal{D}(\mathcal{S}, 2\delta)$ with constant $\mu > 0$. -/
def HasLocalRiemannianPL {d r : ℕ} (μ δ fStar : ℝ) (S : Set (Matrix (Fin d) (Fin r) ℝ))
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : Prop :=
  0 < μ ∧
    0 < δ ∧
    IsLocalMinSetWithValue g S fStar ∧
    ∀ x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ∩ Metric.cthickening (2 * δ) S,
      |g x - fStar| ≤ 1 / (2 * μ) * ‖relGrad g x‖ ^ 2

theorem hasLocalRiemannianPL_def {d r : ℕ} (μ δ fStar : ℝ) (S : Set (Matrix (Fin d) (Fin r) ℝ))
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    HasLocalRiemannianPL μ δ fStar S g ↔
      0 < μ ∧
        0 < δ ∧
        IsLocalMinSetWithValue g S fStar ∧
        ∀ x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ∩ Metric.cthickening (2 * δ) S,
          |g x - fStar| ≤ 1 / (2 * μ) * ‖relGrad g x‖ ^ 2 := by rfl

/-- Basin optimality condition stating that $f_{\mathcal{S}}^*$ is a lower bound of $g$ throughout
the Stiefel neighborhood $\mathrm{St}(d,r) \cap \mathcal{D}(\mathcal{S}, 2\delta)$. -/
def HasLocalBasinMinOn {d r : ℕ} (δ fStar : ℝ) (S : Set (Matrix (Fin d) (Fin r) ℝ))
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : Prop :=
  ∀ x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ∩ Metric.cthickening (2 * δ) S, fStar ≤ g x

theorem hasLocalBasinMinOn_def {d r : ℕ} (δ fStar : ℝ) (S : Set (Matrix (Fin d) (Fin r) ℝ))
    (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    HasLocalBasinMinOn δ fStar S g ↔
      ∀ x ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ∩ Metric.cthickening (2 * δ) S,
        fStar ≤ g x := by rfl

/-! ### 4. Merit-Function Regularity Constants -/

/-- Supremum
$s = \sup_{x \in \mathrm{St}(d,r)^\epsilon} \|\mathrm{sym}(x^\top \nabla g(x))\|_{\mathrm{F}}$. -/
def symGradBound {d r : ℕ} (ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ ‖(xᵀ * gradient g x).symPart‖) '' safetyRegion d r ε)

theorem symGradBound_def {d r : ℕ} (ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    symGradBound ε g =
      sSup ((fun x ↦ ‖(xᵀ * gradient g x).symPart‖) '' safetyRegion d r ε) := by rfl

/-- Supremum $\sup_{x \in \mathrm{St}(d,r)^\epsilon} \|\nabla g(x)\|_{\mathrm{F}}$. -/
def gradNormBound {d r : ℕ} (ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ ‖gradient g x‖) '' safetyRegion d r ε)

theorem gradNormBound_def {d r : ℕ} (ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    gradNormBound ε g = sSup ((fun x ↦ ‖gradient g x‖) '' safetyRegion d r ε) := by rfl

/-- Combined Euclidean gradient bound
$\hat{L} = \max(L, \sup_{x \in \mathrm{St}(d,r)^\epsilon} \|\nabla g(x)\|_{\mathrm{F}})$. -/
def gradLipBound {d r : ℕ} (L ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  max L (gradNormBound ε g)

theorem gradLipBound_def {d r : ℕ} (L ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    gradLipBound L ε g = max L (gradNormBound ε g) := by rfl

/-- Threshold lower bound on the penalty weight $\gamma$:
$$\frac{2}{3 - 4\epsilon}\left(L(1 - \epsilon) + 3s +
  \hat{L}^2\frac{(1+\epsilon)^2}{\lambda(1-\epsilon)}\right).$$ -/
def gammaLowerBound {d r : ℕ} (L lam ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  2 / (3 - 4 * ε) *
    (L * (1 - ε) + 3 * symGradBound ε g +
      gradLipBound L ε g ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε))))

theorem gammaLowerBound_def {d r : ℕ} (L lam ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    gammaLowerBound L lam ε g =
      2 / (3 - 4 * ε) *
        (L * (1 - ε) + 3 * symGradBound ε g +
          gradLipBound L ε g ^ 2 * ((1 + ε) ^ 2 / (lam * (1 - ε)))) := by rfl

/-- Alignment constant $\rho = \min\left\{\frac{1}{2}, \frac{\gamma}{4\lambda(1+\epsilon)}\right\}$
for $\langle \Lambda(x), \nabla \mathcal{L}(x) \rangle \ge \rho \|\Lambda(x)\|_{\mathrm{F}}^2$. -/
def meritRho (γ lam ε : ℝ) : ℝ :=
  min (1 / 2) (γ / (4 * lam * (1 + ε)))

theorem meritRho_def (γ lam ε : ℝ) :
    meritRho γ lam ε = min (1 / 2) (γ / (4 * lam * (1 + ε))) := by rfl

theorem meritRho_le_half (γ lam ε : ℝ) : meritRho γ lam ε ≤ 1 / 2 := by
  exact min_le_left _ _

/-- Smoothness constant $L_{f+h}$ of $g + h$ on $\mathrm{St}(d,r)^\epsilon$. -/
def auxSmoothConst {d r : ℕ} (ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  smoothConstOn (safetyRegion d r ε) (fun x ↦ g x + meritAux g x)

theorem auxSmoothConst_def {d r : ℕ} (ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    auxSmoothConst ε g =
      smoothConstOn (safetyRegion d r ε) (fun x ↦ g x + meritAux g x) := by rfl

/-- Smoothness constant $L_{\mathcal{L}}$ of the merit function $\mathcal{L}$ on
$\mathrm{St}(d,r)^\epsilon$. -/
def meritSmoothConst {d r : ℕ} (γ ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  smoothConstOn (safetyRegion d r ε) (meritFunc γ g)

theorem meritSmoothConst_def {d r : ℕ} (γ ε : ℝ) (g : Matrix (Fin d) (Fin r) ℝ → ℝ) :
    meritSmoothConst γ ε g = smoothConstOn (safetyRegion d r ε) (meritFunc γ g) := by rfl

/-- Joint Lipschitz constant $L_\Lambda$ of the global landing field $\Lambda$ and local landing
fields $\Lambda_i$ on $\mathrm{St}(d,r)^\epsilon$. -/
def landingLipConst {n d r : ℕ} (lam ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  jointLipConstOn (safetyRegion d r ε)
    (landingField lam (globalObj f)) (fun i ↦ landingField lam (f i))

theorem landingLipConst_def {n d r : ℕ} (lam ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) :
    landingLipConst lam ε f =
      jointLipConstOn (safetyRegion d r ε)
        (landingField lam (globalObj f)) (fun i ↦ landingField lam (f i)) := by rfl

/-- Combined regularity constant $L' = \max\{\hat{L}, L_{\mathcal{L}}, L_\Lambda\}$. -/
def combinedLip {n d r : ℕ} (L γ lam ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) : ℝ :=
  max (gradLipBound L ε (globalObj f))
    (max (meritSmoothConst γ ε (globalObj f)) (landingLipConst lam ε f))

theorem combinedLip_def {n d r : ℕ} (L γ lam ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) :
    combinedLip L γ lam ε f =
      max (gradLipBound L ε (globalObj f))
        (max (meritSmoothConst γ ε (globalObj f)) (landingLipConst lam ε f)) := by rfl

theorem gradLipBound_le_combinedLip {n d r : ℕ} (L γ lam ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) :
    gradLipBound L ε (globalObj f) ≤ combinedLip L γ lam ε f := by
  exact le_max_left _ _

theorem meritSmoothConst_le_combinedLip {n d r : ℕ} (L γ lam ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) :
    meritSmoothConst γ ε (globalObj f) ≤ combinedLip L γ lam ε f := by
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem landingLipConst_le_combinedLip {n d r : ℕ} (L γ lam ε : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) :
    landingLipConst lam ε f ≤ combinedLip L γ lam ε f := by
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Ratio constant $C = \frac{3 L'}{\lambda (1 - \epsilon)} + 2$ bounding
$\|\nabla \mathcal{L}(x)\|_{\mathrm{F}} \le C \|\Lambda(x)\|_{\mathrm{F}}$. -/
def meritGradRatio (Lp lam ε : ℝ) : ℝ :=
  3 * Lp / (lam * (1 - ε)) + 2

theorem meritGradRatio_def (Lp lam ε : ℝ) :
    meritGradRatio Lp lam ε = 3 * Lp / (lam * (1 - ε)) + 2 := by rfl

/-- Pseudo-gradient-domination factor $\mu'$ defined via
$$\frac{1}{\mu'} =
  \max\left\{\frac{1}{\mu},\;
    \frac{2(3+2\epsilon)^2\hat{L}^2 + \mu L'}{2\mu\lambda^2(1-\epsilon)^2}\right\}.$$ -/
def plMeritFactor (μ Lp hatL lam ε : ℝ) : ℝ :=
  (max (1 / μ) ((2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) /
    (2 * μ * lam ^ 2 * (1 - ε) ^ 2)))⁻¹

theorem plMeritFactor_def (μ Lp hatL lam ε : ℝ) :
    plMeritFactor μ Lp hatL lam ε =
      (max (1 / μ) ((2 * (3 + 2 * ε) ^ 2 * hatL ^ 2 + μ * Lp) /
        (2 * μ * lam ^ 2 * (1 - ε) ^ 2)))⁻¹ := by rfl

/-! ### 5. DRFGT Algorithm, Stacked Matrix Operators, and LTI Systems -/

/-- Network primal-tracking state $(x_{i,k}, y_{i,k})_{i \in \mathrm{Fin}\,n}$ of DRFGT. -/
@[ext]
structure DRFGTState (n d r : ℕ) where
  /-- Local iterate $x_i \in \mathbb{R}^{d \times r}$ at agent $i$. -/
  x : Fin n → Matrix (Fin d) (Fin r) ℝ
  /-- Local landing-field tracking variable $y_i \in \mathbb{R}^{d \times r}$ at agent $i$. -/
  y : Fin n → Matrix (Fin d) (Fin r) ℝ

/-- One decentralized gradient-tracking step updating $(x_k, y_k) \mapsto (x_{k+1}, y_{k+1})$. -/
def drfgtStep {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) : DRFGTState n d r :=
  let xNext : Fin n → Matrix (Fin d) (Fin r) ℝ :=
    fun i ↦ ∑ j : Fin n, W i j • st.x j - α • st.y i
  { x := xNext
    y := fun i ↦
      ∑ j : Fin n, W i j • st.y j +
        landingField lam (f i) (xNext i) - landingField lam (f i) (st.x i) }

@[simp]
theorem drfgtStep_x {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) (i : Fin n) :
    (drfgtStep W α lam f st).x i = ∑ j : Fin n, W i j • st.x j - α • st.y i := by rfl

@[simp]
theorem drfgtStep_y {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) (i : Fin n) :
    (drfgtStep W α lam f st).y i =
      ∑ j : Fin n, W i j • st.y j +
        landingField lam (f i) ((drfgtStep W α lam f st).x i) -
        landingField lam (f i) (st.x i) := by rfl

/-- Standard gradient-tracking initialization $x_{i,0} = x_0$, $y_{i,0} = \Lambda_i(x_0)$
(matching step $k = 1$ of the warm-started algorithm). -/
def drfgtInit {n d r : ℕ} (lam : ℝ) (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x₀ : Matrix (Fin d) (Fin r) ℝ) : DRFGTState n d r where
  x := fun _ ↦ x₀
  y := fun i ↦ landingField lam (f i) x₀

@[simp]
theorem drfgtInit_x {n d r : ℕ} (lam : ℝ) (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x₀ : Matrix (Fin d) (Fin r) ℝ) (i : Fin n) :
    (drfgtInit lam f x₀).x i = x₀ := by rfl

@[simp]
theorem drfgtInit_y {n d r : ℕ} (lam : ℝ) (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x₀ : Matrix (Fin d) (Fin r) ℝ) (i : Fin n) :
    (drfgtInit lam f x₀).y i = landingField lam (f i) x₀ := by rfl

/-- DRFGT iterate sequence initialized via `drfgtInit`. -/
def drfgtIter {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x₀ : Matrix (Fin d) (Fin r) ℝ) : ℕ → DRFGTState n d r
  | 0 => drfgtInit lam f x₀
  | k + 1 => drfgtStep W α lam f (drfgtIter W α lam f x₀ k)

@[simp]
theorem drfgtIter_zero {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) :
    drfgtIter W α lam f x₀ 0 = drfgtInit lam f x₀ := by rfl

@[simp]
theorem drfgtIter_succ {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) (k : ℕ) :
    drfgtIter W α lam f x₀ (k + 1) = drfgtStep W α lam f (drfgtIter W α lam f x₀ k) := by rfl

/-- Literal register state of Algorithm 1 storing $(x_{i,k}, y_{i,k}, \Lambda_{i,k})$, where
line 2 initializes $x_{i,0} = x_0$, $y_{i,0} = 0$, and register $\Lambda_{i,0} = 0$. -/
@[ext]
structure DRFGTWarmState (n d r : ℕ) where
  /-- Local iterate register $x_i$. -/
  x : Fin n → Matrix (Fin d) (Fin r) ℝ
  /-- Local tracking register $y_i$. -/
  y : Fin n → Matrix (Fin d) (Fin r) ℝ
  /-- Cached landing-field register $\Lambda_i$ from the previous step. -/
  lamReg : Fin n → Matrix (Fin d) (Fin r) ℝ

/-- Projection of `DRFGTWarmState` onto `(x, y)`. -/
def DRFGTWarmState.toState {n d r : ℕ} (st : DRFGTWarmState n d r) : DRFGTState n d r :=
  ⟨st.x, st.y⟩

@[simp]
theorem DRFGTWarmState.toState_x {n d r : ℕ} (st : DRFGTWarmState n d r) :
    st.toState.x = st.x := by rfl

@[simp]
theorem DRFGTWarmState.toState_y {n d r : ℕ} (st : DRFGTWarmState n d r) :
    st.toState.y = st.y := by rfl

/-- Literal step of Algorithm 1 updating registers $(x, y, \Lambda_{\mathrm{reg}})$. -/
def drfgtWarmStep {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTWarmState n d r) :
    DRFGTWarmState n d r :=
  let xNext : Fin n → Matrix (Fin d) (Fin r) ℝ :=
    fun i ↦ ∑ j : Fin n, W i j • st.x j - α • st.y i
  let lamNext : Fin n → Matrix (Fin d) (Fin r) ℝ :=
    fun i ↦ landingField lam (f i) (xNext i)
  { x := xNext
    y := fun i ↦ ∑ j : Fin n, W i j • st.y j + lamNext i - st.lamReg i
    lamReg := lamNext }

@[simp]
theorem drfgtWarmStep_x {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTWarmState n d r) (i : Fin n) :
    (drfgtWarmStep W α lam f st).x i = ∑ j : Fin n, W i j • st.x j - α • st.y i := by rfl

@[simp]
theorem drfgtWarmStep_y {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTWarmState n d r) (i : Fin n) :
    (drfgtWarmStep W α lam f st).y i =
      ∑ j : Fin n, W i j • st.y j +
        landingField lam (f i) ((drfgtWarmStep W α lam f st).x i) - st.lamReg i := by rfl

@[simp]
theorem drfgtWarmStep_lamReg {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTWarmState n d r) (i : Fin n) :
    (drfgtWarmStep W α lam f st).lamReg i =
      landingField lam (f i) ((drfgtWarmStep W α lam f st).x i) := by rfl

/-- Literal trajectory of Algorithm 1 initialized with $x_{i,0} = x_0$, $y_{i,0} = 0$, and
$\Lambda_{i,0} = 0$. -/
def drfgtWarmIter {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ)
    (x₀ : Matrix (Fin d) (Fin r) ℝ) : ℕ → DRFGTWarmState n d r
  | 0 => { x := fun _ ↦ x₀, y := fun _ ↦ 0, lamReg := fun _ ↦ 0 }
  | k + 1 => drfgtWarmStep W α lam f (drfgtWarmIter W α lam f x₀ k)

@[simp]
theorem drfgtWarmIter_zero_x {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) (i : Fin n) :
    (drfgtWarmIter W α lam f x₀ 0).x i = x₀ := by rfl

@[simp]
theorem drfgtWarmIter_zero_y {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) (i : Fin n) :
    (drfgtWarmIter W α lam f x₀ 0).y i = 0 := by rfl

@[simp]
theorem drfgtWarmIter_zero_lamReg {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) (i : Fin n) :
    (drfgtWarmIter W α lam f x₀ 0).lamReg i = 0 := by rfl

@[simp]
theorem drfgtWarmIter_succ {n d r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) (k : ℕ) :
    drfgtWarmIter W α lam f x₀ (k + 1) =
      drfgtWarmStep W α lam f (drfgtWarmIter W α lam f x₀ k) := by rfl

/-- Stacked network matrix $\mathbf{z} \in \mathbb{R}^{(n \times d) \times r}$ formed by vertically
concatenating agent matrices $(z_i)_{i \in \mathrm{Fin}\,n}$. -/
def stackMat {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin n × Fin d) (Fin r) ℝ :=
  Matrix.of fun ia b ↦ z ia.1 ia.2 b

theorem stackMat_def {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackMat z = Matrix.of fun ia b ↦ z ia.1 ia.2 b := by rfl

@[simp]
theorem stackMat_apply {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ)
    (i : Fin n) (a : Fin d) (b : Fin r) :
    stackMat z (i, a) b = z i a b := by rfl

/-- Stacked communication operator $\mathbf{W} = W \otimes I_d$. -/
def stackedMix (d : ℕ) {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem stackedMix_def (d : ℕ) {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    stackedMix d W = W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Euclidean network average $\bar{z} = \frac{1}{n}\sum_{i=1}^n z_i$. -/
def netAvg {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  (1 / (n : ℝ)) • ∑ i : Fin n, z i

theorem netAvg_def {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    netAvg z = (1 / (n : ℝ)) • ∑ i : Fin n, z i := by rfl

/-- Stacked network average $\bar{\mathbf{z}} = \mathbf{1}_n \otimes \bar{z}$. -/
def stackAvg {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin n × Fin d) (Fin r) ℝ :=
  stackMat (fun _ ↦ netAvg z)

theorem stackAvg_def {n d r : ℕ} (z : Fin n → Matrix (Fin d) (Fin r) ℝ) :
    stackAvg z = stackMat (fun _ ↦ netAvg z) := by rfl

/-- Safe step-size threshold $\alpha_{\mathrm{safe}}$ in networks:
$$\min\left\{
  \frac{(1-\sigma_W)^2\epsilon}{20\sqrt{n}(G + \lambda\epsilon(1+\epsilon))},\;
  \frac{\lambda\epsilon^2(1-\sigma_W)^2}{16 L'(G + \lambda\epsilon(1+\epsilon))},\;
  \frac{1}{2\lambda},\;
  \frac{\lambda\epsilon(1-\epsilon)}{
    2(G^2 + \lambda^2(1+\epsilon)\epsilon^2 + \frac{\epsilon^4\lambda^2}{16})}
\right\}.$$ -/
def safeStepSize (n : ℕ) (σW G lam ε Lp : ℝ) : ℝ :=
  min
    (min
      ((1 - σW) ^ 2 * ε / (20 * Real.sqrt n * (G + lam * ε * (1 + ε))))
      (lam * ε ^ 2 * (1 - σW) ^ 2 / (16 * Lp * (G + lam * ε * (1 + ε)))))
    (min
      (1 / (2 * lam))
      (lam * ε * (1 - ε) / (2 * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16))))

theorem safeStepSize_def (n : ℕ) (σW G lam ε Lp : ℝ) :
    safeStepSize n σW G lam ε Lp =
      min
        (min
          ((1 - σW) ^ 2 * ε / (20 * Real.sqrt n * (G + lam * ε * (1 + ε))))
          (lam * ε ^ 2 * (1 - σW) ^ 2 / (16 * Lp * (G + lam * ε * (1 + ε)))))
        (min
          (1 / (2 * lam))
          (lam * ε * (1 - ε) /
            (2 * (G ^ 2 + lam ^ 2 * (1 + ε) * ε ^ 2 + ε ^ 4 * lam ^ 2 / 16)))) := by rfl

/-- Spectral gap ratio $\Theta = \frac{1 + \sigma_W^2}{1 - \sigma_W^2}$. -/
def mixingRatio (σW : ℝ) : ℝ :=
  (1 + σW ^ 2) / (1 - σW ^ 2)

theorem mixingRatio_def (σW : ℝ) :
    mixingRatio σW = (1 + σW ^ 2) / (1 - σW ^ 2) := by rfl

/-- 2D consensus LTI transition matrix $\tilde{G}$. -/
def stabilityMatrix (σW α Lp : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * α ^ 2 * mixingRatio σW
    | 0, 1 => 8 * mixingRatio σW
    | 1, 0 => mixingRatio σW * α ^ 2 * Lp ^ 2
    | 1, 1 => (1 + σW ^ 2) / 2

@[simp]
theorem stabilityMatrix_00 (σW α Lp : ℝ) :
    stabilityMatrix σW α Lp 0 0 =
      (1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * α ^ 2 * mixingRatio σW := by rfl

@[simp]
theorem stabilityMatrix_01 (σW α Lp : ℝ) :
    stabilityMatrix σW α Lp 0 1 = 8 * mixingRatio σW := by rfl

@[simp]
theorem stabilityMatrix_10 (σW α Lp : ℝ) :
    stabilityMatrix σW α Lp 1 0 = mixingRatio σW * α ^ 2 * Lp ^ 2 := by rfl

@[simp]
theorem stabilityMatrix_11 (σW α Lp : ℝ) :
    stabilityMatrix σW α Lp 1 1 = (1 + σW ^ 2) / 2 := by rfl

/-- 2D consensus LTI state vector
$\tilde{\xi} = [\|\mathbf{y} - \bar{\mathbf{y}}\|_{\mathrm{F}}^2 / L',\;
L'\|\mathbf{x} - \bar{\mathbf{x}}\|_{\mathrm{F}}^2]^\top$. -/
def stabilityState {n d r : ℕ} (Lp : ℝ) (st : DRFGTState n d r) : Fin 2 → ℝ
  | 0 => ‖stackMat st.y - stackAvg st.y‖ ^ 2 / Lp
  | 1 => Lp * ‖stackMat st.x - stackAvg st.x‖ ^ 2

@[simp]
theorem stabilityState_zero {n d r : ℕ} (Lp : ℝ) (st : DRFGTState n d r) :
    stabilityState Lp st 0 = ‖stackMat st.y - stackAvg st.y‖ ^ 2 / Lp := by rfl

@[simp]
theorem stabilityState_one {n d r : ℕ} (Lp : ℝ) (st : DRFGTState n d r) :
    stabilityState Lp st 1 = Lp * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by rfl

/-- 2D consensus LTI input signal
$\tilde{u} =
[4 L' \alpha^2 \frac{1 + \sigma_W^2}{1 - \sigma_W^2}\|\bar{\mathbf{y}}\|_{\mathrm{F}}^2,\;
0]^\top$. -/
def stabilityInput {n d r : ℕ} (σW α Lp : ℝ) (st : DRFGTState n d r) : Fin 2 → ℝ
  | 0 => 4 * Lp * α ^ 2 * mixingRatio σW * ‖stackAvg st.y‖ ^ 2
  | 1 => 0

@[simp]
theorem stabilityInput_zero {n d r : ℕ} (σW α Lp : ℝ) (st : DRFGTState n d r) :
    stabilityInput σW α Lp st 0 =
      4 * Lp * α ^ 2 * mixingRatio σW * ‖stackAvg st.y‖ ^ 2 := by rfl

@[simp]
theorem stabilityInput_one {n d r : ℕ} (σW α Lp : ℝ) (st : DRFGTState n d r) :
    stabilityInput σW α Lp st 1 = 0 := by rfl

/-- Coupling constant $\Phi = \frac{4 L'}{\rho \mu'} + \frac{8 L' C^2}{\rho^2 \mu'}$ in the local
linear convergence analysis. -/
def plCouplingConst (Lp ρ μ' C : ℝ) : ℝ :=
  4 * Lp / (ρ * μ') + 8 * Lp * C ^ 2 / (ρ ^ 2 * μ')

theorem plCouplingConst_def (Lp ρ μ' C : ℝ) :
    plCouplingConst Lp ρ μ' C = 4 * Lp / (ρ * μ') + 8 * Lp * C ^ 2 / (ρ ^ 2 * μ') := by rfl

/-- 3D state vector $\xi = [\|\mathbf{y} - \bar{\mathbf{y}}\|_{\mathrm{F}}^2 / L',\;
L'\|\mathbf{x} - \bar{\mathbf{x}}\|_{\mathrm{F}}^2,\;
n(\mathcal{L}(\bar{x}) - \mathcal{L}_{\mathcal{S}}^*)]^\top$ for local linear convergence. -/
def localLinearState {n d r : ℕ} (γ Lp fStar : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) : Fin 3 → ℝ
  | 0 => ‖stackMat st.y - stackAvg st.y‖ ^ 2 / Lp
  | 1 => Lp * ‖stackMat st.x - stackAvg st.x‖ ^ 2
  | 2 => (n : ℝ) * (meritFunc γ (globalObj f) (netAvg st.x) - fStar)

@[simp]
theorem localLinearState_zero {n d r : ℕ} (γ Lp fStar : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    localLinearState γ Lp fStar f st 0 = ‖stackMat st.y - stackAvg st.y‖ ^ 2 / Lp := by rfl

@[simp]
theorem localLinearState_one {n d r : ℕ} (γ Lp fStar : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    localLinearState γ Lp fStar f st 1 = Lp * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by rfl

@[simp]
theorem localLinearState_two {n d r : ℕ} (γ Lp fStar : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (st : DRFGTState n d r) :
    localLinearState γ Lp fStar f st 2 =
      (n : ℝ) * (meritFunc γ (globalObj f) (netAvg st.x) - fStar) := by rfl

/-- 3D transition matrix $M$ governing $\xi_k \le M \xi_{k-1}$ under the local Riemannian PŁ
condition. -/
def localLinearMatrix (σW α Lp ρ μ' C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * α ^ 2 * mixingRatio σW
    | 0, 1 => 8 * (1 + α ^ 2 * Lp ^ 2) * mixingRatio σW
    | 0, 2 => 96 * α ^ 2 * Lp ^ 2 * mixingRatio σW / ρ ^ 2
    | 1, 0 => α ^ 2 * Lp ^ 2 * mixingRatio σW
    | 1, 1 => (1 + σW ^ 2) / 2
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => α ^ 2 * Lp ^ 2 + α * Lp * C ^ 2 / ρ
    | 2, 2 => 1 - α * ρ * μ' / 4

@[simp]
theorem localLinearMatrix_00 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 0 0 =
      (1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * α ^ 2 * mixingRatio σW := by rfl

@[simp]
theorem localLinearMatrix_01 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 0 1 = 8 * (1 + α ^ 2 * Lp ^ 2) * mixingRatio σW := by rfl

@[simp]
theorem localLinearMatrix_02 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 0 2 =
      96 * α ^ 2 * Lp ^ 2 * mixingRatio σW / ρ ^ 2 := by rfl

@[simp]
theorem localLinearMatrix_10 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 1 0 = α ^ 2 * Lp ^ 2 * mixingRatio σW := by rfl

@[simp]
theorem localLinearMatrix_11 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 1 1 = (1 + σW ^ 2) / 2 := by rfl

@[simp]
theorem localLinearMatrix_12 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 1 2 = 0 := by rfl

@[simp]
theorem localLinearMatrix_20 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 2 0 = 0 := by rfl

@[simp]
theorem localLinearMatrix_21 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 2 1 = α ^ 2 * Lp ^ 2 + α * Lp * C ^ 2 / ρ := by rfl

@[simp]
theorem localLinearMatrix_22 (σW α Lp ρ μ' C : ℝ) :
    localLinearMatrix σW α Lp ρ μ' C 2 2 = 1 - α * ρ * μ' / 4 := by rfl

/-- Step-size upper bound for local linear convergence:
$$\min\left\{
  \frac{\rho}{2L'},\;
  \frac{1-\sigma_W^2}{\rho\mu'},\;
  \frac{\sqrt{1-\sigma_W^2}}{4 L' \sqrt{\Theta}\, (1 + 12\Phi / \rho^2)^{1/4}},\;
  \frac{1-\sigma_W^2}{16 L' \Theta}
\right\}.$$ -/
def localLinearStepBound (σW Lp ρ μ' C : ℝ) : ℝ :=
  min
    (min (ρ / (2 * Lp)) ((1 - σW ^ 2) / (ρ * μ')))
    (min
      (Real.sqrt (1 - σW ^ 2) /
        (4 * Lp * Real.sqrt (mixingRatio σW) *
          (1 + 12 * plCouplingConst Lp ρ μ' C / ρ ^ 2) ^ (1 / 4 : ℝ)))
      ((1 - σW ^ 2) / (16 * Lp * mixingRatio σW)))

theorem localLinearStepBound_def (σW Lp ρ μ' C : ℝ) :
    localLinearStepBound σW Lp ρ μ' C =
      min
        (min (ρ / (2 * Lp)) ((1 - σW ^ 2) / (ρ * μ')))
        (min
          (Real.sqrt (1 - σW ^ 2) /
            (4 * Lp * Real.sqrt (mixingRatio σW) *
              (1 + 12 * plCouplingConst Lp ρ μ' C / ρ ^ 2) ^ (1 / 4 : ℝ)))
          ((1 - σW ^ 2) / (16 * Lp * mixingRatio σW))) := by rfl

end Papers.arxiv_2405_11590

end

end
