module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v1), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulation, Homogeneous Networks, NCF, and Feed-Forward Architectures

Core definitions and basic API for Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence
in Deep Homogeneous Neural Networks for Small Initializations"*, `arXiv:2403.08121v1` (2025),
verified under standard Lean axioms:

1. **General homogeneous network & empirical loss setup**: dataset output vector `netOutputVec`,
   network Jacobian `netJacobian`, tripartite homogeneity/definability assumptions
   `IsSmoothHomogeneousNet` and `IsHomogeneousNet`, empirical loss `empiricalLoss`, loss derivative
   vector `lossDerivVec`, `IsAdmissibleLoss`, and canonical `squareLoss` and `logisticLoss`
   instances.
2. **Neural Correlation Function (NCF) & constrained sphere KKT points**: `ncf`, `normalizedNCF`,
   sphere-constrained nonlinear program `sphereMaxProgram`, smooth KKT predicates
   `IsSphereKKTPoint`, `IsNonnegSphereKKTPoint`, `IsNonzeroSphereKKTPoint`, and nonsmooth Clarke
   KKT predicates `IsClarkeSphereKKTPoint`, `IsNonnegClarkeSphereKKTPoint`,
   `IsNonzeroClarkeSphereKKTPoint` with $C^1$ equivalence bridges.
3. **Deep feed-forward networks & rank-one weight parameterizations**: Frobenius Hilbert weight
   space `FFWeights`, matrix accessors `FFWeights.mat` and `FFWeights.ofMat`, activations
   `leakyReLU` and `polyLeakyReLU`, coordinatewise activation `vecMap`, recursive layer map
   `ffHiddenAct` and network output `ffNet`, feed-forward NCF `ffNCF`, geometric degree sum
   `geomSum`, and rank-one hidden weight constructor `rankOneWeights`.

## Main declarations

- `netOutputVec`, `netJacobian`, `sphereOutputSup`, `sphereJacobianSup`
- `IsSmoothHomogeneousNet`, `IsHomogeneousNet`, `IsAdmissibleLoss`, `empiricalLoss`,
  `lossDerivVec`, `squareLoss`, `logisticLoss`
- `ncf`, `normalizedNCF`, `sphereMaxProgram`, `IsSphereKKTPoint`, `IsNonnegSphereKKTPoint`,
  `IsNonzeroSphereKKTPoint`, `IsClarkeSphereKKTPoint`, `IsNonnegClarkeSphereKKTPoint`,
  `IsNonzeroClarkeSphereKKTPoint`, `isClarkeSphereKKTPoint_iff_isSphereKKTPoint`
- `FFWeights`, `FFWeights.mat`, `FFWeights.ofMat`, `leakyReLU`, `polyLeakyReLU`, `vecMap`,
  `ffHiddenAct`, `ffNet`, `ffNCF`, `geomSum`, `vecOuter`, `rankOneWeights`, `reducedNCF`

## Source correspondence

- Problem setup & notation (`main.tex`, lines 115–145, 171):
  `\label{L_homo_assumption}` (`IsHomogeneousNet`, `IsSmoothHomogeneousNet`),
  `\label{loss_gn}` (`empiricalLoss`, `lossDerivVec`, `IsAdmissibleLoss`, `squareLoss`,
  `logisticLoss`), `ncf`, `sphereMaxProgram`, `IsSphereKKTPoint`, `IsNonnegSphereKKTPoint`,
  `IsNonzeroSphereKKTPoint`.
- Normalized NCF & sphere bounds (`main.tex`, lines 553–569):
  `\label{bd_sphere}` (`sphereOutputSup`, `sphereJacobianSup`), `\label{N_tilde_def}`
  (`normalizedNCF`).
- Feed-forward networks & rank-one constrained NCF (`main.tex`, lines 270–325):
  `\label{f_nn}` (`FFWeights`, `ffHiddenAct`, `ffNet`, `leakyReLU`, `polyLeakyReLU`),
  `\label{ncf_gn_const}` (`ffNCF`, `IsClarkeSphereKKTPoint`, `IsNonzeroClarkeSphereKKTPoint`,
  `geomSum`, `vecOuter`, `rankOneWeights`, `reducedNCF`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

/-! ### 1. General Homogeneous Neural Networks, Empirical Loss, and NCF -/

/-- Stacked network output vector $\mathcal{H}(\mathbf{X}; \mathbf{w}) \in \mathbb{R}^n$ across
$n$ inputs $\mathbf{x}_1, \dots, \mathbf{x}_n \in \mathbb{R}^d$. -/
noncomputable def netOutputVec {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ H (X i) w

theorem netOutputVec_def {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    netOutputVec X H = fun w ↦ WithLp.toLp 2 fun i ↦ H (X i) w := by rfl

@[simp]
theorem netOutputVec_ofLp {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    (netOutputVec X H w).ofLp i = H (X i) w := by rfl

/-- Jacobian $\mathcal{J}(\mathbf{X}; \mathbf{w}) : \mathbb{R}^k \to \mathbb{R}^n$ of
$\mathbf{w} \mapsto \mathcal{H}(\mathbf{X}; \mathbf{w})$ with respect to $\mathbf{w}$. -/
noncomputable def netJacobian {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (netOutputVec X H) w

theorem netJacobian_def {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    netJacobian X H = fun w ↦ fderiv ℝ (netOutputVec X H) w := by rfl

@[simp]
theorem netJacobian_apply {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (w v : EuclideanSpace ℝ (Fin k)) :
    netJacobian X H w v = fderiv ℝ (netOutputVec X H) w v := by rfl

/-- Supremum $\beta = \sup_{\|\mathbf{w}\|_2 = 1} \|\mathcal{H}(\mathbf{X}; \mathbf{w})\|_2$ on
the unit sphere (zero when $k = 0$, where the unit sphere is empty). -/
noncomputable def sphereOutputSup {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  sSup ((fun w : EuclideanSpace ℝ (Fin k) ↦ ‖netOutputVec X H w‖) ''
    Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)

theorem sphereOutputSup_def {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    sphereOutputSup X H =
      sSup ((fun w : EuclideanSpace ℝ (Fin k) ↦ ‖netOutputVec X H w‖) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := by rfl

/-- Supremum $\alpha = \sup_{\|\mathbf{w}\|_2 = 1} \|\mathcal{J}(\mathbf{X}; \mathbf{w})\|_2$ of
the operator norm on the unit sphere. -/
noncomputable def sphereJacobianSup {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  sSup ((fun w : EuclideanSpace ℝ (Fin k) ↦ ‖netJacobian X H w‖) ''
    Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)

theorem sphereJacobianSup_def {d k n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    sphereJacobianSup X H =
      sSup ((fun w : EuclideanSpace ℝ (Fin k) ↦ ‖netJacobian X H w‖) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := by rfl

/-- Positive $L$-homogeneous smooth network regularity ($L > 0$) with locally Lipschitz output,
definability in an o-minimal structure on $\mathbb{R}$ including polynomials and the real
exponential, and locally Lipschitz gradient. Covers both $L = 2$ and $L > 2$. -/
structure IsSmoothHomogeneousNet {d k : ℕ} (L : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) : Prop where
  /-- Positivity of the homogeneity degree $L > 0$. -/
  deg_pos : 0 < L
  /-- Local Lipschitz continuity of $\mathbf{w} \mapsto \mathcal{H}(\mathbf{x}; \mathbf{w})$. -/
  locallyLipschitz : ∀ x, LocallyLipschitz (H x)
  /-- Definability of $\mathbf{w} \mapsto \mathcal{H}(\mathbf{x}; \mathbf{w})$ in a common
  o-minimal structure on $\mathbb{R}$ that includes polynomials and the real exponential. -/
  definable_exp : ∃ D : Real.OMinimalStructure,
    D.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ Real.exp (t 0)) ∧
    ∀ x, D.IsDefinableFun Set.univ (fun w : Fin k → ℝ ↦ H x (WithLp.toLp 2 w))
  /-- Positive $L$-homogeneity $\mathcal{H}(\mathbf{x}; c \mathbf{w}) =
  c^L \mathcal{H}(\mathbf{x}; \mathbf{w})$ for all $c > 0$. -/
  homogeneous : ∀ x (c : ℝ), 0 < c → ∀ w, H x (c • w) = c ^ L * H x w
  /-- Everywhere differentiability in the weight vector $\mathbf{w}$. -/
  differentiable : ∀ x, Differentiable ℝ (H x)
  /-- Local Lipschitz continuity of $\mathbf{w} \mapsto \nabla_{\mathbf{w}}
  \mathcal{H}(\mathbf{x}; \mathbf{w})$. -/
  locallyLipschitz_grad : ∀ x, LocallyLipschitz (fun w ↦ gradient (H x) w)

/-- Tripartite deep homogeneity assumption ($L > 2$): local Lipschitzness and definability in an
o-minimal structure on $\mathbb{R}$ that includes polynomials and the real exponential, positive
$L$-homogeneity with $L > 2$, and differentiability with locally Lipschitz gradient. -/
structure IsHomogeneousNet {d k : ℕ} (L : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) : Prop where
  /-- Deep homogeneity degree strictly exceeding $2$. -/
  two_lt_deg : 2 < L
  /-- Local Lipschitz continuity of $\mathbf{w} \mapsto \mathcal{H}(\mathbf{x}; \mathbf{w})$. -/
  locallyLipschitz : ∀ x, LocallyLipschitz (H x)
  /-- Definability in an o-minimal structure on $\mathbb{R}$ that includes polynomials and the
  real exponential. -/
  definable_exp : ∃ D : Real.OMinimalStructure,
    D.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ Real.exp (t 0)) ∧
    ∀ x, D.IsDefinableFun Set.univ (fun w : Fin k → ℝ ↦ H x (WithLp.toLp 2 w))
  /-- Positive $L$-homogeneity $\mathcal{H}(\mathbf{x}; c \mathbf{w}) =
  c^L \mathcal{H}(\mathbf{x}; \mathbf{w})$ for all $c > 0$. -/
  homogeneous : ∀ x (c : ℝ), 0 < c → ∀ w, H x (c • w) = c ^ L * H x w
  /-- Everywhere differentiability in $\mathbf{w}$. -/
  differentiable : ∀ x, Differentiable ℝ (H x)
  /-- Local Lipschitz continuity of $\mathbf{w} \mapsto \nabla_{\mathbf{w}}
  \mathcal{H}(\mathbf{x}; \mathbf{w})$. -/
  locallyLipschitz_grad : ∀ x, LocallyLipschitz (fun w ↦ gradient (H x) w)

/-- Every `IsHomogeneousNet` ($L > 2$) satisfies `IsSmoothHomogeneousNet` ($L > 0$). -/
theorem IsHomogeneousNet.toIsSmoothHomogeneousNet {d k : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) : IsSmoothHomogeneousNet L H :=
  { deg_pos := by linarith [hH.two_lt_deg]
    locallyLipschitz := hH.locallyLipschitz
    definable_exp := hH.definable_exp
    homogeneous := hH.homogeneous
    differentiable := hH.differentiable
    locallyLipschitz_grad := hH.locallyLipschitz_grad }

theorem isHomogeneousNet_iff_two_lt_and_smooth {d k : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} :
    IsHomogeneousNet L H ↔ 2 < L ∧ IsSmoothHomogeneousNet L H := by
  exact ⟨fun h ↦ ⟨h.two_lt_deg, h.toIsSmoothHomogeneousNet⟩,
    fun ⟨h2, hs⟩ ↦ ⟨h2, hs.locallyLipschitz, hs.definable_exp, hs.homogeneous,
      hs.differentiable, hs.locallyLipschitz_grad⟩⟩

/-- Admissibility of a scalar loss function $\ell(\hat{y}, y)$: differentiability in the
prediction $\hat{y}$ with locally Lipschitz derivative $\hat{y} \mapsto \partial_{\hat{y}}
\ell(\hat{y}, y)$ for every target label $y \in \mathbb{R}$. -/
def IsAdmissibleLoss (loss : ℝ → ℝ → ℝ) : Prop :=
  (∀ y : ℝ, Differentiable ℝ (fun yhat ↦ loss yhat y)) ∧
    (∀ y : ℝ, LocallyLipschitz (fun yhat ↦ deriv (fun u ↦ loss u y) yhat))

theorem isAdmissibleLoss_def (loss : ℝ → ℝ → ℝ) :
    IsAdmissibleLoss loss =
      ((∀ y : ℝ, Differentiable ℝ (fun yhat ↦ loss yhat y)) ∧
        (∀ y : ℝ, LocallyLipschitz (fun yhat ↦ deriv (fun u ↦ loss u y) yhat))) := by rfl

@[simp]
theorem isAdmissibleLoss_iff {loss : ℝ → ℝ → ℝ} :
    IsAdmissibleLoss loss ↔
      (∀ y : ℝ, Differentiable ℝ (fun yhat ↦ loss yhat y)) ∧
        (∀ y : ℝ, LocallyLipschitz (fun yhat ↦ deriv (fun u ↦ loss u y) yhat)) := by rfl

/-- Empirical training loss $\mathcal{L}(\mathbf{w}) = \sum_{i=1}^n
\ell(\mathcal{H}(\mathbf{x}_i; \mathbf{w}), y_i)$. -/
def empiricalLoss {d k n : ℕ} (loss : ℝ → ℝ → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin n, loss (H (X i) w) (y.ofLp i)

theorem empiricalLoss_def {d k n : ℕ} (loss : ℝ → ℝ → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    empiricalLoss loss X y H = fun w ↦ ∑ i : Fin n, loss (H (X i) w) (y.ofLp i) := by rfl

@[simp]
theorem empiricalLoss_apply {d k n : ℕ} (loss : ℝ → ℝ → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    empiricalLoss loss X y H w = ∑ i : Fin n, loss (H (X i) w) (y.ofLp i) := by rfl

/-- Vector of prediction-wise loss derivatives
$\ell'(\mathbf{z}, \mathbf{y}) = [\partial_{\hat{y}}\ell(z_1, y_1), \dots,
\partial_{\hat{y}}\ell(z_n, y_n)]^\top \in \mathbb{R}^n$. -/
noncomputable def lossDerivVec {n : ℕ} (loss : ℝ → ℝ → ℝ)
    (z y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ deriv (fun yhat ↦ loss yhat (y.ofLp i)) (z.ofLp i)

theorem lossDerivVec_def {n : ℕ} (loss : ℝ → ℝ → ℝ) :
    lossDerivVec (n := n) loss =
      fun z y ↦ WithLp.toLp 2 fun i ↦ deriv (fun yhat ↦ loss yhat (y.ofLp i)) (z.ofLp i) := by rfl

@[simp]
theorem lossDerivVec_ofLp {n : ℕ} (loss : ℝ → ℝ → ℝ)
    (z y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (lossDerivVec loss z y).ofLp i =
      deriv (fun yhat ↦ loss yhat (y.ofLp i)) (z.ofLp i) := by rfl

/-- Square loss $\ell(\hat{y}, y) = \frac{1}{2}(\hat{y} - y)^2$. -/
noncomputable def squareLoss (yhat y : ℝ) : ℝ := (1 / 2 : ℝ) * (yhat - y) ^ 2

theorem squareLoss_def : squareLoss = fun yhat y : ℝ ↦ (1 / 2 : ℝ) * (yhat - y) ^ 2 := by rfl

@[simp]
theorem squareLoss_apply (yhat y : ℝ) : squareLoss yhat y = (1 / 2 : ℝ) * (yhat - y) ^ 2 := by rfl

theorem hasDerivAt_squareLoss (yhat y : ℝ) :
    HasDerivAt (fun u ↦ squareLoss u y) (yhat - y) yhat := by
  have h0 : HasDerivAt (fun u : ℝ ↦ u - y) 1 yhat := by
    simpa using (hasDerivAt_id' yhat).sub_const y
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u - y) ^ 2)
      ((1 / 2 : ℝ) * ((2 : ℕ) * (yhat - y) ^ (2 - 1) * 1)) yhat :=
    (h0.pow 2).const_mul (1 / 2 : ℝ)
  simpa [squareLoss] using h1.congr_deriv (by ring)

theorem deriv_squareLoss (yhat y : ℝ) :
    deriv (fun u ↦ squareLoss u y) yhat = yhat - y :=
  (hasDerivAt_squareLoss yhat y).deriv

/-- Square loss satisfies `IsAdmissibleLoss`. -/
theorem isAdmissibleLoss_squareLoss : IsAdmissibleLoss squareLoss := by
  refine ⟨fun y yhat ↦ (hasDerivAt_squareLoss yhat y).differentiableAt, fun y ↦ ?_⟩
  have hlip := (LipschitzWith.id).sub (LipschitzWith.const y)
  have heq : (fun yhat : ℝ ↦ deriv (fun u ↦ squareLoss u y) yhat) = fun yhat ↦ yhat - y :=
    funext fun yhat ↦ deriv_squareLoss yhat y
  rw [heq]
  exact hlip.locallyLipschitz

@[simp]
theorem neg_lossDerivVec_squareLoss_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    -lossDerivVec squareLoss 0 y = y := by
  ext i
  simp

/-- Logistic loss $\ell(\hat{y}, y) = \log(1 + \exp(-\hat{y} y))$. -/
noncomputable def logisticLoss (yhat y : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-yhat * y))

theorem logisticLoss_def :
    logisticLoss = fun yhat y : ℝ ↦ Real.log (1 + Real.exp (-yhat * y)) := by rfl

@[simp]
theorem logisticLoss_apply (yhat y : ℝ) :
    logisticLoss yhat y = Real.log (1 + Real.exp (-yhat * y)) := by rfl

theorem hasDerivAt_logisticLoss (yhat y : ℝ) :
    HasDerivAt (fun u ↦ logisticLoss u y)
      (-y * Real.exp (-yhat * y) / (1 + Real.exp (-yhat * y))) yhat := by
  have hexp : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp (-u * y))
      (-y * Real.exp (-yhat * y)) yhat := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -u * y) (-y) yhat := by
      simpa using ((hasDerivAt_id' yhat).neg).mul_const y
    simpa [mul_comm] using (hlin.exp).const_add (1 : ℝ)
  have hpos : 1 + Real.exp (-yhat * y) ≠ 0 := by positivity
  simpa [logisticLoss, div_eq_mul_inv, mul_comm] using hexp.log hpos

theorem deriv_logisticLoss (yhat y : ℝ) :
    deriv (fun u ↦ logisticLoss u y) yhat =
      -y * Real.exp (-yhat * y) / (1 + Real.exp (-yhat * y)) :=
  (hasDerivAt_logisticLoss yhat y).deriv

/-- Logistic loss satisfies `IsAdmissibleLoss`. -/
theorem isAdmissibleLoss_logisticLoss : IsAdmissibleLoss logisticLoss := by
  refine ⟨fun y yhat ↦ (hasDerivAt_logisticLoss yhat y).differentiableAt, fun y ↦ ?_⟩
  have hcd : ContDiff ℝ 1 (fun yhat : ℝ ↦
      -y * Real.exp (-yhat * y) / (1 + Real.exp (-yhat * y))) := by
    refine ContDiff.div ?_ ?_ (fun x ↦ by positivity)
    · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const))
    · exact contDiff_const.add (Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const))
  have heq : (fun yhat : ℝ ↦ deriv (fun u ↦ logisticLoss u y) yhat) =
      fun yhat ↦ -y * Real.exp (-yhat * y) / (1 + Real.exp (-yhat * y)) :=
    funext fun yhat ↦ deriv_logisticLoss yhat y
  rw [heq]
  exact hcd.locallyLipschitz

@[simp]
theorem neg_lossDerivVec_logisticLoss_zero {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    -lossDerivVec logisticLoss 0 y = (1 / 2 : ℝ) • y := by
  ext i
  change -(lossDerivVec logisticLoss 0 y).ofLp i = (1 / 2 : ℝ) * y.ofLp i
  rw [lossDerivVec_ofLp, deriv_logisticLoss]
  have h0 : (0 : EuclideanSpace ℝ (Fin n)).ofLp i = 0 := rfl
  rw [h0]
  simp only [neg_zero, zero_mul, Real.exp_zero]
  ring

/-- Neural Correlation Function (NCF) $\mathcal{N}_{\mathbf{z}, \mathcal{H}}(\mathbf{w}) =
\mathbf{z}^\top \mathcal{H}(\mathbf{X}; \mathbf{w})$. -/
noncomputable def ncf {d k n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ⟪z, netOutputVec X H w⟫_ℝ

theorem ncf_def {d k n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    ncf z X H = fun w ↦ ⟪z, netOutputVec X H w⟫_ℝ := by rfl

@[simp]
theorem ncf_apply {d k n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    ncf z X H w = ∑ i : Fin n, z.ofLp i * H (X i) w := by
  simp [ncf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Normalized Neural Correlation Function
$\tilde{\mathcal{N}}(\mathbf{u}) = \mathcal{N}_{\mathbf{z}, \mathcal{H}}(\mathbf{u}) /
\|\mathbf{u}\|_2^L$ for $\mathbf{u} \ne \mathbf{0}$. -/
noncomputable def normalizedNCF {d k n : ℕ} (L : ℝ) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ncf z X H u / ‖u‖ ^ L

theorem normalizedNCF_def {d k n : ℕ} (L : ℝ) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ) :
    normalizedNCF L z X H = fun u ↦ ncf z X H u / ‖u‖ ^ L := by rfl

@[simp]
theorem normalizedNCF_apply {d k n : ℕ} (L : ℝ) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    normalizedNCF L z X H u = ncf z X H u / ‖u‖ ^ L := by rfl

/-! ### 2. Smooth and Nonsmooth Sphere-Constrained KKT Points -/

section SphereKKTDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximization problem $\max_{\|u\|^2 = R} f(u)$, encoded canonically as a minimization
`Optimization.NonlinearProgram` with objective $-f(u)$ and equality constraint $\|u\|^2 - R = 0$. -/
def sphereMaxProgram (R : ℝ) (f : E → ℝ) : Optimization.NonlinearProgram E Unit Empty where
  obj u := -f u
  eqCon _ u := ‖u‖ ^ 2 - R
  ineqCon := Empty.elim

omit [InnerProductSpace ℝ E] in
theorem sphereMaxProgram_def (R : ℝ) (f : E → ℝ) :
    sphereMaxProgram R f =
      { obj := fun u ↦ -f u, eqCon := fun _ u ↦ ‖u‖ ^ 2 - R, ineqCon := Empty.elim } := by rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem sphereMaxProgram_obj (R : ℝ) (f : E → ℝ) (u : E) :
    (sphereMaxProgram R f).obj u = -f u := by rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem sphereMaxProgram_eqCon (R : ℝ) (f : E → ℝ) (i : Unit) (u : E) :
    (sphereMaxProgram R f).eqCon i u = ‖u‖ ^ 2 - R := by rfl

/-- First-order smooth KKT point of $\max_{\|u\|^2 = R} f(u)$ via
`Optimization.NonlinearProgram.IsKKTPoint`. -/
def IsSphereKKTPoint (R : ℝ) (f : E → ℝ) (u : E) : Prop :=
  ∃ μ : Unit → ℝ, (sphereMaxProgram R f).IsKKTPoint u μ Empty.elim

theorem isSphereKKTPoint_def (R : ℝ) (f : E → ℝ) (u : E) :
    IsSphereKKTPoint R f u =
      (∃ μ : Unit → ℝ, (sphereMaxProgram R f).IsKKTPoint u μ Empty.elim) := by rfl

/-- Non-negative smooth KKT point ($f(u) \ge 0$) of $\max_{\|u\|^2 = R} f(u)$. -/
def IsNonnegSphereKKTPoint (R : ℝ) (f : E → ℝ) (u : E) : Prop :=
  IsSphereKKTPoint R f u ∧ 0 ≤ f u

theorem isNonnegSphereKKTPoint_def (R : ℝ) (f : E → ℝ) (u : E) :
    IsNonnegSphereKKTPoint R f u = (IsSphereKKTPoint R f u ∧ 0 ≤ f u) := by rfl

@[simp]
theorem isNonnegSphereKKTPoint_iff {R : ℝ} {f : E → ℝ} {u : E} :
    IsNonnegSphereKKTPoint R f u ↔ IsSphereKKTPoint R f u ∧ 0 ≤ f u := by rfl

/-- Non-zero smooth KKT point ($f(u) \ne 0$) of $\max_{\|u\|^2 = R} f(u)$. -/
def IsNonzeroSphereKKTPoint (R : ℝ) (f : E → ℝ) (u : E) : Prop :=
  IsSphereKKTPoint R f u ∧ f u ≠ 0

theorem isNonzeroSphereKKTPoint_def (R : ℝ) (f : E → ℝ) (u : E) :
    IsNonzeroSphereKKTPoint R f u = (IsSphereKKTPoint R f u ∧ f u ≠ 0) := by rfl

@[simp]
theorem isNonzeroSphereKKTPoint_iff {R : ℝ} {f : E → ℝ} {u : E} :
    IsNonzeroSphereKKTPoint R f u ↔ IsSphereKKTPoint R f u ∧ f u ≠ 0 := by rfl

/-- Nonsmooth Clarke first-order KKT point of $\max_{\|u\|^2 = R} f(u)$:
$\|u\|^2 = R$ and $0 \in \partial f(u) + \lambda u$ (equivalently $-\lambda u \in \partial f(u)$)
for some $\lambda \in \mathbb{R}$. -/
def IsClarkeSphereKKTPoint (R : ℝ) (f : E → ℝ) (u : E) : Prop :=
  ‖u‖ ^ 2 = R ∧ ∃ lam : ℝ, -(lam • u) ∈ VariationalAnalysis.clarkeGradSubdiff f u

theorem isClarkeSphereKKTPoint_def (R : ℝ) (f : E → ℝ) (u : E) :
    IsClarkeSphereKKTPoint R f u =
      (‖u‖ ^ 2 = R ∧ ∃ lam : ℝ, -(lam • u) ∈ VariationalAnalysis.clarkeGradSubdiff f u) := by rfl

@[simp]
theorem isClarkeSphereKKTPoint_iff {R : ℝ} {f : E → ℝ} {u : E} :
    IsClarkeSphereKKTPoint R f u ↔
      ‖u‖ ^ 2 = R ∧ ∃ lam : ℝ, -(lam • u) ∈ VariationalAnalysis.clarkeGradSubdiff f u := by rfl

/-- Equivalent formulation $0 \in \lambda u + \partial f(u)$ matching the paper's KKT inclusion. -/
theorem isClarkeSphereKKTPoint_iff_zero_mem_add {R : ℝ} {f : E → ℝ} {u : E} :
    IsClarkeSphereKKTPoint R f u ↔
      ‖u‖ ^ 2 = R ∧ ∃ lam : ℝ, (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f u + {lam • u} := by
  rw [isClarkeSphereKKTPoint_iff]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ ?_
  constructor
  · intro h
    exact ⟨-(lam • u), h, lam • u, rfl, neg_add_cancel (lam • u)⟩
  · rintro ⟨g, hg, v, rfl, hsum⟩
    have hge : g = -(lam • u) := eq_neg_of_add_eq_zero_left hsum
    rwa [← hge]

/-- Non-negative Clarke KKT point ($f(u) \ge 0$) of $\max_{\|u\|^2 = R} f(u)$. -/
def IsNonnegClarkeSphereKKTPoint (R : ℝ) (f : E → ℝ) (u : E) : Prop :=
  IsClarkeSphereKKTPoint R f u ∧ 0 ≤ f u

theorem isNonnegClarkeSphereKKTPoint_def (R : ℝ) (f : E → ℝ) (u : E) :
    IsNonnegClarkeSphereKKTPoint R f u = (IsClarkeSphereKKTPoint R f u ∧ 0 ≤ f u) := by rfl

@[simp]
theorem isNonnegClarkeSphereKKTPoint_iff {R : ℝ} {f : E → ℝ} {u : E} :
    IsNonnegClarkeSphereKKTPoint R f u ↔ IsClarkeSphereKKTPoint R f u ∧ 0 ≤ f u := by rfl

/-- Non-zero Clarke KKT point ($f(u) \ne 0$) of $\max_{\|u\|^2 = R} f(u)$. -/
def IsNonzeroClarkeSphereKKTPoint (R : ℝ) (f : E → ℝ) (u : E) : Prop :=
  IsClarkeSphereKKTPoint R f u ∧ f u ≠ 0

theorem isNonzeroClarkeSphereKKTPoint_def (R : ℝ) (f : E → ℝ) (u : E) :
    IsNonzeroClarkeSphereKKTPoint R f u = (IsClarkeSphereKKTPoint R f u ∧ f u ≠ 0) := by rfl

@[simp]
theorem isNonzeroClarkeSphereKKTPoint_iff {R : ℝ} {f : E → ℝ} {u : E} :
    IsNonzeroClarkeSphereKKTPoint R f u ↔ IsClarkeSphereKKTPoint R f u ∧ f u ≠ 0 := by rfl

end SphereKKTDefs

section SphereKKTComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Explicit gradient characterization of `IsSphereKKTPoint`: $\|u\|^2 = R$ and
$\nabla f(u) = \lambda^* u$ for some multiplier $\lambda^* \in \mathbb{R}$. -/
theorem isSphereKKTPoint_iff_gradient {R : ℝ} {f : E → ℝ} {u : E}
    (hf : DifferentiableAt ℝ f u) :
    IsSphereKKTPoint R f u ↔ ‖u‖ ^ 2 = R ∧ ∃ lam : ℝ, gradient f u = lam • u := by
  have hdual_eq : ∀ v : E, InnerProductSpace.toDual ℝ E v = innerSL ℝ v := fun v ↦ by
    ext w
    simp
  have hnorm_grad : HasGradientAt (fun x : E ↦ ‖x‖ ^ 2 - R) ((2 : ℝ) • u) u := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual_eq]
    have hfd : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (innerSL ℝ ((2 : ℝ) • u)) u := by
      have hid : HasFDerivAt (fun x : E ↦ ⟪x, x⟫_ℝ) (innerSL ℝ ((2 : ℝ) • u)) u :=
        ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv (by
          ext v
          simp [two_smul, real_inner_comm])
      simpa only [real_inner_self_eq_norm_sq] using hid
    exact hfd.sub_const R
  have hneg_grad : HasGradientAt (fun x : E ↦ -f x) (-gradient f u) u := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).neg
  rw [isSphereKKTPoint_def]
  constructor
  · rintro ⟨μ, hKKT⟩
    rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient] at hKKT
    rcases hKKT with ⟨hfeas, -, -, hstat⟩
    rw [Optimization.NonlinearProgram.isFeasible_iff] at hfeas
    have hu : ‖u‖ ^ 2 = R := sub_eq_zero.mp (hfeas.1 ())
    have hg1 : gradient (sphereMaxProgram R f).obj u = -gradient f u := hneg_grad.gradient
    have hg2 : gradient ((sphereMaxProgram R f).eqCon ()) u = (2 : ℝ) • u := hnorm_grad.gradient
    refine ⟨hu, -2 * μ (), ?_⟩
    simp only [Fintype.sum_unique, Fintype.sum_empty, sub_zero, hg1, hg2] at hstat
    have h0 : -gradient f u - μ () • (2 : ℝ) • u = 0 := hstat
    calc
      gradient f u = -(μ () • (2 : ℝ) • u) := by
        simpa [sub_eq_zero] using neg_eq_iff_eq_neg.mp (sub_eq_zero.mp h0)
      _ = (-2 * μ ()) • u := by
        rw [smul_smul, ← neg_smul]
        ring_nf
  · rintro ⟨hu, lam, hgrad⟩
    refine ⟨fun _ ↦ -(lam / 2), ?_⟩
    rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient]
    refine ⟨?_, fun j ↦ j.elim, fun j ↦ j.elim, ?_⟩
    · rw [Optimization.NonlinearProgram.isFeasible_iff]
      exact ⟨fun _ ↦ by simp [hu], fun j ↦ j.elim⟩
    · have hg1 : gradient (sphereMaxProgram R f).obj u = -gradient f u := hneg_grad.gradient
      have hg2 : gradient ((sphereMaxProgram R f).eqCon ()) u = (2 : ℝ) • u := hnorm_grad.gradient
      simp only [Fintype.sum_unique, Fintype.sum_empty, sub_zero, hg1, hg2, hgrad]
      rw [smul_smul]
      have hscalar : -(lam / 2) * 2 = -lam := by ring
      rw [hscalar, neg_smul, sub_neg_eq_add, neg_add_cancel]

/-- Bridge theorem: whenever $f$ has a continuous gradient near $u$ (e.g. $f$ is $C^1$ or has
locally Lipschitz gradient), nonsmooth `IsClarkeSphereKKTPoint` coincides with smooth
`IsSphereKKTPoint`. -/
theorem isClarkeSphereKKTPoint_iff_isSphereKKTPoint {R : ℝ} {f : E → ℝ} {u : E}
    (hdiff : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ f y)
    (hcont : ContinuousAt (gradient f) u) :
    IsClarkeSphereKKTPoint R f u ↔ IsSphereKKTPoint R f u := by
  have hdual_eq : ∀ v : E, InnerProductSpace.toDual ℝ E v = innerSL ℝ v := fun v ↦ by
    ext w
    simp
  have hclarke : VariationalAnalysis.clarkeGradSubdiff f u = {gradient f u} := by
    refine HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt ?_ hcont
    filter_upwards [hdiff] with y hy
    rw [← hdual_eq]
    exact hasGradientAt_iff_hasFDerivAt.mp hy.hasGradientAt
  rw [isClarkeSphereKKTPoint_iff, hclarke, isSphereKKTPoint_iff_gradient hdiff.self_of_nhds]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨lam, hmem⟩
    exact ⟨-lam, by simpa [neg_smul] using hmem.symm⟩
  · rintro ⟨lam, hgrad⟩
    exact ⟨-lam, by simp [hgrad]⟩

end SphereKKTComplete

/-! ### 3. Deep Feed-Forward Neural Networks and Rank-One Weights -/

/-- Trainable weight tuple $(\mathbf{W}_1, \dots, \mathbf{W}_L)$ of an $L$-layer feed-forward
neural network with layer dimensions `dims : Fin (L + 1) → ℕ`, equipped with the Frobenius $L^2$
Hilbert space structure (`‖W‖ ^ 2 = ∑_l ‖W_l‖_F^2`). -/
abbrev FFWeights {L : ℕ} (dims : Fin (L + 1) → ℕ) : Type :=
  PiLp 2 fun l : Fin L ↦ EuclideanSpace ℝ (Fin (dims l.succ) × Fin (dims l.castSucc))

/-- Extract the $l$-th weight matrix $\mathbf{W}_l \in \mathbb{R}^{k_l \times k_{l-1}}$. -/
def FFWeights.mat {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims) (l : Fin L) :
    Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ :=
  Matrix.of fun r c ↦ (W.ofLp l).ofLp (r, c)

theorem FFWeights.mat_def {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims) (l : Fin L) :
    W.mat l = Matrix.of fun r c ↦ (W.ofLp l).ofLp (r, c) := by rfl

@[simp]
theorem FFWeights.mat_apply {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims)
    (l : Fin L) (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)) :
    W.mat l r c = (W.ofLp l).ofLp (r, c) := by rfl

/-- Construct `FFWeights dims` from a family of layer matrices. -/
noncomputable def FFWeights.ofMat {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (M : ∀ l : Fin L, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    FFWeights dims :=
  WithLp.toLp 2 fun l ↦ WithLp.toLp 2 fun rc ↦ M l rc.1 rc.2

theorem FFWeights.ofMat_def {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (M : ∀ l : Fin L, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    FFWeights.ofMat M = WithLp.toLp 2 fun l ↦ WithLp.toLp 2 fun rc ↦ M l rc.1 rc.2 := by rfl

@[simp]
theorem FFWeights.mat_ofMat {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (M : ∀ l : Fin L, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) (l : Fin L) :
    (FFWeights.ofMat M).mat l = M l := by
  ext r c
  rfl

@[simp]
theorem FFWeights.ofMat_mat {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims) :
    FFWeights.ofMat W.mat = W := by
  ext l rc
  rfl

@[ext]
theorem FFWeights.ext_mat {L : ℕ} {dims : Fin (L + 1) → ℕ} {W₁ W₂ : FFWeights dims}
    (h : ∀ l : Fin L, W₁.mat l = W₂.mat l) : W₁ = W₂ := by
  rw [← FFWeights.ofMat_mat W₁, ← FFWeights.ofMat_mat W₂]
  congr 1
  funext l
  exact h l

/-- Squared norm of `FFWeights` equals the sum of squared Frobenius norms across all $L$ layers. -/
theorem FFWeights.norm_sq_eq {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims) :
    ‖W‖ ^ 2 = ∑ l : Fin L, ∑ r : Fin (dims l.succ), ∑ c : Fin (dims l.castSucc),
      (W.mat l r c) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp

/-- Inner product on `FFWeights` equals $\sum_{l=1}^L \mathrm{tr}(W_{1,l}^\top W_{2,l})$. -/
theorem FFWeights.inner_eq {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : FFWeights dims) :
    ⟪W₁, W₂⟫_ℝ = ∑ l : Fin L, ∑ r : Fin (dims l.succ), ∑ c : Fin (dims l.castSucc),
      W₁.mat l r c * W₂.mat l r c := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp [mul_comm]

/-- Leaky ReLU activation $\sigma(x) = \max(x, \alpha x)$. -/
def leakyReLU (α x : ℝ) : ℝ := max x (α * x)

theorem leakyReLU_def (α : ℝ) : leakyReLU α = fun x ↦ max x (α * x) := by rfl

@[simp]
theorem leakyReLU_apply (α x : ℝ) : leakyReLU α x = max x (α * x) := by rfl

theorem leakyReLU_one (x : ℝ) : leakyReLU 1 x = x := by simp [leakyReLU]

theorem leakyReLU_zero_right (α : ℝ) : leakyReLU α 0 = 0 := by simp [leakyReLU]

/-- Polynomial Leaky ReLU activation $\sigma(x) = \max(x, \alpha x)^p$. -/
def polyLeakyReLU (α : ℝ) (p : ℕ) (x : ℝ) : ℝ := max x (α * x) ^ p

theorem polyLeakyReLU_def (α : ℝ) (p : ℕ) :
    polyLeakyReLU α p = fun x ↦ max x (α * x) ^ p := by rfl

@[simp]
theorem polyLeakyReLU_apply (α : ℝ) (p : ℕ) (x : ℝ) :
    polyLeakyReLU α p x = max x (α * x) ^ p := by rfl

theorem polyLeakyReLU_one_exp (α x : ℝ) : polyLeakyReLU α 1 x = leakyReLU α x := by
  simp [polyLeakyReLU, leakyReLU]

theorem polyLeakyReLU_one_slope (p : ℕ) (x : ℝ) : polyLeakyReLU 1 p x = x ^ p := by
  simp [polyLeakyReLU]

/-- Coordinatewise application of a scalar function $\sigma : \mathbb{R} \to \mathbb{R}$ on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def vecMap {m : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ σ (v.ofLp i)

theorem vecMap_def {m : ℕ} (σ : ℝ → ℝ) :
    vecMap (m := m) σ = fun v ↦ WithLp.toLp 2 fun i ↦ σ (v.ofLp i) := by rfl

@[simp]
theorem vecMap_ofLp {m : ℕ} (σ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (vecMap σ v).ofLp i = σ (v.ofLp i) := by rfl

/-- Matrix-vector action on `EuclideanSpace`. -/
noncomputable def matVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (v : EuclideanSpace ℝ (Fin c)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

theorem matVec_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    matVec M = fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp) := by rfl

@[simp]
theorem matVec_ofLp {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (v : EuclideanSpace ℝ (Fin c)) (i : Fin r) :
    (matVec M v).ofLp i = (M *ᵥ v.ofLp) i := by rfl

/-- Post-activation feature vector $\phi^l(\mathbf{x}) \in \mathbb{R}^{k_l}$ at layer
$l \in \{0, \dots, L\}$ (with $\phi^0(\mathbf{x}) = \mathbf{x}$ and
$\phi^{l+1}(\mathbf{x}) = \sigma(\mathbf{W}_{l+1} \phi^l(\mathbf{x}))$). -/
noncomputable def ffHiddenAct {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ l : Fin (L + 1), EuclideanSpace ℝ (Fin (dims l))
  | ⟨0, _⟩ => x
  | ⟨l + 1, hl⟩ =>
      let prev : Fin L := ⟨l, Nat.lt_of_succ_lt_succ hl⟩
      vecMap σ (matVec (W.mat prev) (ffHiddenAct σ W x prev.castSucc))

@[simp]
theorem ffHiddenAct_zero {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ffHiddenAct σ W x 0 = x := by
  change ffHiddenAct σ W x ⟨0, Nat.zero_lt_succ L⟩ = x
  rw [ffHiddenAct]

@[simp]
theorem ffHiddenAct_succ {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) (l : Fin L) :
    ffHiddenAct σ W x l.succ = vecMap σ (matVec (W.mat l) (ffHiddenAct σ W x l.castSucc)) := by
  rcases l with ⟨l, hl⟩
  change ffHiddenAct σ W x ⟨l + 1, Nat.succ_lt_succ hl⟩ = _
  rw [ffHiddenAct]

/-- Pre-activation vector $\mathbf{h}^{l+1}(\mathbf{x}) = \mathbf{W}_{l+1} \phi^l(\mathbf{x}) \in
\mathbb{R}^{k_{l+1}}$ for layer $l : \mathrm{Fin}\;L$. -/
noncomputable def ffPreAct {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) (l : Fin L) :
    EuclideanSpace ℝ (Fin (dims l.succ)) :=
  matVec (W.mat l) (ffHiddenAct σ W x l.castSucc)

theorem ffPreAct_def {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) (l : Fin L) :
    ffPreAct σ W x l = matVec (W.mat l) (ffHiddenAct σ W x l.castSucc) := by rfl

@[simp]
theorem vecMap_ffPreAct {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) (l : Fin L) :
    vecMap σ (ffPreAct σ W x l) = ffHiddenAct σ W x l.succ := by
  rw [ffHiddenAct_succ, ffPreAct_def]

/-- Output $\mathcal{H}(\mathbf{x}; \mathbf{W}_1, \dots, \mathbf{W}_L) =
\mathbf{W}_L \sigma(\mathbf{W}_{L-1} \cdots \sigma(\mathbf{W}_1 \mathbf{x}) \cdots) \in \mathbb{R}$
of an $L$-layer feed-forward neural network (`dims (Fin.last L) = 1`), with no activation on the
final linear layer $\mathbf{W}_L$. -/
noncomputable def ffNet : {L : ℕ} → (ℝ → ℝ) → {dims : Fin (L + 1) → ℕ} →
    FFWeights dims → EuclideanSpace ℝ (Fin (dims 0)) → ℝ
  | 0, _, _, _, _ => 0
  | m + 1, σ, _, W, x =>
      ∑ r : Fin _, (ffPreAct σ W x (Fin.last m)).ofLp r

theorem ffNet_succ {m : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 1 + 1) → ℕ}
    (W : FFWeights dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ffNet σ W x =
      ∑ r : Fin (dims (Fin.last (m + 1))), (ffPreAct σ W x (Fin.last m)).ofLp r := by rfl

/-- When `dims (Fin.last (m + 1)) = 1`, `ffNet` evaluates the single coordinate of the top
linear layer $\mathbf{W}_L \phi^{L-1}(\mathbf{x})$. -/
theorem ffNet_eq_dotProduct {m : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 1 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 1)) = 1) (W : FFWeights dims)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ffNet σ W x =
      ∑ c : Fin (dims (Fin.last m).castSucc),
        W.mat (Fin.last m) ⟨0, by simp [hOut]⟩ c *
          (ffHiddenAct σ W x (Fin.last m).castSucc).ofLp c := by
  rw [ffNet_succ]
  have huniq : (Finset.univ : Finset (Fin (dims (Fin.last (m + 1))))) =
      {⟨0, by simp [hOut]⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext
    exact Nat.lt_one_iff.mp (lt_of_lt_of_eq i.2 hOut)
  rw [huniq, Finset.sum_singleton]
  simp [ffPreAct, matVec, Matrix.mulVec, dotProduct]

/-- Feed-forward Neural Correlation Function
$\mathcal{N}(\mathbf{W}_1, \dots, \mathbf{W}_L) = \sum_{i=1}^n y_i
\mathcal{H}(\mathbf{x}_i; \mathbf{W}_1, \dots, \mathbf{W}_L)$. -/
noncomputable def ffNCF {L n : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (W : FFWeights dims) : ℝ :=
  ∑ i : Fin n, y.ofLp i * ffNet σ W (X i)

theorem ffNCF_def {L n : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n)) :
    ffNCF σ X y = fun W ↦ ∑ i : Fin n, y.ofLp i * ffNet σ W (X i) := by rfl

@[simp]
theorem ffNCF_apply {L n : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (W : FFWeights dims) :
    ffNCF σ X y W = ∑ i : Fin n, y.ofLp i * ffNet σ W (X i) := by rfl

/-- Geometric sum $\hat{p} = \sum_{j=0}^{L-1} p^j = p^{L-1} + p^{L-2} + \dots + 1$. -/
def geomSum (p L : ℕ) : ℝ := ∑ j ∈ Finset.range L, (p : ℝ) ^ j

theorem geomSum_def (p L : ℕ) : geomSum p L = ∑ j ∈ Finset.range L, (p : ℝ) ^ j := by rfl

@[simp]
theorem geomSum_one_left (L : ℕ) : geomSum 1 L = (L : ℝ) := by simp [geomSum]

theorem geomSum_pos {p L : ℕ} (hL : 1 ≤ L) : 0 < geomSum p L := by
  rw [geomSum]
  have h0 : (0 : ℕ) ∈ Finset.range L := Finset.mem_range.mpr (by omega)
  have hnonneg : ∀ j ∈ Finset.range L, 0 ≤ (p : ℝ) ^ j := fun _ _ ↦ by positivity
  exact lt_of_lt_of_le (by simp) (Finset.single_le_sum hnonneg h0)

/-- Outer product $\mathbf{a} \mathbf{b}^\top \in \mathbb{R}^{r \times c}$ of two Euclidean
vectors. -/
def vecOuter {r c : ℕ} (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin c)) :
    Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ a.ofLp i * b.ofLp j

theorem vecOuter_def {r c : ℕ} (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin c)) :
    vecOuter a b = Matrix.of fun i j ↦ a.ofLp i * b.ofLp j := by rfl

@[simp]
theorem vecOuter_apply {r c : ℕ} (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin c))
    (i : Fin r) (j : Fin c) :
    vecOuter a b i j = a.ofLp i * b.ofLp j := by rfl

@[simp]
theorem matVec_vecOuter {r c : ℕ} (a : EuclideanSpace ℝ (Fin r)) (b : EuclideanSpace ℝ (Fin c))
    (x : EuclideanSpace ℝ (Fin c)) :
    matVec (vecOuter a b) x = ⟪b, x⟫_ℝ • a := by
  ext i
  simp [matVec, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    Finset.mul_sum, mul_comm, mul_assoc]

/-- Entrywise absolute value $|\mathbf{z}| \in \mathbb{R}^m$ of a Euclidean vector. -/
noncomputable def vecAbs {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  vecMap abs z

theorem vecAbs_def {m : ℕ} : vecAbs (m := m) = vecMap abs := by rfl

@[simp]
theorem vecAbs_ofLp {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (vecAbs z).ofLp i = |z.ofLp i| := by rfl

/-- Rank-one hidden weight tuple
$\overline{\mathbf{W}}_{1:L} = (\mathbf{a}_1 \mathbf{b}_1^\top, \dots,
\mathbf{a}_{L-1} \mathbf{b}_{L-1}^\top, \overline{\mathbf{w}}^\top)$ for an $L = (m + 2)$-layer
feed-forward network (`m : ℕ`, so $L = m + 2 \ge 2$). -/
noncomputable def rankOneWeights {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) :
    FFWeights dims :=
  FFWeights.ofMat <| Fin.lastCases
    (Matrix.of fun _ c ↦ wBar.ofLp c)
    (fun l : Fin (m + 1) ↦ vecOuter (a l) (b l))

theorem rankOneWeights_def {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) :
    rankOneWeights a b wBar =
      FFWeights.ofMat (Fin.lastCases (Matrix.of fun _ c ↦ wBar.ofLp c)
        (fun l : Fin (m + 1) ↦ vecOuter (a l) (b l))) := by rfl

@[simp]
theorem rankOneWeights_mat_castSucc {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (l : Fin (m + 1)) :
    (rankOneWeights a b wBar).mat l.castSucc = vecOuter (a l) (b l) := by
  rw [rankOneWeights_def, FFWeights.mat_ofMat, Fin.lastCases_castSucc]

@[simp]
theorem rankOneWeights_mat_last {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) :
    (rankOneWeights a b wBar).mat (Fin.last (m + 1)) = Matrix.of fun _ c ↦ wBar.ofLp c := by
  rw [rankOneWeights_def, FFWeights.mat_ofMat]
  exact Fin.lastCases_last

/-- Non-negativity of all entries of a Euclidean vector $\mathbf{v} \ge \mathbf{0}$. -/
def VecNonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, 0 ≤ v.ofLp i

theorem vecNonneg_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    VecNonneg v = (∀ i : Fin d, 0 ≤ v.ofLp i) := by rfl

@[simp]
theorem vecNonneg_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    VecNonneg v ↔ ∀ i : Fin d, 0 ≤ v.ofLp i := by rfl

/-- Reduced single-vector objective
$\sum_{i=1}^n y_i \sigma^{L-1}(\mathbf{x}_i^\top \mathbf{u})$ governing the input-layer
direction $\mathbf{b}_1 \in \mathbb{R}^d$ in the rank-one KKT characterizations. -/
noncomputable def reducedNCF {d n : ℕ} (σ : ℝ → ℝ) (numIter : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, y.ofLp i * (σ^[numIter] ⟪X i, u⟫_ℝ)

theorem reducedNCF_def {d n : ℕ} (σ : ℝ → ℝ) (numIter : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    reducedNCF σ numIter X y = fun u ↦ ∑ i : Fin n, y.ofLp i * (σ^[numIter] ⟪X i, u⟫_ℝ) := by rfl

@[simp]
theorem reducedNCF_apply {d n : ℕ} (σ : ℝ → ℝ) (numIter : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin d)) :
    reducedNCF σ numIter X y u = ∑ i : Fin n, y.ofLp i * (σ^[numIter] ⟪X i, u⟫_ℝ) := by rfl

end Papers.arxiv_2403_08121
