module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Hadi Susanto,
   "Neural networks for bifurcation and linear stability analysis of steady states in partial
   differential equations", arXiv:2407.19707, https://arxiv.org/abs/2407.19707. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Network Formulations for PDEs, Continuation, and Stability Analysis

This module formalizes Section 4 and the network architecture benchmarks of
Section 5 of Shahab and Susanto (2025), *Neural networks for bifurcation and
linear stability analysis of steady states in partial differential equations* (`arXiv:2407.19707`),
under standard Lean axioms.

## Main declarations

* **Activations, smoothness, and NN1 architecture**: `gaussianAct`, `contDiff_gaussianAct`,
  `ANN.contDiff_realize_gaussian`, `ANN.contDiff_realizeEuclidVec_gaussian`,
  `ANN.contDiff_realizeEuclidScalar_gaussian`, `nn_realize_contDiff_activations`,
  `nn_realizeEuclidScalar_contDiff_activations`, `twoHiddenLayerANN`, `realize_twoHiddenLayerANN`,
  `realize_twoHiddenLayerANN_eq_sum`, `uniformHiddenChain`, `uniformHiddenANN`,
  `paramCount_uniformHiddenANN`, `paramCount_eq_of_uniformHidden`, `bratu1D_burgers_paramCount_eq`,
  `bratu2D_paramCount_eq`, `fig1_paramCount_eq`, `nn1Loss`, `nn1Loss_nonneg`,
  `nn1Loss_eq_zero_iff`, and `isMinOn_nn1Loss_of_exact`.
* **Exact boundary condition enforcement**: `unitIntervalBoundary`, `frontier_unitInterval`,
  `unitSquare`, `unitSquareBoundary`, `frontier_unitSquare`, `enforceDirichlet1DSin`,
  `enforceDirichlet1DPoly`, `enforceDirichlet2DSin`, `enforceDirichlet2DPoly`, smoothness
  preservation, boundary vanishing, and boundary-loss annihilation reducing `nn1Loss` to
  `NeuralNetwork.physicsLoss`.
* **NN2 pseudo-arclength continuation**: `arclengthDefect`, `nn2Predictor`, `nn2Predictor_one`,
  `nn2CorrectorSystem`, `nn2Loss`, `nn2Loss_nonneg`, `nn2Loss_eq_zero_iff`,
  `isMinOn_nn2Loss_of_exact`, and `exists_nn2_continuation_branch_witness`.
* **NN3 eigenvalue problem and quadrature**: `nn3RayleighApprox`, `nn3RayleighExact1D`,
  `nn3RayleighTrapezoidal1D`, `abs_integral_sub_compositeTrapezoidal_rayleighNum_le`,
  `abs_integral_sub_compositeTrapezoidal_rayleighDen_le`,
  `abs_nn3RayleighExact1D_sub_trapezoidal_le`, `tendsto_nn3RayleighTrapezoidal1D`, `nn3Loss`,
  `nn3Loss_nonneg`, `nn3Loss_eq_zero_iff`, `isMinOn_nn3Loss_of_exact`, and
  `exists_nn3Loss_exact_and_nonexact`.
* **Sturm–Liouville nodeless ground-state maximality**: `isSturmLiouvilleSolOn_of_eigenEq`,
  `dirichletEigenvalue_le_of_nodeless`, `dirichletEigenvalue_lt_of_nodeless_of_not_const_mul`,
  `exists_mem_Ioo_eq_zero_of_lt_nodeless_eigenvalue`, `deriv_dirichletEigenvalue_le_of_nodeless`,
  `laplacian1D_mode_eigenvalue_le`, and `laplacian1D_higher_mode_strict_lt_and_zero`.

## Source correspondence

* `main.tex`:
  * `\label{formulation_NN1}`,
    `\label{numberofweight}`: `gaussianAct`, `contDiff_gaussianAct`,
    `nn_realize_contDiff_activations`, `twoHiddenLayerANN`, `realize_twoHiddenLayerANN`,
    `uniformHiddenChain`, `uniformHiddenANN`, `paramCount_uniformHiddenANN`,
    `paramCount_eq_of_uniformHidden`, `nn1Loss`, and Section 5 parameter count benchmarks (`46`,
    `151`, `1341`).
  * `\label{enforcing_BC}`: `enforceDirichlet1DSin`, `enforceDirichlet1DPoly`,
    `enforceDirichlet2DSin`, `enforceDirichlet2DPoly`, and their boundary-loss vanishing lemmas.
  * `\label{subsection_arclength}`, `\label{system2}`:
    `arclengthDefect`, `nn2Predictor`, `nn2CorrectorSystem`, and `nn2Loss`.
  * `\label{eigenvalueproblem_NN}`, `\label{loss2}`:
    `nn3RayleighApprox`, `nn3RayleighExact1D`, `nn3RayleighTrapezoidal1D`, `nn3Loss`, and the
    Sturm–Liouville nodeless ground-state maximality theorem.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2407_19707

private lemma hasDerivAt_sin_freq (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
  exact ((Real.hasDerivAt_sin (ω * x)).comp x hlin).congr_deriv (by ring)

private lemma hasDerivAt_freq_cos (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ω * Real.cos (ω * t)) (-(ω ^ 2) * Real.sin (ω * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
  exact (((Real.hasDerivAt_cos (ω * x)).comp x hlin).const_mul ω).congr_deriv (by ring)

/-! ### 1. NN1 Architecture, Smoothness, Parameter Counts, and Collocation Loss -/

section NN1Smoothness

/-- Gaussian activation function `x ↦ exp (-(x ^ 2))`. -/
noncomputable def gaussianAct (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2))

theorem gaussianAct_def (x : ℝ) : gaussianAct x = Real.exp (-(x ^ 2)) := rfl

@[simp, grind =]
theorem gaussianAct_apply (x : ℝ) : gaussianAct x = Real.exp (-(x ^ 2)) := rfl

/-- `gaussianAct` is strictly positive everywhere on `ℝ`. -/
theorem gaussianAct_pos (x : ℝ) : 0 < gaussianAct x := Real.exp_pos _

/-- `gaussianAct` is bounded above by `1` everywhere on `ℝ`. -/
theorem gaussianAct_le_one (x : ℝ) : gaussianAct x ≤ 1 := by
  rw [gaussianAct_apply, Real.exp_le_one_iff]; nlinarith [sq_nonneg x]

/-- `gaussianAct` is an even function on `ℝ`. -/
theorem gaussianAct_even (x : ℝ) : gaussianAct (-x) = gaussianAct x := by
  simp [gaussianAct_apply]

/-- The Gaussian activation `gaussianAct` is `ContDiff ℝ k` for every regularity order `k`. -/
theorem contDiff_gaussianAct {k : WithTop ℕ∞} : ContDiff ℝ k gaussianAct := by
  change ContDiff ℝ k fun x : ℝ ↦ Real.exp (-(x ^ 2))
  exact Real.contDiff_exp.comp ((contDiff_id.pow 2).neg)

namespace ANN

/-- Every `gaussianAct`-activated network realization `Φ.realize gaussianAct` is `ContDiff ℝ k`. -/
theorem contDiff_realize_gaussian (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Φ.realize gaussianAct) :=
  Φ.contDiff_realize contDiff_gaussianAct

/-- Every `gaussianAct`-activated Euclidean vector realization is `ContDiff ℝ k`. -/
theorem contDiff_realizeEuclidVec_gaussian (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    ContDiff ℝ k (Φ.realizeEuclidVec gaussianAct hin hout) :=
  Φ.contDiff_realizeEuclidVec contDiff_gaussianAct hin hout

/-- Every `gaussianAct`-activated Euclidean scalar realization is `ContDiff ℝ k`. -/
theorem contDiff_realizeEuclidScalar_gaussian (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ k (Φ.realizeEuclidScalar gaussianAct hin hout) :=
  Φ.contDiff_realizeEuclidScalar contDiff_gaussianAct hin hout

end ANN

/-- Unified $C^\infty$ smoothness theorem: for any feedforward network `Φ` and any activation
`a ∈ {Real.tanh, Real.sigmoid, gaussianAct}`, `Φ.realize a` is `ContDiff ℝ ⊤`. -/
theorem nn_realize_contDiff_activations (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : a ∈ ({Real.tanh, Real.sigmoid, gaussianAct} : Set (ℝ → ℝ))) :
    ContDiff ℝ ⊤ (Φ.realize a) := by
  rcases ha with rfl | rfl | rfl
  · exact Φ.contDiff_realize_tanh
  · exact Φ.contDiff_realize_sigmoid
  · exact ANN.contDiff_realize_gaussian Φ

/-- Unified $C^\infty$ smoothness theorem for Euclidean scalar realizations: for any feedforward
network `Φ` with `Φ.inDim = d`, `Φ.outDim = 1`, and `a ∈ {Real.tanh, Real.sigmoid, gaussianAct}`,
`Φ.realizeEuclidScalar a hin hout` is `ContDiff ℝ ⊤`. -/
theorem nn_realizeEuclidScalar_contDiff_activations (Φ : NeuralNetwork.ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) {a : ℝ → ℝ}
    (ha : a ∈ ({Real.tanh, Real.sigmoid, gaussianAct} : Set (ℝ → ℝ))) :
    ContDiff ℝ ⊤ (Φ.realizeEuclidScalar a hin hout) := by
  rcases ha with rfl | rfl | rfl
  · exact Φ.contDiff_realizeEuclidScalar_tanh hin hout
  · exact Φ.contDiff_realizeEuclidScalar_sigmoid hin hout
  · exact ANN.contDiff_realizeEuclidScalar_gaussian Φ hin hout

end NN1Smoothness

section TwoHiddenLayer

/-- Scalar-output neural network with two hidden layers of widths `q₁`, `q₂` and input dimension
`p`. -/
def twoHiddenLayerANN {p q₁ q₂ : ℕ} (L₁ : NeuralNetwork.AffineLayer p q₁)
    (L₂ : NeuralNetwork.AffineLayer q₁ q₂) (L₃ : NeuralNetwork.AffineLayer q₂ 1) :
    NeuralNetwork.ANN :=
  ⟨p, 1, NeuralNetwork.ANNChain.cons L₁
    (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))⟩

theorem twoHiddenLayerANN_def {p q₁ q₂ : ℕ} (L₁ : NeuralNetwork.AffineLayer p q₁)
    (L₂ : NeuralNetwork.AffineLayer q₁ q₂) (L₃ : NeuralNetwork.AffineLayer q₂ 1) :
    twoHiddenLayerANN L₁ L₂ L₃ = ⟨p, 1, NeuralNetwork.ANNChain.cons L₁
      (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))⟩ := rfl

@[simp, grind =] theorem inDim_twoHiddenLayerANN {p q₁ q₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer p q₁) (L₂ : NeuralNetwork.AffineLayer q₁ q₂)
    (L₃ : NeuralNetwork.AffineLayer q₂ 1) : (twoHiddenLayerANN L₁ L₂ L₃).inDim = p := rfl

@[simp, grind =] theorem outDim_twoHiddenLayerANN {p q₁ q₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer p q₁) (L₂ : NeuralNetwork.AffineLayer q₁ q₂)
    (L₃ : NeuralNetwork.AffineLayer q₂ 1) : (twoHiddenLayerANN L₁ L₂ L₃).outDim = 1 := rfl

/-- Output dimension `1` of `twoHiddenLayerANN` is nonzero. -/
instance instNeZeroOutDimTwoHiddenLayerANN {p q₁ q₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer p q₁) (L₂ : NeuralNetwork.AffineLayer q₁ q₂)
    (L₃ : NeuralNetwork.AffineLayer q₂ 1) :
    NeZero (twoHiddenLayerANN L₁ L₂ L₃).outDim := ⟨Nat.one_ne_zero⟩

@[simp, grind =] theorem length_twoHiddenLayerANN {p q₁ q₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer p q₁) (L₂ : NeuralNetwork.AffineLayer q₁ q₂)
    (L₃ : NeuralNetwork.AffineLayer q₂ 1) : (twoHiddenLayerANN L₁ L₂ L₃).length = 3 := rfl

@[simp, grind =] theorem hiddenLength_twoHiddenLayerANN {p q₁ q₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer p q₁) (L₂ : NeuralNetwork.AffineLayer q₁ q₂)
    (L₃ : NeuralNetwork.AffineLayer q₂ 1) : (twoHiddenLayerANN L₁ L₂ L₃).hiddenLength = 2 := rfl

@[simp, grind =] theorem dims_twoHiddenLayerANN {p q₁ q₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer p q₁) (L₂ : NeuralNetwork.AffineLayer q₁ q₂)
    (L₃ : NeuralNetwork.AffineLayer q₂ 1) :
    (twoHiddenLayerANN L₁ L₂ L₃).dims = [p, q₁, q₂, 1] := rfl

@[simp, grind =] theorem paramCount_twoHiddenLayerANN {p q₁ q₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer p q₁) (L₂ : NeuralNetwork.AffineLayer q₁ q₂)
    (L₃ : NeuralNetwork.AffineLayer q₂ 1) :
    (twoHiddenLayerANN L₁ L₂ L₃).paramCount = q₁ * (p + 1) + q₂ * (q₁ + 1) + (q₂ + 1) := by
  simp [twoHiddenLayerANN_def, NeuralNetwork.ANN.paramCount_mk, add_assoc]

/-- Explicit realization of a two-hidden-layer scalar-output network matching
`σ(σ(x W₁ + b₁) W₂ + b₂) W₃ + b₃`. -/
@[simp, grind =]
theorem realize_twoHiddenLayerANN {p q₁ q₂ : ℕ} (L₁ : NeuralNetwork.AffineLayer p q₁)
    (L₂ : NeuralNetwork.AffineLayer q₁ q₂) (L₃ : NeuralNetwork.AffineLayer q₂ 1)
    (σ : ℝ → ℝ) (x : Fin p → ℝ) :
    (twoHiddenLayerANN L₁ L₂ L₃).realize σ x 0 =
      L₃.eval (NeuralNetwork.multidimAct σ
        (L₂.eval (NeuralNetwork.multidimAct σ (L₁.eval x)))) 0 := rfl

/-- Expanded matrix-sum realization of a two-hidden-layer scalar-output network. -/
theorem realize_twoHiddenLayerANN_eq_sum {p q₁ q₂ : ℕ} (L₁ : NeuralNetwork.AffineLayer p q₁)
    (L₂ : NeuralNetwork.AffineLayer q₁ q₂) (L₃ : NeuralNetwork.AffineLayer q₂ 1)
    (σ : ℝ → ℝ) (x : Fin p → ℝ) :
    (twoHiddenLayerANN L₁ L₂ L₃).realize σ x 0 =
      ∑ j : Fin q₂, L₃.weight 0 j *
        σ ((∑ i : Fin q₁, L₂.weight j i *
          σ ((∑ k : Fin p, L₁.weight i k * x k) + L₁.bias i)) + L₂.bias j) + L₃.bias 0 := by
  simp only [realize_twoHiddenLayerANN, NeuralNetwork.AffineLayer.eval_apply,
    NeuralNetwork.multidimAct_apply, Matrix.mulVec, dotProduct]

/-- Euclidean scalar realization of `twoHiddenLayerANN`. -/
theorem realizeEuclidScalar_twoHiddenLayerANN {p q₁ q₂ : ℕ}
    (L₁ : NeuralNetwork.AffineLayer p q₁) (L₂ : NeuralNetwork.AffineLayer q₁ q₂)
    (L₃ : NeuralNetwork.AffineLayer q₂ 1) (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (twoHiddenLayerANN L₁ L₂ L₃).realizeEuclidScalar σ rfl rfl x =
      L₃.eval (NeuralNetwork.multidimAct σ
        (L₂.eval (NeuralNetwork.multidimAct σ (L₁.eval x.ofLp)))) 0 := rfl

end TwoHiddenLayer

section ParameterCount

/-- Tail chain consisting of `k` hidden-to-hidden affine layers of uniform width `q` followed by a
scalar readout layer `q → 1`. -/
def uniformHiddenChain {q : ℕ} :
    (k : ℕ) → (Fin k → NeuralNetwork.AffineLayer q q) →
      NeuralNetwork.AffineLayer q 1 → NeuralNetwork.ANNChain q 1
  | 0, _, outLayer => NeuralNetwork.ANNChain.single outLayer
  | k + 1, hiddenLayers, outLayer =>
      NeuralNetwork.ANNChain.cons (hiddenLayers 0)
        (uniformHiddenChain k (fun i ↦ hiddenLayers i.succ) outLayer)

@[simp, grind =] theorem length_uniformHiddenChain {q : ℕ} (k : ℕ)
    (hiddenLayers : Fin k → NeuralNetwork.AffineLayer q q)
    (outLayer : NeuralNetwork.AffineLayer q 1) :
    (uniformHiddenChain k hiddenLayers outLayer).length = k + 1 := by
  induction k with | zero => rfl | succ k ih => simp [uniformHiddenChain, ih]

@[simp, grind =] theorem paramCount_uniformHiddenChain {q : ℕ} (k : ℕ)
    (hiddenLayers : Fin k → NeuralNetwork.AffineLayer q q)
    (outLayer : NeuralNetwork.AffineLayer q 1) :
    (uniformHiddenChain k hiddenLayers outLayer).paramCount = k * (q + 1) * q + (q + 1) := by
  induction k with
  | zero => simp [uniformHiddenChain]
  | succ k ih => rw [uniformHiddenChain, NeuralNetwork.ANNChain.paramCount_cons, ih]; ring

/-- Every node `j ≤ k` in `uniformHiddenChain k` has width `q`. -/
theorem dimAt_uniformHiddenChain {q : ℕ} (k : ℕ)
    (hiddenLayers : Fin k → NeuralNetwork.AffineLayer q q)
    (outLayer : NeuralNetwork.AffineLayer q 1) {j : ℕ} (hj : j ≤ k) :
    (uniformHiddenChain k hiddenLayers outLayer).dimAt j = q := by
  induction k generalizing j with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hj; rfl
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      rw [uniformHiddenChain, NeuralNetwork.ANNChain.dimAt_cons_succ]
      exact ih (fun i ↦ hiddenLayers i.succ) (Nat.succ_le_succ_iff.mp hj)

/-- Feedforward scalar-output neural network with `p` inputs, `l ≥ 1` hidden layers of uniform
width `q`, and one scalar output. -/
def uniformHiddenANN (p q : ℕ) {l : ℕ} (_hl : 1 ≤ l)
    (inLayer : NeuralNetwork.AffineLayer p q)
    (hiddenLayers : Fin (l - 1) → NeuralNetwork.AffineLayer q q)
    (outLayer : NeuralNetwork.AffineLayer q 1) : NeuralNetwork.ANN :=
  ⟨p, 1, NeuralNetwork.ANNChain.cons inLayer (uniformHiddenChain (l - 1) hiddenLayers outLayer)⟩

theorem uniformHiddenANN_def (p q : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (inLayer : NeuralNetwork.AffineLayer p q)
    (hiddenLayers : Fin (l - 1) → NeuralNetwork.AffineLayer q q)
    (outLayer : NeuralNetwork.AffineLayer q 1) :
    uniformHiddenANN p q hl inLayer hiddenLayers outLayer = ⟨p, 1,
      NeuralNetwork.ANNChain.cons inLayer (uniformHiddenChain (l - 1) hiddenLayers outLayer)⟩ :=
  rfl

@[simp, grind =] theorem inDim_uniformHiddenANN (p q : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (inL : NeuralNetwork.AffineLayer p q) (hL : Fin (l - 1) → NeuralNetwork.AffineLayer q q)
    (outL : NeuralNetwork.AffineLayer q 1) :
    (uniformHiddenANN p q hl inL hL outL).inDim = p := rfl

@[simp, grind =] theorem outDim_uniformHiddenANN (p q : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (inL : NeuralNetwork.AffineLayer p q) (hL : Fin (l - 1) → NeuralNetwork.AffineLayer q q)
    (outL : NeuralNetwork.AffineLayer q 1) :
    (uniformHiddenANN p q hl inL hL outL).outDim = 1 := rfl

@[simp, grind =] theorem length_uniformHiddenANN (p q : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (inL : NeuralNetwork.AffineLayer p q) (hL : Fin (l - 1) → NeuralNetwork.AffineLayer q q)
    (outL : NeuralNetwork.AffineLayer q 1) :
    (uniformHiddenANN p q hl inL hL outL).length = l + 1 := by
  simp only [uniformHiddenANN_def, NeuralNetwork.ANN.length_mk,
    NeuralNetwork.ANNChain.length_cons, length_uniformHiddenChain]
  omega

@[simp, grind =] theorem hiddenLength_uniformHiddenANN (p q : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (inL : NeuralNetwork.AffineLayer p q) (hL : Fin (l - 1) → NeuralNetwork.AffineLayer q q)
    (outL : NeuralNetwork.AffineLayer q 1) :
    (uniformHiddenANN p q hl inL hL outL).hiddenLength = l := by
  simp only [uniformHiddenANN_def, NeuralNetwork.ANN.hiddenLength_mk,
    NeuralNetwork.ANNChain.hiddenLength_cons, length_uniformHiddenChain]
  omega

/-- Every hidden layer `1 ≤ k ≤ l` of `uniformHiddenANN p q hl` has width `q`. -/
theorem dimAt_uniformHiddenANN (p q : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (inL : NeuralNetwork.AffineLayer p q) (hL : Fin (l - 1) → NeuralNetwork.AffineLayer q q)
    (outL : NeuralNetwork.AffineLayer q 1) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    (uniformHiddenANN p q hl inL hL outL).dimAt k = q := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1)
  rw [uniformHiddenANN_def, NeuralNetwork.ANN.dimAt_mk, NeuralNetwork.ANNChain.dimAt_cons_succ]
  exact dimAt_uniformHiddenChain (l - 1) hL outL (by omega)

/-- Exact total parameter count `(p + 1) * q + (l - 1) * (q + 1) * q + (q + 1)` for
`uniformHiddenANN`. -/
theorem paramCount_uniformHiddenANN (p q : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (inL : NeuralNetwork.AffineLayer p q) (hL : Fin (l - 1) → NeuralNetwork.AffineLayer q q)
    (outL : NeuralNetwork.AffineLayer q 1) :
    (uniformHiddenANN p q hl inL hL outL).paramCount =
      (p + 1) * q + (l - 1) * (q + 1) * q + (q + 1) := by
  rw [uniformHiddenANN_def, NeuralNetwork.ANN.paramCount_mk,
    NeuralNetwork.ANNChain.paramCount_cons, paramCount_uniformHiddenChain]
  ring

/-- General parameter count characterization: any feedforward network `Φ` with `p` inputs,
`l = Φ.hiddenLength ≥ 1` hidden layers each of width `q`, and `1` output has exact total parameter
count `(p + 1) * q + (Φ.hiddenLength - 1) * (q + 1) * q + (q + 1)`. -/
theorem paramCount_eq_of_uniformHidden {Φ : NeuralNetwork.ANN} {p q : ℕ}
    (hp : Φ.inDim = p) (ho : Φ.outDim = 1) (hl : 1 ≤ Φ.hiddenLength)
    (hq : ∀ k, 1 ≤ k → k ≤ Φ.hiddenLength → Φ.dimAt k = q) :
    Φ.paramCount = (p + 1) * q + (Φ.hiddenLength - 1) * (q + 1) * q + (q + 1) := by
  set m : ℕ := Φ.hiddenLength - 1
  have hm : m + 1 = Φ.hiddenLength := Nat.sub_add_cancel hl
  have hlen : Φ.length = m + 2 := by
    rw [NeuralNetwork.ANN.hiddenLength_def] at hm; have hpos := Φ.one_le_length; omega
  rw [Φ.paramCount_eq_sum_dimAt, hlen, Finset.sum_range_succ, Finset.sum_range_succ']
  have hzero : Φ.dimAt 1 * (Φ.dimAt 0 + 1) = (p + 1) * q := by
    rw [Φ.dimAt_zero, hp, hq 1 le_rfl hl]; ring
  have hlast : Φ.dimAt (m + 2) * (Φ.dimAt (m + 1) + 1) = q + 1 := by
    rw [← hlen, Φ.dimAt_length, ho, hm, hq Φ.hiddenLength hl le_rfl]; ring
  have hmid :
      ∑ k ∈ Finset.range m, Φ.dimAt (k + 1 + 1) * (Φ.dimAt (k + 1) + 1) = m * (q + 1) * q := by
    have hcongr : ∑ k ∈ Finset.range m, Φ.dimAt (k + 1 + 1) * (Φ.dimAt (k + 1) + 1) =
        ∑ _k ∈ Finset.range m, ((q + 1) * q) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [hq (k + 2) (by omega) (by omega), hq (k + 1) (by omega) (by omega)]; ring
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  rw [hmid, hzero, hlast]; ring

/-- Exact parameter count `46` for the 1D Bratu and 1D Burgers architecture
(`p = 1`, `l = 2`, `q = 5`). -/
theorem bratu1D_burgers_paramCount_eq {Φ : NeuralNetwork.ANN} (hp : Φ.inDim = 1)
    (ho : Φ.outDim = 1) (hl : Φ.hiddenLength = 2)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 → Φ.dimAt k = 5) : Φ.paramCount = 46 := by
  have h := paramCount_eq_of_uniformHidden hp ho (by omega) (fun k hk1 hk2 ↦ hq k hk1 (by omega))
  rw [hl] at h; omega

/-- Existence of a `NeuralNetwork.ANN` witnessing the 1D Bratu and 1D Burgers architecture
(`p = 1`, `l = 2`, `q = 5`, `46` parameters). -/
theorem exists_bratu1D_burgers_ann : ∃ Φ : NeuralNetwork.ANN, Φ.inDim = 1 ∧ Φ.outDim = 1 ∧
    Φ.hiddenLength = 2 ∧ (∀ k, 1 ≤ k → k ≤ 2 → Φ.dimAt k = 5) ∧ Φ.paramCount = 46 := by
  let Φ := uniformHiddenANN 1 5 (by decide : 1 ≤ 2) ⟨0, 0⟩ (fun _ ↦ ⟨0, 0⟩) ⟨0, 0⟩
  exact ⟨Φ, rfl, rfl, hiddenLength_uniformHiddenANN _ _ _ _ _ _,
    fun k hk1 hk2 ↦ dimAt_uniformHiddenANN _ _ _ _ _ _ hk1 hk2,
    by rw [paramCount_uniformHiddenANN]⟩

/-- Exact parameter count `151` for the 2D Bratu architecture (`p = 2`, `l = 2`, `q = 10`). -/
theorem bratu2D_paramCount_eq {Φ : NeuralNetwork.ANN} (hp : Φ.inDim = 2)
    (ho : Φ.outDim = 1) (hl : Φ.hiddenLength = 2)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 → Φ.dimAt k = 10) : Φ.paramCount = 151 := by
  have h := paramCount_eq_of_uniformHidden hp ho (by omega) (fun k hk1 hk2 ↦ hq k hk1 (by omega))
  rw [hl] at h; omega

/-- Existence of a `NeuralNetwork.ANN` witnessing the 2D Bratu architecture
(`p = 2`, `l = 2`, `q = 10`, `151` parameters). -/
theorem exists_bratu2D_ann : ∃ Φ : NeuralNetwork.ANN, Φ.inDim = 2 ∧ Φ.outDim = 1 ∧
    Φ.hiddenLength = 2 ∧ (∀ k, 1 ≤ k → k ≤ 2 → Φ.dimAt k = 10) ∧ Φ.paramCount = 151 := by
  let Φ := uniformHiddenANN 2 10 (by decide : 1 ≤ 2) ⟨0, 0⟩ (fun _ ↦ ⟨0, 0⟩) ⟨0, 0⟩
  exact ⟨Φ, rfl, rfl, hiddenLength_uniformHiddenANN _ _ _ _ _ _,
    fun k hk1 hk2 ↦ dimAt_uniformHiddenANN _ _ _ _ _ _ hk1 hk2,
    by rw [paramCount_uniformHiddenANN]⟩

/-- Exact parameter count `1341` for the four-hidden-layer architecture
(`p = 2`, `l = 4`, `q = 20`). -/
theorem fig1_paramCount_eq {Φ : NeuralNetwork.ANN} (hp : Φ.inDim = 2)
    (ho : Φ.outDim = 1) (hl : Φ.hiddenLength = 4)
    (hq : ∀ k, 1 ≤ k → k ≤ 4 → Φ.dimAt k = 20) : Φ.paramCount = 1341 := by
  have h := paramCount_eq_of_uniformHidden hp ho (by omega) (fun k hk1 hk2 ↦ hq k hk1 (by omega))
  rw [hl] at h; omega

/-- Existence of a `NeuralNetwork.ANN` witnessing the four-hidden-layer architecture
(`p = 2`, `l = 4`, `q = 20`, `1341` parameters). -/
theorem exists_fig1_ann : ∃ Φ : NeuralNetwork.ANN, Φ.inDim = 2 ∧ Φ.outDim = 1 ∧
    Φ.hiddenLength = 4 ∧ (∀ k, 1 ≤ k → k ≤ 4 → Φ.dimAt k = 20) ∧ Φ.paramCount = 1341 := by
  let Φ := uniformHiddenANN 2 20 (by decide : 1 ≤ 4) ⟨0, 0⟩ (fun _ ↦ ⟨0, 0⟩) ⟨0, 0⟩
  exact ⟨Φ, rfl, rfl, hiddenLength_uniformHiddenANN _ _ _ _ _ _,
    fun k hk1 hk2 ↦ dimAt_uniformHiddenANN _ _ _ _ _ _ hk1 hk2,
    by rw [paramCount_uniformHiddenANN]⟩

end ParameterCount

section NN1Loss

variable {X Y W B ι_p ι_b : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
variable [Fintype ι_p] [Fintype ι_b]

/-- NN1 collocation loss `NeuralNetwork.pinnLoss 1 α` with interior weight `1` and boundary
weight `α`. -/
noncomputable def nn1Loss (α : ℝ) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (g : X → B) (ptsI : ι_p → X) (ptsB : ι_b → X)
    (u : X → Y) : ℝ :=
  NeuralNetwork.pinnLoss 1 α D f B_op g ptsI ptsB u

theorem nn1Loss_def (α : ℝ) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (g : X → B) (ptsI : ι_p → X) (ptsB : ι_b → X) (u : X → Y) :
    nn1Loss α D f B_op g ptsI ptsB u =
      NeuralNetwork.pinnLoss 1 α D f B_op g ptsI ptsB u := rfl

/-- Explicit scalar sum expansion of `nn1Loss`. -/
theorem nn1Loss_eq_sum (α : ℝ) (D : (X → Y) → X → ℝ) (f : X → ℝ)
    (B_op : (X → Y) → X → ℝ) (g : X → ℝ) (ptsI : ι_p → X) (ptsB : ι_b → X) (u : X → Y) :
    nn1Loss α D f B_op g ptsI ptsB u =
      ((∑ i : ι_p, (D u (ptsI i) - f (ptsI i)) ^ 2) / (Fintype.card ι_p : ℝ)) +
        α * ((∑ j : ι_b, (B_op u (ptsB j) - g (ptsB j)) ^ 2) / (Fintype.card ι_b : ℝ)) := by
  rw [nn1Loss_def, NeuralNetwork.pinnLoss_def, NeuralNetwork.physicsLoss_def,
    NeuralNetwork.boundaryLoss_def, one_mul]
  simp [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs]

/-- `nn1Loss` is nonnegative whenever `0 ≤ α`. -/
theorem nn1Loss_nonneg {α : ℝ} (hα : 0 ≤ α) (D : (X → Y) → X → W) (f : X → W)
    (B_op : (X → Y) → X → B) (g : X → B) (ptsI : ι_p → X) (ptsB : ι_b → X) (u : X → Y) :
    0 ≤ nn1Loss α D f B_op g ptsI ptsB u :=
  NeuralNetwork.pinnLoss_nonneg zero_le_one hα D f B_op g ptsI ptsB u

/-- For `0 < α` and nonempty collocation and boundary grids in normed residual spaces, `nn1Loss`
vanishes if and only if all interior and boundary collocation equations hold. -/
theorem nn1Loss_eq_zero_iff {W' B' : Type*} [NormedAddCommGroup W'] [NormedAddCommGroup B']
    [Nonempty ι_p] [Nonempty ι_b] {α : ℝ} (hα : 0 < α)
    (D : (X → Y) → X → W') (f : X → W') (B_op : (X → Y) → X → B') (g : X → B')
    (ptsI : ι_p → X) (ptsB : ι_b → X) (u : X → Y) :
    nn1Loss α D f B_op g ptsI ptsB u = 0 ↔
      (∀ i, D u (ptsI i) = f (ptsI i)) ∧ (∀ j, B_op u (ptsB j) = g (ptsB j)) :=
  NeuralNetwork.pinnLoss_eq_zero_iff zero_lt_one hα D f B_op g ptsI ptsB u

/-- Global optimality of any exact collocation solution for `nn1Loss` when `0 ≤ α`. -/
theorem isMinOn_nn1Loss_of_exact {α : ℝ} (hα : 0 ≤ α)
    (D : (X → Y) → X → W) (f : X → W) (B_op : (X → Y) → X → B) (g : X → B)
    (ptsI : ι_p → X) (ptsB : ι_b → X) {u : X → Y}
    (hp : ∀ i, D u (ptsI i) = f (ptsI i)) (hb : ∀ j, B_op u (ptsB j) = g (ptsB j)) :
    IsMinOn (nn1Loss α D f B_op g ptsI ptsB) Set.univ u :=
  NeuralNetwork.isMinOn_pinnLoss_of_exact zero_le_one hα D f B_op g ptsI ptsB hp hb

end NN1Loss

/-! ### 2. Enforcing Homogeneous Dirichlet Boundary Conditions -/

section EnforcingBoundaryConditions

/-- Boundary `{0, 1}` of the unit interval `[0, 1]`. -/
def unitIntervalBoundary : Set ℝ := {0, 1}

/-- The topological frontier of `[0, 1]` equals `unitIntervalBoundary`. -/
theorem frontier_unitInterval : frontier (Set.Icc (0 : ℝ) 1) = unitIntervalBoundary :=
  frontier_Icc zero_le_one

/-- Two-dimensional unit square `[0, 1]^2`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- Boundary of `[0, 1]^2`: points `(x, y) ∈ [0, 1]^2` with `x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1`. -/
def unitSquareBoundary : Set (ℝ × ℝ) :=
  {z ∈ unitSquare | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

/-- The topological frontier of `[0, 1]^2` equals `unitSquareBoundary`. -/
theorem frontier_unitSquare : frontier unitSquare = unitSquareBoundary := by
  rw [unitSquare, frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
  ext ⟨x, y⟩
  simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
    unitSquareBoundary, Set.mem_ofPred_eq, unitSquare]
  constructor
  · rintro (⟨hx, hy | hy⟩ | ⟨hx | hx, hy⟩)
    · exact ⟨⟨hx, by subst hy; simp⟩, Or.inr (Or.inr (Or.inl hy))⟩
    · exact ⟨⟨hx, by subst hy; simp⟩, Or.inr (Or.inr (Or.inr hy))⟩
    · exact ⟨⟨by subst hx; simp, hy⟩, Or.inl hx⟩
    · exact ⟨⟨by subst hx; simp, hy⟩, Or.inr (Or.inl hx)⟩
  · rintro ⟨⟨hx, hy⟩, h1 | h2 | h3 | h4⟩
    · exact Or.inr ⟨Or.inl h1, hy⟩
    · exact Or.inr ⟨Or.inr h2, hy⟩
    · exact Or.inl ⟨hx, Or.inl h3⟩
    · exact Or.inl ⟨hx, Or.inr h4⟩

/-- 1D sinusoidal boundary-enforcing multiplier `x ↦ u x * Real.sin (Real.pi * x)`. -/
noncomputable def enforceDirichlet1DSin (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x * Real.sin (Real.pi * x)

@[simp, grind =] theorem enforceDirichlet1DSin_apply (u : ℝ → ℝ) (x : ℝ) :
    enforceDirichlet1DSin u x = u x * Real.sin (Real.pi * x) := rfl

/-- 1D polynomial boundary-enforcing multiplier `x ↦ u x * x * (1 - x)`. -/
noncomputable def enforceDirichlet1DPoly (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x * x * (1 - x)

@[simp, grind =] theorem enforceDirichlet1DPoly_apply (u : ℝ → ℝ) (x : ℝ) :
    enforceDirichlet1DPoly u x = u x * x * (1 - x) := rfl

/-- 2D sinusoidal boundary-enforcing multiplier
`(x, y) ↦ u (x, y) * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)`. -/
noncomputable def enforceDirichlet2DSin (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  u z * Real.sin (Real.pi * z.1) * Real.sin (Real.pi * z.2)

@[simp, grind =] theorem enforceDirichlet2DSin_apply (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    enforceDirichlet2DSin u z = u z * Real.sin (Real.pi * z.1) * Real.sin (Real.pi * z.2) := rfl

/-- 2D polynomial boundary-enforcing multiplier
`(x, y) ↦ u (x, y) * x * y * (1 - x) * (1 - y)`. -/
noncomputable def enforceDirichlet2DPoly (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  u z * z.1 * z.2 * (1 - z.1) * (1 - z.2)

@[simp, grind =] theorem enforceDirichlet2DPoly_apply (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    enforceDirichlet2DPoly u z = u z * z.1 * z.2 * (1 - z.1) * (1 - z.2) := rfl

/-- `enforceDirichlet1DSin u` vanishes at `x = 0`. -/
theorem enforceDirichlet1DSin_zero (u : ℝ → ℝ) : enforceDirichlet1DSin u 0 = 0 := by
  simp [enforceDirichlet1DSin_apply]

/-- `enforceDirichlet1DSin u` vanishes at `x = 1`. -/
theorem enforceDirichlet1DSin_one (u : ℝ → ℝ) : enforceDirichlet1DSin u 1 = 0 := by
  simp [enforceDirichlet1DSin_apply]

/-- `enforceDirichlet1DSin u` vanishes on `unitIntervalBoundary`. -/
theorem enforceDirichlet1DSin_eq_zero_of_mem_boundary (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ unitIntervalBoundary) : enforceDirichlet1DSin u x = 0 := by
  rcases hx with rfl | rfl <;> simp

/-- `enforceDirichlet1DSin u` vanishes on `frontier (Set.Icc 0 1)`. -/
theorem enforceDirichlet1DSin_eq_zero_of_mem_frontier (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ frontier (Set.Icc (0 : ℝ) 1)) : enforceDirichlet1DSin u x = 0 :=
  enforceDirichlet1DSin_eq_zero_of_mem_boundary u (frontier_unitInterval ▸ hx)

/-- `enforceDirichlet1DPoly u` vanishes at `x = 0`. -/
theorem enforceDirichlet1DPoly_zero (u : ℝ → ℝ) : enforceDirichlet1DPoly u 0 = 0 := by
  simp [enforceDirichlet1DPoly_apply]

/-- `enforceDirichlet1DPoly u` vanishes at `x = 1`. -/
theorem enforceDirichlet1DPoly_one (u : ℝ → ℝ) : enforceDirichlet1DPoly u 1 = 0 := by
  simp [enforceDirichlet1DPoly_apply]

/-- `enforceDirichlet1DPoly u` vanishes on `unitIntervalBoundary`. -/
theorem enforceDirichlet1DPoly_eq_zero_of_mem_boundary (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ unitIntervalBoundary) : enforceDirichlet1DPoly u x = 0 := by
  rcases hx with rfl | rfl <;> simp

/-- `enforceDirichlet1DPoly u` vanishes on `frontier (Set.Icc 0 1)`. -/
theorem enforceDirichlet1DPoly_eq_zero_of_mem_frontier (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ frontier (Set.Icc (0 : ℝ) 1)) : enforceDirichlet1DPoly u x = 0 :=
  enforceDirichlet1DPoly_eq_zero_of_mem_boundary u (frontier_unitInterval ▸ hx)

/-- `enforceDirichlet2DSin u` vanishes on all four sides of `[0, 1]^2`. -/
theorem enforceDirichlet2DSin_eq_zero_of_boundary (u : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) : enforceDirichlet2DSin u z = 0 := by
  rcases hz with h | h | h | h <;> simp [enforceDirichlet2DSin_apply, h]

/-- `enforceDirichlet2DSin u` vanishes on `frontier unitSquare`. -/
theorem enforceDirichlet2DSin_eq_zero_of_mem_frontier (u : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz : z ∈ frontier unitSquare) : enforceDirichlet2DSin u z = 0 := by
  rw [frontier_unitSquare] at hz; exact enforceDirichlet2DSin_eq_zero_of_boundary u hz.2

/-- `enforceDirichlet2DPoly u` vanishes on all four sides of `[0, 1]^2`. -/
theorem enforceDirichlet2DPoly_eq_zero_of_boundary (u : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) : enforceDirichlet2DPoly u z = 0 := by
  rcases hz with h | h | h | h <;> simp [enforceDirichlet2DPoly_apply, h]

/-- `enforceDirichlet2DPoly u` vanishes on `frontier unitSquare`. -/
theorem enforceDirichlet2DPoly_eq_zero_of_mem_frontier (u : ℝ × ℝ → ℝ) {z : ℝ × ℝ}
    (hz : z ∈ frontier unitSquare) : enforceDirichlet2DPoly u z = 0 := by
  rw [frontier_unitSquare] at hz; exact enforceDirichlet2DPoly_eq_zero_of_boundary u hz.2

/-- `enforceDirichlet1DSin` preserves `ContDiff ℝ k`. -/
theorem contDiff_enforceDirichlet1DSin {k : WithTop ℕ∞} {u : ℝ → ℝ} (hu : ContDiff ℝ k u) :
    ContDiff ℝ k (enforceDirichlet1DSin u) :=
  hu.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- `enforceDirichlet1DPoly` preserves `ContDiff ℝ k`. -/
theorem contDiff_enforceDirichlet1DPoly {k : WithTop ℕ∞} {u : ℝ → ℝ} (hu : ContDiff ℝ k u) :
    ContDiff ℝ k (enforceDirichlet1DPoly u) :=
  (hu.mul contDiff_id).mul (contDiff_const.sub contDiff_id)

/-- `enforceDirichlet2DSin` preserves `ContDiff ℝ k`. -/
theorem contDiff_enforceDirichlet2DSin {k : WithTop ℕ∞} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ k u) :
    ContDiff ℝ k (enforceDirichlet2DSin u) :=
  (hu.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

/-- `enforceDirichlet2DPoly` preserves `ContDiff ℝ k`. -/
theorem contDiff_enforceDirichlet2DPoly {k : WithTop ℕ∞} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ k u) :
    ContDiff ℝ k (enforceDirichlet2DPoly u) :=
  (((hu.mul contDiff_fst).mul contDiff_snd).mul (contDiff_const.sub contDiff_fst)).mul
    (contDiff_const.sub contDiff_snd)

section BoundaryLossVanishing

variable {W ι_p ι_b : Type*} [SeminormedAddCommGroup W] [Fintype ι_p] [Fintype ι_b]

/-- Homogeneous Dirichlet boundary loss vanishes identically for `enforceDirichlet1DSin u` on
`unitIntervalBoundary`. -/
theorem boundaryLoss_enforceDirichlet1DSin_eq_zero (u : ℝ → ℝ) (ptsB : ι_b → ℝ)
    (hpts : ∀ j, ptsB j ∈ unitIntervalBoundary) :
    NeuralNetwork.boundaryLoss id 0 ptsB (enforceDirichlet1DSin u) = 0 :=
  NeuralNetwork.boundaryLoss_eq_zero_of_exact id 0 ptsB fun j ↦
    enforceDirichlet1DSin_eq_zero_of_mem_boundary u (hpts j)

/-- For `enforceDirichlet1DSin u`, `nn1Loss` reduces exactly to the interior `physicsLoss`. -/
theorem nn1Loss_enforceDirichlet1DSin (α : ℝ) (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W)
    (ptsI : ι_p → ℝ) (ptsB : ι_b → ℝ) (hpts : ∀ j, ptsB j ∈ unitIntervalBoundary)
    (u : ℝ → ℝ) :
    nn1Loss α D f id 0 ptsI ptsB (enforceDirichlet1DSin u) =
      NeuralNetwork.physicsLoss D f ptsI (enforceDirichlet1DSin u) := by
  rw [nn1Loss_def, NeuralNetwork.pinnLoss_def,
    boundaryLoss_enforceDirichlet1DSin_eq_zero u ptsB hpts, mul_zero, add_zero, one_mul]

/-- Homogeneous Dirichlet boundary loss vanishes identically for `enforceDirichlet1DPoly u` on
`unitIntervalBoundary`. -/
theorem boundaryLoss_enforceDirichlet1DPoly_eq_zero (u : ℝ → ℝ) (ptsB : ι_b → ℝ)
    (hpts : ∀ j, ptsB j ∈ unitIntervalBoundary) :
    NeuralNetwork.boundaryLoss id 0 ptsB (enforceDirichlet1DPoly u) = 0 :=
  NeuralNetwork.boundaryLoss_eq_zero_of_exact id 0 ptsB fun j ↦
    enforceDirichlet1DPoly_eq_zero_of_mem_boundary u (hpts j)

/-- For `enforceDirichlet1DPoly u`, `nn1Loss` reduces exactly to the interior `physicsLoss`. -/
theorem nn1Loss_enforceDirichlet1DPoly (α : ℝ) (D : (ℝ → ℝ) → ℝ → W) (f : ℝ → W)
    (ptsI : ι_p → ℝ) (ptsB : ι_b → ℝ) (hpts : ∀ j, ptsB j ∈ unitIntervalBoundary)
    (u : ℝ → ℝ) :
    nn1Loss α D f id 0 ptsI ptsB (enforceDirichlet1DPoly u) =
      NeuralNetwork.physicsLoss D f ptsI (enforceDirichlet1DPoly u) := by
  rw [nn1Loss_def, NeuralNetwork.pinnLoss_def,
    boundaryLoss_enforceDirichlet1DPoly_eq_zero u ptsB hpts, mul_zero, add_zero, one_mul]

/-- Homogeneous Dirichlet boundary loss vanishes identically for `enforceDirichlet2DSin u` on the
sides of `[0, 1]^2`. -/
theorem boundaryLoss_enforceDirichlet2DSin_eq_zero (u : ℝ × ℝ → ℝ) (ptsB : ι_b → ℝ × ℝ)
    (hpts : ∀ j, (ptsB j).1 = 0 ∨ (ptsB j).1 = 1 ∨ (ptsB j).2 = 0 ∨ (ptsB j).2 = 1) :
    NeuralNetwork.boundaryLoss id 0 ptsB (enforceDirichlet2DSin u) = 0 :=
  NeuralNetwork.boundaryLoss_eq_zero_of_exact id 0 ptsB fun j ↦
    enforceDirichlet2DSin_eq_zero_of_boundary u (hpts j)

/-- For `enforceDirichlet2DSin u`, `nn1Loss` reduces exactly to the interior `physicsLoss`. -/
theorem nn1Loss_enforceDirichlet2DSin (α : ℝ) (D : (ℝ × ℝ → ℝ) → ℝ × ℝ → W) (f : ℝ × ℝ → W)
    (ptsI : ι_p → ℝ × ℝ) (ptsB : ι_b → ℝ × ℝ)
    (hpts : ∀ j, (ptsB j).1 = 0 ∨ (ptsB j).1 = 1 ∨ (ptsB j).2 = 0 ∨ (ptsB j).2 = 1)
    (u : ℝ × ℝ → ℝ) :
    nn1Loss α D f id 0 ptsI ptsB (enforceDirichlet2DSin u) =
      NeuralNetwork.physicsLoss D f ptsI (enforceDirichlet2DSin u) := by
  rw [nn1Loss_def, NeuralNetwork.pinnLoss_def,
    boundaryLoss_enforceDirichlet2DSin_eq_zero u ptsB hpts, mul_zero, add_zero, one_mul]

/-- Homogeneous Dirichlet boundary loss vanishes identically for `enforceDirichlet2DPoly u` on
the sides of `[0, 1]^2`. -/
theorem boundaryLoss_enforceDirichlet2DPoly_eq_zero (u : ℝ × ℝ → ℝ) (ptsB : ι_b → ℝ × ℝ)
    (hpts : ∀ j, (ptsB j).1 = 0 ∨ (ptsB j).1 = 1 ∨ (ptsB j).2 = 0 ∨ (ptsB j).2 = 1) :
    NeuralNetwork.boundaryLoss id 0 ptsB (enforceDirichlet2DPoly u) = 0 :=
  NeuralNetwork.boundaryLoss_eq_zero_of_exact id 0 ptsB fun j ↦
    enforceDirichlet2DPoly_eq_zero_of_boundary u (hpts j)

/-- For `enforceDirichlet2DPoly u`, `nn1Loss` reduces exactly to the interior `physicsLoss`. -/
theorem nn1Loss_enforceDirichlet2DPoly (α : ℝ) (D : (ℝ × ℝ → ℝ) → ℝ × ℝ → W) (f : ℝ × ℝ → W)
    (ptsI : ι_p → ℝ × ℝ) (ptsB : ι_b → ℝ × ℝ)
    (hpts : ∀ j, (ptsB j).1 = 0 ∨ (ptsB j).1 = 1 ∨ (ptsB j).2 = 0 ∨ (ptsB j).2 = 1)
    (u : ℝ × ℝ → ℝ) :
    nn1Loss α D f id 0 ptsI ptsB (enforceDirichlet2DPoly u) =
      NeuralNetwork.physicsLoss D f ptsI (enforceDirichlet2DPoly u) := by
  rw [nn1Loss_def, NeuralNetwork.pinnLoss_def,
    boundaryLoss_enforceDirichlet2DPoly_eq_zero u ptsB hpts, mul_zero, add_zero, one_mul]

end BoundaryLossVanishing

end EnforcingBoundaryConditions

/-! ### 3. NN2 Pseudo-Arclength Continuation -/

section NN2Continuation

/-- Arclength constraint residual `√((normU - normPrev) ^ 2 + (θμ - μPrev) ^ 2) - δ`. -/
noncomputable def arclengthDefect (normU normPrev θμ μPrev δ : ℝ) : ℝ :=
  Real.sqrt ((normU - normPrev) ^ 2 + (θμ - μPrev) ^ 2) - δ

theorem arclengthDefect_def (normU normPrev θμ μPrev δ : ℝ) :
    arclengthDefect normU normPrev θμ μPrev δ =
      Real.sqrt ((normU - normPrev) ^ 2 + (θμ - μPrev) ^ 2) - δ := rfl

@[simp, grind =] theorem arclengthDefect_apply (normU normPrev θμ μPrev δ : ℝ) :
    arclengthDefect normU normPrev θμ μPrev δ =
      Real.sqrt ((normU - normPrev) ^ 2 + (θμ - μPrev) ^ 2) - δ := rfl

/-- For `0 ≤ δ`, `arclengthDefect normU normPrev θμ μPrev δ = 0` iff
`(normU - normPrev) ^ 2 + (θμ - μPrev) ^ 2 = δ ^ 2`. -/
theorem arclengthDefect_eq_zero_iff {normU normPrev θμ μPrev δ : ℝ} (hδ : 0 ≤ δ) :
    arclengthDefect normU normPrev θμ μPrev δ = 0 ↔
      (normU - normPrev) ^ 2 + (θμ - μPrev) ^ 2 = δ ^ 2 := by
  rw [arclengthDefect_def, sub_eq_zero, Real.sqrt_eq_iff_eq_sq (by positivity) hδ]

/-- Secant predictor `(θPrev, μPrev) + τ • (θPrev - θPrev2, μPrev - μPrev2)` for NN2. -/
noncomputable def nn2Predictor {m : ℕ} (θPrev θPrev2 : Fin m → ℝ) (μPrev μPrev2 τ : ℝ) :
    (Fin m → ℝ) × ℝ :=
  (θPrev, μPrev) + τ • (θPrev - θPrev2, μPrev - μPrev2)

theorem nn2Predictor_def {m : ℕ} (θPrev θPrev2 : Fin m → ℝ) (μPrev μPrev2 τ : ℝ) :
    nn2Predictor θPrev θPrev2 μPrev μPrev2 τ =
      (θPrev, μPrev) + τ • (θPrev - θPrev2, μPrev - μPrev2) := rfl

@[simp, grind =] theorem nn2Predictor_fst {m : ℕ} (θPrev θPrev2 : Fin m → ℝ)
    (μPrev μPrev2 τ : ℝ) (i : Fin m) :
    (nn2Predictor θPrev θPrev2 μPrev μPrev2 τ).1 i = θPrev i + τ * (θPrev i - θPrev2 i) := rfl

@[simp, grind =] theorem nn2Predictor_snd {m : ℕ} (θPrev θPrev2 : Fin m → ℝ)
    (μPrev μPrev2 τ : ℝ) :
    (nn2Predictor θPrev θPrev2 μPrev μPrev2 τ).2 = μPrev + τ * (μPrev - μPrev2) := rfl

@[simp] theorem nn2Predictor_zero {m : ℕ} (θPrev θPrev2 : Fin m → ℝ) (μPrev μPrev2 : ℝ) :
    nn2Predictor θPrev θPrev2 μPrev μPrev2 0 = (θPrev, μPrev) := by
  ext i <;> simp

/-- Specialization of `nn2Predictor` at `τ = 1`:
`(fun i ↦ 2 * θPrev i - θPrev2 i, 2 * μPrev - μPrev2)`. -/
@[simp, grind =] theorem nn2Predictor_one {m : ℕ} (θPrev θPrev2 : Fin m → ℝ)
    (μPrev μPrev2 : ℝ) :
    nn2Predictor θPrev θPrev2 μPrev μPrev2 1 =
      (fun i ↦ 2 * θPrev i - θPrev2 i, 2 * μPrev - μPrev2) := by
  ext i <;> simp [two_mul] <;> ring

section NN2System

variable {X Y W B ι_p ι_b : Type*}

/-- NN2 corrector nonlinear system enforcing interior PDE collocation, boundary collocation, and
exact pseudo-arclength step constraint `arclengthDefect = 0`. -/
def nn2CorrectorSystem (N : ℝ → (X → Y) → X → W) (f : ℝ → X → W)
    (B_op : ℝ → (X → Y) → X → B) (g : ℝ → X → B) (ptsI : ι_p → X) (ptsB : ι_b → X)
    (normFn : (X → Y) → ℝ) (normPrev μPrev δ : ℝ) (u : X → Y) (θμ : ℝ) : Prop :=
  (∀ i, N θμ u (ptsI i) = f θμ (ptsI i)) ∧
  (∀ j, B_op θμ u (ptsB j) = g θμ (ptsB j)) ∧
  arclengthDefect (normFn u) normPrev θμ μPrev δ = 0

theorem nn2CorrectorSystem_def (N : ℝ → (X → Y) → X → W) (f : ℝ → X → W)
    (B_op : ℝ → (X → Y) → X → B) (g : ℝ → X → B) (ptsI : ι_p → X) (ptsB : ι_b → X)
    (normFn : (X → Y) → ℝ) (normPrev μPrev δ : ℝ) (u : X → Y) (θμ : ℝ) :
    nn2CorrectorSystem N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ ↔
      (∀ i, N θμ u (ptsI i) = f θμ (ptsI i)) ∧
      (∀ j, B_op θμ u (ptsB j) = g θμ (ptsB j)) ∧
      arclengthDefect (normFn u) normPrev θμ μPrev δ = 0 := Iff.rfl

end NN2System

section NN2Loss

variable {X Y W B ι_p ι_b : Type*} [SeminormedAddCommGroup W] [SeminormedAddCommGroup B]
variable [Fintype ι_p] [Fintype ι_b]

/-- NN2 pseudo-arclength continuation loss combining `NeuralNetwork.pinnLoss 1 α` with
`β * (arclengthDefect ...) ^ 2`. -/
noncomputable def nn2Loss (α β : ℝ) (N : ℝ → (X → Y) → X → W) (f : ℝ → X → W)
    (B_op : ℝ → (X → Y) → X → B) (g : ℝ → X → B) (ptsI : ι_p → X) (ptsB : ι_b → X)
    (normFn : (X → Y) → ℝ) (normPrev μPrev δ : ℝ) (u : X → Y) (θμ : ℝ) : ℝ :=
  NeuralNetwork.pinnLoss 1 α (N θμ) (f θμ) (B_op θμ) (g θμ) ptsI ptsB u +
    β * (arclengthDefect (normFn u) normPrev θμ μPrev δ) ^ 2

theorem nn2Loss_def (α β : ℝ) (N : ℝ → (X → Y) → X → W) (f : ℝ → X → W)
    (B_op : ℝ → (X → Y) → X → B) (g : ℝ → X → B) (ptsI : ι_p → X) (ptsB : ι_b → X)
    (normFn : (X → Y) → ℝ) (normPrev μPrev δ : ℝ) (u : X → Y) (θμ : ℝ) :
    nn2Loss α β N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ =
      NeuralNetwork.pinnLoss 1 α (N θμ) (f θμ) (B_op θμ) (g θμ) ptsI ptsB u +
        β * (arclengthDefect (normFn u) normPrev θμ μPrev δ) ^ 2 := rfl

/-- Decomposition of `nn2Loss` as `nn1Loss` plus the weighted squared arclength defect. -/
theorem nn2Loss_eq_nn1Loss_add (α β : ℝ) (N : ℝ → (X → Y) → X → W) (f : ℝ → X → W)
    (B_op : ℝ → (X → Y) → X → B) (g : ℝ → X → B) (ptsI : ι_p → X) (ptsB : ι_b → X)
    (normFn : (X → Y) → ℝ) (normPrev μPrev δ : ℝ) (u : X → Y) (θμ : ℝ) :
    nn2Loss α β N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ =
      nn1Loss α (N θμ) (f θμ) (B_op θμ) (g θμ) ptsI ptsB u +
        β * (arclengthDefect (normFn u) normPrev θμ μPrev δ) ^ 2 := rfl

/-- `nn2Loss` is nonnegative whenever `0 ≤ α` and `0 ≤ β`. -/
theorem nn2Loss_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (N : ℝ → (X → Y) → X → W) (f : ℝ → X → W) (B_op : ℝ → (X → Y) → X → B) (g : ℝ → X → B)
    (ptsI : ι_p → X) (ptsB : ι_b → X) (normFn : (X → Y) → ℝ)
    (normPrev μPrev δ : ℝ) (u : X → Y) (θμ : ℝ) :
    0 ≤ nn2Loss α β N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ :=
  add_nonneg (NeuralNetwork.pinnLoss_nonneg zero_le_one hα _ _ _ _ ptsI ptsB u)
    (mul_nonneg hβ (sq_nonneg _))

/-- With `0 < α`, `0 < β`, and nonempty grids in normed spaces, `nn2Loss` vanishes iff
`nn2CorrectorSystem` holds. -/
theorem nn2Loss_eq_zero_iff {W' B' : Type*} [NormedAddCommGroup W'] [NormedAddCommGroup B']
    [Nonempty ι_p] [Nonempty ι_b] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (N : ℝ → (X → Y) → X → W') (f : ℝ → X → W') (B_op : ℝ → (X → Y) → X → B') (g : ℝ → X → B')
    (ptsI : ι_p → X) (ptsB : ι_b → X) (normFn : (X → Y) → ℝ)
    (normPrev μPrev δ : ℝ) (u : X → Y) (θμ : ℝ) :
    nn2Loss α β N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ = 0 ↔
      nn2CorrectorSystem N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ := by
  rw [nn2Loss_def,
    add_eq_zero_iff_of_nonneg
      (NeuralNetwork.pinnLoss_nonneg zero_le_one hα.le _ _ _ _ ptsI ptsB u)
      (mul_nonneg hβ.le (sq_nonneg _)),
    NeuralNetwork.pinnLoss_eq_zero_iff zero_lt_one hα, mul_eq_zero, or_iff_right hβ.ne',
    sq_eq_zero_iff, and_assoc, nn2CorrectorSystem_def]

/-- Global joint optimality in `(u, θμ)` of any exact solution of `nn2CorrectorSystem`. -/
theorem isMinOn_nn2Loss_of_exact {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (N : ℝ → (X → Y) → X → W) (f : ℝ → X → W) (B_op : ℝ → (X → Y) → X → B) (g : ℝ → X → B)
    (ptsI : ι_p → X) (ptsB : ι_b → X) (normFn : (X → Y) → ℝ)
    (normPrev μPrev δ : ℝ) {u : X → Y} {θμ : ℝ}
    (hsys : nn2CorrectorSystem N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ) :
    IsMinOn (fun p : (X → Y) × ℝ ↦
      nn2Loss α β N f B_op g ptsI ptsB normFn normPrev μPrev δ p.1 p.2) Set.univ (u, θμ) := by
  rintro ⟨v, μ⟩ _
  rcases hsys with ⟨hp, hb, harc⟩
  have hu : nn2Loss α β N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ = 0 := by
    rw [nn2Loss_def, NeuralNetwork.pinnLoss_def,
      NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ ptsI hp,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ ptsB hb, harc]
    ring
  change nn2Loss α β N f B_op g ptsI ptsB normFn normPrev μPrev δ u θμ ≤
    nn2Loss α β N f B_op g ptsI ptsB normFn normPrev μPrev δ v μ
  rw [hu]
  exact nn2Loss_nonneg hα hβ N f B_op g ptsI ptsB normFn normPrev μPrev δ v μ

end NN2Loss

private lemma secondDeriv_quadBranch (r x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ 4 * r * t * (1 - t))) x = -8 * r := by
  have h1 : deriv (fun t : ℝ ↦ 4 * r * t * (1 - t)) = fun t ↦ 4 * r * (1 - 2 * t) := by
    ext y
    have hlin : HasDerivAt (fun t : ℝ ↦ 4 * r * t) (4 * r) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (4 * r)
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
      simpa only [zero_sub] using (hasDerivAt_id' y).const_sub (1 : ℝ)
    exact ((hlin.mul hsub).congr_deriv (by ring)).deriv
  rw [h1]
  exact (((((hasDerivAt_id' x).const_mul 2).const_sub (1 : ℝ)).const_mul (4 * r)).congr_deriv
    (by ring)).deriv

/-- Non-vacuity witness for NN2 pseudo-arclength continuation past a turning point: on the 1D
Dirichlet BVP `(-u'' / 8 - 1)^2 + μ^2 - 1 = 0`, `u(0) = u(1) = 0` with `normFn u = |u (1 / 2)|`
and `δ = 1`, three explicit states `(u₁, 1 / 2) → (u₂, 1) → (u₃, 1 / 2)` trace across the fold
turning point `μ = 1` with exact step-size `1`. -/
theorem exists_nn2_continuation_branch_witness :
    ∃ (N : ℝ → (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
      (B_op : ℝ → (ℝ → ℝ) → ℝ → ℝ) (g : ℝ → ℝ → ℝ)
      (ptsI : Fin 2 → ℝ) (ptsB : Fin 2 → ℝ) (normFn : (ℝ → ℝ) → ℝ)
      (u₁ u₂ u₃ : ℝ → ℝ) (μ₁ μ₂ μ₃ : ℝ),
      μ₁ < μ₂ ∧ μ₃ < μ₂ ∧
      (∀ i, N μ₁ u₁ (ptsI i) = f μ₁ (ptsI i)) ∧
      (∀ j, B_op μ₁ u₁ (ptsB j) = g μ₁ (ptsB j)) ∧
      nn2CorrectorSystem N f B_op g ptsI ptsB normFn (normFn u₁) μ₁ 1 u₂ μ₂ ∧
      nn2CorrectorSystem N f B_op g ptsI ptsB normFn (normFn u₂) μ₂ 1 u₃ μ₃ ∧
      nn2Loss 1 1 N f B_op g ptsI ptsB normFn (normFn u₂) μ₂ 1 u₃ μ₃ = 0 ∧
      IsMinOn (fun p : (ℝ → ℝ) × ℝ ↦
        nn2Loss 1 1 N f B_op g ptsI ptsB normFn (normFn u₂) μ₂ 1 p.1 p.2)
        Set.univ (u₃, μ₃) ∧
      0 < nn2Loss 1 1 N f B_op g ptsI ptsB normFn (normFn u₂) μ₂ 1 u₃ 0 := by
  let N : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun μ u x ↦ (-deriv (deriv u) x / 8 - 1) ^ 2 + μ ^ 2 - 1
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let B_op : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun _ u x ↦ u x
  let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ptsI : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  let ptsB : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let normFn : (ℝ → ℝ) → ℝ := fun u ↦ |u (1 / 2)|
  let r₁ : ℝ := 1 - Real.sqrt 3 / 2; let r₂ : ℝ := 1; let r₃ : ℝ := 1 + Real.sqrt 3 / 2
  let u₁ : ℝ → ℝ := fun x ↦ 4 * r₁ * x * (1 - x)
  let u₂ : ℝ → ℝ := fun x ↦ 4 * r₂ * x * (1 - x)
  let u₃ : ℝ → ℝ := fun x ↦ 4 * r₃ * x * (1 - x)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr2_pos : 0 < r₂ := by dsimp [r₂]; norm_num
  have hr3_pos : 0 < r₃ := by dsimp [r₃]; positivity
  have hnorm : ∀ r : ℝ, 0 < r → normFn (fun x ↦ 4 * r * x * (1 - x)) = r := fun r hr ↦ by
    dsimp [normFn]; rw [show 4 * r * (1 / 2 : ℝ) * (1 - 1 / 2) = r by ring, abs_of_pos hr]
  have hpde : ∀ r μ : ℝ, (r - 1) ^ 2 + μ ^ 2 = 1 →
      ∀ x : ℝ, N μ (fun t ↦ 4 * r * t * (1 - t)) x = f μ x := fun r μ hcirc x ↦ by
    dsimp [N, f]; rw [secondDeriv_quadBranch r x, show -(-8 * r) / 8 - 1 = r - 1 by ring]; linarith
  have hbc : ∀ r μ : ℝ, ∀ j : Fin 2,
      B_op μ (fun t ↦ 4 * r * t * (1 - t)) (ptsB j) = g μ (ptsB j) := fun r μ j ↦ by
    fin_cases j <;> simp [B_op, g, ptsB]
  have hsys2 : nn2CorrectorSystem N f B_op g ptsI ptsB normFn (normFn u₁) (1 / 2) 1 u₂ 1 := by
    refine ⟨fun i ↦ hpde r₂ 1 (by dsimp [r₂]; norm_num) (ptsI i), hbc r₂ 1, ?_⟩
    rw [arclengthDefect_apply, hnorm r₂ hr2_pos, hnorm r₁ hr1_pos]
    have hdist : (r₂ - r₁) ^ 2 + ((1 : ℝ) - 1 / 2) ^ 2 = 1 := by dsimp [r₁, r₂]; nlinarith [hsq3]
    rw [hdist, Real.sqrt_one, sub_self]
  have hsys3 : nn2CorrectorSystem N f B_op g ptsI ptsB normFn (normFn u₂) 1 1 u₃ (1 / 2) := by
    refine ⟨fun i ↦ hpde r₃ (1 / 2) (by dsimp [r₃]; nlinarith [hsq3]) (ptsI i), hbc r₃ (1 / 2), ?_⟩
    rw [arclengthDefect_apply, hnorm r₃ hr3_pos, hnorm r₂ hr2_pos]
    have hdist : (r₃ - r₂) ^ 2 + ((1 / 2 : ℝ) - 1) ^ 2 = 1 := by dsimp [r₂, r₃]; nlinarith [hsq3]
    rw [hdist, Real.sqrt_one, sub_self]
  refine ⟨N, f, B_op, g, ptsI, ptsB, normFn, u₁, u₂, u₃, 1 / 2, 1, 1 / 2,
    by norm_num, by norm_num,
    fun i ↦ hpde r₁ (1 / 2) (by dsimp [r₁]; nlinarith [hsq3]) (ptsI i), hbc r₁ (1 / 2),
    hsys2, hsys3,
    (nn2Loss_eq_zero_iff zero_lt_one zero_lt_one _ _ _ _ ptsI ptsB _ _ _ _ u₃ (1 / 2)).mpr hsys3,
    isMinOn_nn2Loss_of_exact zero_le_one zero_le_one _ _ _ _ ptsI ptsB _ _ _ _ hsys3, ?_⟩
  have hpos_term : 0 < NeuralNetwork.physicsLoss (N 0) (f 0) ptsI u₃ := by
    rw [NeuralNetwork.physicsLoss_def, Fin.sum_univ_two]
    simp only [NeuralNetwork.physicsResidual_apply, Fintype.card_fin, Nat.cast_ofNat,
      Real.norm_eq_abs, sq_abs]
    have hres : ∀ i : Fin 2, N 0 u₃ (ptsI i) - f 0 (ptsI i) = -(1 / 4) := fun i ↦ by
      dsimp [N, f, u₃]; rw [secondDeriv_quadBranch r₃ (ptsI i),
        show -(-8 * r₃) / 8 - 1 = r₃ - 1 by ring]; dsimp [r₃]; nlinarith [hsq3]
    rw [hres 0, hres 1]; norm_num
  have hnn_b : 0 ≤ NeuralNetwork.boundaryLoss (B_op 0) (g 0) ptsB u₃ :=
    NeuralNetwork.boundaryLoss_nonneg _ _ ptsB u₃
  have hnn_a : 0 ≤ 1 * (arclengthDefect (normFn u₃) (normFn u₂) 0 1 1) ^ 2 :=
    mul_nonneg zero_le_one (sq_nonneg _)
  rw [nn2Loss_def, NeuralNetwork.pinnLoss_def, one_mul, one_mul]; linarith

end NN2Continuation

/-! ### 4. NN3 Eigenvalue Problem, Rayleigh Quotient Quadrature, and Loss -/

section NN3RayleighAndLoss

/-- General Rayleigh quotient approximation `⟨N v, v⟩ / ⟨v, v⟩` with respect to a pairing
`inner`. -/
noncomputable def nn3RayleighApprox {α : Type*}
    (inner : (α → ℝ) → (α → ℝ) → ℝ) (N : (α → ℝ) → α → ℝ) (v : α → ℝ) : ℝ :=
  inner (N v) v / inner v v

theorem nn3RayleighApprox_def {α : Type*}
    (inner : (α → ℝ) → (α → ℝ) → ℝ) (N : (α → ℝ) → α → ℝ) (v : α → ℝ) :
    nn3RayleighApprox inner N v = inner (N v) v / inner v v := rfl

/-- Exact 1D $L^2([0, 1])$ Rayleigh quotient
`(∫ x in 0..1, N v x * v x) / (∫ x in 0..1, v x ^ 2)`. -/
noncomputable def nn3RayleighExact1D (N : (ℝ → ℝ) → ℝ → ℝ) (v : ℝ → ℝ) : ℝ :=
  nn3RayleighApprox (fun f g ↦ ∫ x in (0 : ℝ)..1, f x * g x) N v

theorem nn3RayleighExact1D_def (N : (ℝ → ℝ) → ℝ → ℝ) (v : ℝ → ℝ) :
    nn3RayleighExact1D N v =
      (∫ x in (0 : ℝ)..1, N v x * v x) / (∫ x in (0 : ℝ)..1, v x * v x) := rfl

/-- Composite trapezoidal quadrature approximation of the 1D Rayleigh quotient on `[0, 1]` with `n`
subintervals. -/
noncomputable def nn3RayleighTrapezoidal1D (N : (ℝ → ℝ) → ℝ → ℝ) (n : ℕ) (v : ℝ → ℝ) : ℝ :=
  nn3RayleighApprox
    (fun f g ↦ intervalIntegral.compositeTrapezoidal (fun x ↦ f x * g x) 0 1 n) N v

theorem nn3RayleighTrapezoidal1D_def (N : (ℝ → ℝ) → ℝ → ℝ) (n : ℕ) (v : ℝ → ℝ) :
    nn3RayleighTrapezoidal1D N n v =
      intervalIntegral.compositeTrapezoidal (fun x ↦ N v x * v x) 0 1 n /
        intervalIntegral.compositeTrapezoidal (fun x ↦ v x * v x) 0 1 n := rfl

/-- Variational exactness: if `N v x = lam * v x` on `[0, 1]` and `∫ x in 0..1, v x * v x ≠ 0`,
then `nn3RayleighExact1D N v = lam`. -/
theorem nn3RayleighExact1D_eq_of_eigenfunction {N : (ℝ → ℝ) → ℝ → ℝ} {v : ℝ → ℝ} {lam : ℝ}
    (heig : ∀ x ∈ Set.Icc (0 : ℝ) 1, N v x = lam * v x)
    (hden : ∫ x in (0 : ℝ)..1, v x * v x ≠ 0) : nn3RayleighExact1D N v = lam := by
  rw [nn3RayleighExact1D_def]
  have hnum : (∫ x in (0 : ℝ)..1, N v x * v x) = ∫ x in (0 : ℝ)..1, lam * (v x * v x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx; rw [heig x hx, mul_assoc]
  rw [hnum, intervalIntegral.integral_const_mul, mul_div_cancel_right₀ _ hden]

/-- Discrete variational exactness: if `N v x = lam * v x` on `[0, 1]` and the trapezoidal
denominator is nonzero, then `nn3RayleighTrapezoidal1D N n v = lam`. -/
theorem nn3RayleighTrapezoidal1D_eq_of_eigenfunction {N : (ℝ → ℝ) → ℝ → ℝ} {v : ℝ → ℝ}
    {lam : ℝ} {n : ℕ} (hn : n ≠ 0)
    (heig : ∀ x ∈ Set.Icc (0 : ℝ) 1, N v x = lam * v x)
    (hden : intervalIntegral.compositeTrapezoidal (fun x ↦ v x * v x) 0 1 n ≠ 0) :
    nn3RayleighTrapezoidal1D N n v = lam := by
  rw [nn3RayleighTrapezoidal1D_def]
  have hnum : intervalIntegral.compositeTrapezoidal (fun x ↦ N v x * v x) 0 1 n =
      intervalIntegral.compositeTrapezoidal (fun x ↦ lam * (v x * v x)) 0 1 n := by
    simp only [intervalIntegral.compositeTrapezoidal_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hmem0 := intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hn hk_lt.le
    have hmem1 := intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hn hk_lt
    simp only [intervalIntegral.trapezoidalRule_def, heig _ hmem0, heig _ hmem1, mul_assoc]
  rw [hnum, intervalIntegral.compositeTrapezoidal_smul, mul_div_cancel_right₀ _ hden]

/-- $O(h^2)$ composite trapezoidal quadrature error bound for the Rayleigh numerator. -/
theorem abs_integral_sub_compositeTrapezoidal_rayleighNum_le
    {N : (ℝ → ℝ) → ℝ → ℝ} {v f' f'' : ℝ → ℝ} {M : ℝ} {n : ℕ} (hn : 0 < n)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ N v t * v t) (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume 0 1) (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f'' x| ≤ M) :
    |(∫ x in (0 : ℝ)..1, N v x * v x) -
        intervalIntegral.compositeTrapezoidal (fun x ↦ N v x * v x) 0 1 n| ≤
      M / (12 * (n : ℝ) ^ 2) := by
  simpa using intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
    zero_le_one hn hf hf' hf'' hM

/-- $O(h^2)$ composite trapezoidal quadrature error bound for the Rayleigh denominator. -/
theorem abs_integral_sub_compositeTrapezoidal_rayleighDen_le
    {v g' g'' : ℝ → ℝ} {M : ℝ} {n : ℕ} (hn : 0 < n)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ v t * v t) (g' x) x)
    (hg' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (hg'' : IntervalIntegrable g'' volume 0 1) (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g'' x| ≤ M) :
    |(∫ x in (0 : ℝ)..1, v x * v x) -
        intervalIntegral.compositeTrapezoidal (fun x ↦ v x * v x) 0 1 n| ≤
      M / (12 * (n : ℝ) ^ 2) := by
  simpa using intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
    zero_le_one hn hg hg' hg'' hM

/-- $O(h^2)$ quadrature convergence bound for the full Rayleigh quotient `nn3RayleighTrapezoidal1D`
when both integrands are $C^2$ on `[0, 1]` and the exact and discrete denominators are positive. -/
theorem abs_nn3RayleighExact1D_sub_trapezoidal_le
    {N : (ℝ → ℝ) → ℝ → ℝ} {v f' f'' g' g'' : ℝ → ℝ} {M₁ M₂ : ℝ} {n : ℕ} (hn : 0 < n)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ N v t * v t) (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume 0 1) (hM₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f'' x| ≤ M₁)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ v t * v t) (g' x) x)
    (hg' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (hg'' : IntervalIntegrable g'' volume 0 1) (hM₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g'' x| ≤ M₂)
    (hI_pos : 0 < ∫ x in (0 : ℝ)..1, v x * v x)
    (hT_pos : 0 < intervalIntegral.compositeTrapezoidal (fun x ↦ v x * v x) 0 1 n) :
    |nn3RayleighExact1D N v - nn3RayleighTrapezoidal1D N n v| ≤
      ((M₁ * (∫ x in (0 : ℝ)..1, v x * v x) +
        |∫ x in (0 : ℝ)..1, N v x * v x| * M₂) /
        (12 * (∫ x in (0 : ℝ)..1, v x * v x) *
          intervalIntegral.compositeTrapezoidal (fun x ↦ v x * v x) 0 1 n)) / (n : ℝ) ^ 2 := by
  let I_N := ∫ x in (0 : ℝ)..1, N v x * v x
  let I_D := ∫ x in (0 : ℝ)..1, v x * v x
  let T_N := intervalIntegral.compositeTrapezoidal (fun x ↦ N v x * v x) 0 1 n
  let T_D := intervalIntegral.compositeTrapezoidal (fun x ↦ v x * v x) 0 1 n
  have hNum := abs_integral_sub_compositeTrapezoidal_rayleighNum_le hn hf hf' hf'' hM₁
  have hDen := abs_integral_sub_compositeTrapezoidal_rayleighDen_le hn hg hg' hg'' hM₂
  have hsplit : I_N / I_D - T_N / T_D = ((I_N - T_N) * I_D + I_N * (T_D - I_D)) / (I_D * T_D) := by
    rw [div_sub_div _ _ hI_pos.ne' hT_pos.ne']; ring
  have hden_pos : 0 < I_D * T_D := mul_pos hI_pos hT_pos
  have hnum_le : |(I_N - T_N) * I_D + I_N * (T_D - I_D)| ≤
      (M₁ * I_D + |I_N| * M₂) / (12 * (n : ℝ) ^ 2) := by
    calc |(I_N - T_N) * I_D + I_N * (T_D - I_D)|
        ≤ |(I_N - T_N) * I_D| + |I_N * (T_D - I_D)| := abs_add_le _ _
      _ = |I_N - T_N| * I_D + |I_N| * |I_D - T_D| := by
            rw [abs_mul, abs_mul, abs_of_pos hI_pos, abs_sub_comm T_D I_D]
      _ ≤ (M₁ / (12 * (n : ℝ) ^ 2)) * I_D + |I_N| * (M₂ / (12 * (n : ℝ) ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_right hNum hI_pos.le)
              (mul_le_mul_of_nonneg_left hDen (abs_nonneg _))
      _ = (M₁ * I_D + |I_N| * M₂) / (12 * (n : ℝ) ^ 2) := by ring
  rw [nn3RayleighExact1D_def, nn3RayleighTrapezoidal1D_def]
  change |I_N / I_D - T_N / T_D| ≤ ((M₁ * I_D + |I_N| * M₂) / (12 * I_D * T_D)) / (n : ℝ) ^ 2
  rw [hsplit, abs_div, abs_of_pos hden_pos]
  calc |((I_N - T_N) * I_D + I_N * (T_D - I_D))| / (I_D * T_D)
      ≤ ((M₁ * I_D + |I_N| * M₂) / (12 * (n : ℝ) ^ 2)) / (I_D * T_D) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = ((M₁ * I_D + |I_N| * M₂) / (12 * I_D * T_D)) / (n : ℝ) ^ 2 := by
          rw [div_div, div_div]; congr 1; ring

/-- Asymptotic convergence `nn3RayleighTrapezoidal1D N n v → nn3RayleighExact1D N v` as
`n → ∞` for $C^2$ profiles with nonzero $L^2([0, 1])$ norm. -/
theorem tendsto_nn3RayleighTrapezoidal1D {N : (ℝ → ℝ) → ℝ → ℝ} {v f' f'' g' g'' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ N v t * v t) (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Set.Icc 0 1))
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ v t * v t) (g' x) x)
    (hg' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (hg'' : ContinuousOn g'' (Set.Icc 0 1)) (hden : ∫ x in (0 : ℝ)..1, v x * v x ≠ 0) :
    Tendsto (fun n ↦ nn3RayleighTrapezoidal1D N n v) atTop (nhds (nn3RayleighExact1D N v)) :=
  (intervalIntegral.tendsto_compositeTrapezoidal zero_le_one hf hf' hf'').div
    (intervalIntegral.tendsto_compositeTrapezoidal zero_le_one hg hg' hg'') hden

section NN3Loss

variable {X B' ι_p ι_b : Type*} [SeminormedAddCommGroup B'] [Fintype ι_p] [Fintype ι_b]

/-- NN3 eigenvalue collocation loss combining `NeuralNetwork.pinnLoss 1 α` for
`N v x - lam v * v x = 0` and boundary condition `B_op v y = 0` with `γ * (normFn v - 1) ^ 2`. -/
noncomputable def nn3Loss (α γ : ℝ) (N : (X → ℝ) → X → ℝ) (lam : (X → ℝ) → ℝ)
    (B_op : (X → ℝ) → X → B') (ptsI : ι_p → X) (ptsB : ι_b → X)
    (normFn : (X → ℝ) → ℝ) (v : X → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss 1 α (fun w x ↦ N w x - lam w * w x) 0 B_op 0 ptsI ptsB v +
    γ * (normFn v - 1) ^ 2

theorem nn3Loss_def (α γ : ℝ) (N : (X → ℝ) → X → ℝ) (lam : (X → ℝ) → ℝ)
    (B_op : (X → ℝ) → X → B') (ptsI : ι_p → X) (ptsB : ι_b → X)
    (normFn : (X → ℝ) → ℝ) (v : X → ℝ) :
    nn3Loss α γ N lam B_op ptsI ptsB normFn v =
      NeuralNetwork.pinnLoss 1 α (fun w x ↦ N w x - lam w * w x) 0 B_op 0 ptsI ptsB v +
        γ * (normFn v - 1) ^ 2 := rfl

/-- `nn3Loss` is nonnegative whenever `0 ≤ α` and `0 ≤ γ`. -/
theorem nn3Loss_nonneg {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (N : (X → ℝ) → X → ℝ) (lam : (X → ℝ) → ℝ) (B_op : (X → ℝ) → X → B')
    (ptsI : ι_p → X) (ptsB : ι_b → X) (normFn : (X → ℝ) → ℝ) (v : X → ℝ) :
    0 ≤ nn3Loss α γ N lam B_op ptsI ptsB normFn v :=
  add_nonneg (NeuralNetwork.pinnLoss_nonneg zero_le_one hα _ _ _ _ ptsI ptsB v)
    (mul_nonneg hγ (sq_nonneg _))

/-- With `0 < α`, `0 < γ`, and nonempty grids in a normed boundary space, `nn3Loss` vanishes if
and only if `N v (ptsI i) = lam v * v (ptsI i)`, `B_op v (ptsB j) = 0`, and `normFn v = 1`. -/
theorem nn3Loss_eq_zero_iff {B'' : Type*} [NormedAddCommGroup B'']
    [Nonempty ι_p] [Nonempty ι_b] {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (N : (X → ℝ) → X → ℝ) (lam : (X → ℝ) → ℝ) (B_op : (X → ℝ) → X → B'')
    (ptsI : ι_p → X) (ptsB : ι_b → X) (normFn : (X → ℝ) → ℝ) (v : X → ℝ) :
    nn3Loss α γ N lam B_op ptsI ptsB normFn v = 0 ↔
      (∀ i, N v (ptsI i) = lam v * v (ptsI i)) ∧
      (∀ j, B_op v (ptsB j) = 0) ∧
      normFn v = 1 := by
  rw [nn3Loss_def,
    add_eq_zero_iff_of_nonneg
      (NeuralNetwork.pinnLoss_nonneg zero_le_one hα.le _ _ _ _ ptsI ptsB v)
      (mul_nonneg hγ.le (sq_nonneg _)),
    NeuralNetwork.pinnLoss_eq_zero_iff zero_lt_one hα, mul_eq_zero, or_iff_right hγ.ne',
    sq_eq_zero_iff, sub_eq_zero]
  simp only [Pi.zero_apply, sub_eq_zero, and_assoc]

/-- Global optimality of any normalized exact eigenfunction for `nn3Loss` when `0 ≤ α` and
`0 ≤ γ`. -/
theorem isMinOn_nn3Loss_of_exact {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (N : (X → ℝ) → X → ℝ) (lam : (X → ℝ) → ℝ) (B_op : (X → ℝ) → X → B')
    (ptsI : ι_p → X) (ptsB : ι_b → X) (normFn : (X → ℝ) → ℝ) {v : X → ℝ}
    (hp : ∀ i, N v (ptsI i) = lam v * v (ptsI i))
    (hb : ∀ j, B_op v (ptsB j) = 0) (hn : normFn v = 1) :
    IsMinOn (nn3Loss α γ N lam B_op ptsI ptsB normFn) Set.univ v := by
  intro w _
  have hv : nn3Loss α γ N lam B_op ptsI ptsB normFn v = 0 := by
    rw [nn3Loss_def, NeuralNetwork.pinnLoss_def,
      NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ ptsI (fun i ↦ by simp [hp i]),
      NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ ptsB (fun j ↦ by simp [hb j]), hn]
    ring
  rw [hv]
  exact nn3Loss_nonneg hα hγ N lam B_op ptsI ptsB normFn w

end NN3Loss

/-- Non-vacuity witness for `nn3Loss`: on `v'' = λ v` with Dirichlet BCs at `0` and `1`, the
normalized ground state `v₀(x) = sin (π x)` (under `|v (1 / 2)|`) achieves zero `nn3Loss` and
global optimality while `2 • v₀` incurs positive loss. -/
theorem exists_nn3Loss_exact_and_nonexact :
    ∃ (N : (ℝ → ℝ) → ℝ → ℝ) (lam : (ℝ → ℝ) → ℝ) (B_op : (ℝ → ℝ) → ℝ → ℝ)
      (ptsI : Fin 2 → ℝ) (ptsB : Fin 2 → ℝ) (normFn : (ℝ → ℝ) → ℝ)
      (vExact vBad : ℝ → ℝ),
      nn3Loss 1 1 N lam B_op ptsI ptsB normFn vExact = 0 ∧
      IsMinOn (nn3Loss 1 1 N lam B_op ptsI ptsB normFn) Set.univ vExact ∧
      0 < nn3Loss 1 1 N lam B_op ptsI ptsB normFn vBad := by
  let N : (ℝ → ℝ) → ℝ → ℝ := fun v x ↦ deriv (deriv v) x
  let lam : (ℝ → ℝ) → ℝ := fun _ ↦ -(Real.pi ^ 2)
  let B_op : (ℝ → ℝ) → ℝ → ℝ := fun v x ↦ v x
  let ptsI : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  let ptsB : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let normFn : (ℝ → ℝ) → ℝ := fun v ↦ |v (1 / 2)|
  let vExact : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  let vBad : ℝ → ℝ := fun x ↦ 2 * Real.sin (Real.pi * x)
  have h1 : deriv vExact = fun t ↦ Real.pi * Real.cos (Real.pi * t) :=
    funext fun y ↦ (hasDerivAt_sin_freq Real.pi y).deriv
  have hp : ∀ i : Fin 2, N vExact (ptsI i) = lam vExact * vExact (ptsI i) := fun i ↦ by
    dsimp [N, lam]; rw [h1, (hasDerivAt_freq_cos Real.pi (ptsI i)).deriv]
  have hb : ∀ j : Fin 2, B_op vExact (ptsB j) = 0 := fun j ↦ by
    fin_cases j <;> simp [B_op, vExact, ptsB]
  have hn : normFn vExact = 1 := by
    dsimp [normFn, vExact]; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  refine ⟨N, lam, B_op, ptsI, ptsB, normFn, vExact, vBad,
    (nn3Loss_eq_zero_iff zero_lt_one zero_lt_one _ _ _ ptsI ptsB _ vExact).mpr ⟨hp, hb, hn⟩,
    isMinOn_nn3Loss_of_exact zero_le_one zero_le_one _ _ _ ptsI ptsB _ hp hb hn, ?_⟩
  have hnn_p : 0 ≤ NeuralNetwork.pinnLoss 1 1
      (fun w x ↦ N w x - lam w * w x) 0 B_op 0 ptsI ptsB vBad :=
    NeuralNetwork.pinnLoss_nonneg zero_le_one zero_le_one _ _ _ _ ptsI ptsB vBad
  have hnorm_bad : normFn vBad = 2 := by
    dsimp [normFn, vBad]; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  rw [nn3Loss_def, hnorm_bad]; linarith

end NN3RayleighAndLoss

/-! ### 5. Sturm–Liouville Nodeless Ground-State Maximality Theorem -/

section SturmLiouvilleGroundState

/-- Bridge from first-order derivative hypotheses for `v'' + q v = lam v` on `[0, 1]` to
`ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun x ↦ q x - lam) v v' (Set.Icc 0 1)`. -/
theorem isSturmLiouvilleSolOn_of_eigenEq {q v v' : ℝ → ℝ} {lam : ℝ}
    (hv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt v (v' x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v' (lam * v x - q x * v x) (Set.Icc 0 1) x) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun x ↦ q x - lam) v v' (Set.Icc 0 1) := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro x hx
  exact ⟨zero_lt_one, by simpa only [div_one] using (hv x hx).1,
    (hv x hx).2.congr_deriv (by ring)⟩

/-- **Sturm–Liouville nodeless ground-state maximality theorem**: if `q` is continuous on `[0, 1]`
and `(v₀, v₀')` solves `v₀'' + q v₀ = lam₀ v₀` on `[0, 1]` with no zeros in `(0, 1)` (in
particular, a nodeless Dirichlet ground state with `v₀ 0 = 0` and `v₀ 1 = 0`), then every
nontrivial Dirichlet eigenpair `(v, v', lam)` solving `v'' + q v = lam v` on `[0, 1]` with
`v 0 = 0` and `v 1 = 0` satisfies `lam ≤ lam₀`. -/
theorem dirichletEigenvalue_le_of_nodeless {q v₀ v₀' v v' : ℝ → ℝ} {lam₀ lam : ℝ}
    (hq : ContinuousOn q (Set.Icc 0 1))
    (hv₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v₀ (v₀' x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v₀' (lam₀ * v₀ x - q x * v₀ x) (Set.Icc 0 1) x)
    (hv₀_nodeless : ∀ x ∈ Set.Ioo (0 : ℝ) 1, v₀ x ≠ 0)
    (hv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v (v' x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v' (lam * v x - q x * v x) (Set.Icc 0 1) x)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv_nontriv : ∃ x ∈ Set.Icc (0 : ℝ) 1, v x ≠ 0) :
    lam ≤ lam₀ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t₀, ht₀, hvt₀⟩ := hv_nontriv
  have hq₁ : ContinuousOn (fun x ↦ q x - lam) (Set.Icc 0 1) := hq.sub continuousOn_const
  have hq₂ : ContinuousOn (fun x ↦ q x - lam₀) (Set.Icc 0 1) := hq.sub continuousOn_const
  have hzero : ∃ t ∈ Set.Ioo (0 : ℝ) 1, v₀ t = 0 :=
    ODE.exists_mem_Ioo_eq_zero_of_lt_q (p₁ := fun _ ↦ 1) (q₁ := fun x ↦ q x - lam)
      (p₂ := fun _ ↦ 1) (q₂ := fun x ↦ q x - lam₀) zero_lt_one
      continuousOn_const hq₁ continuousOn_const hq₂
      (fun _ _ ↦ le_rfl) (fun t _ ↦ by linarith)
      (isSturmLiouvilleSolOn_of_eigenEq hv) (isSturmLiouvilleSolOn_of_eigenEq hv₀)
      hv0 hv1 ⟨t₀, ht₀, by linarith, hvt₀⟩
  obtain ⟨t, ht, hvt⟩ := hzero
  exact hv₀_nodeless t ht hvt

/-- **Strict eigenvalue gap for non-proportional modes**: under the hypotheses of
`dirichletEigenvalue_le_of_nodeless`, if `v` is not a scalar multiple of `v₀` on `[0, 1]`, then
`lam < lam₀`. -/
theorem dirichletEigenvalue_lt_of_nodeless_of_not_const_mul
    {q v₀ v₀' v v' : ℝ → ℝ} {lam₀ lam : ℝ} (hq : ContinuousOn q (Set.Icc 0 1))
    (hv₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v₀ (v₀' x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v₀' (lam₀ * v₀ x - q x * v₀ x) (Set.Icc 0 1) x)
    (hv₀_nodeless : ∀ x ∈ Set.Ioo (0 : ℝ) 1, v₀ x ≠ 0)
    (hv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v (v' x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v' (lam * v x - q x * v x) (Set.Icc 0 1) x)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv_nontriv : ∃ x ∈ Set.Icc (0 : ℝ) 1, v x ≠ 0)
    (hnot_mul : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = c * v₀ x) : lam < lam₀ := by
  have hle := dirichletEigenvalue_le_of_nodeless hq hv₀ hv₀_nodeless hv hv0 hv1 hv_nontriv
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  subst heq
  have hq₀ : ContinuousOn (fun x ↦ q x - lam) (Set.Icc 0 1) := hq.sub continuousOn_const
  rcases ODE.sturm_picone_comparison (p₁ := fun _ ↦ 1) (q₁ := fun x ↦ q x - lam)
      (p₂ := fun _ ↦ 1) (q₂ := fun x ↦ q x - lam) zero_lt_one
      continuousOn_const hq₀ continuousOn_const hq₀
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (isSturmLiouvilleSolOn_of_eigenEq hv) (isSturmLiouvilleSolOn_of_eigenEq hv₀)
      hv0 hv1 hv_nontriv with
    ⟨t, ht, hvt⟩ | ⟨_, _, c, hc, hrel, _⟩
  · exact hv₀_nodeless t ht hvt
  · refine hnot_mul ⟨c⁻¹, fun x hx ↦ ?_⟩; rw [hrel x hx, inv_mul_cancel_left₀ hc]

/-- **Oscillation of sub-maximal eigenfunctions**: any solution `(v, v')` of `v'' + q v = lam v` on
`[0, 1]` with `lam < lam₀` must vanish at least once in `(0, 1)` when `v₀` is a nodeless
Dirichlet ground state (`v₀ 0 = 0`, `v₀ 1 = 0`). -/
theorem exists_mem_Ioo_eq_zero_of_lt_nodeless_eigenvalue
    {q v₀ v₀' v v' : ℝ → ℝ} {lam₀ lam : ℝ} (hq : ContinuousOn q (Set.Icc 0 1))
    (hv₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v₀ (v₀' x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v₀' (lam₀ * v₀ x - q x * v₀ x) (Set.Icc 0 1) x)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀_nodeless : ∀ x ∈ Set.Ioo (0 : ℝ) 1, v₀ x ≠ 0)
    (hv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt v (v' x) (Set.Icc 0 1) x ∧
      HasDerivWithinAt v' (lam * v x - q x * v x) (Set.Icc 0 1) x)
    (hlt : lam < lam₀) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, v x = 0 := by
  have hmid : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq₁ : ContinuousOn (fun x ↦ q x - lam₀) (Set.Icc 0 1) := hq.sub continuousOn_const
  have hq₂ : ContinuousOn (fun x ↦ q x - lam) (Set.Icc 0 1) := hq.sub continuousOn_const
  exact ODE.exists_mem_Ioo_eq_zero_of_lt_q (p₁ := fun _ ↦ 1) (q₁ := fun x ↦ q x - lam₀)
    (p₂ := fun _ ↦ 1) (q₂ := fun x ↦ q x - lam) zero_lt_one
    continuousOn_const hq₁ continuousOn_const hq₂
    (fun _ _ ↦ le_rfl) (fun t _ ↦ by linarith)
    (isSturmLiouvilleSolOn_of_eigenEq hv₀) (isSturmLiouvilleSolOn_of_eigenEq hv)
    hv₀0 hv₀1 ⟨1 / 2, Set.Ioo_subset_Icc_self hmid, by linarith, hv₀_nodeless _ hmid⟩

/-- Second-derivative (`deriv (deriv v)`) formulation of `dirichletEigenvalue_le_of_nodeless` for
classical `C^2` solutions on `[0, 1]`. -/
theorem deriv_dirichletEigenvalue_le_of_nodeless {q v₀ v : ℝ → ℝ} {lam₀ lam : ℝ}
    (hq : ContinuousOn q (Set.Icc 0 1))
    (hv₀_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ v₀ x)
    (hv₀_d2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv v₀) x)
    (hv₀_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, deriv (deriv v₀) x + q x * v₀ x = lam₀ * v₀ x)
    (hv₀_nodeless : ∀ x ∈ Set.Ioo (0 : ℝ) 1, v₀ x ≠ 0)
    (hv_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ v x)
    (hv_d2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv v) x)
    (hv_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, deriv (deriv v) x + q x * v x = lam * v x)
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv_nontriv : ∃ x ∈ Set.Icc (0 : ℝ) 1, v x ≠ 0) :
    lam ≤ lam₀ :=
  dirichletEigenvalue_le_of_nodeless hq
    (fun x hx ↦ ⟨(hv₀_d1 x hx).hasDerivAt.hasDerivWithinAt,
      ((hv₀_d2 x hx).hasDerivAt.congr_deriv (by linarith [hv₀_eq x hx])).hasDerivWithinAt⟩)
    hv₀_nodeless
    (fun x hx ↦ ⟨(hv_d1 x hx).hasDerivAt.hasDerivWithinAt,
      ((hv_d2 x hx).hasDerivAt.congr_deriv (by linarith [hv_eq x hx])).hasDerivWithinAt⟩)
    hv0 hv1 hv_nontriv

section Laplacian1DInstantiation

/-- The fundamental 1D Laplacian Dirichlet mode `v₀(x) = sin (π * x)` solves `v₀'' = -π^2 v₀` on
`[0, 1]`, vanishes at `0` and `1`, and has no zeros in `(0, 1)`. -/
theorem laplacian1D_groundState_nodeless :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ Real.sin (Real.pi * t)) (Real.pi * Real.cos (Real.pi * x))
        (Set.Icc 0 1) x ∧
      HasDerivWithinAt (fun t ↦ Real.pi * Real.cos (Real.pi * t))
        ((-(Real.pi ^ 2)) * Real.sin (Real.pi * x) - 0 * Real.sin (Real.pi * x))
        (Set.Icc 0 1) x) ∧
    Real.sin (Real.pi * 0) = 0 ∧ Real.sin (Real.pi * 1) = 0 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, Real.sin (Real.pi * x) ≠ 0) := by
  refine ⟨fun x _ ↦ ⟨(hasDerivAt_sin_freq Real.pi x).hasDerivWithinAt, ?_⟩,
    by simp, by simp, fun x hx ↦ ?_⟩
  · simpa only [zero_mul, sub_zero] using (hasDerivAt_freq_cos Real.pi x).hasDerivWithinAt
  · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
      (by nlinarith [Real.pi_pos, hx.2])).ne'

/-- Every 1D Laplacian Dirichlet mode `v_k(x) = sin (k * π * x)` (`k : ℕ`) solves
`v_k'' = -(k * π)^2 v_k` on `[0, 1]` with `v_k(0) = v_k(1) = 0`. -/
theorem laplacian1D_mode_eigenpair (k : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ Real.sin ((k : ℝ) * Real.pi * t))
        (((k : ℝ) * Real.pi) * Real.cos (((k : ℝ) * Real.pi) * x)) (Set.Icc 0 1) x ∧
      HasDerivWithinAt (fun t ↦ ((k : ℝ) * Real.pi) * Real.cos (((k : ℝ) * Real.pi) * t))
        ((-(((k : ℝ) * Real.pi) ^ 2)) * Real.sin ((k : ℝ) * Real.pi * x) -
          0 * Real.sin ((k : ℝ) * Real.pi * x)) (Set.Icc 0 1) x) ∧
    Real.sin ((k : ℝ) * Real.pi * 0) = 0 ∧ Real.sin ((k : ℝ) * Real.pi * 1) = 0 := by
  refine ⟨fun x _ ↦ ⟨?_, ?_⟩, by simp, ?_⟩
  · simpa only [mul_assoc] using (hasDerivAt_sin_freq ((k : ℝ) * Real.pi) x).hasDerivWithinAt
  · simpa only [zero_mul, sub_zero, mul_assoc] using
      (hasDerivAt_freq_cos ((k : ℝ) * Real.pi) x).hasDerivWithinAt
  · simpa only [mul_one] using Real.sin_nat_mul_pi k

/-- Direct instantiation of `dirichletEigenvalue_le_of_nodeless` on the 1D Laplacian `q = 0`:
for every `k ≥ 1`, `-((k * π) ^ 2) ≤ -(π ^ 2)`. -/
theorem laplacian1D_mode_eigenvalue_le {k : ℕ} (hk : 1 ≤ k) :
    -(((k : ℝ) * Real.pi) ^ 2) ≤ -(Real.pi ^ 2) := by
  obtain ⟨hv₀, _, _, hv₀_nodeless⟩ := laplacian1D_groundState_nodeless
  obtain ⟨hv, hv0, hv1⟩ := laplacian1D_mode_eigenpair k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmid : 1 / (2 * (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith⟩
  have hne : Real.sin ((k : ℝ) * Real.pi * (1 / (2 * (k : ℝ)))) ≠ 0 := by
    rw [show (k : ℝ) * Real.pi * (1 / (2 * (k : ℝ))) = Real.pi / 2 by field_simp [hk_pos.ne'],
      Real.sin_pi_div_two]
    exact one_ne_zero
  exact dirichletEigenvalue_le_of_nodeless continuousOn_const
    hv₀ hv₀_nodeless hv hv0 hv1 ⟨1 / (2 * (k : ℝ)), hmid, hne⟩

/-- Higher modes `v_k(x) = sin (k * π * x)` (`k ≥ 2`) have strictly smaller eigenvalues than the
nodeless ground state `-π^2`, are not proportional to `sin (π * x)`, and possess an interior zero
in `(0, 1)`. -/
theorem laplacian1D_higher_mode_strict_lt_and_zero {k : ℕ} (hk : 2 ≤ k) :
    -(((k : ℝ) * Real.pi) ^ 2) < -(Real.pi ^ 2) ∧
    (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Real.sin ((k : ℝ) * Real.pi * x) = c * Real.sin (Real.pi * x)) ∧
    (∃ x ∈ Set.Ioo (0 : ℝ) 1, Real.sin ((k : ℝ) * Real.pi * x) = 0) := by
  obtain ⟨hv₀, hv₀0, hv₀1, hv₀_nodeless⟩ := laplacian1D_groundState_nodeless
  obtain ⟨hv, hv0, hv1⟩ := laplacian1D_mode_eigenpair k
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnot_mul : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Real.sin ((k : ℝ) * Real.pi * x) = c * Real.sin (Real.pi * x) := by
    rintro ⟨c, hc⟩
    have h1 := hc (1 / (k : ℝ)) ⟨by positivity, by rw [div_le_one hk_pos]; linarith⟩
    rw [show (k : ℝ) * Real.pi * (1 / (k : ℝ)) = Real.pi by field_simp [hk_pos.ne'],
      Real.sin_pi] at h1
    have hsin_pos : 0 < Real.sin (Real.pi * (1 / (k : ℝ))) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (div_pos one_pos hk_pos))
        (by rw [mul_one_div, div_lt_iff₀ hk_pos]; nlinarith [Real.pi_pos])
    have hc0 : c = 0 := (mul_eq_zero.mp h1.symm).resolve_right hsin_pos.ne'
    have h2 := hc (1 / (2 * (k : ℝ))) ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    rw [show (k : ℝ) * Real.pi * (1 / (2 * (k : ℝ))) = Real.pi / 2 by field_simp [hk_pos.ne'],
      Real.sin_pi_div_two, hc0, zero_mul] at h2
    exact one_ne_zero h2
  have hmid : 1 / (2 * (k : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  have hne : Real.sin ((k : ℝ) * Real.pi * (1 / (2 * (k : ℝ)))) ≠ 0 := by
    rw [show (k : ℝ) * Real.pi * (1 / (2 * (k : ℝ))) = Real.pi / 2 by field_simp [hk_pos.ne'],
      Real.sin_pi_div_two]
    exact one_ne_zero
  have hlt := dirichletEigenvalue_lt_of_nodeless_of_not_const_mul continuousOn_const
    hv₀ hv₀_nodeless hv hv0 hv1 ⟨1 / (2 * (k : ℝ)), hmid, hne⟩ hnot_mul
  exact ⟨hlt, hnot_mul, exists_mem_Ioo_eq_zero_of_lt_nodeless_eigenvalue continuousOn_const
    hv₀ hv₀0 hv₀1 hv₀_nodeless hv hlt⟩

end Laplacian1DInstantiation

end SturmLiouvilleGroundState

end Papers.arxiv_2407_19707
