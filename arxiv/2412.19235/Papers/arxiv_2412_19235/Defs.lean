module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Alexey O. Malkhanov,
   Mikhail E. Smorkalov, "Are Two Hidden Layers Still Enough for the Physics-Informed Neural
   Networks?", arXiv:2412.19235, https://arxiv.org/abs/2412.19235, DOI:
   https://doi.org/10.1016/j.jcp.2025.114085. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2412_19235.ODEBenchmarks

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Network Architectures, Losses, and Initializations (`arXiv:2412.19235v1`)

Shared architectural carriers, parameter-space encodings, composite and componentwise ODE
collocation losses, uniform grid helpers, optimal inflection-root step parameter `Δζ`,
deterministic initialization constructors, and separable PINN carriers for Vasiliy A. Es'kin,
Alexey O. Malkhanov, and Mikhail E. Smorkalov, *Are Two Hidden Layers Still Enough for the
Physics-Informed Neural Networks?* (`arXiv:2412.19235v1`,
`Eskin_tinyPINN_2024_arxiv.tex`), formalized in Lean with standard
axioms:

1. **Single-hidden-layer sigmoid PINN (`SingleHiddenPINN`)**: scalar single-hidden-layer sigmoid
   architecture (Eq. (3)), exact bridge `toANN` to `NeuralNetwork.ANN.singleHiddenLayer1D`,
   `C^k` smoothness, first and second spatial/temporal derivatives (Eq. (14)), full Euclidean
   parameter bijection `ParamSpace N` (`toParam` / `ofParam`) with parameter smoothness, and
   output-layer parameter slice `OutParamSpace N` (`withOutParam`) with explicit continuous linear
   maps `evalOutCLM` and `derivOutCLM` establishing affine/linear dependence on output weights and
   bias.
2. **Multi-component ODE system PINNs and collocation losses (`SystemPINN`)**: vector evaluation
   `evalSystem` in `EuclideanSpace ℝ (Fin n)`, parameter bijection `SystemParamSpace n N`, initial
   condition loss `systemICLoss` (Eq. (5)), physics residual loss `systemResidualLoss`
   (Eq. (6)), weighted composite loss `systemCompositeLoss` (Eq. (4)), exact bridge to
   `NeuralNetwork.pinnLoss`, guarded zero-loss characterization, global minimizer predicate
   `IsCompositeLossMinimizer` (Eq. (8)), and componentwise loss decomposition
   (Eqs. (22)–(26)).
3. **Uniform grids, optimal `Δζ`, and Algorithms 1 & 2 (Algorithm 1, Algorithm 2,
   Eq. (51))**: `gridStep`, `gridPoint`, `optimalDeltaZeta = log(2 + √3) / 2` with its exact
   third-derivative root characterization, `alg1Init`, `alg2InitComponent`, and `alg2InitSystem`.
4. **Separable architectures for parametric ODEs and 2D PDEs (Eqs. (56)–(57),
   Eqs. (60)–(61), Algorithm 4)**: `WindowNet` (difference-of-sigmoids bump
   basis), `ParametricSPINN`, and `SeparablePINN2D` (with bridge `toSeparableANN` to
   `NeuralNetwork.SeparableANN 2 r`).

## Main declarations

- `Papers.arxiv_2412_19235.SingleHiddenPINN`, `Papers.arxiv_2412_19235.SingleHiddenPINN.eval`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.toANN`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.realize_toANN`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.contDiff_eval`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.hasDerivAt_eval`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.deriv_eval`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.hasDerivAt_deriv_eval`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.iteratedDeriv_two_eval`.
- `Papers.arxiv_2412_19235.ParamSpace`, `Papers.arxiv_2412_19235.SingleHiddenPINN.toParam`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.ofParam`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.contDiff_eval_ofParam`,
  `Papers.arxiv_2412_19235.SingleHiddenPINN.contDiff_deriv_eval_ofParam`,
  `Papers.arxiv_2412_19235.OutParamSpace`, `Papers.arxiv_2412_19235.withOutParam`,
  `Papers.arxiv_2412_19235.evalOutCLM`, `Papers.arxiv_2412_19235.derivOutCLM`,
  `Papers.arxiv_2412_19235.exists_affine_eval_withOutParam`,
  `Papers.arxiv_2412_19235.exists_affine_deriv_withOutParam`.
- `Papers.arxiv_2412_19235.SystemPINN`, `Papers.arxiv_2412_19235.evalSystem`,
  `Papers.arxiv_2412_19235.SystemParamSpace`, `Papers.arxiv_2412_19235.toSystemParam`,
  `Papers.arxiv_2412_19235.ofSystemParam`, `Papers.arxiv_2412_19235.systemICLoss`,
  `Papers.arxiv_2412_19235.systemResidualLoss`, `Papers.arxiv_2412_19235.systemCompositeLoss`,
  `Papers.arxiv_2412_19235.systemCompositeLoss_eq_pinnLoss`,
  `Papers.arxiv_2412_19235.systemCompositeLoss_eq_zero_iff`,
  `Papers.arxiv_2412_19235.IsCompositeLossMinimizer`, `Papers.arxiv_2412_19235.compResidual`,
  `Papers.arxiv_2412_19235.compPointLoss`, `Papers.arxiv_2412_19235.compICLoss`,
  `Papers.arxiv_2412_19235.compResidualLoss`,
  `Papers.arxiv_2412_19235.systemICLoss_eq_sum_compICLoss`,
  `Papers.arxiv_2412_19235.systemResidualLoss_eq_sum_compResidualLoss`.
- `Papers.arxiv_2412_19235.gridStep`, `Papers.arxiv_2412_19235.gridPoint`,
  `Papers.arxiv_2412_19235.optimalDeltaZeta`, `Papers.arxiv_2412_19235.optimalDeltaZeta_pos`,
  `Papers.arxiv_2412_19235.iteratedDeriv_three_sigmoid_two_mul_eq_zero_iff`,
  `Papers.arxiv_2412_19235.alg1Init`, `Papers.arxiv_2412_19235.alg2InitComponent`,
  `Papers.arxiv_2412_19235.alg2InitSystem`.
- `Papers.arxiv_2412_19235.WindowNet`, `Papers.arxiv_2412_19235.ParametricSPINN`,
  `Papers.arxiv_2412_19235.SeparablePINN2D`,
  `Papers.arxiv_2412_19235.SeparablePINN2D.toSeparableANN`.

## Source correspondence

- Section 2 (Eqs. (3)–(8), Algorithm 1): `SingleHiddenPINN`, `SystemPINN`,
  `evalSystem`, `systemICLoss`, `systemResidualLoss`, `systemCompositeLoss`,
  `IsCompositeLossMinimizer`, `gridStep`, `gridPoint`, `alg1Init`.
- Section 2.1.3 (Eqs. (14)–(16), Algorithm 2):
  `SingleHiddenPINN.deriv_eval`, `alg2InitComponent`, `alg2InitSystem`.
- Section 3.2 (Eqs. (22)–(26)): `compResidual`, `compPointLoss`, `compICLoss`,
  `compResidualLoss`, `systemICLoss_eq_sum_compICLoss`,
  `systemResidualLoss_eq_sum_compResidualLoss`.
- Section 4.1 (Eqs. (50)–(51)): `optimalDeltaZeta`, `optimalDeltaZeta_pos`,
  `iteratedDeriv_three_sigmoid_two_mul_optimalDeltaZeta`,
  `iteratedDeriv_three_sigmoid_two_mul_eq_zero_iff`.
- Section 4.3 (Eqs. (56)–(57), Algorithm 4) & Section 5.1
  (Eqs. (60)–(61)): `WindowNet`, `ParametricSPINN`, `SeparablePINN2D`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2412_19235

/-! ### 1. Single-Hidden-Layer Sigmoid PINN and Parameter Encodings -/

/-- Trainable parameters `(w1, b1, w2, b2)` of a scalar single-hidden-layer logistic-sigmoid PINN
with `N` hidden neurons: `u_θ(x) = ∑ k : Fin N, w2 k * sigmoid (w1 k * x + b1 k) + b2`. -/
@[ext]
structure SingleHiddenPINN (N : ℕ) where
  /-- Input-to-hidden layer weights `W^(1)_k`. -/
  w1 : Fin N → ℝ
  /-- Hidden-layer biases `b^(1)_k`. -/
  b1 : Fin N → ℝ
  /-- Hidden-to-output layer weights `W^(2)_k`. -/
  w2 : Fin N → ℝ
  /-- Scalar output-layer bias `b^(2)_0`. -/
  b2 : ℝ

/-- Full Euclidean parameter space `ℝ^{3N + 1}` encoding `(w1, b1, w2, b2)` of a
`SingleHiddenPINN N`. -/
abbrev ParamSpace (N : ℕ) := EuclideanSpace ℝ ((Fin N × Fin 3) ⊕ Unit)

/-- Euclidean parameter space `ℝ^{N + 1}` for the linear readout slice `(w2, b2)` of a
`SingleHiddenPINN N` with frozen hidden parameters `(w1, b1)`. -/
abbrev OutParamSpace (N : ℕ) := EuclideanSpace ℝ (Fin N ⊕ Unit)

namespace SingleHiddenPINN

section EvalAndBridge

/-- Pointwise evaluation `(∑ k : Fin N, θ.w2 k * Real.sigmoid (θ.w1 k * x + θ.b1 k)) + θ.b2` of a
single-hidden-layer sigmoid PINN. -/
@[expose] noncomputable def eval {N : ℕ} (θ : SingleHiddenPINN N) (x : ℝ) : ℝ :=
  (∑ k : Fin N, θ.w2 k * Real.sigmoid (θ.w1 k * x + θ.b1 k)) + θ.b2

lemma eval_def {N : ℕ} (θ : SingleHiddenPINN N) (x : ℝ) :
    θ.eval x = (∑ k : Fin N, θ.w2 k * Real.sigmoid (θ.w1 k * x + θ.b1 k)) + θ.b2 := rfl

@[simp, grind =]
lemma eval_mk {N : ℕ} (w1 b1 w2 : Fin N → ℝ) (b2 x : ℝ) :
    (SingleHiddenPINN.mk w1 b1 w2 b2).eval x =
      (∑ k : Fin N, w2 k * Real.sigmoid (w1 k * x + b1 k)) + b2 := rfl

@[simp, grind =]
lemma eval_zero_neurons (θ : SingleHiddenPINN 0) (x : ℝ) : θ.eval x = θ.b2 := by
  simp [eval_def]

/-- Canonical representation of `θ : SingleHiddenPINN N` as a depth-`2` `NeuralNetwork.ANN` via
`NeuralNetwork.ANN.singleHiddenLayer1D`. -/
@[expose] def toANN {N : ℕ} (θ : SingleHiddenPINN N) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer1D θ.w1 θ.b1 θ.w2 θ.b2

lemma toANN_def {N : ℕ} (θ : SingleHiddenPINN N) :
    θ.toANN = NeuralNetwork.ANN.singleHiddenLayer1D θ.w1 θ.b1 θ.w2 θ.b2 := rfl

@[simp, grind =] lemma inDim_toANN {N : ℕ} (θ : SingleHiddenPINN N) : θ.toANN.inDim = 1 := rfl

/-- Input dimension of `θ.toANN` is `1 ≠ 0`. -/
instance instNeZeroInDimToANN {N : ℕ} (θ : SingleHiddenPINN N) : NeZero θ.toANN.inDim :=
  ⟨Nat.one_ne_zero⟩

@[simp, grind =] lemma outDim_toANN {N : ℕ} (θ : SingleHiddenPINN N) : θ.toANN.outDim = 1 := rfl

/-- Output dimension of `θ.toANN` is `1 ≠ 0`. -/
instance instNeZeroOutDimToANN {N : ℕ} (θ : SingleHiddenPINN N) : NeZero θ.toANN.outDim :=
  ⟨Nat.one_ne_zero⟩

@[simp, grind =] lemma length_toANN {N : ℕ} (θ : SingleHiddenPINN N) : θ.toANN.length = 2 := rfl

@[simp, grind =] lemma dims_toANN {N : ℕ} (θ : SingleHiddenPINN N) : θ.toANN.dims = [1, N, 1] := rfl

/-- Coordinate-vector realization of `θ.toANN` with `Real.sigmoid`. -/
@[simp, grind =]
theorem realize_toANN_vec {N : ℕ} (θ : SingleHiddenPINN N)
    (v : Fin θ.toANN.inDim → ℝ) :
    θ.toANN.realize Real.sigmoid v 0 = θ.eval (v 0) :=
  NeuralNetwork.ANN.realize_singleHiddenLayer1D θ.w1 θ.b1 θ.w2 θ.b2 Real.sigmoid v

/-- Realization of `θ.toANN` with `Real.sigmoid` agrees identically with `θ.eval`. -/
theorem realize_toANN {N : ℕ} (θ : SingleHiddenPINN N) (x : ℝ) :
    θ.toANN.realize Real.sigmoid (fun _ ↦ x) 0 = θ.eval x :=
  θ.realize_toANN_vec (fun _ ↦ x)

end EvalAndBridge

section Calculus

/-- Every `SingleHiddenPINN` realization `θ.eval` is `ContDiff ℝ k` for any `k : WithTop ℕ∞`. -/
theorem contDiff_eval {N : ℕ} (θ : SingleHiddenPINN N) {k : WithTop ℕ∞} :
    ContDiff ℝ k θ.eval := by
  rw [funext θ.eval_def]
  refine (ContDiff.sum fun i _ ↦ contDiff_const.mul ?_).add contDiff_const
  exact NeuralNetwork.contDiff_sigmoid'.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- Exact first derivative `HasDerivAt` of `θ.eval` at `x`. -/
theorem hasDerivAt_eval {N : ℕ} (θ : SingleHiddenPINN N) (x : ℝ) :
    HasDerivAt θ.eval
      (∑ k : Fin N, θ.w2 k * θ.w1 k * deriv Real.sigmoid (θ.w1 k * x + θ.b1 k)) x := by
  rw [funext θ.eval_def]
  have hsum : HasDerivAt
      (fun y ↦ ∑ k : Fin N, θ.w2 k * Real.sigmoid (θ.w1 k * y + θ.b1 k))
      (∑ k : Fin N, θ.w2 k * θ.w1 k * deriv Real.sigmoid (θ.w1 k * x + θ.b1 k)) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hlin : HasDerivAt (fun y ↦ θ.w1 k * y + θ.b1 k) (θ.w1 k) x := by
      simpa using ((hasDerivAt_id' x).const_mul (θ.w1 k)).add_const (θ.b1 k)
    have hsig : HasDerivAt (Real.sigmoid ∘ fun y ↦ θ.w1 k * y + θ.b1 k)
        (deriv Real.sigmoid (θ.w1 k * x + θ.b1 k) * θ.w1 k) x := by
      rw [Real.deriv_sigmoid_apply]
      exact (Real.hasDerivAt_sigmoid (θ.w1 k * x + θ.b1 k)).comp x hlin
    exact (hsig.const_mul (θ.w2 k)).congr_deriv (by ring)
  simpa using hsum.add_const θ.b2

/-- Pointwise first derivative formula for `θ.eval`. -/
@[simp, grind =]
theorem deriv_eval {N : ℕ} (θ : SingleHiddenPINN N) (x : ℝ) :
    deriv θ.eval x = ∑ k : Fin N, θ.w2 k * θ.w1 k * deriv Real.sigmoid (θ.w1 k * x + θ.b1 k) :=
  (θ.hasDerivAt_eval x).deriv

/-- Exact second derivative `HasDerivAt` of `deriv θ.eval` at `x`. -/
theorem hasDerivAt_deriv_eval {N : ℕ} (θ : SingleHiddenPINN N) (x : ℝ) :
    HasDerivAt (deriv θ.eval)
      (∑ k : Fin N, θ.w2 k * θ.w1 k ^ 2 * iteratedDeriv 2 Real.sigmoid (θ.w1 k * x + θ.b1 k))
      x := by
  rw [funext θ.deriv_eval]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hlin : HasDerivAt (fun y ↦ θ.w1 k * y + θ.b1 k) (θ.w1 k) x := by
    simpa using ((hasDerivAt_id' x).const_mul (θ.w1 k)).add_const (θ.b1 k)
  have hlt : ((1 : ℕ) : WithTop ℕ∞) < (2 : WithTop ℕ∞) := by norm_num
  have hdiff : Differentiable ℝ (deriv Real.sigmoid) := by
    simpa [iteratedDeriv_one] using
      (NeuralNetwork.contDiff_sigmoid' (k := 2)).differentiable_iteratedDeriv 1 hlt
  have hd2 : HasDerivAt (deriv Real.sigmoid)
      (iteratedDeriv 2 Real.sigmoid (θ.w1 k * x + θ.b1 k)) (θ.w1 k * x + θ.b1 k) := by
    have hd := (hdiff.differentiableAt (x := θ.w1 k * x + θ.b1 k)).hasDerivAt
    rwa [show deriv (deriv Real.sigmoid) (θ.w1 k * x + θ.b1 k) =
      iteratedDeriv 2 Real.sigmoid (θ.w1 k * x + θ.b1 k) by
        rw [iteratedDeriv_succ, iteratedDeriv_one]] at hd
  exact ((hd2.comp x hlin).const_mul (θ.w2 k * θ.w1 k)).congr_deriv (by ring)

/-- Pointwise second derivative formula for `θ.eval`. -/
theorem iteratedDeriv_two_eval {N : ℕ} (θ : SingleHiddenPINN N) (x : ℝ) :
    iteratedDeriv 2 θ.eval x =
      ∑ k : Fin N, θ.w2 k * θ.w1 k ^ 2 * iteratedDeriv 2 Real.sigmoid (θ.w1 k * x + θ.b1 k) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (θ.hasDerivAt_deriv_eval x).deriv

end Calculus

section ParameterSpace

/-- Pack `(w1, b1, w2, b2)` into the Euclidean parameter space `ParamSpace N`. -/
@[expose] def toParam {N : ℕ} (θ : SingleHiddenPINN N) : ParamSpace N :=
  WithLp.toLp 2 fun
    | Sum.inl (k, 0) => θ.w1 k
    | Sum.inl (k, 1) => θ.b1 k
    | Sum.inl (k, 2) => θ.w2 k
    | Sum.inr () => θ.b2

/-- Unpack a Euclidean parameter vector `p : ParamSpace N` into a `SingleHiddenPINN N`. -/
@[expose] def ofParam {N : ℕ} (p : ParamSpace N) : SingleHiddenPINN N where
  w1 k := p (Sum.inl (k, 0))
  b1 k := p (Sum.inl (k, 1))
  w2 k := p (Sum.inl (k, 2))
  b2 := p (Sum.inr ())

@[simp, grind =]
theorem ofParam_toParam {N : ℕ} (θ : SingleHiddenPINN N) : ofParam θ.toParam = θ := by
  ext k <;> rfl

@[simp, grind =]
theorem toParam_ofParam {N : ℕ} (p : ParamSpace N) : (ofParam p).toParam = p := by
  ext idx
  rcases idx with ⟨k, i⟩ | ⟨⟩
  · fin_cases i <;> rfl
  · rfl

private lemma contDiff_param_coord {ι : Type*} [Fintype ι] {k : WithTop ℕ∞} (idx : ι) :
    ContDiff ℝ k (fun p : EuclideanSpace ℝ ι ↦ p idx) :=
  (contDiff_apply ℝ (fun _ : ι ↦ ℝ) idx).comp (PiLp.contDiff_ofLp (p := 2))

/-- For every fixed `x : ℝ`, parameter evaluation `p ↦ (ofParam p).eval x` is `ContDiff ℝ k`. -/
theorem contDiff_eval_ofParam {N : ℕ} {k : WithTop ℕ∞} (x : ℝ) :
    ContDiff ℝ k (fun p : ParamSpace N ↦ (ofParam p).eval x) := by
  change ContDiff ℝ k fun p : ParamSpace N ↦
    (∑ j : Fin N, p (Sum.inl (j, 2)) *
      Real.sigmoid (p (Sum.inl (j, 0)) * x + p (Sum.inl (j, 1)))) + p (Sum.inr ())
  refine (ContDiff.sum fun j _ ↦ (contDiff_param_coord (Sum.inl (j, 2))).mul ?_).add
    (contDiff_param_coord (Sum.inr ()))
  exact NeuralNetwork.contDiff_sigmoid'.comp
    (((contDiff_param_coord (Sum.inl (j, 0))).mul contDiff_const).add
      (contDiff_param_coord (Sum.inl (j, 1))))

/-- For every fixed `x : ℝ`, parameter derivative evaluation `p ↦ deriv (ofParam p).eval x` is
`ContDiff ℝ k`. -/
theorem contDiff_deriv_eval_ofParam {N : ℕ} {k : WithTop ℕ∞} (x : ℝ) :
    ContDiff ℝ k (fun p : ParamSpace N ↦ deriv (ofParam p).eval x) := by
  have heq : (fun p : ParamSpace N ↦ deriv (ofParam p).eval x) = fun p ↦
      ∑ j : Fin N, p (Sum.inl (j, 2)) * p (Sum.inl (j, 0)) *
        (Real.sigmoid (p (Sum.inl (j, 0)) * x + p (Sum.inl (j, 1))) *
          (1 - Real.sigmoid (p (Sum.inl (j, 0)) * x + p (Sum.inl (j, 1))))) := by
    ext p; simp [deriv_eval, ofParam]
  rw [heq]
  refine ContDiff.sum fun j _ ↦ ?_
  have hsig : ContDiff ℝ k (fun p : ParamSpace N ↦
      Real.sigmoid (p (Sum.inl (j, 0)) * x + p (Sum.inl (j, 1)))) :=
    NeuralNetwork.contDiff_sigmoid'.comp
      (((contDiff_param_coord (Sum.inl (j, 0))).mul contDiff_const).add
        (contDiff_param_coord (Sum.inl (j, 1))))
  exact ((contDiff_param_coord (Sum.inl (j, 2))).mul (contDiff_param_coord (Sum.inl (j, 0)))).mul
    (hsig.mul (contDiff_const.sub hsig))

end ParameterSpace

end SingleHiddenPINN

section OutputLayerSlice

/-- Construct a `SingleHiddenPINN N` from frozen hidden parameters `(w1, b1)` and output-layer
parameter vector `q : OutParamSpace N`. -/
@[expose]
def withOutParam {N : ℕ} (w1 b1 : Fin N → ℝ) (q : OutParamSpace N) : SingleHiddenPINN N where
  w1 := w1
  b1 := b1
  w2 k := q (Sum.inl k)
  b2 := q (Sum.inr ())

@[simp, grind =] lemma withOutParam_w1 {N : ℕ} (w1 b1 : Fin N → ℝ) (q : OutParamSpace N) :
    (withOutParam w1 b1 q).w1 = w1 := rfl

@[simp, grind =] lemma withOutParam_b1 {N : ℕ} (w1 b1 : Fin N → ℝ) (q : OutParamSpace N) :
    (withOutParam w1 b1 q).b1 = b1 := rfl

@[simp, grind =] lemma withOutParam_w2 {N : ℕ} (w1 b1 : Fin N → ℝ) (q : OutParamSpace N)
    (k : Fin N) : (withOutParam w1 b1 q).w2 k = q (Sum.inl k) := rfl

@[simp, grind =] lemma withOutParam_b2 {N : ℕ} (w1 b1 : Fin N → ℝ) (q : OutParamSpace N) :
    (withOutParam w1 b1 q).b2 = q (Sum.inr ()) := rfl

/-- Continuous linear functional `q ↦ (withOutParam w1 b1 q).eval x` on `OutParamSpace N`. -/
@[expose]
noncomputable def evalOutCLM {N : ℕ} (w1 b1 : Fin N → ℝ) (x : ℝ) : OutParamSpace N →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 (Sum.elim (fun k ↦ Real.sigmoid (w1 k * x + b1 k)) (fun _ ↦ 1)))

@[simp, grind =]
theorem evalOutCLM_apply {N : ℕ} (w1 b1 : Fin N → ℝ) (x : ℝ) (q : OutParamSpace N) :
    evalOutCLM w1 b1 x q = (withOutParam w1 b1 q).eval x := by
  simp [evalOutCLM, SingleHiddenPINN.eval_def, withOutParam,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Continuous linear functional `q ↦ deriv (withOutParam w1 b1 q).eval x` on `OutParamSpace N`. -/
@[expose]
noncomputable def derivOutCLM {N : ℕ} (w1 b1 : Fin N → ℝ) (x : ℝ) : OutParamSpace N →L[ℝ] ℝ :=
  innerSL ℝ
    (WithLp.toLp 2 (Sum.elim (fun k ↦ w1 k * deriv Real.sigmoid (w1 k * x + b1 k)) (fun _ ↦ 0)))

@[simp, grind =]
theorem derivOutCLM_apply {N : ℕ} (w1 b1 : Fin N → ℝ) (x : ℝ) (q : OutParamSpace N) :
    derivOutCLM w1 b1 x q = deriv (withOutParam w1 b1 q).eval x := by
  simp only [derivOutCLM, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
    Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero, SingleHiddenPINN.deriv_eval,
    withOutParam_w2, withOutParam_w1, withOutParam_b1]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- For fixed `(w1, b1, x)`, `q ↦ (withOutParam w1 b1 q).eval x` is an affine map `L q + c` on
`OutParamSpace N` (specifically linear with `L = evalOutCLM w1 b1 x` and `c = 0`). -/
theorem exists_affine_eval_withOutParam {N : ℕ} (w1 b1 : Fin N → ℝ) (x : ℝ) :
    ∃ (L : OutParamSpace N →L[ℝ] ℝ) (c : ℝ),
      ∀ q : OutParamSpace N, (withOutParam w1 b1 q).eval x = L q + c :=
  ⟨evalOutCLM w1 b1 x, 0, fun q ↦ by simp⟩

/-- For fixed `(w1, b1, x)`, `q ↦ deriv (withOutParam w1 b1 q).eval x` is an affine map `L q + c`
on `OutParamSpace N` (specifically linear with `L = derivOutCLM w1 b1 x` and `c = 0`). -/
theorem exists_affine_deriv_withOutParam {N : ℕ} (w1 b1 : Fin N → ℝ) (x : ℝ) :
    ∃ (L : OutParamSpace N →L[ℝ] ℝ) (c : ℝ),
      ∀ q : OutParamSpace N, deriv (withOutParam w1 b1 q).eval x = L q + c :=
  ⟨derivOutCLM w1 b1 x, 0, fun q ↦ by simp⟩

end OutputLayerSlice

/-! ### 2. Multi-Component ODE System PINN and Composite Collocation Losses -/

section SystemPINN

/-- Multi-component ODE system PINN assigning a separate `SingleHiddenPINN N` to each of the `n`
state components `l : Fin n`. -/
abbrev SystemPINN (n N : ℕ) := Fin n → SingleHiddenPINN N

/-- Vector evaluation `x ↦ ((Θ 0).eval x, ..., (Θ (n - 1)).eval x)` in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def evalSystem {n N : ℕ} (Θ : SystemPINN n N) (x : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun l ↦ (Θ l).eval x

lemma evalSystem_def {n N : ℕ} (Θ : SystemPINN n N) (x : ℝ) :
    evalSystem Θ x = WithLp.toLp 2 fun l ↦ (Θ l).eval x := rfl

@[simp, grind =]
lemma evalSystem_apply {n N : ℕ} (Θ : SystemPINN n N) (x : ℝ) (l : Fin n) :
    evalSystem Θ x l = (Θ l).eval x := rfl

/-- Coordinatewise `HasDerivAt` of `evalSystem Θ` at `x`. -/
theorem hasDerivAt_evalSystem {n N : ℕ} (Θ : SystemPINN n N) (x : ℝ) :
    HasDerivAt (evalSystem Θ) (WithLp.toLp 2 fun l ↦ deriv (Θ l).eval x) x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pi.mpr fun l ↦ (Θ l).hasDerivAt_eval x |>.congr_deriv ( (Θ l).deriv_eval x).symm)

@[simp, grind =]
theorem deriv_evalSystem_apply {n N : ℕ} (Θ : SystemPINN n N) (x : ℝ) (l : Fin n) :
    deriv (evalSystem Θ) x l = deriv (Θ l).eval x := by
  rw [(hasDerivAt_evalSystem Θ x).deriv]

/-- `evalSystem Θ` is smooth (`ContDiff ℝ k`) for every regularity order `k`. -/
theorem contDiff_evalSystem {n N : ℕ} (Θ : SystemPINN n N) {k : WithTop ℕ∞} :
    ContDiff ℝ k (evalSystem Θ) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun l ↦ (Θ l).contDiff_eval)

/-- Joint Euclidean parameter space `ℝ^{n(3N + 1)}` for an `n`-component `SystemPINN n N`. -/
abbrev SystemParamSpace (n N : ℕ) := EuclideanSpace ℝ (Fin n × ((Fin N × Fin 3) ⊕ Unit))

/-- Pack a `SystemPINN n N` into `SystemParamSpace n N`. -/
@[expose] def toSystemParam {n N : ℕ} (Θ : SystemPINN n N) : SystemParamSpace n N :=
  WithLp.toLp 2 fun p ↦ (Θ p.1).toParam p.2

/-- Unpack `P : SystemParamSpace n N` into a `SystemPINN n N`. -/
@[expose] def ofSystemParam {n N : ℕ} (P : SystemParamSpace n N) : SystemPINN n N :=
  fun l ↦ SingleHiddenPINN.ofParam (WithLp.toLp 2 fun idx ↦ P (l, idx))

@[simp, grind =]
theorem ofSystemParam_toSystemParam {n N : ℕ} (Θ : SystemPINN n N) :
    ofSystemParam (toSystemParam Θ) = Θ := by
  ext l k <;> rfl

@[simp, grind =]
theorem toSystemParam_ofSystemParam {n N : ℕ} (P : SystemParamSpace n N) :
    toSystemParam (ofSystemParam P) = P := by
  ext ⟨l, idx⟩
  rcases idx with ⟨k, i⟩ | ⟨⟩
  · fin_cases i <;> rfl
  · rfl

/-! #### Composite and Componentwise Collocation Losses -/

/-- Squared Euclidean initial-condition loss `‖evalSystem Θ x₀ - g‖ ^ 2`. -/
@[expose] noncomputable def systemICLoss {n N : ℕ} (x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (Θ : SystemPINN n N) : ℝ :=
  ‖evalSystem Θ x₀ - g‖ ^ 2

lemma systemICLoss_def {n N : ℕ} (x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (Θ : SystemPINN n N) : systemICLoss x₀ g Θ = ‖evalSystem Θ x₀ - g‖ ^ 2 := rfl

/-- Mean-squared ODE residual collocation loss on finite sample points `pts : ι → ℝ`. -/
@[expose] noncomputable def systemResidualLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ)
    (Θ : SystemPINN n N) : ℝ :=
  NeuralNetwork.physicsLoss (odeResidual N_op) 0 pts (evalSystem Θ)

lemma systemResidualLoss_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ)
    (Θ : SystemPINN n N) :
    systemResidualLoss N_op pts Θ =
      NeuralNetwork.physicsLoss (odeResidual N_op) 0 pts (evalSystem Θ) := rfl

/-- Weighted composite PINN loss `lam_ic * systemICLoss + lam_r * systemResidualLoss`. -/
@[expose] noncomputable def systemCompositeLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (lam_ic lam_r x₀ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) : ℝ :=
  lam_ic * systemICLoss x₀ g Θ + lam_r * systemResidualLoss N_op pts Θ

lemma systemCompositeLoss_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (lam_ic lam_r x₀ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) :
    systemCompositeLoss lam_ic lam_r x₀ N_op g pts Θ =
      lam_ic * systemICLoss x₀ g Θ + lam_r * systemResidualLoss N_op pts Θ := rfl

/-- Exact bridge identifying `systemCompositeLoss` with `NeuralNetwork.pinnLoss` on `evalSystem Θ`
with singleton initial-point trace `Unit → ℝ` at `x₀`. -/
theorem systemCompositeLoss_eq_pinnLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (lam_ic lam_r x₀ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) :
    systemCompositeLoss lam_ic lam_r x₀ N_op g pts Θ =
      NeuralNetwork.pinnLoss lam_r lam_ic (odeResidual N_op) 0 id (fun _ ↦ g)
        pts (fun _ : Unit ↦ x₀) (evalSystem Θ) := by
  rw [systemCompositeLoss_def, systemICLoss_def, systemResidualLoss_def,
    NeuralNetwork.pinnLoss_def, ← dirichletBoundaryLoss_singleton_eq x₀ g (evalSystem Θ),
    NeuralNetwork.dirichletBoundaryLoss_def, add_comm]

/-- `systemICLoss` is nonnegative. -/
theorem systemICLoss_nonneg {n N : ℕ} (x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (Θ : SystemPINN n N) : 0 ≤ systemICLoss x₀ g Θ :=
  sq_nonneg _

/-- `systemResidualLoss` is nonnegative. -/
theorem systemResidualLoss_nonneg {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ)
    (Θ : SystemPINN n N) : 0 ≤ systemResidualLoss N_op pts Θ :=
  NeuralNetwork.physicsLoss_nonneg _ _ _ _

/-- `systemCompositeLoss` is nonnegative whenever `0 ≤ lam_ic` and `0 ≤ lam_r`. -/
theorem systemCompositeLoss_nonneg {n N : ℕ} {ι : Type*} [Fintype ι] {lam_ic lam_r : ℝ}
    (h_ic : 0 ≤ lam_ic) (h_r : 0 ≤ lam_r) (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) :
    0 ≤ systemCompositeLoss lam_ic lam_r x₀ N_op g pts Θ := by
  rw [systemCompositeLoss_eq_pinnLoss]
  exact NeuralNetwork.pinnLoss_nonneg h_r h_ic _ _ _ _ _ _ _

/-- Guarded zero-loss characterization: for `0 < lam_ic`, `0 < lam_r`, and `[Nonempty ι]`,
`systemCompositeLoss` vanishes iff `evalSystem Θ` matches `g` at `x₀` and has zero `odeResidual`
at all collocation nodes `pts i`. -/
theorem systemCompositeLoss_eq_zero_iff {n N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam_ic lam_r : ℝ} (h_ic : 0 < lam_ic) (h_r : 0 < lam_r) (x₀ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ : SystemPINN n N) :
    systemCompositeLoss lam_ic lam_r x₀ N_op g pts Θ = 0 ↔
      evalSystem Θ x₀ = g ∧ ∀ i : ι, odeResidual N_op (evalSystem Θ) (pts i) = 0 := by
  rw [systemCompositeLoss_eq_pinnLoss, NeuralNetwork.pinnLoss_eq_zero_iff h_r h_ic]
  simp [and_comm]

/-- Global minimizer predicate `θ* ∈ argmin_θ L(θ)` for `systemCompositeLoss`. -/
@[expose] def IsCompositeLossMinimizer {n N : ℕ} {ι : Type*} [Fintype ι]
    (lam_ic lam_r x₀ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ_star : SystemPINN n N) : Prop :=
  IsMinOn (systemCompositeLoss lam_ic lam_r x₀ N_op g pts) Set.univ Θ_star

@[simp, grind =]
lemma isCompositeLossMinimizer_iff {n N : ℕ} {ι : Type*} [Fintype ι]
    (lam_ic lam_r x₀ : ℝ) (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (Θ_star : SystemPINN n N) :
    IsCompositeLossMinimizer lam_ic lam_r x₀ N_op g pts Θ_star ↔
      IsMinOn (systemCompositeLoss lam_ic lam_r x₀ N_op g pts) Set.univ Θ_star := Iff.rfl

/-- Any `Θ_star` achieving zero `systemCompositeLoss` for nonnegative weights `0 ≤ lam_ic`,
`0 ≤ lam_r` is a global minimizer (`IsCompositeLossMinimizer`). -/
theorem isCompositeLossMinimizer_of_eq_zero {n N : ℕ} {ι : Type*} [Fintype ι]
    {lam_ic lam_r x₀ : ℝ} (h_ic : 0 ≤ lam_ic) (h_r : 0 ≤ lam_r)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n)} {pts : ι → ℝ} {Θ_star : SystemPINN n N}
    (hz : systemCompositeLoss lam_ic lam_r x₀ N_op g pts Θ_star = 0) :
    IsCompositeLossMinimizer lam_ic lam_r x₀ N_op g pts Θ_star := fun Θ _ ↦ by
  dsimp; rw [hz]; exact systemCompositeLoss_nonneg h_ic h_r x₀ N_op g pts Θ

/-- `l`-th scalar component `odeResidual N_op u x l` of the ODE residual vector. -/
@[expose] noncomputable def compResidual {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (l : Fin n) (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) : ℝ :=
  odeResidual N_op u x l

lemma compResidual_def {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (l : Fin n) (u : ℝ → EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    compResidual N_op l u x = odeResidual N_op u x l := rfl

@[simp, grind =]
theorem compResidual_evalSystem {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (l : Fin n) (Θ : SystemPINN n N) (x : ℝ) :
    compResidual N_op l (evalSystem Θ) x = deriv (Θ l).eval x + N_op (evalSystem Θ x) x l := by
  simp [compResidual_def]

/-- Pointwise squared residual `(compResidual N_op l (evalSystem Θ) x) ^ 2` of component `l`. -/
@[expose] noncomputable def compPointLoss {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (l : Fin n) (Θ : SystemPINN n N) (x : ℝ) : ℝ :=
  (compResidual N_op l (evalSystem Θ) x) ^ 2

lemma compPointLoss_def {n N : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (l : Fin n) (Θ : SystemPINN n N) (x : ℝ) :
    compPointLoss N_op l Θ x = (compResidual N_op l (evalSystem Θ) x) ^ 2 := rfl

/-- Squared initial-condition discrepancy `((Θ l).eval x₀ - g l) ^ 2` of component `l`. -/
@[expose] noncomputable def compICLoss {n N : ℕ} (x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n)) (l : Fin n)
    (Θ : SystemPINN n N) : ℝ :=
  ((Θ l).eval x₀ - g l) ^ 2

lemma compICLoss_def {n N : ℕ} (x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n)) (l : Fin n)
    (Θ : SystemPINN n N) : compICLoss x₀ g l Θ = ((Θ l).eval x₀ - g l) ^ 2 := rfl

/-- Mean-squared residual loss of component `l` across collocation nodes `pts : ι → ℝ`. -/
@[expose] noncomputable def compResidualLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (l : Fin n)
    (Θ : SystemPINN n N) : ℝ :=
  (∑ i : ι, compPointLoss N_op l Θ (pts i)) / (Fintype.card ι : ℝ)

lemma compResidualLoss_def {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ) (l : Fin n)
    (Θ : SystemPINN n N) :
    compResidualLoss N_op pts l Θ =
      (∑ i : ι, compPointLoss N_op l Θ (pts i)) / (Fintype.card ι : ℝ) := rfl

/-- Componentwise decomposition of `systemICLoss`: `‖evalSystem Θ x₀ - g‖² = ∑ l, compICLoss`. -/
theorem systemICLoss_eq_sum_compICLoss {n N : ℕ} (x₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (Θ : SystemPINN n N) :
    systemICLoss x₀ g Θ = ∑ l : Fin n, compICLoss x₀ g l Θ := by
  rw [systemICLoss_def, EuclideanSpace.real_norm_sq_eq]; rfl

/-- Componentwise decomposition of `systemResidualLoss`:
`systemResidualLoss N_op pts Θ = ∑ l : Fin n, compResidualLoss N_op pts l Θ`. -/
theorem systemResidualLoss_eq_sum_compResidualLoss {n N : ℕ} {ι : Type*} [Fintype ι]
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)) (pts : ι → ℝ)
    (Θ : SystemPINN n N) :
    systemResidualLoss N_op pts Θ = ∑ l : Fin n, compResidualLoss N_op pts l Θ := by
  rw [systemResidualLoss_def, NeuralNetwork.physicsLoss_euclideanSpace_eq, Finset.sum_comm,
    Finset.sum_div]
  simp [compResidualLoss_def, compPointLoss_def, compResidual_def]

end SystemPINN

/-! ### 3. Uniform Grids, Optimal `Δζ`, and Initialization Algorithms 1 & 2 -/

section Initialization

/-- Uniform mesh step `(X - x₀) / N` partitioning `[x₀, X]` into `N` equal cells. -/
@[expose] noncomputable def gridStep (x₀ X : ℝ) (N : ℕ) : ℝ :=
  (X - x₀) / (N : ℝ)

lemma gridStep_def (x₀ X : ℝ) (N : ℕ) : gridStep x₀ X N = (X - x₀) / (N : ℝ) := rfl

@[simp, grind =]
lemma gridStep_zero_left (X : ℝ) (N : ℕ) : gridStep 0 X N = X / (N : ℝ) := by
  simp [gridStep_def]

/-- `k`-th uniform grid node `x₀ + k * Δx`. -/
@[expose] def gridPoint (x₀ Δx : ℝ) (k : ℕ) : ℝ :=
  x₀ + (k : ℝ) * Δx

lemma gridPoint_def (x₀ Δx : ℝ) (k : ℕ) : gridPoint x₀ Δx k = x₀ + (k : ℝ) * Δx := rfl

@[simp, grind =]
lemma gridPoint_zero (x₀ Δx : ℝ) : gridPoint x₀ Δx 0 = x₀ := by
  simp [gridPoint_def]

@[simp, grind =]
lemma gridPoint_succ (x₀ Δx : ℝ) (k : ℕ) :
    gridPoint x₀ Δx (k + 1) = gridPoint x₀ Δx k + Δx := by
  simp [gridPoint_def]; ring

/-- Analytically optimal dimensionless half-step `Δζ = log(2 + √3) / 2` where
`σ'''(±2 Δζ) = 0`. -/
@[expose] noncomputable def optimalDeltaZeta : ℝ :=
  Real.log (2 + Real.sqrt 3) / 2

lemma optimalDeltaZeta_def : optimalDeltaZeta = Real.log (2 + Real.sqrt 3) / 2 := rfl

/-- Strict positivity `0 < optimalDeltaZeta`. -/
theorem optimalDeltaZeta_pos : 0 < optimalDeltaZeta := by
  rw [optimalDeltaZeta_def]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact half_pos (Real.log_pos (by linarith))

/-- At `Δζ = optimalDeltaZeta`, `iteratedDeriv 3 Real.sigmoid (2 * optimalDeltaZeta) = 0`. -/
@[simp, grind =]
theorem iteratedDeriv_three_sigmoid_two_mul_optimalDeltaZeta :
    iteratedDeriv 3 Real.sigmoid (2 * optimalDeltaZeta) = 0 := by
  rw [optimalDeltaZeta_def, mul_div_cancel₀ _ two_ne_zero]
  exact Real.iteratedDeriv_three_sigmoid_eq_zero_iff.mpr (Or.inl rfl)

/-- `optimalDeltaZeta` is the unique positive value `Δζ > 0` solving
`iteratedDeriv 3 Real.sigmoid (2 * Δζ) = 0`. -/
theorem iteratedDeriv_three_sigmoid_two_mul_eq_zero_iff {Δζ : ℝ} (hΔζ : 0 < Δζ) :
    iteratedDeriv 3 Real.sigmoid (2 * Δζ) = 0 ↔ Δζ = optimalDeltaZeta := by
  rw [Real.iteratedDeriv_three_sigmoid_pos_root_iff (by positivity), optimalDeltaZeta_def]
  constructor <;> intro h <;> linarith

/-- **Algorithm 1 Initialization**: unit hidden weights `w1 k = 1`, cell-endpoint hidden biases
`b1 k = -gridPoint x₀ (gridStep x₀ X N) (k + 1)`, prescribed output weights `w2`, and initial-value
output bias `b2 = u0`. -/
@[expose] noncomputable def alg1Init (x₀ X : ℝ) (N : ℕ) (w2 : Fin N → ℝ) (u0 : ℝ) :
    SingleHiddenPINN N where
  w1 _ := 1
  b1 k := -gridPoint x₀ (gridStep x₀ X N) (k.val + 1)
  w2 := w2
  b2 := u0

@[simp, grind =] lemma alg1Init_w1 (x₀ X : ℝ) (N : ℕ) (w2 : Fin N → ℝ) (u0 : ℝ) (k : Fin N) :
    (alg1Init x₀ X N w2 u0).w1 k = 1 := rfl

@[simp, grind =] lemma alg1Init_b1 (x₀ X : ℝ) (N : ℕ) (w2 : Fin N → ℝ) (u0 : ℝ) (k : Fin N) :
    (alg1Init x₀ X N w2 u0).b1 k = -gridPoint x₀ (gridStep x₀ X N) (k.val + 1) := rfl

@[simp, grind =] lemma alg1Init_w2 (x₀ X : ℝ) (N : ℕ) (w2 : Fin N → ℝ) (u0 : ℝ) :
    (alg1Init x₀ X N w2 u0).w2 = w2 := rfl

@[simp, grind =] lemma alg1Init_b2 (x₀ X : ℝ) (N : ℕ) (w2 : Fin N → ℝ) (u0 : ℝ) :
    (alg1Init x₀ X N w2 u0).b2 = u0 := rfl

/-- On `[0, X]`, the `k`-th hidden bias of `alg1Init` equals `-(k + 1) * (X / N)`. -/
@[grind =]
theorem alg1Init_b1_zero_left (X : ℝ) (N : ℕ) (w2 : Fin N → ℝ) (u0 : ℝ) (k : Fin N) :
    (alg1Init 0 X N w2 u0).b1 k = -(((k.val : ℝ) + 1) * (X / (N : ℝ))) := by
  simp [alg1Init, gridPoint_def]; ring

/-- **Algorithm 2 Strictly Deterministic Component Initialization**: scaled hidden weights
`2 * Δζ / Δx`, cell-aligned hidden biases `-(2 * Δζ / Δx) * x_{k+1}`, Euler-slope output weights
`-2 * Δx * N_op g x_{k+1} l / Δζ`, and initial-value output bias `g l`. -/
@[expose] noncomputable def alg2InitComponent {n : ℕ} (x₀ X Δζ : ℝ) (N : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) : SingleHiddenPINN N :=
  let Δx := gridStep x₀ X N
  { w1 := fun _ ↦ 2 * Δζ / Δx
    b1 := fun k ↦ -(2 * Δζ / Δx) * gridPoint x₀ Δx (k.val + 1)
    w2 := fun k ↦ -2 * Δx * N_op g (gridPoint x₀ Δx (k.val + 1)) l / Δζ
    b2 := g l }

@[simp, grind =]
lemma alg2InitComponent_w1 {n : ℕ} (x₀ X Δζ : ℝ) (N : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) (k : Fin N) :
    (alg2InitComponent x₀ X Δζ N N_op g l).w1 k = 2 * Δζ / gridStep x₀ X N := rfl

@[simp, grind =]
lemma alg2InitComponent_b1 {n : ℕ} (x₀ X Δζ : ℝ) (N : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) (k : Fin N) :
    (alg2InitComponent x₀ X Δζ N N_op g l).b1 k =
      -(2 * Δζ / gridStep x₀ X N) * gridPoint x₀ (gridStep x₀ X N) (k.val + 1) := rfl

@[simp, grind =]
lemma alg2InitComponent_w2 {n : ℕ} (x₀ X Δζ : ℝ) (N : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) (k : Fin N) :
    (alg2InitComponent x₀ X Δζ N N_op g l).w2 k =
      -2 * gridStep x₀ X N * N_op g (gridPoint x₀ (gridStep x₀ X N) (k.val + 1)) l / Δζ := rfl

@[simp, grind =]
lemma alg2InitComponent_b2 {n : ℕ} (x₀ X Δζ : ℝ) (N : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    (alg2InitComponent x₀ X Δζ N N_op g l).b2 = g l := rfl

/-- Hidden pre-activation of the `k`-th neuron in `alg2InitComponent` equals
`(2 * Δζ / Δx) * (x - x_{k+1})` on any interval `[x₀, X]`. -/
theorem alg2InitComponent_preact {n : ℕ} (x₀ X Δζ : ℝ) (N : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) (k : Fin N) (x : ℝ) :
    (alg2InitComponent x₀ X Δζ N N_op g l).w1 k * x +
        (alg2InitComponent x₀ X Δζ N N_op g l).b1 k =
      (2 * Δζ / gridStep x₀ X N) * (x - gridPoint x₀ (gridStep x₀ X N) (k.val + 1)) := by
  simp only [alg2InitComponent_w1, alg2InitComponent_b1]; ring

/-- On `[0, X]` with nonzero step `gridStep 0 X N ≠ 0`, `alg2InitComponent`'s hidden bias reduces
to `-2 * (k + 1) * Δζ`. -/
@[grind =]
theorem alg2InitComponent_b1_zero_left {n : ℕ} {X : ℝ} {N : ℕ}
    (hstep : gridStep 0 X N ≠ 0) (Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) (k : Fin N) :
    (alg2InitComponent 0 X Δζ N N_op g l).b1 k = -2 * ((k.val : ℝ) + 1) * Δζ := by
  rw [alg2InitComponent_b1, gridPoint_def, zero_add]
  field_simp [hstep]; push_cast; ring

/-- **Algorithm 2 System Initialization**: initializes every component `l : Fin n` via
`alg2InitComponent`. -/
@[expose] noncomputable def alg2InitSystem {n : ℕ} (x₀ X Δζ : ℝ) (N : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) : SystemPINN n N :=
  fun l ↦ alg2InitComponent x₀ X Δζ N N_op g l

@[simp, grind =]
lemma alg2InitSystem_apply {n : ℕ} (x₀ X Δζ : ℝ) (N : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    alg2InitSystem x₀ X Δζ N N_op g l = alg2InitComponent x₀ X Δζ N N_op g l := rfl

end Initialization

/-! ### 4. Separable Structures for Parametric Generalization and 2D PDEs -/

section SeparableStructures

/-- Multi-output parameter-window network `Q : ℝ → ℝ^r` activated by the localized
difference-of-sigmoids bump `Real.sigmoidWindow Δζ` (Suggestion 9, Algorithm 4). -/
@[ext]
structure WindowNet (N_q r : ℕ) where
  /-- Input-to-hidden weights `W^(1)_k`. -/
  w1 : Fin N_q → ℝ
  /-- Hidden biases `b^(1)_k`. -/
  b1 : Fin N_q → ℝ
  /-- Hidden-to-output weight matrix `W^(2) ∈ ℝ^{r × N_q}`. -/
  W2 : Matrix (Fin r) (Fin N_q) ℝ
  /-- Output bias vector `b^(2) ∈ ℝ^r`. -/
  b2 : Fin r → ℝ
  /-- Half-width parameter `Δζ` of `Real.sigmoidWindow Δζ`. -/
  Δζ : ℝ

/-- Evaluate the `j`-th output component of `Q : WindowNet N_q r` at parameter `q : ℝ`. -/
@[expose]
noncomputable def WindowNet.eval {N_q r : ℕ} (Q : WindowNet N_q r) (q : ℝ) (j : Fin r) : ℝ :=
  (∑ k : Fin N_q, Q.W2 j k * Real.sigmoidWindow Q.Δζ (Q.w1 k * q + Q.b1 k)) + Q.b2 j

lemma WindowNet.eval_def {N_q r : ℕ} (Q : WindowNet N_q r) (q : ℝ) (j : Fin r) :
    Q.eval q j =
      (∑ k : Fin N_q, Q.W2 j k * Real.sigmoidWindow Q.Δζ (Q.w1 k * q + Q.b1 k)) + Q.b2 j := rfl

@[simp, grind =]
lemma WindowNet.eval_mk {N_q r : ℕ} (w1 b1 : Fin N_q → ℝ) (W2 : Matrix (Fin r) (Fin N_q) ℝ)
    (b2 : Fin r → ℝ) (Δζ q : ℝ) (j : Fin r) :
    (WindowNet.mk w1 b1 W2 b2 Δζ).eval q j =
      (∑ k : Fin N_q, W2 j k * Real.sigmoidWindow Δζ (w1 k * q + b1 k)) + b2 j := rfl

/-- Every output channel `q ↦ Q.eval q j` of a `WindowNet` is `ContDiff ℝ k`. -/
theorem WindowNet.contDiff_eval {N_q r : ℕ} (Q : WindowNet N_q r) (j : Fin r)
    {k : WithTop ℕ∞} : ContDiff ℝ k (fun q ↦ Q.eval q j) := by
  have hwin : ContDiff ℝ k (Real.sigmoidWindow Q.Δζ) := by
    rw [funext (Real.sigmoidWindow_def Q.Δζ)]
    exact NeuralNetwork.contDiff_sigmoid'.sub
      (NeuralNetwork.contDiff_sigmoid'.comp (contDiff_id.sub contDiff_const))
  refine (ContDiff.sum fun m _ ↦ contDiff_const.mul ?_).add contDiff_const
  exact hwin.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- Separable parametric PINN `u_θ(x, q) = ∑ j : Fin r, (U j).eval x * Q.eval q j` combining `r`
coordinate basis networks `U j` with a bump-window parameter network `Q`. -/
@[ext]
structure ParametricSPINN (r N_x N_q : ℕ) where
  /-- Coordinate basis networks `U_j(x)` (`j : Fin r`). -/
  U : Fin r → SingleHiddenPINN N_x
  /-- Parameter-interpolation network `Q(q)` with `r` outputs. -/
  Q : WindowNet N_q r

/-- Pointwise evaluation `∑ j : Fin r, (P.U j).eval x * P.Q.eval q j` of a `ParametricSPINN`. -/
@[expose] noncomputable def ParametricSPINN.eval {r N_x N_q : ℕ} (P : ParametricSPINN r N_x N_q)
    (x q : ℝ) : ℝ :=
  ∑ j : Fin r, (P.U j).eval x * P.Q.eval q j

lemma ParametricSPINN.eval_def {r N_x N_q : ℕ} (P : ParametricSPINN r N_x N_q) (x q : ℝ) :
    P.eval x q = ∑ j : Fin r, (P.U j).eval x * P.Q.eval q j := rfl

@[simp, grind =]
lemma ParametricSPINN.eval_mk {r N_x N_q : ℕ} (U : Fin r → SingleHiddenPINN N_x)
    (Q : WindowNet N_q r) (x q : ℝ) :
    (ParametricSPINN.mk U Q).eval x q = ∑ j : Fin r, (U j).eval x * Q.eval q j := rfl

/-- Factorized `x`-derivative of `P.eval x q` at fixed parameter `q`. -/
theorem ParametricSPINN.hasDerivAt_eval_fst {r N_x N_q : ℕ} (P : ParametricSPINN r N_x N_q)
    (x q : ℝ) :
    HasDerivAt (fun ξ ↦ P.eval ξ q)
      (∑ j : Fin r, deriv (P.U j).eval x * P.Q.eval q j) x := by
  rw [funext fun ξ ↦ P.eval_def ξ q]
  exact HasDerivAt.fun_sum fun j _ ↦
    (((P.U j).hasDerivAt_eval x).congr_deriv ((P.U j).deriv_eval x).symm).mul_const (P.Q.eval q j)

/-- Rank-`r` two-dimensional separable sigmoid PINN `u_θ(t, x) = ∑ j : Fin r, (v j).eval t *
(w j).eval x` for time-dependent 1D PDEs (Suggestion 11). -/
@[ext]
structure SeparablePINN2D (r N_t N_x : ℕ) where
  /-- Temporal univariate basis networks `v_j(t)` (`j : Fin r`). -/
  v : Fin r → SingleHiddenPINN N_t
  /-- Spatial univariate basis networks `w_j(x)` (`j : Fin r`). -/
  w : Fin r → SingleHiddenPINN N_x

namespace SeparablePINN2D

/-- Pointwise evaluation `∑ j : Fin r, (S.v j).eval t * (S.w j).eval x` of `S : SeparablePINN2D`. -/
@[expose] noncomputable def eval {r N_t N_x : ℕ} (S : SeparablePINN2D r N_t N_x) (t x : ℝ) : ℝ :=
  ∑ j : Fin r, (S.v j).eval t * (S.w j).eval x

lemma eval_def {r N_t N_x : ℕ} (S : SeparablePINN2D r N_t N_x) (t x : ℝ) :
    S.eval t x = ∑ j : Fin r, (S.v j).eval t * (S.w j).eval x := rfl

@[simp, grind =]
lemma eval_mk {r N_t N_x : ℕ} (v : Fin r → SingleHiddenPINN N_t)
    (w : Fin r → SingleHiddenPINN N_x) (t x : ℝ) :
    (SeparablePINN2D.mk v w).eval t x = ∑ j : Fin r, (v j).eval t * (w j).eval x := rfl

/-- Bundle a family of `r` scalar `SingleHiddenPINN M` basis networks into a single depth-`2`
`NeuralNetwork.ANN` of input dimension `1`, hidden width `r * M`, and output dimension `r`. -/
@[expose] def stackBasisANN {r M : ℕ} (basis : Fin r → SingleHiddenPINN M) :
    NeuralNetwork.ANN :=
  let e := finProdFinEquiv (m := r) (n := M)
  let W₁ : Matrix (Fin (r * M)) (Fin 1) ℝ :=
    Matrix.of fun p _ ↦ (basis (e.symm p).1).w1 (e.symm p).2
  let b₁ : Fin (r * M) → ℝ := fun p ↦ (basis (e.symm p).1).b1 (e.symm p).2
  let W₂ : Matrix (Fin r) (Fin (r * M)) ℝ :=
    Matrix.of fun j p ↦ if (e.symm p).1 = j then (basis j).w2 (e.symm p).2 else 0
  let b₂ : Fin r → ℝ := fun j ↦ (basis j).b2
  ⟨1, r, NeuralNetwork.ANNChain.cons ⟨W₁, b₁⟩ (NeuralNetwork.ANNChain.single ⟨W₂, b₂⟩)⟩

private lemma realize_stackBasisANN {r M : ℕ} (basis : Fin r → SingleHiddenPINN M)
    (t : ℝ) (j : Fin r) :
    (stackBasisANN basis).realizeAt Real.sigmoid rfl rfl (fun _ ↦ t) j = (basis j).eval t := by
  simp only [stackBasisANN, NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    NeuralNetwork.multidimAct_apply, Fin.sum_univ_one, SingleHiddenPINN.eval_def]
  congr 1
  rw [← Equiv.sum_comp (finProdFinEquiv (m := r) (n := M))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hj']
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Canonical bridge embedding `S : SeparablePINN2D r N_t N_x` as a depth-`2`
`NeuralNetwork.SeparableANN 2 r`. -/
@[expose] def toSeparableANN {r N_t N_x : ℕ} (S : SeparablePINN2D r N_t N_x) :
    NeuralNetwork.SeparableANN 2 r where
  body := Fin.cases (stackBasisANN S.v) (fun _ ↦ stackBasisANN S.w)
  body_inDim := Fin.cases rfl (fun _ ↦ rfl)
  body_outDim := Fin.cases rfl (fun _ ↦ rfl)

/-- Evaluation of `S.toSeparableANN` under `Real.sigmoid` agrees identically with `S.eval`. -/
@[grind =]
theorem eval2D_toSeparableANN {r N_t N_x : ℕ} (S : SeparablePINN2D r N_t N_x) (t x : ℝ) :
    S.toSeparableANN.eval2D Real.sigmoid t x = S.eval t x := by
  rw [NeuralNetwork.SeparableANN.eval2D_eq_sum_mul, eval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : S.toSeparableANN.coordEval Real.sigmoid 0 j t = (S.v j).eval t :=
    realize_stackBasisANN S.v t j
  have hw : S.toSeparableANN.coordEval Real.sigmoid 1 j x = (S.w j).eval x :=
    realize_stackBasisANN S.w x j
  rw [hv, hw]

/-- First-order temporal partial derivative `∂_t (S.eval t x)`. -/
theorem hasDerivAt_eval_fst {r N_t N_x : ℕ} (S : SeparablePINN2D r N_t N_x) (t x : ℝ) :
    HasDerivAt (fun τ ↦ S.eval τ x)
      (∑ j : Fin r, deriv (S.v j).eval t * (S.w j).eval x) t := by
  rw [funext fun τ ↦ S.eval_def τ x]
  exact HasDerivAt.fun_sum fun j _ ↦
    (((S.v j).hasDerivAt_eval t).congr_deriv ((S.v j).deriv_eval t).symm).mul_const
      ((S.w j).eval x)

/-- First-order spatial partial derivative `∂_x (S.eval t x)`. -/
theorem hasDerivAt_eval_snd {r N_t N_x : ℕ} (S : SeparablePINN2D r N_t N_x) (t x : ℝ) :
    HasDerivAt (fun ξ ↦ S.eval t ξ)
      (∑ j : Fin r, (S.v j).eval t * deriv (S.w j).eval x) x := by
  rw [funext fun ξ ↦ S.eval_def t ξ]
  exact HasDerivAt.fun_sum fun j _ ↦
    (((S.w j).hasDerivAt_eval x).congr_deriv ((S.w j).deriv_eval x).symm).const_mul
      ((S.v j).eval t)

/-- Second-order spatial partial derivative `∂²_x (S.eval t x)`. -/
theorem iteratedDeriv_two_eval_snd {r N_t N_x : ℕ} (S : SeparablePINN2D r N_t N_x) (t x : ℝ) :
    iteratedDeriv 2 (fun ξ ↦ S.eval t ξ) x =
      ∑ j : Fin r, (S.v j).eval t * iteratedDeriv 2 (S.w j).eval x := by
  have hfirst : deriv (fun ξ ↦ S.eval t ξ) =
      fun ξ ↦ ∑ j : Fin r, (S.v j).eval t * deriv (S.w j).eval ξ :=
    funext fun ξ ↦ (S.hasDerivAt_eval_snd t ξ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst]
  refine (HasDerivAt.fun_sum fun j _ ↦ ?_).deriv
  exact (((S.w j).hasDerivAt_deriv_eval x).congr_deriv
    ((S.w j).iteratedDeriv_two_eval x).symm).const_mul ((S.v j).eval t)

end SeparablePINN2D

end SeparableStructures

end Papers.arxiv_2412_19235
