module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Dante Kalise,
   "Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
   modelling", arXiv:2404.02825 (v2, 2025-07-14), https://arxiv.org/abs/2404.02825v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Piecewise
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Neural Feedback Architectures, Supervised MSE Losses, and Synthetic Binary LQR Systems

Formalization of Section 5 of Giacomo Albi, Sara Bicego, and Dante Kalise,
*Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
modelling* (`arXiv:2404.02825v2`, `2025-07-14`), built directly on `NeuralNetwork.AffineLayer`,
`NeuralNetwork.ANNChain`, `NeuralNetwork.ANN`, `NeuralNetwork.multidimAct`, `Real.sigmoid`,
`Real.softplus`, `Real.tanh`, `Matrix.IsControllable`, and `Matrix.riccatiIter`.

## Main declarations

- **Activations**: `lipschitzWith_sigmoid`, `contDiff_softplus`, `lipschitzWith_tanh`, `elu`,
  `elu_def`, `hasDerivAt_elu`, `deriv_elu`, `differentiable_elu`, `continuous_elu`,
  `contDiff_one_elu`, `strictMono_elu`, `monotone_elu`, `lipschitzWith_elu`,
  `not_differentiableAt_deriv_elu_zero`, `not_contDiff_two_elu`.
- **Feedforward architectures & supervised losses**: `fnnLayer`, `fnnLayer_def`,
  `continuous_fnnLayer`, `contDiff_fnnLayer`, `annLayeredStage`, `annChain_realize_eq_layered`,
  `ann_realize_eq_layered`, `MixedActChain`, `MixedActChain.realize`,
  `MixedActChain.continuous_realize`, `MixedActChain.contDiff_realize`,
  `MixedActChain.prependIdAffine`, `MixedActChain.ofANNChain`, `MixedActChain.toANNChain`,
  `MixedActFNN`, `MixedActFNN.single`, `MixedActFNN.length`, `MixedActFNN.hiddenLength`,
  `MixedActFNN.dims`, `MixedActFNN.paramCount`, `MixedActFNN.HasPosDims`,
  `MixedActFNN.AllActs`, `MixedActFNN.realize`, `MixedActFNN.continuous_realize`,
  `MixedActFNN.contDiff_realize`, `MixedActFNN.ofANN`, `MixedActFNN.toANN`,
  `MixedActFNN.annEquivUniform`, `empiricalMSE`, `empiricalMSE_def`, `empiricalMSE_eq_dataLoss`,
  `empiricalMSE_nonneg`, `empiricalMSE_eq_zero_iff`, `relativeValidationMSE`,
  `relativeValidationMSE_def`, `relativeValidationMSE_nonneg`,
  `relativeValidationMSE_eq_zero_iff`, `relativeValidationRMSE`, `relativeValidationRMSE_def`,
  `relativeValidationRMSE_nonneg`, `relativeValidationRMSE_eq_zero_iff`.
- **One-to-one LSTM & hybrid RNNs**: `LSTMCell`, `LSTMCell.paramCount`, `LSTMCell.paramCount_eq`,
  `LSTMCell.evalInputGate`, `LSTMCell.evalCand`, `LSTMCell.evalCell`, `LSTMCell.evalOutputGate`,
  `LSTMCell.eval`, `LSTMCell.continuous_eval`, `LSTMCell.contDiff_eval`,
  `LSTMCell.abs_evalCell_le_one`, `LSTMCell.abs_eval_le_one`,
  `LSTMCell.abs_eval_tanh_sigmoid_le_one`, `HybridLSTMNet`, `HybridLSTMNet.headFNN`,
  `HybridLSTMNet.realize`, `HybridLSTMNet.paramCount`, `HybridLSTMNet.continuous_realize`,
  `HybridLSTMNet.contDiff_realize`.
- **Binary semilinear dynamics, controllability, DARE reduction & `d = 2` witnesses**:
  `pairVec`, `binaryInteractionBlock`, `binaryInteractionBlock_mulVec_pairVec`,
  `binaryFullGenerator`, `binaryFullStateMat`, `binaryFullStateMat_eq_fromBlocks`,
  `binaryFullControlMat`, `binaryFullControlMat_eq_fromRows`, `binaryFullStateMat_mulVec_add_eq`,
  `reachableSubmoduleUpTo_two_binaryFullStateMat`, `isControllable_binaryFullStateMat`,
  `isControllable_binaryVelocityMat`, `riccatiStep_binaryFull_eq_fromBlocks`,
  `riccatiIter_binaryFull_eq_fromBlocks`, `lqrGain_binaryFull_eq_fromCols`,
  `posSemidef_fromBlocks_zero_left`, `posSemidef_riccatiIter_binaryFull`, `pairAvgProjMat`,
  `isSymm_pairAvgProjMat`, `mul_self_pairAvgProjMat`, `consensusQMat_eq_one_sub`,
  `posSemidef_consensusQMat`, `unitAffineLayer`, `witnessCellFinTwo`, `witnessHybridFinTwo`,
  `cuckerSmaleKernel`, `witnessPosA`, `witnessPosB`, `witnessConsensusDiffMat`,
  `witnessConsensusQv`, `witness_lstmCell_finTwo`, `witness_mixedAct_hybrid_finTwo`,
  `witness_binaryFull_controllable_finTwo`, `witness_dare_reduction_finTwo`.

## Source correspondence

From `main.tex`:
- Section 5.1 (lines 662--691), `\eqref{training}`--`\eqref{hyp_tuning}`: `fnnLayer`,
  `annLayeredStage`, `annChain_realize_eq_layered`, `ann_realize_eq_layered`, `MixedActChain`,
  `MixedActFNN`, `empiricalMSE`, `relativeValidationMSE`, `relativeValidationRMSE`.
- Section 5.2 (lines 692--722), `\eqref{LSTM_eq}`: `LSTMCell`, `HybridLSTMNet`, and activation
  regularity (`Real.sigmoid`, `lipschitzWith_sigmoid`, `Real.softplus`, `contDiff_softplus`,
  `Real.tanh`, `lipschitzWith_tanh`, and `elu` from Section 6.3, lines 1122--1126).
- Section 5.3 (lines 736--795), `\eqref{tilde_din}`--`\eqref{dyn_s}` and `\eqref{eq:ABmatrix}`:
  `binaryInteractionBlock`, `binaryFullGenerator`, `binaryFullStateMat`, `binaryFullControlMat`,
  `binaryFullStateMat_mulVec_add_eq`, `isControllable_binaryFullStateMat`,
  `riccatiIter_binaryFull_eq_fromBlocks`, `lqrGain_binaryFull_eq_fromCols`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2404_02825

/-! ### 1. Activation Functions (`Real.sigmoid`, `Real.softplus`, `Real.tanh`, `elu`) -/

section Activations

/-- Mathlib's logistic sigmoid `Real.sigmoid` is `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    (Real.hasDerivAt_sigmoid x).deriv, Real.norm_of_nonneg
      (mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- `Real.softplus` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_softplus {k : WithTop ℕ∞} : ContDiff ℝ k Real.softplus := by
  rw [show Real.softplus = fun x : ℝ ↦ Real.log (1 + Real.exp x) from funext Real.softplus_def]
  exact (contDiff_const.add Real.contDiff_exp).log fun _ ↦ by positivity

/-- `Real.tanh` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (Real.hasDerivAt_tanh x).deriv,
    Real.norm_of_nonneg (by positivity)]
  have hc : 1 ≤ Real.cosh x ^ 2 := by nlinarith [Real.one_le_cosh x]
  simpa using inv_le_one_of_one_le₀ hc

/-- Exponential Linear Unit (ELU) activation: `exp x - 1` for `x ≤ 0` and `x` for `0 < x`. -/
noncomputable def elu (x : ℝ) : ℝ :=
  if x ≤ 0 then Real.exp x - 1 else x

/-- Definitional formula for `elu`. -/
lemma elu_def (x : ℝ) : elu x = if x ≤ 0 then Real.exp x - 1 else x := rfl

@[grind =]
lemma elu_of_nonpos {x : ℝ} (hx : x ≤ 0) : elu x = Real.exp x - 1 := by simp [elu, hx]

@[grind =]
lemma elu_of_pos {x : ℝ} (hx : 0 < x) : elu x = x := by simp [elu, hx.not_ge]

@[simp, grind =]
lemma elu_zero : elu 0 = 0 := by simp [elu]

private lemma hasDerivWithinAt_elu_Iic_zero : HasDerivWithinAt elu (1 : ℝ) (Set.Iic 0) 0 := by
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ Real.exp t - 1) (Real.exp 0) (Set.Iic 0) 0 :=
    ((Real.hasDerivAt_exp 0).sub_const (1 : ℝ)).hasDerivWithinAt
  rw [Real.exp_zero] at h1
  exact h1.congr (fun y hy ↦ elu_of_nonpos hy) (by simp)

private lemma hasDerivWithinAt_elu_Ici_zero : HasDerivWithinAt elu (1 : ℝ) (Set.Ici 0) 0 := by
  refine ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr (fun y hy ↦ ?_) (by simp)
  rcases eq_or_lt_of_le hy with rfl | hy'
  · simp
  · simp [elu_of_pos hy']

/-- Exact pointwise derivative of `elu`: `Real.exp x` for `x ≤ 0` and `1` for `0 < x`. -/
theorem hasDerivAt_elu (x : ℝ) : HasDerivAt elu (if x ≤ 0 then Real.exp x else 1) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_left]
    · refine ((Real.hasDerivAt_exp x).sub_const 1).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      exact elu_of_nonpos hy.le
    · exact hx.le
  · simp only [le_rfl, ↓reduceIte, Real.exp_zero, ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hasDerivWithinAt_elu_Iic_zero.union hasDerivWithinAt_elu_Ici_zero
  · rw [ite_eq_right]
    · refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact elu_of_pos hy
    · exact hx.not_ge

/-- Closed form of `deriv elu` everywhere on `ℝ`. -/
@[simp, grind =]
theorem deriv_elu (x : ℝ) : deriv elu x = if x ≤ 0 then Real.exp x else 1 :=
  (hasDerivAt_elu x).deriv

/-- `elu` is everywhere differentiable on `ℝ`. -/
theorem differentiable_elu : Differentiable ℝ elu := fun x ↦ (hasDerivAt_elu x).differentiableAt

/-- `elu` is continuous on `ℝ`. -/
theorem continuous_elu : Continuous elu := differentiable_elu.continuous

/-- `elu` is continuously differentiable (`C^1`) on `ℝ`. -/
theorem contDiff_one_elu : ContDiff ℝ 1 elu := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_elu, ?_⟩
  rw [show deriv elu = fun x : ℝ ↦ if x ≤ 0 then Real.exp x else 1 from funext deriv_elu]
  refine Continuous.if (fun x hx ↦ ?_) Real.continuous_exp continuous_const
  change x ∈ frontier (Set.Iic (0 : ℝ)) at hx
  rw [frontier_Iic, Set.mem_singleton_iff] at hx
  simp [hx]

/-- `elu` is strictly increasing on `ℝ`. -/
theorem strictMono_elu : StrictMono elu := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [deriv_elu]; split_ifs <;> positivity

/-- `elu` is monotone on `ℝ`. -/
theorem monotone_elu : Monotone elu := strictMono_elu.monotone

/-- `elu` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_elu : LipschitzWith 1 elu := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_elu fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, deriv_elu]
  split_ifs with hx
  · rw [Real.norm_of_nonneg (Real.exp_pos x).le]; exact Real.exp_le_one_iff.mpr hx
  · norm_num

/-- Sharp failure of `C^2` regularity at `0`: `deriv elu` is not differentiable at `0`. -/
theorem not_differentiableAt_deriv_elu_zero : ¬ DifferentiableAt ℝ (deriv elu) 0 := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hleft : HasDerivWithinAt (deriv elu) 1 (Set.Iic 0) 0 := by
    have he : HasDerivWithinAt (deriv elu) (Real.exp 0) (Set.Iic 0) 0 :=
      ((Real.hasDerivAt_exp 0).hasDerivWithinAt (s := Set.Iic 0)).congr
        (fun y (hy : y ≤ 0) ↦ by simp [hy]) (by simp)
    simpa [Real.exp_zero] using he
  have hright : HasDerivWithinAt (deriv elu) 0 (Set.Ici 0) 0 := by
    have he : HasDerivWithinAt (deriv elu) 0 (Set.Ici 0) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)).congr
        (fun y (hy : 0 ≤ y) ↦ by rcases eq_or_lt_of_le hy with rfl | hy' <;> simp [*]) (by simp)
    exact he
  have hd1 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hleft
  have hd0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hright
  linarith

/-- Consequently, `elu` fails to be `C^2` on `ℝ`. -/
theorem not_contDiff_two_elu : ¬ ContDiff ℝ 2 elu := fun h ↦ by
  have hderiv_diff : Differentiable ℝ (deriv elu) := by
    simpa [iteratedDeriv_one] using h.differentiable_iteratedDeriv 1 (by norm_num)
  exact not_differentiableAt_deriv_elu_zero (hderiv_diff 0)

end Activations

/-! ### 2. Layered Feedforward Realizations, Mixed Activations, and MSE Losses -/

section FeedforwardAndLosses

/-- Single feedforward layer `l(x) = multidimAct σ (L.eval x)`. -/
def fnnLayer (σ : ℝ → ℝ) {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : Fin m → ℝ) : Fin n → ℝ :=
  NeuralNetwork.multidimAct σ (L.eval x)

lemma fnnLayer_def (σ : ℝ → ℝ) {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (x : Fin m → ℝ) :
    fnnLayer σ L x = NeuralNetwork.multidimAct σ (L.eval x) := rfl

@[simp, grind =]
lemma fnnLayer_apply (σ : ℝ → ℝ) {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : Fin m → ℝ) (i : Fin n) : fnnLayer σ L x i = σ (L.eval x i) := rfl

@[simp, grind =]
lemma fnnLayer_id {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (x : Fin m → ℝ) :
    fnnLayer id L x = L.eval x := rfl

/-- Continuity of `fnnLayer σ L` when `σ` is continuous. -/
theorem continuous_fnnLayer {σ : ℝ → ℝ} (hσ : Continuous σ) {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) : Continuous (fnnLayer σ L) :=
  (NeuralNetwork.continuous_multidimAct hσ).comp L.continuous_eval

/-- `ContDiff ℝ k` regularity of `fnnLayer σ L` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_fnnLayer {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) : ContDiff ℝ k (fnnLayer σ L) :=
  (NeuralNetwork.contDiff_multidimAct hσ).comp L.contDiff_eval

/-- Stage-`k` layered evaluation `l_k ∘ ... ∘ l_1(x)` associated with an `ANNChain`, where the
input stage `l_1` uses `σ_1 = id`, hidden stages use `a`, and the output stage uses `σ_K = id`. -/
def annLayeredStage {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ) :
    (k : ℕ) → (Fin m → ℝ) → (Fin (c.dimAt k) → ℝ)
  | 0, x =>
      NeuralNetwork.castVec c.dimAt_zero (fnnLayer id ⟨(1 : Matrix (Fin m) (Fin m) ℝ), 0⟩ x)
  | k + 1, x =>
      fnnLayer (if k + 1 < c.length then a else id) (c.layerAt k) (annLayeredStage c a k x)

@[simp, grind =]
lemma annLayeredStage_zero {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ)
    (x : Fin m → ℝ) : annLayeredStage c a 0 x = NeuralNetwork.castVec c.dimAt_zero x := by
  ext i
  simp [annLayeredStage, NeuralNetwork.AffineLayer.eval_def, Matrix.one_mulVec]

@[simp, grind =]
lemma annLayeredStage_succ {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ)
    (k : ℕ) (x : Fin m → ℝ) :
    annLayeredStage c a (k + 1) x =
      fnnLayer (if k + 1 < c.length then a else id) (c.layerAt k)
        (annLayeredStage c a k x) := rfl

private lemma annLayeredStage_cons_succ {m r n : ℕ}
    (head : NeuralNetwork.AffineLayer m r) (tail : NeuralNetwork.ANNChain r n)
    (a : ℝ → ℝ) (k : ℕ) (x : Fin m → ℝ) :
    annLayeredStage (NeuralNetwork.ANNChain.cons head tail) a (k + 1) x =
      annLayeredStage tail a k (NeuralNetwork.multidimAct a (head.eval x)) := by
  induction k with
  | zero =>
    have hlt : 0 + 1 < (NeuralNetwork.ANNChain.cons head tail).length := by
      simpa using tail.length_pos
    rw [annLayeredStage_succ (k := 0), ite_eq_left]
    · ext i; simp [annLayeredStage_zero]; rfl
    · exact hlt
  | succ k ih =>
    conv_lhs => rw [annLayeredStage_succ]
    conv_rhs => rw [annLayeredStage_succ]
    simp only [NeuralNetwork.ANNChain.length_cons, Nat.add_lt_add_iff_right]
    exact congrArg (fnnLayer (if k + 1 < tail.length then a else id) (tail.layerAt k)) ih

/-- Exact bridge from `NeuralNetwork.ANNChain.realize` to layered composition `l_K ∘ ... ∘ l_1`
with `σ_1 = σ_K = id`. -/
theorem annChain_realize_eq_layered {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    NeuralNetwork.castVec c.dimAt_length.symm (annLayeredStage c a c.length x) =
      c.realize a x := by
  induction c with
  | single L =>
    ext i
    simp [annLayeredStage_succ, annLayeredStage_zero, NeuralNetwork.ANNChain.length_single]
  | cons head tail ih =>
    rw [NeuralNetwork.ANNChain.realize_cons]
    have hstep : (annLayeredStage (NeuralNetwork.ANNChain.cons head tail) a (tail.length + 1) x :
        Fin (tail.dimAt tail.length) → ℝ) =
        annLayeredStage tail a tail.length (NeuralNetwork.multidimAct a (head.eval x)) :=
      annLayeredStage_cons_succ head tail a tail.length x
    ext i
    rw [NeuralNetwork.castVec_apply]
    calc annLayeredStage (NeuralNetwork.ANNChain.cons head tail) a
            (NeuralNetwork.ANNChain.cons head tail).length x
            (i.cast (NeuralNetwork.ANNChain.cons head tail).dimAt_length.symm)
        = annLayeredStage tail a tail.length (NeuralNetwork.multidimAct a (head.eval x))
            (i.cast tail.dimAt_length.symm) := congrFun hstep _
      _ = tail.realize a (NeuralNetwork.multidimAct a (head.eval x)) i := by
          simpa only [NeuralNetwork.castVec_apply] using
            congrFun (ih (NeuralNetwork.multidimAct a (head.eval x))) i

/-- Layered-composition formula for a bundled `NeuralNetwork.ANN`. -/
theorem ann_realize_eq_layered (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    NeuralNetwork.castVec Φ.chain.dimAt_length.symm (annLayeredStage Φ.chain a Φ.length x) =
      Φ.realize a x :=
  annChain_realize_eq_layered Φ.chain a x

/-- Nonempty chain of dimension-compatible affine layers, pairing each hidden `AffineLayer` with
its own scalar activation function `ℝ → ℝ`. -/
inductive MixedActChain : ℕ → ℕ → Type
  | single {m n : ℕ} (layer : NeuralNetwork.AffineLayer m n) : MixedActChain m n
  | cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k) (act : ℝ → ℝ)
      (tail : MixedActChain k n) : MixedActChain m n

namespace MixedActChain

/-- Number of affine transformations (`≥ 1`) in a `MixedActChain`. -/
def length : {m n : ℕ} → MixedActChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ _ tail => tail.length + 1

@[simp, grind =] lemma length_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (single L).length = 1 := rfl
@[simp, grind =] lemma length_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (act : ℝ → ℝ) (tail : MixedActChain k n) : (cons head act tail).length = tail.length + 1 := rfl

lemma one_le_length {m n : ℕ} (c : MixedActChain m n) : 1 ≤ c.length := by
  cases c <;> simp

/-- Number of hidden layers `c.length - 1`. -/
def hiddenLength {m n : ℕ} (c : MixedActChain m n) : ℕ := c.length - 1

/-- Layer dimension tuple `[l_0, ..., l_L]` of a `MixedActChain`. -/
def dims : {m n : ℕ} → MixedActChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ _ tail => m :: tail.dims

@[simp, grind =] lemma dims_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (single L).dims = [m, n] := rfl
@[simp, grind =] lemma dims_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (act : ℝ → ℝ) (tail : MixedActChain k n) : (cons head act tail).dims = m :: tail.dims := rfl

/-- Total scalar parameter count `∑_{k=1}^L l_k (l_{k-1} + 1)`. -/
def paramCount : {m n : ℕ} → MixedActChain m n → ℕ
  | _, _, single L => L.paramCount
  | _, _, cons head _ tail => head.paramCount + tail.paramCount

@[simp, grind =] lemma paramCount_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (single L).paramCount = n * (m + 1) := rfl
@[simp, grind =] lemma paramCount_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (act : ℝ → ℝ) (tail : MixedActChain k n) :
    (cons head act tail).paramCount = k * (m + 1) + tail.paramCount := rfl

/-- Predicate asserting every layer dimension in `c.dims` is strictly positive. -/
def HasPosDims {m n : ℕ} (c : MixedActChain m n) : Prop := ∀ d ∈ c.dims, 0 < d

@[simp, grind =] lemma hasPosDims_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := by simp [HasPosDims]
@[simp, grind =] lemma hasPosDims_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (act : ℝ → ℝ) (tail : MixedActChain k n) :
    (cons head act tail).HasPosDims ↔ 0 < m ∧ tail.HasPosDims := by simp [HasPosDims]

/-- Predicate asserting every hidden layer activation in `c` satisfies `P`. -/
def AllActs (P : (ℝ → ℝ) → Prop) : {m n : ℕ} → MixedActChain m n → Prop
  | _, _, single _ => True
  | _, _, cons _ act tail => P act ∧ tail.AllActs P

@[simp] lemma allActs_single (P : (ℝ → ℝ) → Prop) {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (single L).AllActs P := trivial
@[simp, grind =] lemma allActs_cons (P : (ℝ → ℝ) → Prop) {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (act : ℝ → ℝ) (tail : MixedActChain k n) :
    (cons head act tail).AllActs P ↔ P act ∧ tail.AllActs P := Iff.rfl

/-- Realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `MixedActChain`. -/
def realize : {m n : ℕ} → MixedActChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, single L, x => L.eval x
  | _, _, cons head act tail, x => tail.realize (fnnLayer act head x)

@[simp, grind =] lemma realize_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x : Fin m → ℝ) : (single L).realize x = L.eval x := rfl
@[simp, grind =] lemma realize_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (act : ℝ → ℝ) (tail : MixedActChain k n) (x : Fin m → ℝ) :
    (cons head act tail).realize x = tail.realize (fnnLayer act head x) := rfl

/-- Continuity of `c.realize` when every hidden activation in `c` is continuous. -/
theorem continuous_realize {m n : ℕ} (c : MixedActChain m n) (hc : c.AllActs Continuous) :
    Continuous c.realize := by
  induction c with
  | single L => exact L.continuous_eval
  | cons head act tail ih => exact (ih hc.2).comp (continuous_fnnLayer hc.1 head)

/-- `ContDiff ℝ k` regularity of `c.realize` when every hidden activation is `ContDiff ℝ k`. -/
theorem contDiff_realize {k : WithTop ℕ∞} {m n : ℕ} (c : MixedActChain m n)
    (hc : c.AllActs (ContDiff ℝ k)) : ContDiff ℝ k c.realize := by
  induction c with
  | single L => exact L.contDiff_eval
  | cons head act tail ih => exact (ih hc.2).comp (contDiff_fnnLayer hc.1 head)

/-- Prepending an identity-activated affine input layer merges via `AffineLayer.comp`. -/
def prependIdAffine : {l m n : ℕ} → MixedActChain m n → NeuralNetwork.AffineLayer l m →
    MixedActChain l n
  | _, _, _, single L₁, L₀ => single (L₁.comp L₀)
  | _, _, _, cons head₁ act₁ tail₁, L₀ => cons (head₁.comp L₀) act₁ tail₁

@[simp, grind =]
theorem realize_prependIdAffine {l m n : ℕ} (c : MixedActChain m n)
    (L₀ : NeuralNetwork.AffineLayer l m) (x : Fin l → ℝ) :
    (c.prependIdAffine L₀).realize x = c.realize (fnnLayer id L₀ x) := by
  cases c <;> simp [prependIdAffine, fnnLayer]

/-- Embed a uniform-activation `NeuralNetwork.ANNChain` into `MixedActChain`. -/
def ofANNChain (a : ℝ → ℝ) : {m n : ℕ} → NeuralNetwork.ANNChain m n → MixedActChain m n
  | _, _, NeuralNetwork.ANNChain.single L => single L
  | _, _, NeuralNetwork.ANNChain.cons head tail => cons head a (ofANNChain a tail)

/-- Forget per-layer activations to recover the underlying `NeuralNetwork.ANNChain`. -/
def toANNChain : {m n : ℕ} → MixedActChain m n → NeuralNetwork.ANNChain m n
  | _, _, single L => NeuralNetwork.ANNChain.single L
  | _, _, cons head _ tail => NeuralNetwork.ANNChain.cons head (toANNChain tail)

@[simp, grind =] lemma realize_ofANNChain (a : ℝ → ℝ) {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (x : Fin m → ℝ) : (ofANNChain a c).realize x = c.realize a x := by
  induction c with
  | single L => rfl
  | cons head tail ih => simp [ofANNChain, ih, fnnLayer_def]

@[simp, grind =] lemma paramCount_ofANNChain (a : ℝ → ℝ) {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) : (ofANNChain a c).paramCount = c.paramCount := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ofANNChain, ih]

@[simp, grind =] lemma length_ofANNChain (a : ℝ → ℝ) {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) : (ofANNChain a c).length = c.length := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ofANNChain, ih]

@[simp, grind =] lemma dims_ofANNChain (a : ℝ → ℝ) {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) : (ofANNChain a c).dims = c.dims := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ofANNChain, ih]

@[simp] lemma allActs_ofANNChain (a : ℝ → ℝ) {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    (ofANNChain a c).AllActs (· = a) := by
  induction c with
  | single _ => simp [ofANNChain]
  | cons _ _ ih => simp [ofANNChain, ih]

@[simp, grind =] lemma toANNChain_ofANNChain (a : ℝ → ℝ) {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) : (ofANNChain a c).toANNChain = c := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ofANNChain, toANNChain, ih]

lemma ofANNChain_toANNChain (a : ℝ → ℝ) {m n : ℕ} {c : MixedActChain m n}
    (hc : c.AllActs (· = a)) : ofANNChain a c.toANNChain = c := by
  induction c with
  | single _ => rfl
  | cons head act tail ih => rcases hc with ⟨rfl, htail⟩; simp [ofANNChain, toANNChain, ih htail]

end MixedActChain

/-- Bundled mixed-activation feedforward neural network generalizing `NeuralNetwork.ANN`. -/
@[ext]
structure MixedActFNN where
  /-- Input dimension `l_0`. -/
  inDim : ℕ
  /-- Output dimension `l_L`. -/
  outDim : ℕ
  /-- Chain of affine layers paired with hidden activations. -/
  chain : MixedActChain inDim outDim

namespace MixedActFNN

/-- Construct a single-layer `MixedActFNN` with linear output (`σ_K = id`). -/
def single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : MixedActFNN :=
  ⟨m, n, MixedActChain.single L⟩

/-- Number of affine transformations (`≥ 1`). -/
def length (Φ : MixedActFNN) : ℕ := Φ.chain.length

/-- Number of hidden layers `Φ.length - 1`. -/
def hiddenLength (Φ : MixedActFNN) : ℕ := Φ.chain.hiddenLength

/-- Dimension tuple `[l_0, ..., l_L]` of a `MixedActFNN`. -/
def dims (Φ : MixedActFNN) : List ℕ := Φ.chain.dims

/-- Total scalar parameter count of a `MixedActFNN`. -/
def paramCount (Φ : MixedActFNN) : ℕ := Φ.chain.paramCount

/-- Predicate asserting every layer dimension in `Φ.dims` is strictly positive. -/
def HasPosDims (Φ : MixedActFNN) : Prop := Φ.chain.HasPosDims

/-- Predicate asserting every hidden activation in `Φ` satisfies `P`. -/
def AllActs (P : (ℝ → ℝ) → Prop) (Φ : MixedActFNN) : Prop := Φ.chain.AllActs P

/-- Realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` of a `MixedActFNN`. -/
def realize (Φ : MixedActFNN) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ := Φ.chain.realize x

lemma realize_def (Φ : MixedActFNN) (x : Fin Φ.inDim → ℝ) : Φ.realize x = Φ.chain.realize x := rfl
lemma paramCount_def (Φ : MixedActFNN) : Φ.paramCount = Φ.chain.paramCount := rfl

/-- Continuity of `Φ.realize` when all hidden activations are continuous. -/
theorem continuous_realize (Φ : MixedActFNN) (hΦ : Φ.AllActs Continuous) :
    Continuous Φ.realize := Φ.chain.continuous_realize hΦ

/-- `ContDiff ℝ k` regularity of `Φ.realize` when all hidden activations are `ContDiff ℝ k`. -/
theorem contDiff_realize {k : WithTop ℕ∞} (Φ : MixedActFNN) (hΦ : Φ.AllActs (ContDiff ℝ k)) :
    ContDiff ℝ k Φ.realize := Φ.chain.contDiff_realize hΦ

/-- Embed a uniform-activation `NeuralNetwork.ANN` into `MixedActFNN`. -/
def ofANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) : MixedActFNN :=
  ⟨Φ.inDim, Φ.outDim, MixedActChain.ofANNChain a Φ.chain⟩

/-- Forget per-layer activations to recover a `NeuralNetwork.ANN`. -/
def toANN (Φ : MixedActFNN) : NeuralNetwork.ANN := ⟨Φ.inDim, Φ.outDim, Φ.chain.toANNChain⟩

@[simp, grind =] lemma realize_ofANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) (x : Fin Φ.inDim → ℝ) :
    (ofANN a Φ).realize x = Φ.realize a x := MixedActChain.realize_ofANNChain a Φ.chain x

@[simp, grind =] lemma paramCount_ofANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) :
    (ofANN a Φ).paramCount = Φ.paramCount := MixedActChain.paramCount_ofANNChain a Φ.chain

@[simp, grind =] lemma length_ofANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) :
    (ofANN a Φ).length = Φ.length := MixedActChain.length_ofANNChain a Φ.chain

@[simp, grind =] lemma dims_ofANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) :
    (ofANN a Φ).dims = Φ.dims := MixedActChain.dims_ofANNChain a Φ.chain

@[simp, grind =] lemma hasPosDims_ofANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) :
    (ofANN a Φ).HasPosDims ↔ Φ.HasPosDims := by
  rcases Φ with ⟨m, n, c⟩
  simp [HasPosDims, MixedActChain.HasPosDims, NeuralNetwork.ANN.hasPosDims_def, ofANN]

@[simp] lemma allActs_ofANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) :
    (ofANN a Φ).AllActs (· = a) := MixedActChain.allActs_ofANNChain a Φ.chain

@[simp, grind =] lemma toANN_ofANN (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) :
    (ofANN a Φ).toANN = Φ := by ext <;> simp [toANN, ofANN]

lemma ofANN_toANN (a : ℝ → ℝ) {Φ : MixedActFNN} (hΦ : Φ.AllActs (· = a)) :
    ofANN a Φ.toANN = Φ := by
  rcases Φ with ⟨m, n, c⟩
  simp only [ofANN, toANN]
  congr 1
  exact MixedActChain.ofANNChain_toANNChain a hΦ

/-- Canonical equivalence between `NeuralNetwork.ANN` and uniform-activation `MixedActFNN`s. -/
def annEquivUniform (a : ℝ → ℝ) :
    NeuralNetwork.ANN ≃ {Φ : MixedActFNN // Φ.AllActs (· = a)} where
  toFun Φ := ⟨ofANN a Φ, allActs_ofANN a Φ⟩
  invFun Φ := Φ.1.toANN
  left_inv Φ := toANN_ofANN a Φ
  right_inv Φ := Subtype.ext (ofANN_toANN a Φ.2)

@[simp, grind =] lemma annEquivUniform_apply (a : ℝ → ℝ) (Φ : NeuralNetwork.ANN) :
    (annEquivUniform a Φ).1 = ofANN a Φ := rfl

@[simp, grind =] lemma annEquivUniform_symm_apply (a : ℝ → ℝ)
    (Φ : {Φ : MixedActFNN // Φ.AllActs (· = a)}) :
    (annEquivUniform a).symm Φ = Φ.1.toANN := rfl

end MixedActFNN

/-- Empirical training MSE `(∑ i, ‖y i - ψ (x i)‖ ^ 2) / N_s`. -/
noncomputable def empiricalMSE {ι X Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (x : ι → X) (y : ι → Y) (ψ : X → Y) : ℝ :=
  (∑ i : ι, ‖y i - ψ (x i)‖ ^ 2) / (Fintype.card ι : ℝ)

lemma empiricalMSE_def {ι X Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (x : ι → X) (y : ι → Y) (ψ : X → Y) :
    empiricalMSE x y ψ = (∑ i : ι, ‖y i - ψ (x i)‖ ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- `empiricalMSE` coincides with `NeuralNetwork.dataLoss`. -/
theorem empiricalMSE_eq_dataLoss {ι X Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (x : ι → X) (y : ι → Y) (ψ : X → Y) :
    empiricalMSE x y ψ = NeuralNetwork.dataLoss x y ψ := by
  rw [empiricalMSE_def, NeuralNetwork.dataLoss_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]

/-- `empiricalMSE` is always nonnegative. -/
theorem empiricalMSE_nonneg {ι X Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (x : ι → X) (y : ι → Y) (ψ : X → Y) : 0 ≤ empiricalMSE x y ψ := by
  rw [empiricalMSE_eq_dataLoss]; exact NeuralNetwork.dataLoss_nonneg x y ψ

/-- On a nonempty finite training set (`Fintype.card ι ≠ 0`) with normed codomain `Y`,
`empiricalMSE` vanishes iff `ψ (x i) = y i` at every training sample. -/
theorem empiricalMSE_eq_zero_iff {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup Y]
    (hN : Fintype.card ι ≠ 0) (x : ι → X) (y : ι → Y) (ψ : X → Y) :
    empiricalMSE x y ψ = 0 ↔ ∀ i, ψ (x i) = y i := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hN)
  rw [empiricalMSE_eq_dataLoss]; exact NeuralNetwork.dataLoss_eq_zero_iff x y ψ

/-- Relative validation MSE `(∑ j, ‖y j - ψ (x j)‖ ^ 2 / ‖y j‖ ^ 2) / N_t`. -/
noncomputable def relativeValidationMSE {ι X Y : Type*} [Fintype ι]
    [SeminormedAddCommGroup Y] (x : ι → X) (y : ι → Y) (ψ : X → Y) : ℝ :=
  (∑ j : ι, ‖y j - ψ (x j)‖ ^ 2 / ‖y j‖ ^ 2) / (Fintype.card ι : ℝ)

lemma relativeValidationMSE_def {ι X Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (x : ι → X) (y : ι → Y) (ψ : X → Y) :
    relativeValidationMSE x y ψ =
      (∑ j : ι, ‖y j - ψ (x j)‖ ^ 2 / ‖y j‖ ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- `relativeValidationMSE` is always nonnegative. -/
theorem relativeValidationMSE_nonneg {ι X Y : Type*} [Fintype ι]
    [SeminormedAddCommGroup Y] (x : ι → X) (y : ι → Y) (ψ : X → Y) :
    0 ≤ relativeValidationMSE x y ψ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (Nat.cast_nonneg _)

/-- On a nonempty finite validation set (`Fintype.card ι ≠ 0`) with nonzero targets `∀ j, y j ≠ 0`,
`relativeValidationMSE` vanishes iff `ψ (x j) = y j` for all `j`. -/
theorem relativeValidationMSE_eq_zero_iff {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup Y]
    (hN : Fintype.card ι ≠ 0) {y : ι → Y} (hy : ∀ j, y j ≠ 0) (x : ι → X) (ψ : X → Y) :
    relativeValidationMSE x y ψ = 0 ↔ ∀ j, ψ (x j) = y j := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [relativeValidationMSE_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ by simp [h j]⟩
  have hj := h j (Finset.mem_univ j)
  have hyn : ‖y j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hy j))
  rw [div_eq_zero_iff, or_iff_left hyn, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hj
  exact hj.symm

/-- Hyperparameter-tuning objective `√(relativeValidationMSE x y ψ)`. -/
noncomputable def relativeValidationRMSE {ι X Y : Type*} [Fintype ι]
    [SeminormedAddCommGroup Y] (x : ι → X) (y : ι → Y) (ψ : X → Y) : ℝ :=
  Real.sqrt (relativeValidationMSE x y ψ)

lemma relativeValidationRMSE_def {ι X Y : Type*} [Fintype ι] [SeminormedAddCommGroup Y]
    (x : ι → X) (y : ι → Y) (ψ : X → Y) :
    relativeValidationRMSE x y ψ = Real.sqrt (relativeValidationMSE x y ψ) := rfl

/-- `relativeValidationRMSE` is always nonnegative. -/
theorem relativeValidationRMSE_nonneg {ι X Y : Type*} [Fintype ι]
    [SeminormedAddCommGroup Y] (x : ι → X) (y : ι → Y) (ψ : X → Y) :
    0 ≤ relativeValidationRMSE x y ψ := Real.sqrt_nonneg _

/-- Zero characterization of `relativeValidationRMSE` on nonempty sets with nonzero targets. -/
theorem relativeValidationRMSE_eq_zero_iff {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup Y]
    (hN : Fintype.card ι ≠ 0) {y : ι → Y} (hy : ∀ j, y j ≠ 0) (x : ι → X) (ψ : X → Y) :
    relativeValidationRMSE x y ψ = 0 ↔ ∀ j, ψ (x j) = y j := by
  rw [relativeValidationRMSE_def, Real.sqrt_eq_zero (relativeValidationMSE_nonneg x y ψ)]
  exact relativeValidationMSE_eq_zero_iff hN hy x ψ

end FeedforwardAndLosses

/-! ### 3. One-to-One LSTM Cells and Hybrid RNNs -/

section LSTMAndHybrid

/-- One-to-one LSTM cell mapping `ℝ^nIn → ℝ^nHid` via input gate, candidate, and output gate
affine layers. -/
@[ext]
structure LSTMCell (nIn nHid : ℕ) where
  /-- Input gate affine layer `W_i x + b_i`. -/
  inputLayer : NeuralNetwork.AffineLayer nIn nHid
  /-- Candidate state affine layer `W_c x + b_c`. -/
  candLayer : NeuralNetwork.AffineLayer nIn nHid
  /-- Output gate affine layer `W_o x + b_o`. -/
  outputLayer : NeuralNetwork.AffineLayer nIn nHid

namespace LSTMCell

/-- Total scalar parameter count of an `LSTMCell`. -/
def paramCount {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) : ℕ :=
  cell.inputLayer.paramCount + cell.candLayer.paramCount + cell.outputLayer.paramCount

/-- Exact formula `3 * nHid * (nIn + 1)` for `LSTMCell.paramCount`. -/
@[simp, grind =] theorem paramCount_eq {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) :
    cell.paramCount = 3 * nHid * (nIn + 1) := by simp [paramCount]; ring

/-- Input gate `i = ρ(W_i x + b_i)`. -/
def evalInputGate {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) : Fin nHid → ℝ :=
  NeuralNetwork.multidimAct ρ (cell.inputLayer.eval x)

lemma evalInputGate_def {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) :
    cell.evalInputGate ρ x = NeuralNetwork.multidimAct ρ (cell.inputLayer.eval x) := rfl

@[simp, grind =] lemma evalInputGate_apply {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nHid) :
    cell.evalInputGate ρ x j = ρ (cell.inputLayer.eval x j) := rfl

/-- Candidate value `c̃ = σ(W_c x + b_c)`. -/
def evalCand {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) : Fin nHid → ℝ :=
  NeuralNetwork.multidimAct σ (cell.candLayer.eval x)

lemma evalCand_def {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    cell.evalCand σ x = NeuralNetwork.multidimAct σ (cell.candLayer.eval x) := rfl

@[simp, grind =] lemma evalCand_apply {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nHid) : cell.evalCand σ x j = σ (cell.candLayer.eval x j) := rfl

/-- Cell value `c = i ⊙ c̃`. -/
def evalCell {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) : Fin nHid → ℝ :=
  fun j ↦ cell.evalInputGate ρ x j * cell.evalCand σ x j

lemma evalCell_def {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ ρ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    cell.evalCell σ ρ x = fun j ↦ cell.evalInputGate ρ x j * cell.evalCand σ x j := rfl

@[simp, grind =] lemma evalCell_apply {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nHid) :
    cell.evalCell σ ρ x j = cell.evalInputGate ρ x j * cell.evalCand σ x j := rfl

/-- Output gate `o = ρ(W_o x + b_o)`. -/
def evalOutputGate {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) : Fin nHid → ℝ :=
  NeuralNetwork.multidimAct ρ (cell.outputLayer.eval x)

lemma evalOutputGate_def {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) :
    cell.evalOutputGate ρ x = NeuralNetwork.multidimAct ρ (cell.outputLayer.eval x) := rfl

@[simp, grind =] lemma evalOutputGate_apply {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nHid) :
    cell.evalOutputGate ρ x j = ρ (cell.outputLayer.eval x j) := rfl

/-- Final output `h = o ⊙ σ(c)` of a one-to-one LSTM cell. -/
def eval {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) : Fin nHid → ℝ :=
  fun j ↦ cell.evalOutputGate ρ x j * NeuralNetwork.multidimAct σ (cell.evalCell σ ρ x) j

lemma eval_def {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ ρ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    cell.eval σ ρ x =
      fun j ↦ cell.evalOutputGate ρ x j * NeuralNetwork.multidimAct σ (cell.evalCell σ ρ x) j :=
  rfl

@[simp, grind =] lemma eval_apply {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) (σ ρ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nHid) :
    cell.eval σ ρ x j = cell.evalOutputGate ρ x j * σ (cell.evalCell σ ρ x j) := rfl

private theorem continuous_evalInputGate {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) : Continuous (cell.evalInputGate ρ) :=
  (NeuralNetwork.continuous_multidimAct hρ).comp cell.inputLayer.continuous_eval

private theorem continuous_evalCand {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) {σ : ℝ → ℝ}
    (hσ : Continuous σ) : Continuous (cell.evalCand σ) :=
  (NeuralNetwork.continuous_multidimAct hσ).comp cell.candLayer.continuous_eval

private theorem continuous_evalCell {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) {σ ρ : ℝ → ℝ}
    (hσ : Continuous σ) (hρ : Continuous ρ) : Continuous (cell.evalCell σ ρ) :=
  continuous_pi fun j ↦
    ((continuous_apply j).comp (cell.continuous_evalInputGate hρ)).mul
      ((continuous_apply j).comp (cell.continuous_evalCand hσ))

/-- Continuity of the full one-to-one LSTM cell map `cell.eval σ ρ`. -/
theorem continuous_eval {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) {σ ρ : ℝ → ℝ}
    (hσ : Continuous σ) (hρ : Continuous ρ) : Continuous (cell.eval σ ρ) :=
  continuous_pi fun j ↦
    ((continuous_apply j).comp
      ((NeuralNetwork.continuous_multidimAct hρ).comp cell.outputLayer.continuous_eval)).mul
      ((continuous_apply j).comp
        ((NeuralNetwork.continuous_multidimAct hσ).comp (cell.continuous_evalCell hσ hρ)))

private theorem contDiff_evalCell {k : WithTop ℕ∞} {nIn nHid : ℕ} (cell : LSTMCell nIn nHid)
    {σ ρ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) (hρ : ContDiff ℝ k ρ) :
    ContDiff ℝ k (cell.evalCell σ ρ) :=
  contDiff_pi.mpr fun j ↦
    ((contDiff_apply ℝ (fun _ : Fin nHid ↦ ℝ) j).comp
      ((NeuralNetwork.contDiff_multidimAct hρ).comp cell.inputLayer.contDiff_eval)).mul
      ((contDiff_apply ℝ (fun _ : Fin nHid ↦ ℝ) j).comp
        ((NeuralNetwork.contDiff_multidimAct hσ).comp cell.candLayer.contDiff_eval))

/-- `ContDiff ℝ k` regularity of the full one-to-one LSTM cell map `cell.eval σ ρ`. -/
theorem contDiff_eval {k : WithTop ℕ∞} {nIn nHid : ℕ} (cell : LSTMCell nIn nHid)
    {σ ρ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) (hρ : ContDiff ℝ k ρ) :
    ContDiff ℝ k (cell.eval σ ρ) :=
  contDiff_pi.mpr fun j ↦
    ((contDiff_apply ℝ (fun _ : Fin nHid ↦ ℝ) j).comp
      ((NeuralNetwork.contDiff_multidimAct hρ).comp cell.outputLayer.contDiff_eval)).mul
      ((contDiff_apply ℝ (fun _ : Fin nHid ↦ ℝ) j).comp
        ((NeuralNetwork.contDiff_multidimAct hσ).comp (cell.contDiff_evalCell hσ hρ)))

private lemma abs_mul_le_one_of_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) : |a * b| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr hb) ha.1).trans (by simpa using ha.2)

/-- Uniform `[-1, 1]` bound on cell states `c` when `ρ` maps into `[0, 1]` and `σ` maps into
`[-1, 1]`. -/
theorem abs_evalCell_le_one {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) {σ ρ : ℝ → ℝ}
    (hρ : ∀ t, ρ t ∈ Set.Icc (0 : ℝ) 1) (hσ : ∀ t, σ t ∈ Set.Icc (-1 : ℝ) 1)
    (x : Fin nIn → ℝ) (j : Fin nHid) : |cell.evalCell σ ρ x j| ≤ 1 :=
  abs_mul_le_one_of_Icc (hρ (cell.inputLayer.eval x j)) (hσ (cell.candLayer.eval x j))

/-- Uniform `[-1, 1]` cell-output bound: when `ρ` maps into `[0, 1]` and `σ` maps into `[-1, 1]`,
every coordinate of `cell.eval σ ρ x` satisfies `|cell.eval σ ρ x j| ≤ 1`. -/
theorem abs_eval_le_one {nIn nHid : ℕ} (cell : LSTMCell nIn nHid) {σ ρ : ℝ → ℝ}
    (hρ : ∀ t, ρ t ∈ Set.Icc (0 : ℝ) 1) (hσ : ∀ t, σ t ∈ Set.Icc (-1 : ℝ) 1)
    (x : Fin nIn → ℝ) (j : Fin nHid) : |cell.eval σ ρ x j| ≤ 1 :=
  abs_mul_le_one_of_Icc (hρ (cell.outputLayer.eval x j)) (hσ (cell.evalCell σ ρ x j))

/-- Specialization of `LSTMCell.abs_eval_le_one` to `σ = Real.tanh` and `ρ = Real.sigmoid`. -/
theorem abs_eval_tanh_sigmoid_le_one {nIn nHid : ℕ} (cell : LSTMCell nIn nHid)
    (x : Fin nIn → ℝ) (j : Fin nHid) : |cell.eval Real.tanh Real.sigmoid x j| ≤ 1 :=
  cell.abs_eval_le_one (fun t ↦ ⟨Real.sigmoid_nonneg t, Real.sigmoid_le_one t⟩)
    (fun t ↦ ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩) x j

end LSTMCell

/-- Hybrid RNN combining a one-to-one `LSTMCell` hidden layer with a `MixedActChain` tail. -/
@[ext]
structure HybridLSTMNet where
  /-- Input dimension. -/
  inDim : ℕ
  /-- Hidden LSTM dimension. -/
  hidDim : ℕ
  /-- Output dimension. -/
  outDim : ℕ
  /-- Leading one-to-one LSTM cell `ℝ^inDim → ℝ^hidDim`. -/
  lstm : LSTMCell inDim hidDim
  /-- Activation function `σ` of the LSTM cell. -/
  lstmAct : ℝ → ℝ
  /-- Recurrent activation function `ρ` of the LSTM cell. -/
  lstmRecAct : ℝ → ℝ
  /-- Feedforward head mapping `ℝ^hidDim → ℝ^outDim`. -/
  head : MixedActChain hidDim outDim

namespace HybridLSTMNet

/-- View the feedforward tail of a `HybridLSTMNet` as a bundled `MixedActFNN`. -/
def headFNN (net : HybridLSTMNet) : MixedActFNN := ⟨net.hidDim, net.outDim, net.head⟩

/-- Realization `(Fin net.inDim → ℝ) → (Fin net.outDim → ℝ)` of a `HybridLSTMNet`. -/
def realize (net : HybridLSTMNet) (x : Fin net.inDim → ℝ) : Fin net.outDim → ℝ :=
  net.headFNN.realize (net.lstm.eval net.lstmAct net.lstmRecAct x)

lemma realize_def (net : HybridLSTMNet) (x : Fin net.inDim → ℝ) :
    net.realize x = net.headFNN.realize (net.lstm.eval net.lstmAct net.lstmRecAct x) := rfl

/-- Total scalar parameter count of a `HybridLSTMNet`. -/
def paramCount (net : HybridLSTMNet) : ℕ := net.lstm.paramCount + net.headFNN.paramCount

/-- Continuity of `HybridLSTMNet.realize` when all activations are continuous. -/
theorem continuous_realize (net : HybridLSTMNet) (hσ : Continuous net.lstmAct)
    (hρ : Continuous net.lstmRecAct) (hhead : net.headFNN.AllActs Continuous) :
    Continuous net.realize :=
  (net.headFNN.continuous_realize hhead).comp (net.lstm.continuous_eval hσ hρ)

/-- `ContDiff ℝ k` regularity of `HybridLSTMNet.realize` when all activations are
`ContDiff ℝ k`. -/
theorem contDiff_realize {k : WithTop ℕ∞} (net : HybridLSTMNet)
    (hσ : ContDiff ℝ k net.lstmAct) (hρ : ContDiff ℝ k net.lstmRecAct)
    (hhead : net.headFNN.AllActs (ContDiff ℝ k)) :
    ContDiff ℝ k net.realize :=
  (net.headFNN.contDiff_realize hhead).comp (net.lstm.contDiff_eval hσ hρ)

end HybridLSTMNet

end LSTMAndHybrid

/-! ### 4. Second-Order Binary Semilinear System, Controllability, and Block DARE Reduction -/

section BinarySystemAndDARE

/-- Pair two `d`-dimensional agent vectors `(u, u_*)` into `Fin 2 × Fin d → ℝ`. -/
def pairVec {d : ℕ} (u u_star : Fin d → ℝ) : Fin 2 × Fin d → ℝ :=
  fun p ↦ if p.1 = 0 then u p.2 else u_star p.2

lemma pairVec_def {d : ℕ} (u u_star : Fin d → ℝ) :
    pairVec u u_star = fun p ↦ if p.1 = 0 then u p.2 else u_star p.2 := rfl

@[simp, grind =] lemma pairVec_zero {d : ℕ} (u u_star : Fin d → ℝ) (i : Fin d) :
    pairVec u u_star (0, i) = u i := rfl

@[simp, grind =] lemma pairVec_one {d : ℕ} (u u_star : Fin d → ℝ) (i : Fin d) :
    pairVec u u_star (1, i) = u_star i := rfl

/-- Velocity-coupling block `[-P(x, x_*) I_d, P(x, x_*) I_d; P(x_*, x) I_d, -P(x_*, x) I_d]` on
`Fin 2 × Fin d`. -/
def binaryInteractionBlock {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (x x_star : Fin d → ℝ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.of fun (a, i) (b, j) ↦
    if i = j then
      match a, b with
      | 0, 0 => -P x x_star
      | 0, 1 => P x x_star
      | 1, 0 => P x_star x
      | 1, 1 => -P x_star x
    else 0

@[simp, grind =] lemma binaryInteractionBlock_apply {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (x x_star : Fin d → ℝ) (a b : Fin 2) (i j : Fin d) :
    binaryInteractionBlock P x x_star (a, i) (b, j) =
      if i = j then
        match a, b with
        | 0, 0 => -P x x_star
        | 0, 1 => P x x_star
        | 1, 0 => P x_star x
        | 1, 1 => -P x_star x
      else 0 := rfl

/-- Action of `binaryInteractionBlock P x x_star` on a paired velocity vector `(v, v_*)`. -/
theorem binaryInteractionBlock_mulVec_pairVec {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (x x_star v v_star : Fin d → ℝ) :
    binaryInteractionBlock P x x_star *ᵥ pairVec v v_star =
      pairVec (fun i ↦ P x x_star * (v_star i - v i))
        (fun i ↦ P x_star x * (v i - v_star i)) := by
  ext ⟨a, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    binaryInteractionBlock_apply, pairVec]
  fin_cases a <;> simp <;> ring

/-- Full-state generator `[[0, I], [0, binaryInteractionBlock P x x_star]]`. -/
def binaryFullGenerator {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (x x_star : Fin d → ℝ) :
    Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ :=
  Matrix.fromBlocks 0 1 0 (binaryInteractionBlock P x x_star)

/-- Discrete-time state transition matrix `I + Δt • G(s)` for the second-order binary system. -/
def binaryFullStateMat {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Δt : ℝ)
    (x x_star : Fin d → ℝ) :
    Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ :=
  1 + Δt • binaryFullGenerator P x x_star

/-- Block representation of `binaryFullStateMat`. -/
theorem binaryFullStateMat_eq_fromBlocks {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (Δt : ℝ) (x x_star : Fin d → ℝ) :
    binaryFullStateMat P Δt x x_star =
      Matrix.fromBlocks 1 (Δt • 1) 0 (1 + Δt • binaryInteractionBlock P x x_star) := by
  rw [binaryFullStateMat, binaryFullGenerator, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add]
  simp

/-- Discrete-time control matrix `Δt • [0; I]` for the second-order binary system. -/
def binaryFullControlMat {d : ℕ} (Δt : ℝ) :
    Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) (Fin 2 × Fin d) ℝ :=
  Δt • Matrix.fromRows (0 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) 1

/-- Row-partitioned representation of `binaryFullControlMat`. -/
theorem binaryFullControlMat_eq_fromRows {d : ℕ} (Δt : ℝ) :
    binaryFullControlMat Δt =
      Matrix.fromRows (0 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (Δt • 1) := by
  ext (_ | _) _ <;> simp [binaryFullControlMat]

/-- **Exact Factorization Theorem**: one forward-Euler step `A s + B u` built from
`binaryFullStateMat` and `binaryFullControlMat` reproduces `\eqref{tilde_din}` componentwise. -/
theorem binaryFullStateMat_mulVec_add_eq {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (Δt : ℝ) (x x_star v v_star u u_star : Fin d → ℝ) :
    binaryFullStateMat P Δt x x_star *ᵥ Sum.elim (pairVec x x_star) (pairVec v v_star) +
        binaryFullControlMat Δt *ᵥ pairVec u u_star =
      Sum.elim
        (pairVec (fun i ↦ x i + Δt * v i) (fun i ↦ x_star i + Δt * v_star i))
        (pairVec
          (fun i ↦ v i + Δt * (P x x_star * (v_star i - v i) + u i))
          (fun i ↦ v_star i + Δt * (P x_star x * (v i - v_star i) + u_star i))) := by
  rw [binaryFullStateMat_eq_fromBlocks, binaryFullControlMat_eq_fromRows, Matrix.fromBlocks_mulVec,
    Matrix.fromRows_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, binaryInteractionBlock_mulVec_pairVec]
  ext (⟨a, i⟩ | ⟨a, i⟩) <;> (fin_cases a <;> simp [pairVec] <;> ring)

/-- **Unconditional 2-Step Reachability**: for every dimension `d : ℕ`, kernel `P`, configuration
`x, x_star`, and nonzero step size `Δt ≠ 0`, `reachableSubmoduleUpTo ... 2 = ⊤`. -/
theorem reachableSubmoduleUpTo_two_binaryFullStateMat {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) (x x_star : Fin d → ℝ) :
    Matrix.reachableSubmoduleUpTo (binaryFullStateMat P Δt x x_star)
      (binaryFullControlMat Δt) 2 = ⊤ := by
  classical
  let A := binaryFullStateMat P Δt x x_star
  let B := binaryFullControlMat (d := d) Δt
  let A_v := (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) +
    Δt • binaryInteractionBlock P x x_star
  have hB : ∀ w : Fin 2 × Fin d → ℝ,
      B *ᵥ (Δt⁻¹ • w) = Sum.elim (0 : Fin 2 × Fin d → ℝ) w := fun w ↦ by
    rw [show B = binaryFullControlMat Δt from rfl, binaryFullControlMat_eq_fromRows,
      Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      mul_inv_cancel₀ hΔt, one_smul]
  have hAB : A * B = Matrix.fromRows ((Δt * Δt) • (1 : Matrix (Fin 2 × Fin d) _ ℝ))
      (Δt • A_v) := by
    dsimp only [A, B, A_v]
    rw [binaryFullStateMat_eq_fromBlocks, binaryFullControlMat_eq_fromRows,
      Matrix.fromBlocks_mul_fromRows]
    simp [smul_smul]
  have htop : ∀ z : Fin 2 × Fin d → ℝ,
      Sum.elim z (0 : Fin 2 × Fin d → ℝ) ∈ Matrix.reachableSubmoduleUpTo A B 2 := fun z ↦ by
    let u : Fin 2 × Fin d → ℝ := (Δt * Δt)⁻¹ • z
    let v : Fin 2 × Fin d → ℝ := A_v *ᵥ u
    have h1 : (A ^ 1 * B) *ᵥ u ∈ Matrix.reachableSubmoduleUpTo A B 2 :=
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) u
    have h0 : (A ^ 0 * B) *ᵥ v ∈ Matrix.reachableSubmoduleUpTo A B 2 :=
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) v
    have hsub : (A ^ 1 * B) *ᵥ u - (A ^ 0 * B) *ᵥ v = Sum.elim z 0 := by
      rw [pow_one, pow_zero, Matrix.one_mul, hAB, Matrix.fromRows_mulVec,
        show B = binaryFullControlMat Δt from rfl, binaryFullControlMat_eq_fromRows,
        Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (mul_ne_zero hΔt hΔt), one_smul,
        Matrix.smul_mulVec]
      ext (i | i) <;> simp [v]
    rw [← hsub]; exact Submodule.sub_mem _ h1 h0
  have hbot : ∀ w : Fin 2 × Fin d → ℝ,
      Sum.elim (0 : Fin 2 × Fin d → ℝ) w ∈ Matrix.reachableSubmoduleUpTo A B 2 := fun w ↦ by
    simpa [pow_zero, Matrix.one_mul, hB] using
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := A) (B := B) (by decide : 0 < 2)
        (Δt⁻¹ • w)
  change Matrix.reachableSubmoduleUpTo A B 2 = ⊤
  rw [Submodule.eq_top_iff']
  intro y
  have hy : y = Sum.elim (y ∘ Sum.inl) (0 : Fin 2 × Fin d → ℝ) +
      Sum.elim (0 : Fin 2 × Fin d → ℝ) (y ∘ Sum.inr) := by
    ext (i | i) <;> simp
  rw [hy]
  exact Submodule.add_mem _ (htop (y ∘ Sum.inl)) (hbot (y ∘ Sum.inr))

/-- **Unconditional Controllability Theorem**: for ALL `d : ℕ`, kernels `P`, states `x, x_star`,
and `Δt ≠ 0`, `(binaryFullStateMat P Δt x x_star, binaryFullControlMat Δt)` is controllable. -/
theorem isControllable_binaryFullStateMat {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (x x_star : Fin d → ℝ) :
    Matrix.IsControllable (binaryFullStateMat P Δt x x_star) (binaryFullControlMat Δt) := by
  classical
  rw [Matrix.isControllable_iff, ← top_le_iff,
    ← reachableSubmoduleUpTo_two_binaryFullStateMat P hΔt x x_star]
  exact Matrix.reachableSubmoduleUpTo_le_reachableSubmodule _ _ 2

/-- Unconditional 1-step controllability of the reduced velocity subsystem `(A_v, Δt • I)`. -/
theorem isControllable_binaryVelocityMat {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (x x_star : Fin d → ℝ) :
    Matrix.IsControllable (1 + Δt • binaryInteractionBlock P x x_star)
      (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)) := by
  classical
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro w
  have hm := Matrix.mulVec_mem_reachableSubmodule
    (1 + Δt • binaryInteractionBlock P x x_star)
    (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)) (Δt⁻¹ • w)
  rwa [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hΔt, one_smul] at hm

private lemma lqrControlHessian_binaryFull {d : ℕ} (Δt : ℝ)
    (R P_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) :
    Matrix.lqrControlHessian (binaryFullControlMat Δt) R
        (Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin d) _ ℝ) 0 0 P_v) =
      Matrix.lqrControlHessian (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)) R P_v := by
  rw [Matrix.lqrControlHessian_def, Matrix.lqrControlHessian_def, binaryFullControlMat_eq_fromRows,
    Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.fromCols_mul_fromBlocks]
  simp [Matrix.fromCols_mul_fromRows]

private lemma transpose_binaryFullControlMat_mul_fromBlocks_mul_state {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Δt : ℝ) (x x_star : Fin d → ℝ)
    (P_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) :
    (binaryFullControlMat Δt)ᵀ * Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin d) _ ℝ) 0 0 P_v *
        binaryFullStateMat P Δt x x_star =
      Matrix.fromCols 0 ((Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))ᵀ * P_v *
        (1 + Δt • binaryInteractionBlock P x x_star)) := by
  rw [binaryFullControlMat_eq_fromRows, Matrix.transpose_fromRows, Matrix.transpose_zero,
    Matrix.fromCols_mul_fromBlocks, binaryFullStateMat_eq_fromBlocks]
  simp [Matrix.fromCols_mul_fromBlocks]

/-- **Single-Step Block-Upper-Triangular Riccati Reduction**: for `Q = Matrix.fromBlocks 0 0 0 Q_v`,
`Matrix.riccatiStep` on `Matrix.fromBlocks 0 0 0 P_v` preserves the zero blocks and reduces the
velocity block to `Matrix.riccatiStep` on `(1 + Δt • binaryInteractionBlock P x x_star, Δt • 1)`. -/
theorem riccatiStep_binaryFull_eq_fromBlocks {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Δt : ℝ) (x x_star : Fin d → ℝ)
    (Q_v R P_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) :
    Matrix.riccatiStep (binaryFullStateMat P Δt x x_star) (binaryFullControlMat Δt)
        (Matrix.fromBlocks 0 0 0 Q_v) R (Matrix.fromBlocks 0 0 0 P_v) =
      Matrix.fromBlocks 0 0 0
        (Matrix.riccatiStep (1 + Δt • binaryInteractionBlock P x x_star)
          (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)) Q_v R P_v) := by
  classical
  let A_v := (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) +
    Δt • binaryInteractionBlock P x x_star
  let B_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := Δt • 1
  have hAt : (binaryFullStateMat P Δt x x_star)ᵀ =
      Matrix.fromBlocks 1 0 (Δt • 1)ᵀ A_vᵀ := by
    rw [binaryFullStateMat_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero]
  have hPA : Matrix.fromBlocks 0 0 0 P_v * binaryFullStateMat P Δt x x_star =
      Matrix.fromBlocks 0 0 0 (P_v * A_v) := by
    rw [binaryFullStateMat_eq_fromBlocks, Matrix.fromBlocks_multiply]; simp [A_v]
  have hAtPA : (binaryFullStateMat P Δt x x_star)ᵀ * Matrix.fromBlocks 0 0 0 P_v *
      binaryFullStateMat P Δt x x_star = Matrix.fromBlocks 0 0 0 (A_vᵀ * P_v * A_v) := by
    rw [Matrix.mul_assoc, hPA, hAt, Matrix.fromBlocks_multiply]; simp [Matrix.mul_assoc]
  have hAtPB : (binaryFullStateMat P Δt x x_star)ᵀ * Matrix.fromBlocks 0 0 0 P_v *
      binaryFullControlMat Δt = Matrix.fromRows 0 (A_vᵀ * P_v * B_v) := by
    rw [Matrix.mul_assoc, binaryFullControlMat_eq_fromRows, Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hAt, Matrix.fromBlocks_mul_fromRows]
    simp [B_v]
  rw [Matrix.riccatiStep_def, Matrix.riccatiStep_def, lqrControlHessian_binaryFull, hAtPA,
    hAtPB, transpose_binaryFullControlMat_mul_fromBlocks_mul_state, Matrix.fromRows_mul,
    Matrix.zero_mul, Matrix.fromRows_mul_fromCols]
  simp [A_v, B_v, Matrix.fromBlocks_add, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.mul_assoc]

/-- **Block-Upper-Triangular DARE Reduction Theorem**: every zero-initialized Riccati iterate of
the `4d` velocity-penalized binary system reduces identically to `Matrix.fromBlocks 0 0 0` of
the `2d` velocity-subsystem iterate. -/
theorem riccatiIter_binaryFull_eq_fromBlocks {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Δt : ℝ) (x x_star : Fin d → ℝ)
    (Q_v R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (k : ℕ) :
    Matrix.riccatiIter (binaryFullStateMat P Δt x x_star) (binaryFullControlMat Δt)
        (Matrix.fromBlocks 0 0 0 Q_v) R 0 k =
      Matrix.fromBlocks 0 0 0
        (Matrix.riccatiIter (1 + Δt • binaryInteractionBlock P x x_star)
          (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)) Q_v R 0 k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_succ, ih]
    exact riccatiStep_binaryFull_eq_fromBlocks P Δt x x_star Q_v R _

/-- The optimal LQR feedback gain `Matrix.lqrGain` for `Matrix.fromBlocks 0 0 0 P_v` vanishes on
the position block `(x, x_*)` and reduces to the velocity-subsystem gain. -/
theorem lqrGain_binaryFull_eq_fromCols {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Δt : ℝ) (x x_star : Fin d → ℝ)
    (R P_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) :
    Matrix.lqrGain (binaryFullStateMat P Δt x x_star) (binaryFullControlMat Δt) R
        (Matrix.fromBlocks 0 0 0 P_v) =
      Matrix.fromCols 0
        (Matrix.lqrGain (1 + Δt • binaryInteractionBlock P x x_star)
          (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)) R P_v) := by
  classical
  rw [Matrix.lqrGain_def, Matrix.lqrGain_def, lqrControlHessian_binaryFull,
    transpose_binaryFullControlMat_mul_fromBlocks_mul_state, Matrix.mul_fromCols, Matrix.mul_zero]

/-- Block lifting of positive semidefiniteness for `Matrix.fromBlocks 0 0 0 Q_v`. -/
theorem posSemidef_fromBlocks_zero_left {m n : Type*} [Finite m] [Finite n]
    {Q_v : Matrix n n ℝ} (hQ : Q_v.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 Q_v).PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.isHermitian_fromBlocks_iff]
    exact ⟨Matrix.isHermitian_zero, by simp, by simp, hQ.isHermitian⟩
  · rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simpa [Matrix.zero_mulVec] using hQ.dotProduct_mulVec_nonneg (z ∘ Sum.inr)

/-- Every zero-initialized Riccati iterate of the `4d` velocity-penalized binary system is
positive semidefinite when `Q_v.PosSemidef` and `R.PosDef`. -/
theorem posSemidef_riccatiIter_binaryFull {d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Δt : ℝ) (x x_star : Fin d → ℝ)
    {Q_v R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ}
    (hQ : Q_v.PosSemidef) (hR : R.PosDef) (k : ℕ) :
    (Matrix.riccatiIter (binaryFullStateMat P Δt x x_star) (binaryFullControlMat Δt)
      (Matrix.fromBlocks 0 0 0 Q_v) R 0 k).PosSemidef := by
  classical
  exact Matrix.posSemidef_riccatiIter _ _ (posSemidef_fromBlocks_zero_left hQ) hR
    Matrix.PosSemidef.zero k

/-- Pairwise velocity-averaging projection matrix `M` on `Fin 2 × Fin d`. -/
noncomputable def pairAvgProjMat (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.of fun (_, i) (_, j) ↦ if i = j then (1 / 2 : ℝ) else 0
theorem pairAvgProjMat_def (d : ℕ) :
    pairAvgProjMat d = Matrix.of fun (_, i) (_, j) ↦ if i = j then (1 / 2 : ℝ) else 0 := rfl
@[simp, grind =] lemma pairAvgProjMat_apply (d : ℕ) (a b : Fin 2) (i j : Fin d) :
    pairAvgProjMat d (a, i) (b, j) = if i = j then (1 / 2 : ℝ) else 0 := rfl

/-- Symmetry of the pairwise velocity-averaging matrix `pairAvgProjMat d`. -/
theorem isSymm_pairAvgProjMat (d : ℕ) : (pairAvgProjMat d).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp [eq_comm]

/-- Idempotence `M * M = M` of `pairAvgProjMat d`. -/
theorem mul_self_pairAvgProjMat (d : ℕ) :
    pairAvgProjMat d * pairAvgProjMat d = pairAvgProjMat d := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, pairAvgProjMat_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> norm_num

/-- Algebraic simplification `\mathbb{I}_{2d} + Mᵀ M - 2 M = \mathbb{I}_{2d} - M`. -/
theorem consensusQMat_eq_one_sub (d : ℕ) :
    (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) + (pairAvgProjMat d)ᵀ * pairAvgProjMat d -
        (2 : ℝ) • pairAvgProjMat d = 1 - pairAvgProjMat d := by
  rw [(isSymm_pairAvgProjMat d).eq, mul_self_pairAvgProjMat, two_smul]; abel

/-- Quadratic form evaluation of `1 - pairAvgProjMat d` as
`(1 / 2) ∑ i, (z (0, i) - z (1, i))^2`. -/
theorem dotProduct_one_sub_pairAvgProjMat (d : ℕ) (z : Fin 2 × Fin d → ℝ) :
    z ⬝ᵥ ((1 - pairAvgProjMat d) *ᵥ z) =
      (1 / 2 : ℝ) * ∑ i : Fin d, (z (0, i) - z (1, i)) ^ 2 := by
  have hMv : ∀ a : Fin 2, ∀ i : Fin d,
      (pairAvgProjMat d *ᵥ z) (a, i) = (z (0, i) + z (1, i)) / 2 := fun a i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      pairAvgProjMat_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hMv, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive semidefiniteness of `1 - pairAvgProjMat d`. -/
theorem posSemidef_consensusQMat (d : ℕ) : (1 - pairAvgProjMat d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (isSymm_pairAvgProjMat d)))
    fun z ↦ ?_
  rw [star_trivial, dotProduct_one_sub_pairAvgProjMat]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end BinarySystemAndDARE

/-! ### 5. Concrete `d = 2` Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete all-ones affine layer used in `d = 2` non-vacuity witnesses. -/
def unitAffineLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun _ _ ↦ 1
  bias := fun _ ↦ 1

/-- Concrete `9 → 4` LSTM cell (`d = 2`, input `(s, Δt) ∈ ℝ^9`) with all-ones weights and
biases. -/
def witnessCellFinTwo : LSTMCell 9 4 where
  inputLayer := unitAffineLayer 9 4
  candLayer := unitAffineLayer 9 4
  outputLayer := unitAffineLayer 9 4

/-- Concrete `d = 2` hybrid LSTM-ELU network modeling `s'_{v,θ}^{RNN}` (`softplus` LSTM gates
followed by two `elu` hidden layers and a linear output layer). -/
noncomputable def witnessHybridFinTwo : HybridLSTMNet where
  inDim := 9
  hidDim := 4
  outDim := 4
  lstm := witnessCellFinTwo
  lstmAct := Real.softplus
  lstmRecAct := Real.softplus
  head := MixedActChain.cons (unitAffineLayer 4 4) elu
    (MixedActChain.cons (unitAffineLayer 4 4) elu
      (MixedActChain.single (unitAffineLayer 4 4)))

/-- Cucker–Smale pairwise interaction kernel `P(x, x_*) = (1 + ‖x - x_*‖^2)⁻¹`. -/
noncomputable def cuckerSmaleKernel {d : ℕ} (x x_star : Fin d → ℝ) : ℝ :=
  (1 + ∑ i : Fin d, (x i - x_star i) ^ 2)⁻¹

/-- First witness position in `ℝ²`. -/
def witnessPosA : Fin 2 → ℝ := fun i ↦ (i : ℝ) + 1

/-- Second witness position in `ℝ²`. -/
def witnessPosB : Fin 2 → ℝ := fun _ ↦ 0

/-- Pairwise consensus difference operator `(v, v_*) ↦ (v - v_*) / 2` on `ℝ²`. -/
noncomputable def witnessConsensusDiffMat : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i (a, j) ↦ if i = j then (if a = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0

/-- Consensus velocity penalty `Q_v = C_vᵀ C_v` for `d = 2`. -/
noncomputable def witnessConsensusQv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  witnessConsensusDiffMatᵀ * witnessConsensusDiffMat

private lemma unitAffineLayer_eval_pos {m n : ℕ} {x : Fin m → ℝ}
    (hx : ∀ j, 0 ≤ x j) (i : Fin n) : 0 < (unitAffineLayer m n).eval x i := by
  have hsum : 0 ≤ ∑ j : Fin m, (1 : ℝ) * x j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg zero_le_one (hx j)
  simp only [NeuralNetwork.AffineLayer.eval_apply, unitAffineLayer, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  linarith

/-- Non-vacuity witness for `LSTMCell` (`d = 2`, input dimension `9`, hidden dimension `4`). -/
theorem witness_lstmCell_finTwo :
    witnessCellFinTwo.paramCount = 120 ∧
      ContDiff ℝ ⊤ (witnessCellFinTwo.eval Real.tanh Real.sigmoid) ∧
      (∀ x j, |witnessCellFinTwo.eval Real.tanh Real.sigmoid x j| ≤ 1) ∧
      witnessCellFinTwo.eval Real.tanh Real.sigmoid 0 ≠ 0 := by
  refine ⟨by norm_num [witnessCellFinTwo],
    witnessCellFinTwo.contDiff_eval NeuralNetwork.contDiff_tanh contDiff_sigmoid,
    witnessCellFinTwo.abs_eval_tanh_sigmoid_le_one, fun h0 ↦ ?_⟩
  have hj := congrFun h0 (0 : Fin 4)
  simp only [LSTMCell.eval_apply, LSTMCell.evalOutputGate_apply, LSTMCell.evalCell_apply,
    LSTMCell.evalInputGate_apply, LSTMCell.evalCand_apply, NeuralNetwork.AffineLayer.eval_apply,
    Matrix.mulVec_zero, zero_add, Pi.zero_apply, witnessCellFinTwo, unitAffineLayer] at hj
  have hs : 0 < Real.sigmoid 1 := Real.sigmoid_pos 1
  have ht1 : 0 < Real.tanh 1 := by
    simpa [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr zero_lt_one
  have ht2 : 0 < Real.tanh (Real.sigmoid 1 * Real.tanh 1) := by
    simpa [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr (mul_pos hs ht1)
  linarith [mul_pos hs ht2]

/-- Non-vacuity witness for `MixedActFNN`, `MixedActFNN.ofANN`, and `HybridLSTMNet` (`d = 2`). -/
theorem witness_mixedAct_hybrid_finTwo :
    witnessHybridFinTwo.paramCount = 180 ∧
      ContDiff ℝ 1 witnessHybridFinTwo.realize ∧
      witnessHybridFinTwo.headFNN.HasPosDims ∧
      (MixedActFNN.ofANN Real.softplus witnessHybridFinTwo.headFNN.toANN).toANN =
        witnessHybridFinTwo.headFNN.toANN ∧
      witnessHybridFinTwo.realize 0 ≠ 0 := by
  have hhead_cd : witnessHybridFinTwo.headFNN.AllActs (ContDiff ℝ 1) := by
    simp [witnessHybridFinTwo, HybridLSTMNet.headFNN, MixedActFNN.AllActs, contDiff_one_elu]
  have hpos : witnessHybridFinTwo.headFNN.HasPosDims := by
    simp [witnessHybridFinTwo, HybridLSTMNet.headFNN, MixedActFNN.HasPosDims]
  have hpc : witnessHybridFinTwo.paramCount = 180 := by
    rw [HybridLSTMNet.paramCount, HybridLSTMNet.headFNN, MixedActFNN.paramCount_def]
    dsimp only [witnessHybridFinTwo]
    norm_num [witnessCellFinTwo]
  refine ⟨hpc,
    witnessHybridFinTwo.contDiff_realize (contDiff_softplus (k := 1))
      (contDiff_softplus (k := 1)) hhead_cd,
    hpos, MixedActFNN.toANN_ofANN Real.softplus _, fun h0 ↦ ?_⟩
  have hlstm : ∀ j, 0 ≤ witnessCellFinTwo.eval Real.softplus Real.softplus 0 j := fun j ↦ by
    simp only [LSTMCell.eval_apply, LSTMCell.evalOutputGate_apply, LSTMCell.evalCell_apply,
      LSTMCell.evalInputGate_apply, LSTMCell.evalCand_apply]
    exact mul_nonneg (Real.softplus_nonneg _) (Real.softplus_nonneg _)
  have h1 : ∀ j, 0 ≤ fnnLayer elu (unitAffineLayer 4 4)
      (witnessCellFinTwo.eval Real.softplus Real.softplus 0) j := fun j ↦ by
    have hp := unitAffineLayer_eval_pos hlstm j
    rw [fnnLayer_apply, elu_of_pos hp]; exact hp.le
  have h2 : ∀ j, 0 ≤ fnnLayer elu (unitAffineLayer 4 4)
      (fnnLayer elu (unitAffineLayer 4 4)
        (witnessCellFinTwo.eval Real.softplus Real.softplus 0)) j := fun j ↦ by
    have hp := unitAffineLayer_eval_pos h1 j
    rw [fnnLayer_apply, elu_of_pos hp]; exact hp.le
  have hout := unitAffineLayer_eval_pos h2 (0 : Fin 4)
  have hj : witnessHybridFinTwo.realize (0 : Fin 9 → ℝ) (0 : Fin 4) = 0 :=
    congrFun h0 (0 : Fin 4)
  dsimp only [HybridLSTMNet.realize, HybridLSTMNet.headFNN, witnessHybridFinTwo,
    MixedActFNN.realize, MixedActChain.realize] at hj
  exact hout.ne' hj

/-- Non-vacuity witness for `binaryFullStateMat` controllability (`d = 2`, Cucker–Smale kernel,
`Δt = 1 / 10`). -/
theorem witness_binaryFull_controllable_finTwo :
    binaryInteractionBlock (cuckerSmaleKernel (d := 2)) witnessPosA witnessPosB ≠ 0 ∧
      Matrix.reachableSubmoduleUpTo
        (binaryFullStateMat (cuckerSmaleKernel (d := 2)) (1 / 10) witnessPosA witnessPosB)
        (binaryFullControlMat (1 / 10)) 2 = ⊤ ∧
      Matrix.IsControllable
        (binaryFullStateMat (cuckerSmaleKernel (d := 2)) (1 / 10) witnessPosA witnessPosB)
        (binaryFullControlMat (1 / 10)) := by
  have hne : binaryInteractionBlock (cuckerSmaleKernel (d := 2)) witnessPosA witnessPosB ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun h0 (0, 1)) (0, 1)
    simp only [binaryInteractionBlock_apply, ↓reduceIte, cuckerSmaleKernel, witnessPosA,
      witnessPosB, Fin.sum_univ_two, Matrix.zero_apply] at hent
    norm_num at hent
  exact ⟨hne,
    reachableSubmoduleUpTo_two_binaryFullStateMat _ (by norm_num) witnessPosA witnessPosB,
    isControllable_binaryFullStateMat _ (by norm_num) witnessPosA witnessPosB⟩

/-- Non-vacuity witness for block-triangular DARE reduction (`d = 2`, Cucker–Smale kernel,
`Δt = 1 / 10`, consensus velocity penalty `witnessConsensusQv`, and `R = (1 / 100) • 1`). -/
theorem witness_dare_reduction_finTwo :
    let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 100 : ℝ) • 1
    let Q := Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 0 0
      witnessConsensusQv
    Q.PosSemidef ∧
      R.PosDef ∧
      (∀ k : ℕ,
        Matrix.riccatiIter
          (binaryFullStateMat (cuckerSmaleKernel (d := 2)) (1 / 10) witnessPosA witnessPosB)
          (binaryFullControlMat (1 / 10)) Q R 0 k =
          Matrix.fromBlocks 0 0 0
            (Matrix.riccatiIter
              (1 + (1 / 10 : ℝ) •
                binaryInteractionBlock (cuckerSmaleKernel (d := 2)) witnessPosA witnessPosB)
              ((1 / 10 : ℝ) • 1) witnessConsensusQv R 0 k)) ∧
      Matrix.riccatiIter
        (binaryFullStateMat (cuckerSmaleKernel (d := 2)) (1 / 10) witnessPosA witnessPosB)
        (binaryFullControlMat (1 / 10)) Q R 0 1 ≠ 0 := by
  have hQv : witnessConsensusQv.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, witnessConsensusQv,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · rw [witnessConsensusQv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hR : ((1 / 100 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosDef := by
    refine ⟨(Matrix.isHermitian_one).smul (by simp), fun x hx ↦ ?_⟩
    have hinner : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * ((1 / 100 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) _ ℝ)) i j * xj) =
        ∑ i ∈ x.support, (1 / 100 : ℝ) * (x i * x i) := by
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ x.support
      · rw [Finsupp.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun _ ↦ by simp)]
        simp; ring
      · simp [Finsupp.notMem_support_iff.mp hi]
    rw [hinner]
    exact Finset.sum_pos (fun i hi ↦ mul_pos (by norm_num)
      (mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi))) (Finsupp.support_nonempty_iff.mpr hx)
  refine ⟨posSemidef_fromBlocks_zero_left hQv, hR,
    fun k ↦ riccatiIter_binaryFull_eq_fromBlocks _ _ _ _ _ _ k, fun h0 ↦ ?_⟩
  have h1 := congrFun (congrFun h0 (Sum.inr (0, 0))) (Sum.inr (0, 0))
  rw [riccatiIter_binaryFull_eq_fromBlocks] at h1
  simp only [Matrix.fromBlocks_apply₂₂, Matrix.riccatiIter_succ, Matrix.riccatiIter_zero,
    Matrix.riccatiStep_def, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero,
    witnessConsensusQv, witnessConsensusDiffMat, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fin.sum_univ_two] at h1
  norm_num at h1

end Witnesses

end Papers.arxiv_2404_02825
