module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Luca Saluzzi, and Tizian
   Wenzel, "A comparison study of supervised learning techniques for the approximation of high
   dimensional functions and feedback control", arXiv:2402.01402 (v1, 2024-02-02),
   https://arxiv.org/abs/2402.01402. Original paper copyright (c) 2024 Mathias Oster, Luca Saluzzi,
   and Tizian Wenzel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Data.Matrix.Basic

/-!
# Feedforward and Residual Neural Networks, ReLU Nonlinearity, and 16D Benchmark

Lean 4 formalization of feedforward and residual neural network layers, Lipschitz continuity
and zero-weight identity recovery, non-closure under addition of the fixed-width ReLU model class,
and the 16-dimensional benchmark architecture (`797,185` parameters) from Subsections 3.1, 3.4, and
Section 4 of Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of supervised
learning techniques for the approximation of high dimensional functions and feedback control*
(`arXiv:2402.01402v1`).

## Main declarations

* `Papers.arxiv_2402_01402.NeuralNetwork.feedforwardLayerMap`,
  `Papers.arxiv_2402_01402.NeuralNetwork.residualLayerMap`,
  `Papers.arxiv_2402_01402.NeuralNetwork.realizeResidualChain`,
  `Papers.arxiv_2402_01402.NeuralNetwork.euclidWeightCLM`,
  `Papers.arxiv_2402_01402.NeuralNetwork.euclidWeightNNNorm`,
  `Papers.arxiv_2402_01402.NeuralNetwork.continuous_realizeResidualChain`,
  `Papers.arxiv_2402_01402.NeuralNetwork.lipschitzWith_realizeResidualChain`,
  `Papers.arxiv_2402_01402.NeuralNetwork.realizeResidualChain_of_zero`,
  `Papers.arxiv_2402_01402.NeuralNetwork.singleNeuronReluSet`,
  `Papers.arxiv_2402_01402.NeuralNetwork.not_add_closed_singleNeuronReluSet`,
  `Papers.arxiv_2402_01402.NeuralNetwork.benchmark16dANN`,
  `Papers.arxiv_2402_01402.NeuralNetwork.paramCount_benchmark16dANN`,
  `Papers.arxiv_2402_01402.NeuralNetwork.benchmark16dZeroANN`,
  `Papers.arxiv_2402_01402.NeuralNetwork.exists_benchmark16d_ann`.

## Source correspondence

* `main.tex` (`arXiv:2402.01402v1`):
  - Subsection 3.1 (line 294, nonlinearity of neural network model class): `singleNeuronReluSet`,
    `not_add_closed_singleNeuronReluSet`.
  - Subsection 3.4 (`\label{eq:nn_one_layer_mapping}`,
    lines 536–566) and Section 4 (lines 654–656, 711–713, 798–802): `feedforwardLayerMap`
    through `exists_benchmark16d_ann`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_01402.NeuralNetwork

open _root_.NeuralNetwork
open scoped BigOperators NNReal Real Topology

section LayerAndResidualMaps

/-- Single-layer **feedforward neural network mapping** `f_l(x) = σ(W_l x + b_l)` on Euclidean
spaces `EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)`, applying `layer.eval` followed by
coordinatewise scalar activation `σ`. -/
noncomputable def feedforwardLayerMap (σ : ℝ → ℝ) {m n : ℕ} (layer : AffineLayer m n)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (multidimAct σ (layer.eval x.ofLp))

/-- Definitional formula for `NeuralNetwork.feedforwardLayerMap`. -/
theorem feedforwardLayerMap_def (σ : ℝ → ℝ) {m n : ℕ} (layer : AffineLayer m n)
    (x : EuclideanSpace ℝ (Fin m)) :
    feedforwardLayerMap σ layer x = WithLp.toLp 2 (multidimAct σ (layer.eval x.ofLp)) := rfl

@[simp, grind =]
theorem feedforwardLayerMap_apply (σ : ℝ → ℝ) {m n : ℕ} (layer : AffineLayer m n)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    feedforwardLayerMap σ layer x i =
      σ ((Matrix.mulVec layer.weight x.ofLp) i + layer.bias i) := rfl

/-- Single-layer **residual neural network (ResNet) mapping** `f_l(x) = x + σ(W_l x + b_l)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def residualLayerMap (σ : ℝ → ℝ) {d : ℕ} (layer : AffineLayer d d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + feedforwardLayerMap σ layer x

/-- Definitional formula for `NeuralNetwork.residualLayerMap`. -/
theorem residualLayerMap_def (σ : ℝ → ℝ) {d : ℕ} (layer : AffineLayer d d)
    (x : EuclideanSpace ℝ (Fin d)) :
    residualLayerMap σ layer x = x + feedforwardLayerMap σ layer x := rfl

@[simp, grind =]
theorem residualLayerMap_apply (σ : ℝ → ℝ) {d : ℕ} (layer : AffineLayer d d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    residualLayerMap σ layer x i =
      x i + σ ((Matrix.mulVec layer.weight x.ofLp) i + layer.bias i) := rfl

/-- `L`-layer **residual neural network realization** composing `L` consecutive residual blocks
`layers 0, …, layers (L - 1)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def realizeResidualChain (σ : ℝ → ℝ) {d : ℕ} :
    {L : ℕ} → (Fin L → AffineLayer d d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, _, x => x
  | L + 1, layers, x =>
      residualLayerMap σ (layers (Fin.last L))
        (realizeResidualChain σ (fun l : Fin L ↦ layers l.castSucc) x)

@[simp, grind =]
theorem realizeResidualChain_zero (σ : ℝ → ℝ) {d : ℕ} (layers : Fin 0 → AffineLayer d d)
    (x : EuclideanSpace ℝ (Fin d)) :
    realizeResidualChain σ layers x = x := rfl

@[simp, grind =]
theorem realizeResidualChain_succ (σ : ℝ → ℝ) {d L : ℕ}
    (layers : Fin (L + 1) → AffineLayer d d) (x : EuclideanSpace ℝ (Fin d)) :
    realizeResidualChain σ layers x =
      residualLayerMap σ (layers (Fin.last L))
        (realizeResidualChain σ (fun l : Fin L ↦ layers l.castSucc) x) := rfl

/-- A `1`-layer residual chain coincides with `NeuralNetwork.residualLayerMap` on `layers 0`. -/
theorem realizeResidualChain_one (σ : ℝ → ℝ) {d : ℕ} (layers : Fin 1 → AffineLayer d d)
    (x : EuclideanSpace ℝ (Fin d)) :
    realizeResidualChain σ layers x = residualLayerMap σ (layers 0) x := rfl

/-- Continuity of `NeuralNetwork.feedforwardLayerMap` for any continuous scalar activation `σ`. -/
theorem continuous_feedforwardLayerMap {σ : ℝ → ℝ} (hσ : Continuous σ) {m n : ℕ}
    (layer : AffineLayer m n) :
    Continuous (feedforwardLayerMap σ layer) :=
  (PiLp.continuous_toLp 2 _).comp
    ((continuous_multidimAct hσ).comp (layer.continuous_eval.comp (PiLp.continuous_ofLp 2 _)))

/-- Continuity of `NeuralNetwork.residualLayerMap` for any continuous scalar activation `σ`. -/
theorem continuous_residualLayerMap {σ : ℝ → ℝ} (hσ : Continuous σ) {d : ℕ}
    (layer : AffineLayer d d) :
    Continuous (residualLayerMap σ layer) :=
  continuous_id.add (continuous_feedforwardLayerMap hσ layer)

/-- Continuity of an `L`-layer residual network `NeuralNetwork.realizeResidualChain` for any
continuous scalar activation `σ`. -/
theorem continuous_realizeResidualChain {σ : ℝ → ℝ} (hσ : Continuous σ) {d L : ℕ}
    (layers : Fin L → AffineLayer d d) :
    Continuous (realizeResidualChain σ layers) := by
  induction L with
  | zero => exact continuous_id
  | succ k ih =>
    exact (continuous_residualLayerMap hσ (layers (Fin.last k))).comp
      (ih (fun l : Fin k ↦ layers l.castSucc))

private lemma lipschitzWith_euclid_multidimAct {σ : ℝ → ℝ} {Kσ : ℝ≥0} (hσ : LipschitzWith Kσ σ)
    (n : ℕ) :
    LipschitzWith Kσ
      (fun u : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (multidimAct σ u.ofLp)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 (multidimAct σ u.ofLp) - WithLp.toLp 2 (multidimAct σ v.ofLp)‖ ^ 2 ≤
      ((Kσ : ℝ) * ‖u - v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hσ.dist_le_mul (u i) (v i)
    simp only [Real.dist_eq] at hi
    have h1 : ‖(WithLp.toLp 2 (multidimAct σ u.ofLp) -
        WithLp.toLp 2 (multidimAct σ v.ofLp)) i‖ = |σ (u i) - σ (v i)| := by
      simp [Real.norm_eq_abs]
    have h2 : ‖(u - v) i‖ = |u i - v i| := by simp [Real.norm_eq_abs]
    rw [h1, h2, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg Kσ.coe_nonneg (norm_nonneg _))).mp hsq

/-- Continuous linear map `EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)` induced by the
weight matrix of `layer : AffineLayer m n`. -/
noncomputable def euclidWeightCLM {m n : ℕ} (layer : AffineLayer m n) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((Matrix.mulVecLin layer.weight).comp
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap)).toContinuousLinearMap

@[simp, grind =]
theorem ofLp_euclidWeightCLM {m n : ℕ} (layer : AffineLayer m n)
    (x : EuclideanSpace ℝ (Fin m)) :
    (euclidWeightCLM layer x).ofLp = Matrix.mulVec layer.weight x.ofLp := rfl

/-- Euclidean operator norm `‖euclidWeightCLM layer‖₊` of the weight matrix of an affine layer
`layer : AffineLayer m n`. -/
noncomputable def euclidWeightNNNorm {m n : ℕ} (layer : AffineLayer m n) : ℝ≥0 :=
  ‖euclidWeightCLM layer‖₊

/-- Definitional formula for `euclidWeightNNNorm`. -/
theorem euclidWeightNNNorm_def {m n : ℕ} (layer : AffineLayer m n) :
    euclidWeightNNNorm layer = ‖euclidWeightCLM layer‖₊ := rfl

/-- Euclidean Lipschitz bound for `feedforwardLayerMap`: if `σ` is `Kσ`-Lipschitz,
then `feedforwardLayerMap σ layer` is `(Kσ * euclidWeightNNNorm layer)`-Lipschitz. -/
theorem lipschitzWith_feedforwardLayerMap {σ : ℝ → ℝ} {Kσ : ℝ≥0} (hσ : LipschitzWith Kσ σ)
    {m n : ℕ} (layer : AffineLayer m n) :
    LipschitzWith (Kσ * euclidWeightNNNorm layer) (feedforwardLayerMap σ layer) := by
  have haff : LipschitzWith (euclidWeightNNNorm layer)
      (fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (layer.eval x.ofLp)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (layer.eval x.ofLp)) =
        fun x ↦ euclidWeightCLM layer x + WithLp.toLp 2 layer.bias := by
      ext x i
      rfl
    rw [heq, euclidWeightNNNorm_def]
    simpa only [add_zero] using
      (euclidWeightCLM layer).lipschitzWith.add (LipschitzWith.const (WithLp.toLp 2 layer.bias))
  exact (lipschitzWith_euclid_multidimAct hσ n).comp haff

/-- Euclidean Lipschitz bound for `residualLayerMap`: if `σ` is `Kσ`-Lipschitz,
then `residualLayerMap σ layer` is `(1 + Kσ * euclidWeightNNNorm layer)`-Lipschitz. -/
theorem lipschitzWith_residualLayerMap {σ : ℝ → ℝ} {Kσ : ℝ≥0} (hσ : LipschitzWith Kσ σ)
    {d : ℕ} (layer : AffineLayer d d) :
    LipschitzWith (1 + Kσ * euclidWeightNNNorm layer) (residualLayerMap σ layer) :=
  LipschitzWith.id.add (lipschitzWith_feedforwardLayerMap hσ layer)

/-- Euclidean Lipschitz bound for an `L`-layer residual network
`realizeResidualChain`: if `σ` is `Kσ`-Lipschitz, then `realizeResidualChain σ layers`
is Lipschitz with constant `∏ l : Fin L, (1 + Kσ * euclidWeightNNNorm (layers l))`. -/
theorem lipschitzWith_realizeResidualChain {σ : ℝ → ℝ} {Kσ : ℝ≥0} (hσ : LipschitzWith Kσ σ)
    {d L : ℕ} (layers : Fin L → AffineLayer d d) :
    LipschitzWith (∏ l : Fin L, (1 + Kσ * euclidWeightNNNorm (layers l)))
      (realizeResidualChain σ layers) := by
  induction L with
  | zero =>
    change LipschitzWith _ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    simpa only [Finset.univ_eq_empty, Finset.prod_empty] using
      (LipschitzWith.id :
        LipschitzWith 1 (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, mul_comm]
    exact (lipschitzWith_residualLayerMap hσ (layers (Fin.last k))).comp
      (ih (fun l : Fin k ↦ layers l.castSucc))

/-- At zero weights and zero bias with `σ 0 = 0`, a plain feedforward layer collapses identically
to `0`. -/
@[simp]
theorem feedforwardLayerMap_of_zero {σ : ℝ → ℝ} (hσ : σ 0 = 0) {m n : ℕ}
    {layer : AffineLayer m n} (hW : layer.weight = 0) (hb : layer.bias = 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    feedforwardLayerMap σ layer x = 0 := by
  ext i
  simp [feedforwardLayerMap_apply, hW, hb, hσ]

/-- **Identity recovery of a residual block**: at zero weights and zero bias with `σ 0 = 0`,
`residualLayerMap σ layer` is the exact identity map on `EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem residualLayerMap_of_zero {σ : ℝ → ℝ} (hσ : σ 0 = 0) {d : ℕ}
    {layer : AffineLayer d d} (hW : layer.weight = 0) (hb : layer.bias = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    residualLayerMap σ layer x = x := by
  rw [residualLayerMap_def, feedforwardLayerMap_of_zero hσ hW hb, add_zero]

/-- **Identity recovery of an `L`-layer residual network**: at zero weights and zero biases across
all `L` layers when `σ 0 = 0`, `realizeResidualChain σ layers` recovers the exact identity map on
`EuclideanSpace ℝ (Fin d)` at every depth `L`. -/
theorem realizeResidualChain_of_zero {σ : ℝ → ℝ} (hσ : σ 0 = 0) {d L : ℕ}
    {layers : Fin L → AffineLayer d d}
    (hW : ∀ l : Fin L, (layers l).weight = 0) (hb : ∀ l : Fin L, (layers l).bias = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    realizeResidualChain σ layers x = x := by
  induction L with
  | zero => rfl
  | succ k ih =>
    rw [realizeResidualChain_succ,
      ih (fun l ↦ hW l.castSucc) (fun l ↦ hb l.castSucc),
      residualLayerMap_of_zero hσ (hW (Fin.last k)) (hb (Fin.last k))]

end LayerAndResidualMaps

/-! ### 5. Nonlinearity of the Fixed-Width ReLU Model Class -/

section ReluModelClassNonlinearity

/-- Fixed-width (single-hidden-unit) scalar ReLU model class
`{f : ℝ → ℝ | ∃ c w b d : ℝ, ∀ x, f x = c * max (w * x + b) 0 + d}`. -/
def singleNeuronReluSet : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∃ (c w b d : ℝ), ∀ x : ℝ, f x = c * max (w * x + b) 0 + d}

/-- Definitional formula for `NeuralNetwork.singleNeuronReluSet`. -/
theorem singleNeuronReluSet_def :
    singleNeuronReluSet =
      {f : ℝ → ℝ | ∃ (c w b d : ℝ), ∀ x : ℝ, f x = c * max (w * x + b) 0 + d} := rfl

@[simp, grind =]
theorem mem_singleNeuronReluSet_iff {f : ℝ → ℝ} :
    f ∈ singleNeuronReluSet ↔ ∃ (c w b d : ℝ), ∀ x : ℝ, f x = c * max (w * x + b) 0 + d := Iff.rfl

/-- Characterization of `NeuralNetwork.singleNeuronReluSet` via `NeuralNetwork.relu`. -/
theorem mem_singleNeuronReluSet_iff_relu {f : ℝ → ℝ} :
    f ∈ singleNeuronReluSet ↔ ∃ (c w b d : ℝ), ∀ x : ℝ, f x = c * relu (w * x + b) + d := by
  simp_rw [mem_singleNeuronReluSet_iff, relu_def]

/-- `NeuralNetwork.relu` (`x ↦ max x 0`) belongs to `singleNeuronReluSet`. -/
theorem mem_singleNeuronReluSet_relu : relu ∈ singleNeuronReluSet :=
  ⟨1, 1, 0, 0, fun x ↦ by simp [relu_def]⟩

/-- The reflected rectifier `x ↦ relu (-x)` (`x ↦ max (-x) 0`) belongs to `singleNeuronReluSet`. -/
theorem mem_singleNeuronReluSet_relu_neg : (fun x : ℝ ↦ relu (-x)) ∈ singleNeuronReluSet :=
  ⟨1, -1, 0, 0, fun x ↦ by simp [relu_def]⟩

/-- Pointwise sum identity `relu x + relu (-x) = |x|`. -/
theorem relu_add_relu_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  rw [relu_def, relu_def]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, add_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx, zero_add]

/-- The absolute value function `x ↦ |x|` does **not** belong to `singleNeuronReluSet`. -/
theorem abs_notMem_singleNeuronReluSet : (fun x : ℝ ↦ |x|) ∉ singleNeuronReluSet := by
  rintro ⟨c, w, b, d, h⟩
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · let x₁ : ℝ := max 1 (-b / w)
    let x₂ : ℝ := x₁ + 1
    have hx₁_ge : 1 ≤ x₁ := le_max_left 1 (-b / w)
    have hx₁_div : -b / w ≤ x₁ := le_max_right 1 (-b / w)
    have hw_mul : w * x₁ ≤ -b := by
      have hmul := mul_le_mul_of_nonpos_left hx₁_div hw.le
      rwa [mul_div_cancel₀ (-b) hw.ne] at hmul
    have hm₁ : max (w * x₁ + b) 0 = 0 := max_eq_right (by linarith)
    have hm₂ : max (w * x₂ + b) 0 = 0 := max_eq_right (by dsimp [x₂]; linarith)
    have he₁ : |x₁| = c * max (w * x₁ + b) 0 + d := h x₁
    have he₂ : |x₂| = c * max (w * x₂ + b) 0 + d := h x₂
    rw [hm₁, mul_zero, zero_add, abs_of_pos (by linarith)] at he₁
    rw [hm₂, mul_zero, zero_add, abs_of_pos (by dsimp [x₂]; linarith)] at he₂
    dsimp [x₂] at he₂
    linarith
  · have h0 : |(0 : ℝ)| = c * max (0 * 0 + b) 0 + d := h 0
    have h1 : |(1 : ℝ)| = c * max (0 * 1 + b) 0 + d := h 1
    simp only [zero_mul, zero_add, abs_zero, abs_one] at h0 h1
    linarith
  · let x₁ : ℝ := min (-1) (-b / w)
    let x₂ : ℝ := x₁ - 1
    have hx₁_le : x₁ ≤ -1 := min_le_left (-1) (-b / w)
    have hx₁_div : x₁ ≤ -b / w := min_le_right (-1) (-b / w)
    have hw_mul : w * x₁ ≤ -b := by
      have hmul := mul_le_mul_of_nonneg_left hx₁_div hw.le
      rwa [mul_div_cancel₀ (-b) hw.ne'] at hmul
    have hm₁ : max (w * x₁ + b) 0 = 0 := max_eq_right (by linarith)
    have hm₂ : max (w * x₂ + b) 0 = 0 := max_eq_right (by dsimp [x₂]; linarith)
    have he₁ : |x₁| = c * max (w * x₁ + b) 0 + d := h x₁
    have he₂ : |x₂| = c * max (w * x₂ + b) 0 + d := h x₂
    rw [hm₁, mul_zero, zero_add, abs_of_neg (by linarith)] at he₁
    rw [hm₂, mul_zero, zero_add, abs_of_neg (by dsimp [x₂]; linarith)] at he₂
    dsimp [x₂] at he₂
    linarith

/-- **Nonlinearity of the fixed-width ReLU model class**: `{f : ℝ → ℝ | ∃ c w b d, ∀ x, f x =
c * max (w * x + b) 0 + d}` is not closed under addition, witnessed by `(x ↦ max x 0)` and
`(x ↦ max (-x) 0)` whose sum is `x ↦ |x|`. -/
theorem not_add_closed_singleNeuronReluSet :
    ∃ f₁ ∈ ({f : ℝ → ℝ | ∃ (c w b d : ℝ), ∀ x : ℝ, f x = c * max (w * x + b) 0 + d} : Set (ℝ → ℝ)),
      ∃ f₂ ∈ ({f : ℝ → ℝ | ∃ (c w b d : ℝ), ∀ x : ℝ, f x = c * max (w * x + b) 0 + d} :
          Set (ℝ → ℝ)),
        (f₁ + f₂) = (fun x : ℝ ↦ |x|) ∧
        (f₁ + f₂) ∉
          ({f : ℝ → ℝ | ∃ (c w b d : ℝ), ∀ x : ℝ, f x = c * max (w * x + b) 0 + d} :
            Set (ℝ → ℝ)) := by
  refine ⟨relu, mem_singleNeuronReluSet_relu, fun x ↦ relu (-x), mem_singleNeuronReluSet_relu_neg,
    ?_, ?_⟩
  · ext x
    exact relu_add_relu_neg x
  · rw [show (relu + fun x : ℝ ↦ relu (-x)) = (fun x : ℝ ↦ |x|) from funext relu_add_relu_neg]
    exact abs_notMem_singleNeuronReluSet

end ReluModelClassNonlinearity

/-! ### 6. Section 4 16-Dimensional Benchmark Neural Network Architecture (`797,185` DoFs) -/

section BenchmarkArchitecture

/-- Five-layer (`16 → 512 → 512 → 512 → 512 → 1`) feedforward neural network with three hidden
`512 → 512` fully connected layers used in the 16-dimensional benchmark tests of Section 4
(`Tables 1 & 2`), parameterized by its five affine layers. -/
def benchmark16dANN (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) : ANN :=
  ANN.mk 16 1
    (ANNChain.cons L₁
      (ANNChain.cons L₂
        (ANNChain.cons L₃
          (ANNChain.cons L₄
            (ANNChain.single L₅)))))

/-- Definitional formula for `NeuralNetwork.benchmark16dANN`. -/
theorem benchmark16dANN_def (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) :
    benchmark16dANN L₁ L₂ L₃ L₄ L₅ =
      ANN.mk 16 1
        (ANNChain.cons L₁
          (ANNChain.cons L₂
            (ANNChain.cons L₃
              (ANNChain.cons L₄
                (ANNChain.single L₅))))) := rfl

@[simp, grind =]
theorem inDim_benchmark16dANN (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) :
    (benchmark16dANN L₁ L₂ L₃ L₄ L₅).inDim = 16 := rfl

@[simp, grind =]
theorem outDim_benchmark16dANN (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) :
    (benchmark16dANN L₁ L₂ L₃ L₄ L₅).outDim = 1 := rfl

@[simp, grind =]
theorem length_benchmark16dANN (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) :
    (benchmark16dANN L₁ L₂ L₃ L₄ L₅).length = 5 := rfl

/-- Dimension tuple `[16, 512, 512, 512, 512, 1]` of `NeuralNetwork.benchmark16dANN`. -/
@[simp, grind =]
theorem dims_benchmark16dANN (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) :
    (benchmark16dANN L₁ L₂ L₃ L₄ L₅).dims = [16, 512, 512, 512, 512, 1] := rfl

/-- Hidden-layer dimension list `[512, 512, 512, 512]` of `NeuralNetwork.benchmark16dANN`. -/
@[simp, grind =]
theorem hiddenDim_benchmark16dANN (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) :
    (benchmark16dANN L₁ L₂ L₃ L₄ L₅).hiddenDim = [512, 512, 512, 512] := rfl

/-- Every layer dimension of `NeuralNetwork.benchmark16dANN` is strictly positive. -/
theorem hasPosDims_benchmark16dANN (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) :
    (benchmark16dANN L₁ L₂ L₃ L₄ L₅).HasPosDims := by
  rw [ANN.hasPosDims_def, dims_benchmark16dANN]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact scalar parameter count (DoFs) of the Section 4 16-dimensional benchmark neural network:
`512 * 17 + 3 * (512 * 513) + 1 * 513 = 797185` (`Tables 1 & 2`). -/
@[simp, grind =]
theorem paramCount_benchmark16dANN (L₁ : AffineLayer 16 512) (L₂ L₃ L₄ : AffineLayer 512 512)
    (L₅ : AffineLayer 512 1) :
    (benchmark16dANN L₁ L₂ L₃ L₄ L₅).paramCount = 797185 := by
  simp only [benchmark16dANN, ANN.paramCount_mk, ANNChain.paramCount_cons,
    ANNChain.paramCount_single]

/-- Continuity on `EuclideanSpace ℝ (Fin 16)` of the scalar ReLU realization of
`NeuralNetwork.benchmark16dANN`. -/
theorem continuous_realizeEuclidScalar_benchmark16dANN (L₁ : AffineLayer 16 512)
    (L₂ L₃ L₄ : AffineLayer 512 512) (L₅ : AffineLayer 512 1) :
    Continuous ((benchmark16dANN L₁ L₂ L₃ L₄ L₅).realizeEuclidScalar relu rfl rfl) :=
  (benchmark16dANN L₁ L₂ L₃ L₄ L₅).continuous_realizeEuclidScalar continuous_relu rfl rfl

/-- Concrete zero-initialized `NeuralNetwork.ANN` witness for the Section 4 16-dimensional
benchmark architecture `[16, 512, 512, 512, 512, 1]`. -/
def benchmark16dZeroANN : ANN :=
  benchmark16dANN ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩

@[simp, grind =]
theorem dims_benchmark16dZeroANN :
    benchmark16dZeroANN.dims = [16, 512, 512, 512, 512, 1] := rfl

@[simp, grind =]
theorem paramCount_benchmark16dZeroANN :
    benchmark16dZeroANN.paramCount = 797185 :=
  paramCount_benchmark16dANN _ _ _ _ _

/-- Existence witness for the Section 4 benchmark neural network architecture: there exists
`ann : NeuralNetwork.ANN` with `ann.dims = [16, 512, 512, 512, 512, 1]`, strictly positive
layer dimensions, and `ann.paramCount = 797185`. -/
theorem exists_benchmark16d_ann :
    ∃ ann : ANN, ann.dims = [16, 512, 512, 512, 512, 1] ∧
      ann.HasPosDims ∧ ann.paramCount = 797185 :=
  ⟨benchmark16dZeroANN, rfl, hasPosDims_benchmark16dANN _ _ _ _ _,
    paramCount_benchmark16dZeroANN⟩

end BenchmarkArchitecture

end Papers.arxiv_2402_01402.NeuralNetwork
