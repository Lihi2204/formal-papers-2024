module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schuett, "Application of
   Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of
   BESSY II", arXiv:2405.08824 (v1), https://arxiv.org/abs/2405.08824v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.UniversalApproximation
public import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.FinCases

/-!
# Feedforward Neural Networks, Universal Approximation, and Convolutional Layers

This module formalizes the neural network foundations from Section 2.4 of `arXiv:2405.08824v1`:
multi-layer feedforward neural networks with shared hidden scalar activation and affine output
layer, the piecewise positive characterization and non-polynomial continuity properties of the
rectified linear unit (`Real.relu`), the vector-valued general universal approximation theorem on
compact subsets of Euclidean space (both uniform density and explicit `ε`-uniform bounds, together
with their `Real.relu` specializations), single-channel and multi-channel 2D convolutional neural
network layers (componentwise activation, `-∞`-padded `EReal` and real-valued max pooling,
zero-padded 2D/3D discrete convolution, and 2D/3D vector flattening) with continuity guarantees
and multi-layer ReLU histogram encoders, and the worked `5 × 5` max-pooling and convolution
calculations.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_08824.feedforwardMLPSpec`,
  `Papers.arxiv_2405_08824.evalFeedforwardMLP`,
  `Papers.arxiv_2405_08824.continuous_evalFeedforwardMLP`: multi-layer feedforward architecture
  specification on `TauCeti.Neuromanifold.MLPSpec`, Euclidean realization, layerwise recursion, and
  continuity.
* `Papers.arxiv_2405_08824.relu_eq_ite_pos`: piecewise characterization of `Real.relu` matching
  `ψ_relu(x) = x` if `x > 0` and `0` otherwise.
* `Papers.arxiv_2405_08824.general_approximation_dense`,
  `Papers.arxiv_2405_08824.general_approximation_uniform`,
  `Papers.arxiv_2405_08824.relu_general_approximation_dense`,
  `Papers.arxiv_2405_08824.relu_general_approximation_uniform`: universal approximation in
  `C(K, EuclideanSpace ℝ (Fin d_out))` for continuous non-polynomial activations and `Real.relu`.
* `Papers.arxiv_2405_08824.cnnActivation2D`,
  `Papers.arxiv_2405_08824.cnnMaxPool2DEReal`,
  `Papers.arxiv_2405_08824.cnnMaxPool2D`,
  `Papers.arxiv_2405_08824.cnnConv2D`,
  `Papers.arxiv_2405_08824.cnnFlatten2D`: 2D activation, `-∞`-padded `EReal` and `ℝ`-valued max
  pooling, zero-padded 2D convolution, flattening, equivalence, and continuity.
* `Papers.arxiv_2405_08824.cnnActivation3D`,
  `Papers.arxiv_2405_08824.cnnMaxPool3D`,
  `Papers.arxiv_2405_08824.cnnConv3D`,
  `Papers.arxiv_2405_08824.cnnFlatten3D`,
  `Papers.arxiv_2405_08824.cnnValidOutDim`,
  `Papers.arxiv_2405_08824.cnnValidMaxPool2D`,
  `Papers.arxiv_2405_08824.cnnValidConv2D`,
  `Papers.arxiv_2405_08824.cnnValidMaxPool3D`,
  `Papers.arxiv_2405_08824.cnnValidConv3D`,
  `Papers.arxiv_2405_08824.evalHistogramReLUCNN`: multi-channel CNN layers, arbitrary-kernel
  strided valid 2D/3D convolution and max pooling, 3D flattening, and the 4-convolution 2-maxpool
  continuous ReLU CNN feature encoder `Matrix (Fin 51) (Fin 51) ℝ → EuclideanSpace ℝ (Fin 4)`.
* `Papers.arxiv_2405_08824.exampleConvMatrix`,
  `Papers.arxiv_2405_08824.exampleConvWeights`,
  `Papers.arxiv_2405_08824.cnnMaxPool2D_exampleConvMatrix`,
  `Papers.arxiv_2405_08824.cnnConv2D_exampleConvMatrix`: worked `5 × 5` max-pooling and
  convolutional layer evaluations.

## Source correspondence

* Section 2.4 (`main.tex` lines 806–838): feedforward neural networks and ReLU activation.
* Section 2.4 (`main.tex` lines 844–850): general universal
  approximation theorem and ReLU specialization.
* Section 2.4 (`main.tex` lines 856–889), Section 4.2.2 (`main.tex` line
  1866), Section 5.2.2 (`main.tex` lines 2212–2237), and Section
  5.2.3 (`main.tex` line 2312): 2D and multi-channel convolutional neural network layers, valid
  strided layers for arbitrary positive kernels, vector flattening, and the `51 × 51 → ℝ⁴` ReLU
  CNN encoder `cnn_used`.
* Section 2.4 (`main.tex` lines 890–925): worked `5 × 5` max-pooling and
  convolutional example.

## Formalization Notes

* In `main.tex` line 860, the codomain of the final flattening map
  `Φ^{(n)} : ℝ^{d_n, d_n'} → ℝ^{d_{n-1} · d_{n-1}'}` has a subscript discrepancy against
  `ℝ^{d_n · d_n'}` whenever a prior layer alters the spatial dimensions
  (`cnn_flatten_codomain_dim_mismatch`).
-/

public section

namespace Papers.arxiv_2405_08824

open Polynomial TauCeti.Neuromanifold
open scoped Matrix

/-! ### 1. Feedforward Neural Networks and ReLU Activation -/

/-- Multi-layer feedforward neural network architecture of depth `L` with layer widths
`widths : Fin (L + 1) → ℕ` and shared scalar activation `ψ : ℝ → ℝ` on all `L - 1` hidden
layers (leaving the final `L`-th affine transformation unactivated). -/
@[expose] def feedforwardMLPSpec (L : ℕ) (widths : Fin (L + 1) → ℕ) (ψ : ℝ → ℝ) : MLPSpec ℝ L :=
  ⟨widths, fun _ ↦ ψ⟩

theorem feedforwardMLPSpec_def (L : ℕ) (widths : Fin (L + 1) → ℕ) (ψ : ℝ → ℝ) :
    feedforwardMLPSpec L widths ψ = ⟨widths, fun _ ↦ ψ⟩ := by rfl

@[simp, grind =] theorem feedforwardMLPSpec_width (L : ℕ) (widths : Fin (L + 1) → ℕ) (ψ : ℝ → ℝ) :
    (feedforwardMLPSpec L widths ψ).width = widths := by rfl

@[simp, grind =] theorem feedforwardMLPSpec_activation (L : ℕ) (widths : Fin (L + 1) → ℕ)
    (ψ : ℝ → ℝ) (j : Fin (L - 1)) : (feedforwardMLPSpec L widths ψ).activation j = ψ := by rfl

/-- Depth-`2` (single-hidden-layer) `feedforwardMLPSpec` coincides with
`ShallowNetwork.singleHiddenLayerSpec`. -/
theorem feedforwardMLPSpec_two_eq_singleHiddenLayerSpec (d_in M d_out : ℕ) (ψ : ℝ → ℝ) :
    feedforwardMLPSpec 2 ![d_in, M, d_out] ψ =
      ShallowNetwork.singleHiddenLayerSpec d_in M d_out ψ := by rfl

section FeedforwardMLP

variable {L : ℕ} {widths : Fin (L + 1) → ℕ}

/-- Euclidean realization `Φ : ℝ^{d_0} → ℝ^{d_L}` of a depth-`L` feedforward neural network with
layer widths `widths`, hidden activation `ψ`, and weights/biases `θ`. -/
def evalFeedforwardMLP (ψ : ℝ → ℝ) (θ : (feedforwardMLPSpec L widths ψ).Parameters)
    (x : EuclideanSpace ℝ (Fin (widths 0))) : EuclideanSpace ℝ (Fin (widths (Fin.last L))) :=
  WithLp.toLp 2 ((feedforwardMLPSpec L widths ψ).realize θ (WithLp.ofLp x))

theorem evalFeedforwardMLP_def (ψ : ℝ → ℝ) (θ : (feedforwardMLPSpec L widths ψ).Parameters)
    (x : EuclideanSpace ℝ (Fin (widths 0))) :
    evalFeedforwardMLP ψ θ x =
      WithLp.toLp 2 ((feedforwardMLPSpec L widths ψ).realize θ (WithLp.ofLp x)) := by rfl

@[simp, grind =] theorem ofLp_evalFeedforwardMLP (ψ : ℝ → ℝ)
    (θ : (feedforwardMLPSpec L widths ψ).Parameters) (x : EuclideanSpace ℝ (Fin (widths 0))) :
    WithLp.ofLp (evalFeedforwardMLP ψ θ x) =
      (feedforwardMLPSpec L widths ψ).realize θ (WithLp.ofLp x) := by rfl

/-- Intermediate hidden-layer recursion (`i + 1 < L`): the `(i + 1)`-st prefix state applies the
scalar activation `ψ` componentwise to `W^{(i)} x^{(i)} + b^{(i)}`. -/
theorem feedforwardMLPSpec_evalPrefix_succ_of_lt (ψ : ℝ → ℝ)
    (θ : (feedforwardMLPSpec L widths ψ).Parameters) (x : Fin (widths 0) → ℝ)
    (i : Fin L) (hi : i.val + 1 < L) :
    (feedforwardMLPSpec L widths ψ).evalPrefix θ x i.succ =
      fun j ↦ ψ (((θ i).1 *ᵥ (feedforwardMLPSpec L widths ψ).evalPrefix θ x i.castSucc +
        (θ i).2) j) := by
  ext j
  refine (congr_fun ((feedforwardMLPSpec L widths ψ).evalPrefix_succ θ x i) j).trans ?_
  change (feedforwardMLPSpec L widths ψ).layerActivation i
    (((θ i).1 *ᵥ (feedforwardMLPSpec L widths ψ).evalPrefix θ x i.castSucc) j + (θ i).2 j) = _
  rw [(feedforwardMLPSpec L widths ψ).layerActivation_of_lt i hi]; rfl

private lemma continuous_feedforwardMLPSpec_layerActivation {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (i : Fin L) : Continuous ((feedforwardMLPSpec L widths ψ).layerActivation i) := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hi | hi
  · exact (feedforwardMLPSpec L widths ψ).layerActivation_of_lt i hi ▸ hψ
  · exact (feedforwardMLPSpec L widths ψ).layerActivation_of_val_add_one_eq i hi ▸ continuous_id

private lemma continuous_feedforwardMLPSpec_evalPrefix {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (θ : (feedforwardMLPSpec L widths ψ).Parameters) (i : Fin (L + 1)) :
    Continuous (fun x : Fin (widths 0) → ℝ ↦ (feedforwardMLPSpec L widths ψ).evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    have h0 : (fun x : Fin (widths 0) → ℝ ↦
        (feedforwardMLPSpec L widths ψ).evalPrefix θ x 0) = id :=
      funext fun x ↦ (feedforwardMLPSpec L widths ψ).evalPrefix_zero θ x
    exact h0 ▸ continuous_id
  | succ i ih =>
    refine continuous_pi fun j ↦ ?_
    have hstep : (fun x : Fin (widths 0) → ℝ ↦
        (feedforwardMLPSpec L widths ψ).evalPrefix θ x i.succ j) =
        fun x ↦ (feedforwardMLPSpec L widths ψ).layerActivation i
          ((∑ k : Fin (widths i.castSucc),
            (θ i).1 j k * (feedforwardMLPSpec L widths ψ).evalPrefix θ x i.castSucc k) +
            (θ i).2 j) :=
      funext fun x ↦ (congr_fun ((feedforwardMLPSpec L widths ψ).evalPrefix_succ θ x i) j).trans rfl
    rw [hstep]
    exact (continuous_feedforwardMLPSpec_layerActivation hψ i).comp
      ((continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp ih)).add continuous_const)

/-- Every feedforward neural network with continuous scalar activation `ψ : ℝ → ℝ` defines a
continuous map between Euclidean spaces. -/
theorem continuous_evalFeedforwardMLP {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (θ : (feedforwardMLPSpec L widths ψ).Parameters) : Continuous (evalFeedforwardMLP ψ θ) := by
  have heq : (fun x : Fin (widths 0) → ℝ ↦ (feedforwardMLPSpec L widths ψ).realize θ x) =
      fun x ↦ (feedforwardMLPSpec L widths ψ).evalPrefix θ x (Fin.last L) :=
    funext fun x ↦ (feedforwardMLPSpec L widths ψ).realize_def θ x
  have hrealize := heq ▸ continuous_feedforwardMLPSpec_evalPrefix hψ θ (Fin.last L)
  exact (PiLp.continuous_toLp 2 _).comp (hrealize.comp (PiLp.continuous_ofLp 2 _))

/-- Every feedforward neural network with `Real.relu` hidden activation is continuous. -/
theorem continuous_evalFeedforwardMLP_relu
    (θ : (feedforwardMLPSpec L widths Real.relu).Parameters) :
    Continuous (evalFeedforwardMLP Real.relu θ) :=
  continuous_evalFeedforwardMLP Real.continuous_relu θ

end FeedforwardMLP

/-- Final output-layer recursion for depth `L + 1`: the terminal layer `Φ^{(L + 1)}` is purely
affine, mapping the last hidden state `z` to `W^{(L)} *ᵥ z + b^{(L)}`. -/
theorem evalFeedforwardMLP_succ {L : ℕ} {widths : Fin (L + 2) → ℕ} (ψ : ℝ → ℝ)
    (θ : (feedforwardMLPSpec (L + 1) widths ψ).Parameters)
    (x : EuclideanSpace ℝ (Fin (widths 0))) :
    evalFeedforwardMLP ψ θ x =
      WithLp.toLp 2 ((θ (Fin.last L)).1 *ᵥ
        (feedforwardMLPSpec (L + 1) widths ψ).evalPrefix θ (WithLp.ofLp x) (Fin.last L).castSucc +
        (θ (Fin.last L)).2) := by
  rw [evalFeedforwardMLP_def, (feedforwardMLPSpec (L + 1) widths ψ).realize_succ]

/-- A depth-`1` feedforward network (zero hidden layers) is the affine map
`x ↦ W^{(0)} x + b^{(0)}`. -/
theorem evalFeedforwardMLP_depth_one {widths : Fin 2 → ℕ} (ψ : ℝ → ℝ)
    (θ : (feedforwardMLPSpec 1 widths ψ).Parameters) (x : EuclideanSpace ℝ (Fin (widths 0))) :
    evalFeedforwardMLP ψ θ x = WithLp.toLp 2 ((θ 0).1 *ᵥ WithLp.ofLp x + (θ 0).2) := by
  rw [evalFeedforwardMLP_def, (feedforwardMLPSpec 1 widths ψ).realize_depth_one]

/-- Piecewise positive characterization of the rectified linear unit `Real.relu`:
`Real.relu x = x` if `x > 0` and `0` otherwise. -/
theorem relu_eq_ite_pos (x : ℝ) : Real.relu x = if x > 0 then x else 0 := by
  rw [Real.relu_def]; split_ifs with hx
  · exact max_eq_right hx.le
  · exact max_eq_left (not_lt.mp hx)

/-! ### 2. General Universal Approximation Theorem and ReLU Specialization -/

/-- **General Approximation Theorem (uniform density)**: for any compact subset
`K ⊆ EuclideanSpace ℝ (Fin d_in)` and any continuous non-polynomial activation `ψ : ℝ → ℝ`, the
functions on `K` representable by single-hidden-layer feedforward neural networks with activation
`ψ` are dense in `C(K, EuclideanSpace ℝ (Fin d_out))` with respect to uniform convergence. -/
theorem general_approximation_dense {d_in d_out : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hnp : ∀ P : ℝ[X], ∃ t : ℝ, ψ t ≠ P.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K) :
    Dense {g : C(K, EuclideanSpace ℝ (Fin d_out)) |
      ∃ (M : ℕ) (θ : (feedforwardMLPSpec 2 ![d_in, M, d_out] ψ).Parameters),
        ∀ x : K, g x =
          (evalFeedforwardMLP ψ θ (x : EuclideanSpace ℝ (Fin d_in)) :
            EuclideanSpace ℝ (Fin d_out))} := by
  have hset : {g : C(K, EuclideanSpace ℝ (Fin d_out)) |
      ∃ (M : ℕ) (θ : (feedforwardMLPSpec 2 ![d_in, M, d_out] ψ).Parameters),
        ∀ x : K, g x =
          (evalFeedforwardMLP ψ θ (x : EuclideanSpace ℝ (Fin d_in)) :
            EuclideanSpace ℝ (Fin d_out))} =
      {g : C(K, EuclideanSpace ℝ (Fin d_out)) |
        ∃ (M : ℕ) (θ : (ShallowNetwork.singleHiddenLayerSpec d_in M d_out ψ).Parameters),
          ∀ x : K, g x = WithLp.toLp 2
            ((ShallowNetwork.singleHiddenLayerSpec d_in M d_out ψ).realize θ
              (WithLp.ofLp (x : EuclideanSpace ℝ (Fin d_in))))} := by
    ext g
    exact ⟨fun ⟨M, θ, hθ⟩ ↦ ⟨M, θ, fun x ↦ (hθ x).trans (evalFeedforwardMLP_def ψ θ x.1)⟩,
      fun ⟨M, θ, hθ⟩ ↦ ⟨M, θ, fun x ↦ (hθ x).trans (evalFeedforwardMLP_def ψ θ x.1).symm⟩⟩
  exact hset ▸ ShallowNetwork.dense_mlp_realize_of_continuous_not_polynomial hψ hnp hK

/-- **General Approximation Theorem (`ε`-uniform approximation)**: for any compact subset
`K ⊆ EuclideanSpace ℝ (Fin d_in)`, continuous non-polynomial activation `ψ : ℝ → ℝ`, continuous
target `f : C(K, EuclideanSpace ℝ (Fin d_out))`, and tolerance `0 < ε`, there exist a positive
hidden width `0 < M` and single-hidden-layer parameters
`θ : (feedforwardMLPSpec 2 ![d_in, M, d_out] ψ).Parameters` such that both every pointwise
Euclidean error and `sup_{x ∈ K} ‖Φ(x) - f(x)‖` are strictly less than `ε`. -/
theorem general_approximation_uniform {d_in d_out : ℕ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hnp : ∀ P : ℝ[X], ∃ t : ℝ, ψ t ≠ P.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K)
    (f : C(K, EuclideanSpace ℝ (Fin d_out))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (θ : (feedforwardMLPSpec 2 ![d_in, M, d_out] ψ).Parameters),
      let Φ : EuclideanSpace ℝ (Fin d_in) → EuclideanSpace ℝ (Fin d_out) := evalFeedforwardMLP ψ θ
      (∀ x : K, ‖Φ x - f x‖ < ε) ∧
      BddAbove (Set.range fun x : K ↦ ‖Φ x - f x‖) ∧
      sSup (Set.range fun x : K ↦ ‖Φ x - f x‖) < ε := by
  obtain ⟨M, hM, θ, hpt, hbdd, hsup⟩ :=
    ShallowNetwork.exists_mlp_realize_sub_lt_of_continuous_not_polynomial hψ hnp hK f hε
  refine ⟨M, hM, θ, ?_⟩; dsimp only
  have heq : (fun x : EuclideanSpace ℝ (Fin d_in) ↦
      (evalFeedforwardMLP ψ θ x : EuclideanSpace ℝ (Fin d_out))) =
      fun x ↦ WithLp.toLp 2
        ((ShallowNetwork.singleHiddenLayerSpec d_in M d_out ψ).realize θ (WithLp.ofLp x)) :=
    funext fun x ↦ evalFeedforwardMLP_def ψ θ x
  simpa only [heq] using ⟨hpt, hbdd, hsup⟩

/-- `Real.relu` is both continuous and globally non-polynomial on `ℝ`, satisfying the activation
hypotheses of the general universal approximation theorem. -/
theorem continuous_and_not_polynomial_relu :
    Continuous Real.relu ∧ ∀ P : ℝ[X], ∃ t : ℝ, Real.relu t ≠ P.eval t :=
  ⟨Real.continuous_relu, Real.not_polynomial_relu⟩

/-- **ReLU Universal Approximation (uniform density)**: single-hidden-layer feedforward networks
with `Real.relu` activation are uniformly dense in `C(K, EuclideanSpace ℝ (Fin d_out))` on every
compact subset `K ⊆ EuclideanSpace ℝ (Fin d_in)`. -/
theorem relu_general_approximation_dense {d_in d_out : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K) :
    Dense {g : C(K, EuclideanSpace ℝ (Fin d_out)) |
      ∃ (M : ℕ) (θ : (feedforwardMLPSpec 2 ![d_in, M, d_out] Real.relu).Parameters),
        ∀ x : K, g x =
          (evalFeedforwardMLP Real.relu θ (x : EuclideanSpace ℝ (Fin d_in)) :
            EuclideanSpace ℝ (Fin d_out))} :=
  general_approximation_dense Real.continuous_relu Real.not_polynomial_relu hK

/-- **ReLU Universal Approximation (`ε`-uniform bound)**: every continuous map
`f : C(K, EuclideanSpace ℝ (Fin d_out))` on a compact set `K ⊆ EuclideanSpace ℝ (Fin d_in)` can be
approximated within any `0 < ε` in uniform Euclidean norm by a single-hidden-layer `Real.relu`
feedforward network of positive hidden width. -/
theorem relu_general_approximation_uniform {d_in d_out : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K)
    (f : C(K, EuclideanSpace ℝ (Fin d_out))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : 0 < M) (θ : (feedforwardMLPSpec 2 ![d_in, M, d_out] Real.relu).Parameters),
      let Φ : EuclideanSpace ℝ (Fin d_in) → EuclideanSpace ℝ (Fin d_out) :=
        evalFeedforwardMLP Real.relu θ
      (∀ x : K, ‖Φ x - f x‖ < ε) ∧
      BddAbove (Set.range fun x : K ↦ ‖Φ x - f x‖) ∧
      sSup (Set.range fun x : K ↦ ‖Φ x - f x‖) < ε :=
  general_approximation_uniform Real.continuous_relu Real.not_polynomial_relu hK f hε

/-! ### 3. Two-Dimensional Convolutional Neural Network Layers -/

section CNN2D

variable {d d' : ℕ}

/-- Componentwise 2D activation layer applying `ψ : ℝ → ℝ` to each entry of `A ∈ ℝ^{d × d'}`. -/
def cnnActivation2D (ψ : ℝ → ℝ) (A : Matrix (Fin d) (Fin d') ℝ) : Matrix (Fin d) (Fin d') ℝ :=
  Matrix.of fun i j ↦ ψ (A i j)

theorem cnnActivation2D_def (ψ : ℝ → ℝ) (A : Matrix (Fin d) (Fin d') ℝ) :
    cnnActivation2D ψ A = Matrix.of fun i j ↦ ψ (A i j) := by rfl

@[simp, grind =] theorem cnnActivation2D_apply (ψ : ℝ → ℝ) (A : Matrix (Fin d) (Fin d') ℝ)
    (i : Fin d) (j : Fin d') : cnnActivation2D ψ A i j = ψ (A i j) := by rfl

/-- A 2D componentwise activation layer with continuous scalar activation `ψ` is continuous. -/
theorem continuous_cnnActivation2D {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (cnnActivation2D (d := d) (d' := d') ψ) :=
  continuous_matrix fun i j ↦ hψ.comp (continuous_apply_apply i j)

/-- Extended-real boundary-padded matrix lookup returning `(A k l : EReal)` for integer indices
`(k, l)` inside `{0, …, d - 1} × {0, …, d' - 1}` and `⊥` (`-∞`) outside the matrix bounds. -/
noncomputable def cnnBotPad2D (A : Matrix (Fin d) (Fin d') ℝ) (k l : ℤ) : EReal :=
  if h : 0 ≤ k ∧ k < d ∧ 0 ≤ l ∧ l < d' then
    (A ⟨k.toNat, by omega⟩ ⟨l.toNat, by omega⟩ : EReal)
  else ⊥

theorem cnnBotPad2D_def (A : Matrix (Fin d) (Fin d') ℝ) (k l : ℤ) :
    cnnBotPad2D A k l = if h : 0 ≤ k ∧ k < d ∧ 0 ≤ l ∧ l < d' then
      (A ⟨k.toNat, by omega⟩ ⟨l.toNat, by omega⟩ : EReal) else ⊥ := by rfl

@[simp, grind =] theorem cnnBotPad2D_coe (A : Matrix (Fin d) (Fin d') ℝ) (i : Fin d) (j : Fin d') :
    cnnBotPad2D A i.val j.val = (A i j : EReal) := by
  rw [cnnBotPad2D_def]; split_ifs with h
  · rfl
  · exact absurd ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt,
      Int.natCast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩ h

/-- Out-of-bounds lookup for `cnnBotPad2D` evaluates to `⊥` (`-∞`). -/
theorem cnnBotPad2D_of_out (A : Matrix (Fin d) (Fin d') ℝ) {k l : ℤ}
    (h : ¬ (0 ≤ k ∧ k < d ∧ 0 ≤ l ∧ l < d')) : cnnBotPad2D A k l = ⊥ := by
  rw [cnnBotPad2D_def]; split_ifs; rfl

/-- Zero-padded matrix lookup returning `A k l` for integer indices `(k, l)` inside
`{0, …, d - 1} × {0, …, d' - 1}` and `0` outside the matrix bounds. -/
def cnnZeroPad2D (A : Matrix (Fin d) (Fin d') ℝ) (k l : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k < d ∧ 0 ≤ l ∧ l < d' then A ⟨k.toNat, by omega⟩ ⟨l.toNat, by omega⟩ else 0

theorem cnnZeroPad2D_def (A : Matrix (Fin d) (Fin d') ℝ) (k l : ℤ) :
    cnnZeroPad2D A k l = if h : 0 ≤ k ∧ k < d ∧ 0 ≤ l ∧ l < d' then
      A ⟨k.toNat, by omega⟩ ⟨l.toNat, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem cnnZeroPad2D_coe (A : Matrix (Fin d) (Fin d') ℝ) (i : Fin d) (j : Fin d') :
    cnnZeroPad2D A i.val j.val = A i j := by
  rw [cnnZeroPad2D_def]; split_ifs with h
  · rfl
  · exact absurd ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i.isLt,
      Int.natCast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩ h

/-- Out-of-bounds lookup for `cnnZeroPad2D` evaluates to `0`. -/
theorem cnnZeroPad2D_of_out (A : Matrix (Fin d) (Fin d') ℝ) {k l : ℤ}
    (h : ¬ (0 ≤ k ∧ k < d ∧ 0 ≤ l ∧ l < d')) : cnnZeroPad2D A k l = 0 := by
  rw [cnnZeroPad2D_def]; split_ifs; rfl

private lemma continuous_cnnZeroPad2D (k l : ℤ) :
    Continuous (fun A : Matrix (Fin d) (Fin d') ℝ ↦ cnnZeroPad2D A k l) := by
  by_cases h : 0 ≤ k ∧ k < d ∧ 0 ≤ l ∧ l < d'
  · have heq : (fun A : Matrix (Fin d) (Fin d') ℝ ↦ cnnZeroPad2D A k l) =
        fun A ↦ A ⟨k.toNat, by omega⟩ ⟨l.toNat, by omega⟩ := by
      ext A; rw [cnnZeroPad2D_def]; split_ifs; rfl
    exact heq ▸ continuous_apply_apply _ _
  · have heq : (fun A : Matrix (Fin d) (Fin d') ℝ ↦ cnnZeroPad2D A k l) = fun _ ↦ 0 :=
      funext fun A ↦ cnnZeroPad2D_of_out A h
    exact heq ▸ continuous_const

/-- Extended-real 2D max-pooling layer with border offsets `s, s'` and window size
`(2 * r + 1) × (2 * r' + 1)` (`p = 2 * r`, `p' = 2 * r'`), taking the maximum over shifts
`(Δk, Δl) ∈ [-r, r] × [-r', r']` around `(u + s, v + s')` with out-of-bounds entries set to `⊥`
(`-∞`). -/
noncomputable def cnnMaxPool2DEReal (s s' r r' : ℕ) (A : Matrix (Fin d) (Fin d') ℝ) :
    Matrix (Fin (d - 2 * s)) (Fin (d' - 2 * s')) EReal :=
  Matrix.of fun u v ↦
    (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r' : ℤ)) (r' : ℤ)).sup fun δ ↦
      cnnBotPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2)

theorem cnnMaxPool2DEReal_def (s s' r r' : ℕ) (A : Matrix (Fin d) (Fin d') ℝ) :
    cnnMaxPool2DEReal s s' r r' A = Matrix.of fun u v ↦
      (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r' : ℤ)) (r' : ℤ)).sup fun δ ↦
        cnnBotPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) := by rfl

@[simp, grind =] theorem cnnMaxPool2DEReal_apply (s s' r r' : ℕ) (A : Matrix (Fin d) (Fin d') ℝ)
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    cnnMaxPool2DEReal s s' r r' A u v =
      (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r' : ℤ)) (r' : ℤ)).sup fun δ ↦
        cnnBotPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) := by rfl

end CNN2D

/-- Set of window shifts `(Δk, Δl) ∈ [-r, r] × [-r', r']` around output position `(u, v)` whose
shifted coordinates `(u + s + Δk, v + s' + Δl)` lie inside `Fin d × Fin d'`. -/
def cnnInBoundsShifts (d d' s s' r r' : ℕ)
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) : Finset (ℤ × ℤ) :=
  {δ ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r' : ℤ)) (r' : ℤ) |
    0 ≤ (u.val : ℤ) + s + δ.1 ∧ (u.val : ℤ) + s + δ.1 < d ∧
    0 ≤ (v.val : ℤ) + s' + δ.2 ∧ (v.val : ℤ) + s' + δ.2 < d'}

theorem cnnInBoundsShifts_def (d d' s s' r r' : ℕ)
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    cnnInBoundsShifts d d' s s' r r' u v =
      {δ ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r' : ℤ)) (r' : ℤ) |
        0 ≤ (u.val : ℤ) + s + δ.1 ∧ (u.val : ℤ) + s + δ.1 < d ∧
        0 ≤ (v.val : ℤ) + s' + δ.2 ∧ (v.val : ℤ) + s' + δ.2 < d'} := by rfl

@[simp, grind =] theorem mem_cnnInBoundsShifts {d d' s s' r r' : ℕ}
    {u : Fin (d - 2 * s)} {v : Fin (d' - 2 * s')} {δ : ℤ × ℤ} :
    δ ∈ cnnInBoundsShifts d d' s s' r r' u v ↔
      (-(r : ℤ) ≤ δ.1 ∧ δ.1 ≤ r ∧ -(r' : ℤ) ≤ δ.2 ∧ δ.2 ≤ r') ∧
      (0 ≤ (u.val : ℤ) + s + δ.1 ∧ (u.val : ℤ) + s + δ.1 < d ∧
      0 ≤ (v.val : ℤ) + s' + δ.2 ∧ (v.val : ℤ) + s' + δ.2 < d') := by
  simp only [cnnInBoundsShifts_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_assoc]

/-- The center shift `(0, 0)` at `(u + s, v + s')` always lies within the matrix bounds whenever
`u : Fin (d - 2 * s)` and `v : Fin (d' - 2 * s')`. -/
theorem zero_mem_cnnInBoundsShifts (d d' s s' r r' : ℕ)
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    (0, 0) ∈ cnnInBoundsShifts d d' s s' r r' u v := by
  rw [mem_cnnInBoundsShifts]; have := u.isLt; have := v.isLt; omega

/-- The set of in-bounds window shifts around every valid output cell `(u, v)` is nonempty. -/
theorem cnnInBoundsShifts_nonempty (d d' s s' r r' : ℕ)
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    (cnnInBoundsShifts d d' s s' r r' u v).Nonempty :=
  ⟨(0, 0), zero_mem_cnnInBoundsShifts d d' s s' r r' u v⟩

/-- When the half-window radii satisfy `r ≤ s` and `r' ≤ s'`, every shift in
`[-r, r] × [-r', r']` remains inside `Fin d × Fin d'`. -/
theorem cnnInBoundsShifts_eq_product_of_le {d d' s s' r r' : ℕ} (hr : r ≤ s) (hr' : r' ≤ s')
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    cnnInBoundsShifts d d' s s' r r' u v =
      Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r' : ℤ)) (r' : ℤ) := by
  ext δ
  rw [mem_cnnInBoundsShifts, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have := u.isLt; have := v.isLt; omega

section CNN2DOps

variable {d d' : ℕ}

/-- Real-valued 2D max-pooling layer with border offsets `s, s'` and window size
`(2 * r + 1) × (2 * r' + 1)`, taking the finite maximum over all in-bounds window shifts around
`(u + s, v + s')`. -/
noncomputable def cnnMaxPool2D (s s' r r' : ℕ) (A : Matrix (Fin d) (Fin d') ℝ) :
    Matrix (Fin (d - 2 * s)) (Fin (d' - 2 * s')) ℝ :=
  Matrix.of fun u v ↦
    (cnnInBoundsShifts d d' s s' r r' u v).sup'
      (cnnInBoundsShifts_nonempty d d' s s' r r' u v) fun δ ↦
        cnnZeroPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2)

theorem cnnMaxPool2D_def (s s' r r' : ℕ) (A : Matrix (Fin d) (Fin d') ℝ) :
    cnnMaxPool2D s s' r r' A = Matrix.of fun u v ↦
      (cnnInBoundsShifts d d' s s' r r' u v).sup'
        (cnnInBoundsShifts_nonempty d d' s s' r r' u v) fun δ ↦
          cnnZeroPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) := by rfl

@[simp, grind =] theorem cnnMaxPool2D_apply (s s' r r' : ℕ) (A : Matrix (Fin d) (Fin d') ℝ)
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    cnnMaxPool2D s s' r r' A u v =
      (cnnInBoundsShifts d d' s s' r r' u v).sup'
        (cnnInBoundsShifts_nonempty d d' s s' r r' u v) fun δ ↦
          cnnZeroPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) := by rfl

/-- Real-valued max pooling `cnnMaxPool2D` coincides entrywise in `EReal` with the `-∞`-padded
formulation `cnnMaxPool2DEReal`. -/
theorem coe_cnnMaxPool2D_eq_cnnMaxPool2DEReal (s s' r r' : ℕ)
    (A : Matrix (Fin d) (Fin d') ℝ) (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    (cnnMaxPool2D s s' r r' A u v : EReal) = cnnMaxPool2DEReal s s' r r' A u v := by
  rw [cnnMaxPool2D_apply, cnnMaxPool2DEReal_apply]
  have hmono : ∀ a b : ℝ, ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := fun a b ↦ by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (EReal.coe_le_coe_iff.mpr hab)]
    · rw [max_eq_left hba, max_eq_left (EReal.coe_le_coe_iff.mpr hba)]
  rw [Finset.apply_sup'_eq_sup'_comp (cnnInBoundsShifts_nonempty d d' s s' r r' u v) _ hmono]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun δ hδ ↦ ?_
    have hδ' := mem_cnnInBoundsShifts.mp hδ
    have hmem : δ ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r' : ℤ)) (r' : ℤ) := by
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hδ'.1.1, hδ'.1.2.1⟩, ⟨hδ'.1.2.2.1, hδ'.1.2.2.2⟩⟩
    have hin := hδ'.2
    have hpad : ((cnnZeroPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) : ℝ) : EReal) =
        cnnBotPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) := by
      rw [cnnZeroPad2D_def, cnnBotPad2D_def]; split_ifs; rfl
    change ((cnnZeroPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) : ℝ) : EReal) ≤ _
    rw [hpad]
    exact Finset.le_sup
      (f := fun x : ℤ × ℤ ↦ cnnBotPad2D A ((u.val : ℤ) + s + x.1) ((v.val : ℤ) + s' + x.2)) hmem
  · refine Finset.sup_le fun δ hδ ↦ ?_
    by_cases hin : 0 ≤ (u.val : ℤ) + s + δ.1 ∧ (u.val : ℤ) + s + δ.1 < d ∧
        0 ≤ (v.val : ℤ) + s' + δ.2 ∧ (v.val : ℤ) + s' + δ.2 < d'
    · have hmem : δ ∈ cnnInBoundsShifts d d' s s' r r' u v := by
        rw [cnnInBoundsShifts_def, Finset.mem_filter]; exact ⟨hδ, hin⟩
      have hpad : cnnBotPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) =
          ((cnnZeroPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2) : ℝ) : EReal) := by
        rw [cnnBotPad2D_def, cnnZeroPad2D_def]; split_ifs; rfl
      rw [hpad]
      exact Finset.le_sup' (Real.toEReal ∘ fun x : ℤ × ℤ ↦
        cnnZeroPad2D A ((u.val : ℤ) + s + x.1) ((v.val : ℤ) + s' + x.2)) hmem
    · rw [cnnBotPad2D_of_out A hin]; exact bot_le

/-- Boundary-overhang sanity check: max pooling a constant matrix `(i, j) ↦ c` (even for `c < 0`
when the `(2 * r + 1) × (2 * r' + 1)` window overhangs the boundary at `s = 0, s' = 0`) preserves
the constant `c` rather than introducing spurious zeros. -/
theorem cnnMaxPool2D_const (s s' r r' : ℕ) (c : ℝ) :
    cnnMaxPool2D s s' r r' (Matrix.of fun (_ : Fin d) (_ : Fin d') ↦ c) =
      Matrix.of fun (_ : Fin (d - 2 * s)) (_ : Fin (d' - 2 * s')) ↦ c := by
  ext u v; rw [cnnMaxPool2D_apply, Matrix.of_apply]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun δ hδ ↦ ?_
    have hin := (mem_cnnInBoundsShifts.mp hδ).2
    rw [cnnZeroPad2D_def]; split_ifs; simp only [Matrix.of_apply, le_refl]
  · have h0 := zero_mem_cnnInBoundsShifts d d' s s' r r' u v
    have hin := (mem_cnnInBoundsShifts.mp h0).2
    have hc : cnnZeroPad2D (Matrix.of fun (_ : Fin d) (_ : Fin d') ↦ c)
        ((u.val : ℤ) + s + (0, 0).1) ((v.val : ℤ) + s' + (0, 0).2) = c := by
      rw [cnnZeroPad2D_def]
      split_ifs with h
      · rfl
      · exact absurd hin h
    have hle := Finset.le_sup' (fun δ : ℤ × ℤ ↦
      cnnZeroPad2D (Matrix.of fun (_ : Fin d) (_ : Fin d') ↦ c)
        ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2)) h0
    rwa [hc] at hle

private lemma continuous_finset_sup'_real {X ι : Type*} [TopologicalSpace X]
    (S : Finset ι) (hS : S.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x : X ↦ S.sup' hS (fun i ↦ f i x)) := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa only [Finset.cons_empty, Finset.sup'_singleton] using
        hf a (Finset.mem_singleton_self a)
    · have heq : (fun x : X ↦ (Finset.cons a s has).sup' hS (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hs (fun i ↦ f i x)) :=
        funext fun x ↦ Finset.sup'_cons hs _
      exact heq ▸ (hf a (Finset.mem_cons_self a s)).max
        (ih hs fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Every 2D max-pooling layer `cnnMaxPool2D s s' r r'` is continuous on
`Matrix (Fin d) (Fin d') ℝ`. -/
theorem continuous_cnnMaxPool2D (s s' r r' : ℕ) :
    Continuous (cnnMaxPool2D (d := d) (d' := d') s s' r r') :=
  continuous_matrix fun u v ↦
    continuous_finset_sup'_real (cnnInBoundsShifts d d' s s' r r' u v)
      (cnnInBoundsShifts_nonempty d d' s s' r r' u v)
      (fun δ A ↦ cnnZeroPad2D A ((u.val : ℤ) + s + δ.1) ((v.val : ℤ) + s' + δ.2))
      fun _ _ ↦ continuous_cnnZeroPad2D _ _

/-- Single-channel 2D convolutional layer with border offsets `s, s'`, window size
`(2 * r + 1) × (2 * r' + 1)`, kernel weights `W ∈ ℝ^{(2r+1) × (2r'+1)}`, and scalar bias `b ∈ ℝ`,
padding out-of-bounds entries of `A` by `0`. -/
def cnnConv2D (s s' r r' : ℕ) (W : Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ) (b : ℝ)
    (A : Matrix (Fin d) (Fin d') ℝ) : Matrix (Fin (d - 2 * s)) (Fin (d' - 2 * s')) ℝ :=
  Matrix.of fun u v ↦
    b + ∑ a : Fin (2 * r + 1), ∑ c : Fin (2 * r' + 1),
      cnnZeroPad2D A ((u.val : ℤ) + s + a.val - r) ((v.val : ℤ) + s' + c.val - r') * W a c

theorem cnnConv2D_def (s s' r r' : ℕ) (W : Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ) (b : ℝ)
    (A : Matrix (Fin d) (Fin d') ℝ) :
    cnnConv2D s s' r r' W b A = Matrix.of fun u v ↦
      b + ∑ a : Fin (2 * r + 1), ∑ c : Fin (2 * r' + 1),
        cnnZeroPad2D A ((u.val : ℤ) + s + a.val - r) ((v.val : ℤ) + s' + c.val - r') * W a c := by
  rfl

@[simp, grind =] theorem cnnConv2D_apply (s s' r r' : ℕ)
    (W : Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ) (b : ℝ) (A : Matrix (Fin d) (Fin d') ℝ)
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    cnnConv2D s s' r r' W b A u v =
      b + ∑ a : Fin (2 * r + 1), ∑ c : Fin (2 * r' + 1),
        cnnZeroPad2D A ((u.val : ℤ) + s + a.val - r) ((v.val : ℤ) + s' + c.val - r') * W a c := by
  rfl

/-- Decomposition of `cnnConv2D` into scalar bias `b` plus zero-bias 2D convolution. -/
theorem cnnConv2D_eq_add_zero_bias (s s' r r' : ℕ)
    (W : Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ) (b : ℝ) (A : Matrix (Fin d) (Fin d') ℝ)
    (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    cnnConv2D s s' r r' W b A u v = b + cnnConv2D s s' r r' W 0 A u v := by
  simp only [cnnConv2D_apply, zero_add]

/-- Every 2D convolutional layer `cnnConv2D s s' r r' W b` is continuous in the input matrix `A`. -/
theorem continuous_cnnConv2D (s s' r r' : ℕ)
    (W : Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ) (b : ℝ) :
    Continuous (cnnConv2D (d := d) (d' := d') s s' r r' W b) :=
  continuous_matrix fun _ _ ↦ continuous_const.add
    (continuous_finsetSum Finset.univ fun _ _ ↦
      continuous_finsetSum Finset.univ fun _ _ ↦
        (continuous_cnnZeroPad2D _ _).mul continuous_const)

/-- Row-major 2D flattening layer mapping `A ∈ ℝ^{d × d'}` to `EuclideanSpace ℝ (Fin (d * d'))`
via `finProdFinEquiv`. -/
def cnnFlatten2D (A : Matrix (Fin d) (Fin d') ℝ) : EuclideanSpace ℝ (Fin (d * d')) :=
  WithLp.toLp 2 fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem cnnFlatten2D_def (A : Matrix (Fin d) (Fin d') ℝ) :
    cnnFlatten2D A =
      WithLp.toLp 2 fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =] theorem ofLp_cnnFlatten2D_finProdFinEquiv (A : Matrix (Fin d) (Fin d') ℝ)
    (i : Fin d) (j : Fin d') :
    (cnnFlatten2D A).ofLp (finProdFinEquiv (i, j)) = A i j := by
  simp only [cnnFlatten2D_def, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

/-- The 2D flattening map `cnnFlatten2D` is continuous. -/
theorem continuous_cnnFlatten2D : Continuous (cnnFlatten2D (d := d) (d' := d')) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k ↦
      continuous_apply_apply (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

end CNN2DOps

/-! ### 4. Multi-Channel Convolutional Layers, Flattening, and ReLU CNN Encoders -/

section CNN3D

variable {c d d' : ℕ}

/-- Multi-channel componentwise activation layer on `Fin c → Matrix (Fin d) (Fin d') ℝ`. -/
def cnnActivation3D (ψ : ℝ → ℝ) (X : Fin c → Matrix (Fin d) (Fin d') ℝ) :
    Fin c → Matrix (Fin d) (Fin d') ℝ :=
  fun ch ↦ cnnActivation2D ψ (X ch)

theorem cnnActivation3D_def (ψ : ℝ → ℝ) (X : Fin c → Matrix (Fin d) (Fin d') ℝ) :
    cnnActivation3D ψ X = fun ch ↦ cnnActivation2D ψ (X ch) := by rfl

@[simp, grind =] theorem cnnActivation3D_apply (ψ : ℝ → ℝ)
    (X : Fin c → Matrix (Fin d) (Fin d') ℝ) (ch : Fin c) (i : Fin d) (j : Fin d') :
    cnnActivation3D ψ X ch i j = ψ (X ch i j) := by rfl

/-- Multi-channel activation is continuous whenever the scalar activation `ψ` is continuous. -/
theorem continuous_cnnActivation3D {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (cnnActivation3D (c := c) (d := d) (d' := d') ψ) :=
  continuous_pi fun ch ↦ (continuous_cnnActivation2D hψ).comp (continuous_apply ch)

/-- Multi-channel 2D max-pooling layer applying `cnnMaxPool2D s s' r r'` on each channel. -/
noncomputable def cnnMaxPool3D (s s' r r' : ℕ) (X : Fin c → Matrix (Fin d) (Fin d') ℝ) :
    Fin c → Matrix (Fin (d - 2 * s)) (Fin (d' - 2 * s')) ℝ :=
  fun ch ↦ cnnMaxPool2D s s' r r' (X ch)

theorem cnnMaxPool3D_def (s s' r r' : ℕ) (X : Fin c → Matrix (Fin d) (Fin d') ℝ) :
    cnnMaxPool3D s s' r r' X = fun ch ↦ cnnMaxPool2D s s' r r' (X ch) := by rfl

@[simp, grind =] theorem cnnMaxPool3D_apply (s s' r r' : ℕ) (X : Fin c → Matrix (Fin d) (Fin d') ℝ)
    (ch : Fin c) (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    cnnMaxPool3D s s' r r' X ch u v = cnnMaxPool2D s s' r r' (X ch) u v := by rfl

/-- Multi-channel max pooling `cnnMaxPool3D s s' r r'` is continuous. -/
theorem continuous_cnnMaxPool3D (s s' r r' : ℕ) :
    Continuous (cnnMaxPool3D (c := c) (d := d) (d' := d') s s' r r') :=
  continuous_pi fun ch ↦ (continuous_cnnMaxPool2D s s' r r').comp (continuous_apply ch)

/-- Multi-channel flattening map sending `X : Fin c → Matrix (Fin d) (Fin d') ℝ` to
`EuclideanSpace ℝ (Fin (c * (d * d')))`. -/
def cnnFlatten3D (X : Fin c → Matrix (Fin d) (Fin d') ℝ) : EuclideanSpace ℝ (Fin (c * (d * d'))) :=
  WithLp.toLp 2 fun k ↦
    (cnnFlatten2D (X (finProdFinEquiv.symm k).1)).ofLp (finProdFinEquiv.symm k).2

theorem cnnFlatten3D_def (X : Fin c → Matrix (Fin d) (Fin d') ℝ) :
    cnnFlatten3D X = WithLp.toLp 2 fun k ↦
      (cnnFlatten2D (X (finProdFinEquiv.symm k).1)).ofLp (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =] theorem ofLp_cnnFlatten3D_finProdFinEquiv
    (X : Fin c → Matrix (Fin d) (Fin d') ℝ) (ch : Fin c) (i : Fin d) (j : Fin d') :
    (cnnFlatten3D X).ofLp (finProdFinEquiv (ch, finProdFinEquiv (i, j))) = X ch i j := by
  simp only [cnnFlatten3D_def, WithLp.ofLp_toLp, Equiv.symm_apply_apply,
    ofLp_cnnFlatten2D_finProdFinEquiv]

/-- The 3D multi-channel flattening map `cnnFlatten3D` is continuous. -/
theorem continuous_cnnFlatten3D : Continuous (cnnFlatten3D (c := c) (d := d) (d' := d')) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    (continuous_apply (finProdFinEquiv.symm k).2).comp
      ((PiLp.continuous_ofLp 2 _).comp
        (continuous_cnnFlatten2D.comp (continuous_apply (finProdFinEquiv.symm k).1))))

end CNN3D

/-- Multi-channel 2D convolutional layer mapping `c_in` input channels to `c_out` output channels
by summing 2D convolutions over all input channels for each output channel `o : Fin c_out` and
adding per-channel bias `b o`. -/
def cnnConv3D {c_in c_out d d' : ℕ} (s s' r r' : ℕ)
    (W : Fin c_out → Fin c_in → Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ)
    (b : Fin c_out → ℝ) (X : Fin c_in → Matrix (Fin d) (Fin d') ℝ) :
    Fin c_out → Matrix (Fin (d - 2 * s)) (Fin (d' - 2 * s')) ℝ :=
  fun o ↦ Matrix.of fun u v ↦ b o + ∑ ch : Fin c_in, cnnConv2D s s' r r' (W o ch) 0 (X ch) u v

theorem cnnConv3D_def {c_in c_out d d' : ℕ} (s s' r r' : ℕ)
    (W : Fin c_out → Fin c_in → Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ)
    (b : Fin c_out → ℝ) (X : Fin c_in → Matrix (Fin d) (Fin d') ℝ) :
    cnnConv3D s s' r r' W b X =
      fun o ↦ Matrix.of fun u v ↦
        b o + ∑ ch : Fin c_in, cnnConv2D s s' r r' (W o ch) 0 (X ch) u v := by rfl

@[simp, grind =] theorem cnnConv3D_apply {c_in c_out d d' : ℕ} (s s' r r' : ℕ)
    (W : Fin c_out → Fin c_in → Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ)
    (b : Fin c_out → ℝ) (X : Fin c_in → Matrix (Fin d) (Fin d') ℝ)
    (o : Fin c_out) (u : Fin (d - 2 * s)) (v : Fin (d' - 2 * s')) :
    cnnConv3D s s' r r' W b X o u v =
      b o + ∑ ch : Fin c_in, cnnConv2D s s' r r' (W o ch) 0 (X ch) u v := by rfl

/-- On a single input channel (`c_in = 1`), `cnnConv3D` applies an independent `cnnConv2D` kernel
`W o 0` with bias `b o` for each output channel `o : Fin c_out`. -/
theorem cnnConv3D_single_input {c_out d d' : ℕ} (s s' r r' : ℕ)
    (W : Fin c_out → Fin 1 → Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ)
    (b : Fin c_out → ℝ) (A : Matrix (Fin d) (Fin d') ℝ) (o : Fin c_out) :
    cnnConv3D s s' r r' W b (fun _ : Fin 1 ↦ A) o = cnnConv2D s s' r r' (W o 0) (b o) A := by
  ext u v; rw [cnnConv3D_apply, Fin.sum_univ_one, ← cnnConv2D_eq_add_zero_bias]

/-- Multi-channel convolution `cnnConv3D s s' r r' W b` is continuous. -/
theorem continuous_cnnConv3D {c_in c_out d d' : ℕ} (s s' r r' : ℕ)
    (W : Fin c_out → Fin c_in → Matrix (Fin (2 * r + 1)) (Fin (2 * r' + 1)) ℝ)
    (b : Fin c_out → ℝ) :
    Continuous (cnnConv3D (c_in := c_in) (c_out := c_out) (d := d) (d' := d') s s' r r' W b) :=
  continuous_pi fun o ↦ continuous_matrix fun u v ↦ continuous_const.add
    (continuous_finsetSum Finset.univ fun ch _ ↦
      (continuous_apply_apply u v).comp
        ((continuous_cnnConv2D s s' r r' (W o ch) 0).comp (continuous_apply ch)))

/-- Valid strided output spatial dimension `⌊(d - k) / s⌋ + 1` when `k ≤ d`, `0 < k`, and
`0 < s`, and `0` otherwise. -/
@[expose] def cnnValidOutDim (d k s : ℕ) : ℕ :=
  if k ≤ d ∧ 0 < k ∧ 0 < s then (d - k) / s + 1 else 0

theorem cnnValidOutDim_def (d k s : ℕ) :
    cnnValidOutDim d k s = if k ≤ d ∧ 0 < k ∧ 0 < s then (d - k) / s + 1 else 0 := by rfl

@[simp, grind =] theorem cnnValidOutDim_of_pos {d k s : ℕ} (hkd : k ≤ d) (hk : 0 < k)
    (hs : 0 < s) : cnnValidOutDim d k s = (d - k) / s + 1 := by
  simp [cnnValidOutDim, hkd, hk, hs]

/-- In-bounds index lemma `s * u + a < d` for valid strided convolution and pooling windows. -/
theorem cnnValidIndex_lt {d k s : ℕ} (u : Fin (cnnValidOutDim d k s)) (a : Fin k) :
    s * u.val + a.val < d := by
  by_cases h : k ≤ d ∧ 0 < k ∧ 0 < s
  · have hu : u.val < (d - k) / s + 1 := by simpa [cnnValidOutDim, h] using u.isLt
    have hmul : s * u.val ≤ d - k :=
      (Nat.mul_le_mul_left s (Nat.lt_succ_iff.mp hu)).trans
        (Nat.mul_comm s _ ▸ Nat.div_mul_le_self (d - k) s)
    omega
  · have hu0 : u.val < 0 := by simpa [cnnValidOutDim, h] using u.isLt
    omega

/-- Nonemptiness of the valid pooling kernel window whenever the output spatial grid is nonempty. -/
theorem cnnValidWindow_nonempty {d d' kH kW sH sW : ℕ}
    (u : Fin (cnnValidOutDim d kH sH)) (v : Fin (cnnValidOutDim d' kW sW)) :
    (Finset.univ : Finset (Fin kH × Fin kW)).Nonempty := by
  have hu : 0 < cnnValidOutDim d kH sH := Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  have hv : 0 < cnnValidOutDim d' kW sW := Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
  have hkH : 0 < kH := by by_contra h0; simp [cnnValidOutDim, h0] at hu
  have hkW : 0 < kW := by by_contra h0; simp [cnnValidOutDim, h0] at hv
  exact ⟨(⟨0, hkH⟩, ⟨0, hkW⟩), Finset.mem_univ _⟩

/-- Valid strided 2D max-pooling layer with kernel size `kH × kW` and strides `(sH, sW)`,
supporting both even and odd window sizes. -/
noncomputable def cnnValidMaxPool2D {d d' : ℕ} (kH kW sH sW : ℕ)
    (A : Matrix (Fin d) (Fin d') ℝ) :
    Matrix (Fin (cnnValidOutDim d kH sH)) (Fin (cnnValidOutDim d' kW sW)) ℝ :=
  Matrix.of fun u v ↦
    Finset.univ.sup' (cnnValidWindow_nonempty u v) fun δ : Fin kH × Fin kW ↦
      A ⟨sH * u.val + δ.1.val, cnnValidIndex_lt u δ.1⟩
        ⟨sW * v.val + δ.2.val, cnnValidIndex_lt v δ.2⟩

theorem cnnValidMaxPool2D_def {d d' : ℕ} (kH kW sH sW : ℕ) (A : Matrix (Fin d) (Fin d') ℝ) :
    cnnValidMaxPool2D kH kW sH sW A = Matrix.of fun u v ↦
      Finset.univ.sup' (cnnValidWindow_nonempty u v) fun δ : Fin kH × Fin kW ↦
        A ⟨sH * u.val + δ.1.val, cnnValidIndex_lt u δ.1⟩
          ⟨sW * v.val + δ.2.val, cnnValidIndex_lt v δ.2⟩ := by rfl

@[simp, grind =] theorem cnnValidMaxPool2D_apply {d d' : ℕ} (kH kW sH sW : ℕ)
    (A : Matrix (Fin d) (Fin d') ℝ)
    (u : Fin (cnnValidOutDim d kH sH)) (v : Fin (cnnValidOutDim d' kW sW)) :
    cnnValidMaxPool2D kH kW sH sW A u v =
      Finset.univ.sup' (cnnValidWindow_nonempty u v) fun δ : Fin kH × Fin kW ↦
        A ⟨sH * u.val + δ.1.val, cnnValidIndex_lt u δ.1⟩
          ⟨sW * v.val + δ.2.val, cnnValidIndex_lt v δ.2⟩ := by rfl

/-- Valid strided 2D max pooling `cnnValidMaxPool2D` is continuous. -/
theorem continuous_cnnValidMaxPool2D {d d' : ℕ} (kH kW sH sW : ℕ) :
    Continuous (cnnValidMaxPool2D (d := d) (d' := d') kH kW sH sW) :=
  continuous_matrix fun u v ↦
    continuous_finset_sup'_real Finset.univ (cnnValidWindow_nonempty u v)
      (fun δ (A : Matrix (Fin d) (Fin d') ℝ) ↦ A ⟨sH * u.val + δ.1.val, cnnValidIndex_lt u δ.1⟩
        ⟨sW * v.val + δ.2.val, cnnValidIndex_lt v δ.2⟩)
      fun _ _ ↦ continuous_apply_apply _ _

/-- Valid strided 2D convolutional layer with kernel size `kH × kW`, strides `(sH, sW)`,
kernel weights `W`, and scalar bias `b` (no zero-padding). -/
def cnnValidConv2D {d d' : ℕ} (kH kW sH sW : ℕ) (W : Matrix (Fin kH) (Fin kW) ℝ) (b : ℝ)
    (A : Matrix (Fin d) (Fin d') ℝ) :
    Matrix (Fin (cnnValidOutDim d kH sH)) (Fin (cnnValidOutDim d' kW sW)) ℝ :=
  Matrix.of fun u v ↦
    b + ∑ a : Fin kH, ∑ c : Fin kW,
      A ⟨sH * u.val + a.val, cnnValidIndex_lt u a⟩
        ⟨sW * v.val + c.val, cnnValidIndex_lt v c⟩ * W a c

theorem cnnValidConv2D_def {d d' : ℕ} (kH kW sH sW : ℕ) (W : Matrix (Fin kH) (Fin kW) ℝ)
    (b : ℝ) (A : Matrix (Fin d) (Fin d') ℝ) :
    cnnValidConv2D kH kW sH sW W b A = Matrix.of fun u v ↦
      b + ∑ a : Fin kH, ∑ c : Fin kW,
        A ⟨sH * u.val + a.val, cnnValidIndex_lt u a⟩
          ⟨sW * v.val + c.val, cnnValidIndex_lt v c⟩ * W a c := by rfl

@[simp, grind =] theorem cnnValidConv2D_apply {d d' : ℕ} (kH kW sH sW : ℕ)
    (W : Matrix (Fin kH) (Fin kW) ℝ) (b : ℝ) (A : Matrix (Fin d) (Fin d') ℝ)
    (u : Fin (cnnValidOutDim d kH sH)) (v : Fin (cnnValidOutDim d' kW sW)) :
    cnnValidConv2D kH kW sH sW W b A u v =
      b + ∑ a : Fin kH, ∑ c : Fin kW,
        A ⟨sH * u.val + a.val, cnnValidIndex_lt u a⟩
          ⟨sW * v.val + c.val, cnnValidIndex_lt v c⟩ * W a c := by rfl

/-- Valid strided 2D convolution `cnnValidConv2D` is continuous in the input matrix `A`. -/
theorem continuous_cnnValidConv2D {d d' : ℕ} (kH kW sH sW : ℕ)
    (W : Matrix (Fin kH) (Fin kW) ℝ) (b : ℝ) :
    Continuous (cnnValidConv2D (d := d) (d' := d') kH kW sH sW W b) :=
  continuous_matrix fun u v ↦ continuous_const.add
    (continuous_finsetSum Finset.univ fun a _ ↦
      continuous_finsetSum Finset.univ fun c _ ↦
        (continuous_apply_apply (⟨sH * u.val + a.val, cnnValidIndex_lt u a⟩ : Fin d)
          (⟨sW * v.val + c.val, cnnValidIndex_lt v c⟩ : Fin d')).mul continuous_const)

/-- Multi-channel valid strided 2D max-pooling layer applying `cnnValidMaxPool2D` per channel. -/
noncomputable def cnnValidMaxPool3D {c d d' : ℕ} (kH kW sH sW : ℕ)
    (X : Fin c → Matrix (Fin d) (Fin d') ℝ) :
    Fin c → Matrix (Fin (cnnValidOutDim d kH sH)) (Fin (cnnValidOutDim d' kW sW)) ℝ :=
  fun ch ↦ cnnValidMaxPool2D kH kW sH sW (X ch)

theorem cnnValidMaxPool3D_def {c d d' : ℕ} (kH kW sH sW : ℕ)
    (X : Fin c → Matrix (Fin d) (Fin d') ℝ) :
    cnnValidMaxPool3D kH kW sH sW X = fun ch ↦ cnnValidMaxPool2D kH kW sH sW (X ch) := by rfl

@[simp, grind =] theorem cnnValidMaxPool3D_apply {c d d' : ℕ} (kH kW sH sW : ℕ)
    (X : Fin c → Matrix (Fin d) (Fin d') ℝ) (ch : Fin c)
    (u : Fin (cnnValidOutDim d kH sH)) (v : Fin (cnnValidOutDim d' kW sW)) :
    cnnValidMaxPool3D kH kW sH sW X ch u v = cnnValidMaxPool2D kH kW sH sW (X ch) u v := by rfl

/-- Multi-channel valid strided max pooling `cnnValidMaxPool3D` is continuous. -/
theorem continuous_cnnValidMaxPool3D {c d d' : ℕ} (kH kW sH sW : ℕ) :
    Continuous (cnnValidMaxPool3D (c := c) (d := d) (d' := d') kH kW sH sW) :=
  continuous_pi fun ch ↦ (continuous_cnnValidMaxPool2D kH kW sH sW).comp (continuous_apply ch)

/-- Multi-channel valid strided 2D convolutional layer mapping `c_in` input channels to `c_out`
output channels with kernel size `kH × kW` and strides `(sH, sW)`. -/
def cnnValidConv3D {c_in c_out d d' : ℕ} (kH kW sH sW : ℕ)
    (W : Fin c_out → Fin c_in → Matrix (Fin kH) (Fin kW) ℝ) (b : Fin c_out → ℝ)
    (X : Fin c_in → Matrix (Fin d) (Fin d') ℝ) :
    Fin c_out → Matrix (Fin (cnnValidOutDim d kH sH)) (Fin (cnnValidOutDim d' kW sW)) ℝ :=
  fun o ↦ Matrix.of fun u v ↦
    b o + ∑ ch : Fin c_in, cnnValidConv2D kH kW sH sW (W o ch) 0 (X ch) u v

theorem cnnValidConv3D_def {c_in c_out d d' : ℕ} (kH kW sH sW : ℕ)
    (W : Fin c_out → Fin c_in → Matrix (Fin kH) (Fin kW) ℝ) (b : Fin c_out → ℝ)
    (X : Fin c_in → Matrix (Fin d) (Fin d') ℝ) :
    cnnValidConv3D kH kW sH sW W b X = fun o ↦ Matrix.of fun u v ↦
      b o + ∑ ch : Fin c_in, cnnValidConv2D kH kW sH sW (W o ch) 0 (X ch) u v := by rfl

@[simp, grind =] theorem cnnValidConv3D_apply {c_in c_out d d' : ℕ} (kH kW sH sW : ℕ)
    (W : Fin c_out → Fin c_in → Matrix (Fin kH) (Fin kW) ℝ) (b : Fin c_out → ℝ)
    (X : Fin c_in → Matrix (Fin d) (Fin d') ℝ) (o : Fin c_out)
    (u : Fin (cnnValidOutDim d kH sH)) (v : Fin (cnnValidOutDim d' kW sW)) :
    cnnValidConv3D kH kW sH sW W b X o u v =
      b o + ∑ ch : Fin c_in, cnnValidConv2D kH kW sH sW (W o ch) 0 (X ch) u v := by rfl

/-- Multi-channel valid strided convolution `cnnValidConv3D` is continuous. -/
theorem continuous_cnnValidConv3D {c_in c_out d d' : ℕ} (kH kW sH sW : ℕ)
    (W : Fin c_out → Fin c_in → Matrix (Fin kH) (Fin kW) ℝ) (b : Fin c_out → ℝ) :
    Continuous
      (cnnValidConv3D (c_in := c_in) (c_out := c_out) (d := d) (d' := d') kH kW sH sW W b) :=
  continuous_pi fun o ↦ continuous_matrix fun u v ↦ continuous_const.add
    (continuous_finsetSum Finset.univ fun ch _ ↦
      (continuous_apply_apply u v).comp
        ((continuous_cnnValidConv2D kH kW sH sW (W o ch) 0).comp (continuous_apply ch)))

/-- Spatial dimensions across the six valid conv/pool stages of `cnn_used`:
`(1, 51, 51) → (8, 23, 23) → (8, 11, 11) → (4, 9, 9) → (4, 4, 4) → (4, 3, 3) → (2, 2, 2) → 8`. -/
theorem cnn_used_layer_dims :
    cnnValidOutDim 51 6 2 = 23 ∧ cnnValidOutDim 23 2 2 = 11 ∧
    cnnValidOutDim 11 3 1 = 9 ∧ cnnValidOutDim 9 2 2 = 4 ∧
    cnnValidOutDim 4 2 1 = 3 ∧ cnnValidOutDim 3 2 1 = 2 ∧ 2 * (2 * 2) = 8 := by
  decide

/-- Counterexample to the literal `ℝ^{d_n, d_n'} → ℝ^{d_{n-1} · d_{n-1}'}` flattening codomain
in `\label{defn_cnn}` (`main.tex` line 860): a `3 × 3` matrix (from `ex:convNN`) cannot flatten
bijectively into `ℝ^{5 · 5}` (`Fin 3 × Fin 3 ≃ Fin (5 * 5)` is empty). -/
theorem cnn_flatten_codomain_dim_mismatch :
    IsEmpty (Fin 3 × Fin 3 ≃ Fin (5 * 5)) := by
  refine ⟨fun e ↦ ?_⟩
  have h := Fintype.card_congr e
  simp at h

/-- Exact `cnn_used` 4-convolution, 2-maxpool ReLU CNN encoder from `\label{code:cnn_structure}`
(`main.tex` lines 2212–2237, 2312):
`Conv2d(1,8,k=6,s=2) → ReLU → MaxPool2d(2) → Conv2d(8,4,k=3,s=1) → ReLU → MaxPool2d(2) →`
`Conv2d(4,4,k=2,s=1) → ReLU → Conv2d(4,2,k=2,s=1) → ReLU → Flatten(8) → Linear(8,4)`
mapping `51 × 51` electron histograms to `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def evalHistogramReLUCNN
    (W₁ : Fin 8 → Fin 1 → Matrix (Fin 6) (Fin 6) ℝ) (b₁ : Fin 8 → ℝ)
    (W₂ : Fin 4 → Fin 8 → Matrix (Fin 3) (Fin 3) ℝ) (b₂ : Fin 4 → ℝ)
    (W₃ : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₃ : Fin 4 → ℝ)
    (W₄ : Fin 2 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₄ : Fin 2 → ℝ)
    (θ_out : (feedforwardMLPSpec 1 ![2 * (2 * 2), 4] Real.relu).Parameters)
    (H : Matrix (Fin 51) (Fin 51) ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let X₁ := cnnValidMaxPool3D 2 2 2 2
    (cnnActivation3D Real.relu (cnnValidConv3D 6 6 2 2 W₁ b₁ (fun _ : Fin 1 ↦ H)))
  let X₂ := cnnValidMaxPool3D 2 2 2 2 (cnnActivation3D Real.relu (cnnValidConv3D 3 3 1 1 W₂ b₂ X₁))
  let X₃ := cnnActivation3D Real.relu (cnnValidConv3D 2 2 1 1 W₃ b₃ X₂)
  let X₄ := cnnActivation3D Real.relu (cnnValidConv3D 2 2 1 1 W₄ b₄ X₃)
  (evalFeedforwardMLP Real.relu θ_out (cnnFlatten3D X₄) : EuclideanSpace ℝ (Fin 4))

theorem evalHistogramReLUCNN_def
    (W₁ : Fin 8 → Fin 1 → Matrix (Fin 6) (Fin 6) ℝ) (b₁ : Fin 8 → ℝ)
    (W₂ : Fin 4 → Fin 8 → Matrix (Fin 3) (Fin 3) ℝ) (b₂ : Fin 4 → ℝ)
    (W₃ : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₃ : Fin 4 → ℝ)
    (W₄ : Fin 2 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₄ : Fin 2 → ℝ)
    (θ_out : (feedforwardMLPSpec 1 ![2 * (2 * 2), 4] Real.relu).Parameters)
    (H : Matrix (Fin 51) (Fin 51) ℝ) :
    evalHistogramReLUCNN W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄ θ_out H =
      (evalFeedforwardMLP Real.relu θ_out (cnnFlatten3D
        (cnnActivation3D Real.relu (cnnValidConv3D 2 2 1 1 W₄ b₄
          (cnnActivation3D Real.relu (cnnValidConv3D 2 2 1 1 W₃ b₃
            (cnnValidMaxPool3D 2 2 2 2 (cnnActivation3D Real.relu (cnnValidConv3D 3 3 1 1 W₂ b₂
              (cnnValidMaxPool3D 2 2 2 2 (cnnActivation3D Real.relu
                (cnnValidConv3D 6 6 2 2 W₁ b₁ (fun _ : Fin 1 ↦ H)))))))))))) :
        EuclideanSpace ℝ (Fin 4)) := by rfl

/-- The `51 × 51 → ℝ⁴` ReLU convolutional histogram encoder `evalHistogramReLUCNN` matching
`\label{code:cnn_structure}` is continuous. -/
theorem continuous_evalHistogramReLUCNN
    (W₁ : Fin 8 → Fin 1 → Matrix (Fin 6) (Fin 6) ℝ) (b₁ : Fin 8 → ℝ)
    (W₂ : Fin 4 → Fin 8 → Matrix (Fin 3) (Fin 3) ℝ) (b₂ : Fin 4 → ℝ)
    (W₃ : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₃ : Fin 4 → ℝ)
    (W₄ : Fin 2 → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b₄ : Fin 2 → ℝ)
    (θ_out : (feedforwardMLPSpec 1 ![2 * (2 * 2), 4] Real.relu).Parameters) :
    Continuous (evalHistogramReLUCNN W₁ b₁ W₂ b₂ W₃ b₃ W₄ b₄ θ_out) := by
  have hlift : Continuous (fun H : Matrix (Fin 51) (Fin 51) ℝ ↦ fun _ : Fin 1 ↦ H) :=
    continuous_pi fun _ ↦ continuous_id
  have h₁ := (continuous_cnnValidMaxPool3D 2 2 2 2).comp
    ((continuous_cnnActivation3D Real.continuous_relu).comp
      ((continuous_cnnValidConv3D 6 6 2 2 W₁ b₁).comp hlift))
  have h₂ := (continuous_cnnValidMaxPool3D 2 2 2 2).comp
    ((continuous_cnnActivation3D Real.continuous_relu).comp
      ((continuous_cnnValidConv3D 3 3 1 1 W₂ b₂).comp h₁))
  have h₃ := (continuous_cnnActivation3D Real.continuous_relu).comp
    ((continuous_cnnValidConv3D 2 2 1 1 W₃ b₃).comp h₂)
  have h₄ := (continuous_cnnActivation3D Real.continuous_relu).comp
    ((continuous_cnnValidConv3D 2 2 1 1 W₄ b₄).comp h₃)
  have hout : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * (2 * 2))) ↦
      (evalFeedforwardMLP Real.relu θ_out z : EuclideanSpace ℝ (Fin 4))) :=
    continuous_evalFeedforwardMLP_relu θ_out
  exact hout.comp (continuous_cnnFlatten3D.comp h₄)

/-! ### 5. Worked `5 × 5` Max-Pooling and Convolution Example -/

/-- The `5 × 5` benchmark input matrix `A` from the worked CNN example: rows `(1..5)`, `(6..10)`,
`(11..15)`, `(6..10)`, `(1..5)`. -/
def exampleConvMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 2, 3, 4, 5], ![6, 7, 8, 9, 10], ![11, 12, 13, 14, 15],
    ![6, 7, 8, 9, 10], ![1, 2, 3, 4, 5]]

theorem exampleConvMatrix_def :
    exampleConvMatrix = Matrix.of ![![1, 2, 3, 4, 5], ![6, 7, 8, 9, 10], ![11, 12, 13, 14, 15],
      ![6, 7, 8, 9, 10], ![1, 2, 3, 4, 5]] := by rfl

@[simp, grind =] theorem exampleConvMatrix_apply (i j : Fin 5) :
    exampleConvMatrix i j = (![![1, 2, 3, 4, 5], ![6, 7, 8, 9, 10], ![11, 12, 13, 14, 15],
      ![6, 7, 8, 9, 10], ![1, 2, 3, 4, 5]] : Fin 5 → Fin 5 → ℝ) i j := by rfl

/-- The `3 × 3` horizontal Sobel-type kernel weight matrix `W` with rows `(1, 1, 1)`, `(0, 0, 0)`,
and `(-1, -1, -1)`. -/
def exampleConvWeights : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1], ![0, 0, 0], ![-1, -1, -1]]

theorem exampleConvWeights_def :
    exampleConvWeights = Matrix.of ![![1, 1, 1], ![0, 0, 0], ![-1, -1, -1]] := by rfl

@[simp, grind =] theorem exampleConvWeights_apply (i j : Fin 3) :
    exampleConvWeights i j = (![![1, 1, 1], ![0, 0, 0], ![-1, -1, -1]] : Fin 3 → Fin 3 → ℝ) i j :=
  by rfl

private lemma exampleConvMatrix_le_eleven_add_col (i j : Fin 5) :
    exampleConvMatrix i j ≤ (11 : ℝ) + (j.val : ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [exampleConvMatrix_apply]

/-- Worked `5 × 5` max-pooling evaluation: with offsets `s = 1, s' = 1` and `3 × 3` window
(`r = 1, r' = 1`), `cnnMaxPool2D` maps `exampleConvMatrix` to the `3 × 3` matrix with every row
equal to `(13, 14, 15)`. -/
theorem cnnMaxPool2D_exampleConvMatrix :
    cnnMaxPool2D 1 1 1 1 exampleConvMatrix =
      Matrix.of fun (_i : Fin 3) (j : Fin 3) ↦ (13 : ℝ) + (j.val : ℝ) := by
  ext u v; rw [cnnMaxPool2D_apply, Matrix.of_apply]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun δ hδ ↦ ?_
    have hδ' := mem_cnnInBoundsShifts.mp hδ
    have hin := hδ'.2
    let k : Fin 5 := ⟨((u.val : ℤ) + (1 : ℕ) + δ.1).toNat, by omega⟩
    let l : Fin 5 := ⟨((v.val : ℤ) + (1 : ℕ) + δ.2).toNat, by omega⟩
    have hpad : cnnZeroPad2D exampleConvMatrix ((u.val : ℤ) + (1 : ℕ) + δ.1)
        ((v.val : ℤ) + (1 : ℕ) + δ.2) = exampleConvMatrix k l := by
      rw [cnnZeroPad2D_def]; split_ifs; rfl
    rw [hpad]
    have hl_le : l.val ≤ v.val + 2 := by
      change ((v.val : ℤ) + (1 : ℕ) + δ.2).toNat ≤ v.val + 2; omega
    have hl_real : (l.val : ℝ) ≤ (v.val : ℝ) + 2 := by exact_mod_cast hl_le
    linarith [exampleConvMatrix_le_eleven_add_col k l]
  · let δ₀ : ℤ × ℤ := (1 - (u.val : ℤ), 1)
    have hu := u.isLt; have hv := v.isLt
    have hmem : δ₀ ∈ cnnInBoundsShifts 5 5 1 1 1 1 u v := by
      rw [mem_cnnInBoundsShifts]; dsimp only [δ₀]; omega
    have hk : (u.val : ℤ) + (1 : ℕ) + δ₀.1 = ((2 : Fin 5).val : ℤ) := by
      dsimp only [δ₀, Fin.val_two]; omega
    have hl : (v.val : ℤ) + (1 : ℕ) + δ₀.2 = ((⟨v.val + 2, by omega⟩ : Fin 5).val : ℤ) := by
      dsimp only [δ₀]; omega
    have hval : cnnZeroPad2D exampleConvMatrix ((u.val : ℤ) + (1 : ℕ) + δ₀.1)
        ((v.val : ℤ) + (1 : ℕ) + δ₀.2) = (13 : ℝ) + (v.val : ℝ) := by
      rw [hk, hl, cnnZeroPad2D_coe]; fin_cases v <;> norm_num [exampleConvMatrix_apply]
    rw [← hval]
    exact Finset.le_sup' (fun δ : ℤ × ℤ ↦ cnnZeroPad2D exampleConvMatrix
      ((u.val : ℤ) + (1 : ℕ) + δ.1) ((v.val : ℤ) + (1 : ℕ) + δ.2)) hmem

/-- Worked `5 × 5` convolution evaluation: with offsets `s = 1, s' = 1`, `3 × 3` window
(`r = 1, r' = 1`), kernel `exampleConvWeights`, and bias `b = 0`, `cnnConv2D` maps
`exampleConvMatrix` to the `3 × 3` matrix with rows `(-30, -30, -30)`, `(0, 0, 0)`, and
`(30, 30, 30)`. -/
theorem cnnConv2D_exampleConvMatrix :
    cnnConv2D 1 1 1 1 exampleConvWeights 0 exampleConvMatrix =
      Matrix.of fun (i : Fin 3) (_j : Fin 3) ↦
        if i = 0 then (-30 : ℝ) else if i = 1 then 0 else 30 := by
  ext u v; rw [cnnConv2D_apply, Matrix.of_apply, zero_add]
  have hterm (a c : Fin 3) :
      cnnZeroPad2D exampleConvMatrix ((u.val : ℤ) + (1 : ℕ) + a.val - (1 : ℕ))
          ((v.val : ℤ) + (1 : ℕ) + c.val - (1 : ℕ)) =
        exampleConvMatrix ⟨u.val + a.val, by omega⟩ ⟨v.val + c.val, by omega⟩ := by
    have hr : (u.val : ℤ) + (1 : ℕ) + a.val - (1 : ℕ) =
        ((⟨u.val + a.val, by omega⟩ : Fin 5).val : ℤ) := by push_cast; ring
    have hc : (v.val : ℤ) + (1 : ℕ) + c.val - (1 : ℕ) =
        ((⟨v.val + c.val, by omega⟩ : Fin 5).val : ℤ) := by push_cast; ring
    rw [hr, hc, cnnZeroPad2D_coe]
  simp only [hterm, Fin.sum_univ_succ, Fin.sum_univ_zero, exampleConvMatrix_apply,
    exampleConvWeights_apply]
  fin_cases u <;> fin_cases v <;> norm_num

end Papers.arxiv_2405_08824

end
