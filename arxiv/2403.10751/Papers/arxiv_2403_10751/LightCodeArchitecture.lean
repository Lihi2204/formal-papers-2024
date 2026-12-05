module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, Krishna Narayanan,
   Hyeji Kim, "LightCode: Light Analytical and Neural Codes for Channels with Feedback",
   arXiv:2403.10751 (v1), https://arxiv.org/abs/2403.10751v1, DOI:
   https://doi.org/10.1109/JSAC.2025.3531411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import TauCeti.Geometry.Neuromanifold.Activation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LightCode Neural Architecture and Training Objective

Formalization of the LightCode neural feedback coding architecture, causal zero-padded and compact
round input representations, power reallocation, concrete rate-$3/9$ parameter counts, SoftMax
output normalization, and multi-class cross-entropy training objective from Ankireddy, Narayanan,
and Kim, *LightCode: Light Analytical and Neural Codes for Channels with Feedback*
(`arXiv:2403.10751v1`).

## Main declarations

- **Affine and ReLU primitives**: `affineMap`, `affineMap_apply`, `affineMap_zero`, `reluLayer`,
  `reluLayer_apply`, `reluLayer_nonneg` (wrapping `TauCeti.Neuromanifold.reluActivation`).
- **LightCode feature extractor**: `FeatureExtractor`, `FeatureExtractor.eval`,
  `FeatureExtractor.evalLinearSkip`, `FeatureExtractor.weightCount`,
  `FeatureExtractor.paramCount`.
- **LightCode encoder and parameterized decoder**: `LightCodeEncoder`, `LightCodeEncoder.eval`,
  `LightCodeEncoder.weightCount`, `LightCodeEncoder.paramCount`, `LightCodeDecoder`,
  `LightCodeDecoder.evalLogits`, `LightCodeDecoder.evalProbs`, `LightCodeDecoder.weightCount`,
  `LightCodeDecoder.paramCount`.
- **Causal round inputs and power reallocation**: `causalHistoryPrefix`, `noiselessRoundInput`,
  `noisyRoundInput`, `causalCompactHistoryPrefix`, `noiselessCompactRoundInput`,
  `noisyCompactRoundInput`, strict causality lemmas, `lightcodeRoundTx`, and
  `sum_sq_lightcodeRoundTx_eq`.
- **Concrete rate-$3/9$ instantiations and parameter counts**:
  `projectionFeatureExtractor`, `canonicalFeatureExtractor`, `rate39Encoder`,
  `rate39ScaledDecoder`, `figureNoiselessEncoder` (`3553`), `figureNoiselessDecoder` (`3880`),
  `figure_noiseless_paramCount` (`7433`), `canonicalNoiselessEncoder` (`3585`),
  `paddedFigureNoiselessDecoder` (`3880`, total `7465` in `padded_figure_noiseless_paramCount`),
  `canonicalNoiselessDecoder` (`3680`, total `7265` in `canonical_noiseless_paramCount`),
  `wideMlpNoiselessDecoder` (`4280`, total `7865` in `wide_mlp_noiseless_paramCount`),
  `canonicalNoisyEncoder` (`3873`), and `figureCompactNoisyEncoder` (`3809`).
- **Training objective and cross-entropy analysis**: `TrainingHyperparams`,
  `canonicalTrainingHyperparams`, `softmaxProb` (wrapping `Finset.softmax`), `softmaxProb_pos`,
  `sum_softmaxProb_eq_one`, `softmaxProb_le_one`, `crossEntropyLoss`, `printedCrossEntropyLoss`,
  `crossEntropyLoss_nonneg`, `gibbs_inequality_single` (from `InformationTheory.discreteKLDiv`),
  `pmfShannonEntropyReal_le_singleCrossEntropy`, `printedCrossEntropyLoss_nonpos`,
  `printedCrossEntropyLoss_neg`, and `printedCrossEntropyLoss_canonical_neg`.

## Source correspondence

- Section V Fig. 3, Section VI-A Eqs. (18)–(19) & Fig. 4, Section VII-C, and Appendix B
  Figs. 12–14: `FeatureExtractor`, `LightCodeEncoder`, `LightCodeDecoder`,
  `noiselessRoundInput`, `noisyRoundInput`, `noiselessCompactRoundInput`,
  `noisyCompactRoundInput`, `lightcodeRoundTx`, `sum_sq_lightcodeRoundTx_eq`, and the concrete
  rate-$3/9$ encoder/decoder instantiations (`K = 3`, `D = 9`, `dHidden = 32`, `dFeat = 16`).
- Section VI-B Algorithm 3 & Table I: `TrainingHyperparams`, `canonicalTrainingHyperparams`,
  `softmaxProb`, `crossEntropyLoss`, `printedCrossEntropyLoss`, `crossEntropyLoss_nonneg`,
  `gibbs_inequality_single`, `pmfShannonEntropyReal_le_singleCrossEntropy`,
  `printedCrossEntropyLoss_nonpos`, and `printedCrossEntropyLoss_canonical_neg`.

## Formalization Notes

- **Section VI-B (unnumbered display equation for $\mathcal{L}_{\mathrm{CE}}$ above Table I)**:
  The displayed multi-class cross-entropy objective omits the leading minus sign, printing
  `printedCrossEntropyLoss` ($\le 0$, strictly negative on all interior probability vectors
  including `canonicalNoiselessDecoder.evalProbs (fun _ ↦ 1)` in
  `printedCrossEntropyLoss_canonical_neg`) rather than the nonnegative cross-entropy loss
  `crossEntropyLoss` (`crossEntropyLoss_nonneg`, `gibbs_inequality_single`).
-/

@[expose] public section

namespace Papers.arxiv_2403_10751

open scoped BigOperators ENNReal

/-! ### Affine and ReLU primitives -/

/-- Real affine layer `x ↦ W x + b` from `ℝ^n` to `ℝ^m`. -/
def affineMap {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ (∑ j : Fin n, W i j * x j) + b i

/-- Definitional equation for `affineMap`. -/
theorem affineMap_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    affineMap W b x = fun i ↦ (∑ j : Fin n, W i j * x j) + b i := rfl

/-- Coordinate evaluation of an affine layer. -/
@[simp]
theorem affineMap_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    affineMap W b x i = (∑ j : Fin n, W i j * x j) + b i := rfl

/-- Evaluating an affine layer at the zero input returns its bias vector. -/
@[simp]
theorem affineMap_zero {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    affineMap W b 0 = b := by
  ext i
  simp

/-- Coordinatewise ReLU layer on `ℝ^n`, instantiated from `TauCeti.Neuromanifold.reluActivation`. -/
def reluLayer {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  TauCeti.Neuromanifold.reluActivation (PUnit.unit : PUnit.{1}) x

/-- Definitional equation for `reluLayer`. -/
theorem reluLayer_def {n : ℕ} (x : Fin n → ℝ) :
    reluLayer x = TauCeti.Neuromanifold.reluActivation (PUnit.unit : PUnit.{1}) x := rfl

/-- Coordinate evaluation of `reluLayer`. -/
@[simp]
theorem reluLayer_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    reluLayer x i = max 0 (x i) :=
  TauCeti.Neuromanifold.reluActivation_apply PUnit.unit x i

/-- Every coordinate output of `reluLayer` is nonnegative. -/
theorem reluLayer_nonneg {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ reluLayer x i := by
  rw [reluLayer_apply]
  exact le_max_left 0 (x i)

/-! ### LightCode feature extractor -/

/-- Three-hidden-layer MLP feature extractor with sign-reversed skip connection from the first
affine output to the concatenated final projection layer. -/
@[ext]
structure FeatureExtractor (dIn dHidden dFeat : ℕ) where
  /-- First affine weight matrix (`dHidden × dIn`). -/
  w1 : Matrix (Fin dHidden) (Fin dIn) ℝ
  /-- First affine bias vector. -/
  b1 : Fin dHidden → ℝ
  /-- Second affine weight matrix (`dHidden × dHidden`). -/
  w2 : Matrix (Fin dHidden) (Fin dHidden) ℝ
  /-- Second affine bias vector. -/
  b2 : Fin dHidden → ℝ
  /-- Third affine weight matrix (`dHidden × dHidden`). -/
  w3 : Matrix (Fin dHidden) (Fin dHidden) ℝ
  /-- Third affine bias vector. -/
  b3 : Fin dHidden → ℝ
  /-- Output projection weight matrix (`dFeat × (dHidden + dHidden)`). -/
  w4 : Matrix (Fin dFeat) (Fin (dHidden + dHidden)) ℝ
  /-- Output projection bias vector. -/
  b4 : Fin dFeat → ℝ

/-- Diagram-exact forward pass of `FeatureExtractor`: the first affine output `z1` branches into
three ReLU-activated hidden layers (`h1 → h2 → h3`) and a negated ReLU skip branch
`reluLayer (-z1)`, whose concatenation projects to `dFeat` followed by an output `reluLayer`. -/
def FeatureExtractor.eval {dIn dHidden dFeat : ℕ}
    (fe : FeatureExtractor dIn dHidden dFeat) (x : Fin dIn → ℝ) : Fin dFeat → ℝ :=
  let z1 := affineMap fe.w1 fe.b1 x
  let h1 := reluLayer z1
  let h2 := reluLayer (affineMap fe.w2 fe.b2 h1)
  let h3 := reluLayer (affineMap fe.w3 fe.b3 h2)
  let skip := reluLayer (-z1)
  reluLayer (affineMap fe.w4 fe.b4 (Fin.append h3 skip))

/-- Definitional equation for `FeatureExtractor.eval`. -/
theorem FeatureExtractor.eval_def {dIn dHidden dFeat : ℕ}
    (fe : FeatureExtractor dIn dHidden dFeat) (x : Fin dIn → ℝ) :
    fe.eval x =
      let z1 := affineMap fe.w1 fe.b1 x
      let h1 := reluLayer z1
      let h2 := reluLayer (affineMap fe.w2 fe.b2 h1)
      let h3 := reluLayer (affineMap fe.w3 fe.b3 h2)
      let skip := reluLayer (-z1)
      reluLayer (affineMap fe.w4 fe.b4 (Fin.append h3 skip)) := rfl

/-- Coordinate evaluation of `FeatureExtractor.eval` with expanded intermediate layers. -/
theorem FeatureExtractor.eval_apply {dIn dHidden dFeat : ℕ}
    (fe : FeatureExtractor dIn dHidden dFeat) (x : Fin dIn → ℝ) (i : Fin dFeat) :
    fe.eval x i =
      reluLayer
        (affineMap fe.w4 fe.b4
          (Fin.append
            (reluLayer
              (affineMap fe.w3 fe.b3
                (reluLayer (affineMap fe.w2 fe.b2 (reluLayer (affineMap fe.w1 fe.b1 x))))))
            (reluLayer (-affineMap fe.w1 fe.b1 x)))) i := rfl

/-- Prose-summary variant of `FeatureExtractor` with ReLU activations only between the first two
hidden layers and an unactivated negated skip branch prior to the final linear projection. -/
def FeatureExtractor.evalLinearSkip {dIn dHidden dFeat : ℕ}
    (fe : FeatureExtractor dIn dHidden dFeat) (x : Fin dIn → ℝ) : Fin dFeat → ℝ :=
  let z1 := affineMap fe.w1 fe.b1 x
  let z2 := affineMap fe.w2 fe.b2 (reluLayer z1)
  let z3 := affineMap fe.w3 fe.b3 (reluLayer z2)
  let skip := -z1
  affineMap fe.w4 fe.b4 (Fin.append z3 skip)

/-- Definitional equation for `FeatureExtractor.evalLinearSkip`. -/
theorem FeatureExtractor.evalLinearSkip_def {dIn dHidden dFeat : ℕ}
    (fe : FeatureExtractor dIn dHidden dFeat) (x : Fin dIn → ℝ) :
    fe.evalLinearSkip x =
      let z1 := affineMap fe.w1 fe.b1 x
      let z2 := affineMap fe.w2 fe.b2 (reluLayer z1)
      let z3 := affineMap fe.w3 fe.b3 (reluLayer z2)
      let skip := -z1
      affineMap fe.w4 fe.b4 (Fin.append z3 skip) := rfl

/-- Number of scalar matrix weights in a `FeatureExtractor dIn dHidden dFeat`. -/
def FeatureExtractor.weightCount {dIn dHidden dFeat : ℕ} :
    FeatureExtractor dIn dHidden dFeat → ℕ
  | _ => dHidden * dIn + dHidden * dHidden + dHidden * dHidden + dFeat * (dHidden + dHidden)

/-- Closed-form matrix weight count of `fe : FeatureExtractor dIn dHidden dFeat`. -/
@[simp]
theorem FeatureExtractor.weightCount_eq {dIn dHidden dFeat : ℕ}
    (fe : FeatureExtractor dIn dHidden dFeat) :
    fe.weightCount =
      dHidden * dIn + dHidden * dHidden + dHidden * dHidden + dFeat * (dHidden + dHidden) := rfl

/-- Total number of trainable scalar parameters (weights and biases) in
`fe : FeatureExtractor dIn dHidden dFeat`. -/
def FeatureExtractor.paramCount {dIn dHidden dFeat : ℕ}
    (fe : FeatureExtractor dIn dHidden dFeat) : ℕ :=
  fe.weightCount + dHidden + dHidden + dHidden + dFeat

/-- Closed-form parameter count of `fe : FeatureExtractor dIn dHidden dFeat`. -/
@[simp]
theorem FeatureExtractor.paramCount_eq {dIn dHidden dFeat : ℕ}
    (fe : FeatureExtractor dIn dHidden dFeat) :
    fe.paramCount = fe.weightCount + dHidden + dHidden + dHidden + dFeat := rfl

/-! ### LightCode encoder and parameterized decoder -/

/-- LightCode symbol-by-symbol neural encoder consisting of a feature extractor followed directly
by a scalar linear readout head. -/
@[ext]
structure LightCodeEncoder (dIn dHidden dFeat : ℕ) where
  /-- Feature extractor backbone. -/
  fe : FeatureExtractor dIn dHidden dFeat
  /-- Scalar readout weights. -/
  wOut : Fin dFeat → ℝ
  /-- Scalar readout bias. -/
  bOut : ℝ

/-- Forward pass of `LightCodeEncoder`, mapping an input feature vector via `enc.fe.eval` and an
affine scalar readout head to a real symbol. -/
def LightCodeEncoder.eval {dIn dHidden dFeat : ℕ}
    (enc : LightCodeEncoder dIn dHidden dFeat) (x : Fin dIn → ℝ) : ℝ :=
  ∑ j : Fin dFeat, enc.wOut j * enc.fe.eval x j + enc.bOut

/-- Definitional equation for `LightCodeEncoder.eval`. -/
theorem LightCodeEncoder.eval_def {dIn dHidden dFeat : ℕ}
    (enc : LightCodeEncoder dIn dHidden dFeat) (x : Fin dIn → ℝ) :
    enc.eval x = ∑ j : Fin dFeat, enc.wOut j * enc.fe.eval x j + enc.bOut := rfl

/-- Number of scalar matrix and readout vector weights in
`enc : LightCodeEncoder dIn dHidden dFeat`. -/
def LightCodeEncoder.weightCount {dIn dHidden dFeat : ℕ}
    (enc : LightCodeEncoder dIn dHidden dFeat) : ℕ :=
  enc.fe.weightCount + dFeat

/-- Closed-form weight count of `enc : LightCodeEncoder dIn dHidden dFeat`. -/
@[simp]
theorem LightCodeEncoder.weightCount_eq {dIn dHidden dFeat : ℕ}
    (enc : LightCodeEncoder dIn dHidden dFeat) :
    enc.weightCount = enc.fe.weightCount + dFeat := rfl

/-- Total number of trainable scalar parameters (weights and biases) in
`enc : LightCodeEncoder dIn dHidden dFeat`. -/
def LightCodeEncoder.paramCount {dIn dHidden dFeat : ℕ}
    (enc : LightCodeEncoder dIn dHidden dFeat) : ℕ :=
  enc.fe.paramCount + dFeat + 1

/-- Closed-form parameter count of `enc : LightCodeEncoder dIn dHidden dFeat`. -/
@[simp]
theorem LightCodeEncoder.paramCount_eq {dIn dHidden dFeat : ℕ}
    (enc : LightCodeEncoder dIn dHidden dFeat) :
    enc.paramCount = enc.fe.paramCount + dFeat + 1 := rfl

/-- LightCode neural decoder parameterized by intermediate MLP hidden width `dMlp`, consisting of
a feature extractor followed by a two-layer ReLU MLP head (`dFeat → dMlp → 2 ^ K`) producing
`2 ^ K` class logits. -/
@[ext]
structure LightCodeDecoder (dIn dHidden dFeat dMlp K : ℕ) where
  /-- Feature extractor backbone. -/
  fe : FeatureExtractor dIn dHidden dFeat
  /-- First MLP head weight matrix (`dMlp × dFeat`). -/
  w1 : Matrix (Fin dMlp) (Fin dFeat) ℝ
  /-- First MLP head bias vector. -/
  b1 : Fin dMlp → ℝ
  /-- Second MLP head weight matrix (`2 ^ K × dMlp`). -/
  w2 : Matrix (Fin (2 ^ K)) (Fin dMlp) ℝ
  /-- Second MLP head bias vector. -/
  b2 : Fin (2 ^ K) → ℝ

/-- Forward pass of `LightCodeDecoder` producing unnormalized class logits in `ℝ^(2^K)`. -/
def LightCodeDecoder.evalLogits {dIn dHidden dFeat dMlp K : ℕ}
    (dec : LightCodeDecoder dIn dHidden dFeat dMlp K) (y : Fin dIn → ℝ) : Fin (2 ^ K) → ℝ :=
  affineMap dec.w2 dec.b2 (reluLayer (affineMap dec.w1 dec.b1 (dec.fe.eval y)))

/-- Definitional equation for `LightCodeDecoder.evalLogits`. -/
theorem LightCodeDecoder.evalLogits_def {dIn dHidden dFeat dMlp K : ℕ}
    (dec : LightCodeDecoder dIn dHidden dFeat dMlp K) (y : Fin dIn → ℝ) :
    dec.evalLogits y =
      affineMap dec.w2 dec.b2 (reluLayer (affineMap dec.w1 dec.b1 (dec.fe.eval y))) := rfl

/-- Number of scalar matrix weights in `dec : LightCodeDecoder dIn dHidden dFeat dMlp K`. -/
def LightCodeDecoder.weightCount {dIn dHidden dFeat dMlp K : ℕ}
    (dec : LightCodeDecoder dIn dHidden dFeat dMlp K) : ℕ :=
  dec.fe.weightCount + dFeat * dMlp + dMlp * 2 ^ K

/-- Closed-form matrix weight count of `dec : LightCodeDecoder dIn dHidden dFeat dMlp K`. -/
@[simp]
theorem LightCodeDecoder.weightCount_eq {dIn dHidden dFeat dMlp K : ℕ}
    (dec : LightCodeDecoder dIn dHidden dFeat dMlp K) :
    dec.weightCount = dec.fe.weightCount + dFeat * dMlp + dMlp * 2 ^ K := rfl

/-- Total number of trainable scalar parameters (weights and biases) in
`dec : LightCodeDecoder dIn dHidden dFeat dMlp K`. -/
def LightCodeDecoder.paramCount {dIn dHidden dFeat dMlp K : ℕ}
    (dec : LightCodeDecoder dIn dHidden dFeat dMlp K) : ℕ :=
  dec.fe.paramCount + (dFeat * dMlp + dMlp) + (dMlp * 2 ^ K + 2 ^ K)

/-- Closed-form parameter count of `dec : LightCodeDecoder dIn dHidden dFeat dMlp K`. -/
@[simp]
theorem LightCodeDecoder.paramCount_eq {dIn dHidden dFeat dMlp K : ℕ}
    (dec : LightCodeDecoder dIn dHidden dFeat dMlp K) :
    dec.paramCount =
      dec.fe.paramCount + (dFeat * dMlp + dMlp) + (dMlp * 2 ^ K + 2 ^ K) := rfl

/-! ### Causal zero-padded and compact round inputs and power reallocation -/

/-- Causal prefix of a `D`-round history vector retaining coordinates `< i` and zero-padding
coordinates `≥ i` in `Fin D`. -/
def causalHistoryPrefix {D : ℕ} (i : Fin D) (hist : Fin D → ℝ) : Fin D → ℝ :=
  fun k : Fin D ↦ if _h : k.val < i.val then hist k else 0

/-- Coordinate evaluation of `causalHistoryPrefix`. -/
theorem causalHistoryPrefix_apply {D : ℕ} (i : Fin D) (hist : Fin D → ℝ) (k : Fin D) :
    causalHistoryPrefix i hist k =
      if _h : k.val < i.val then hist k else 0 := rfl

/-- Causal zero-padded encoder input of dimension `K + D` for noiseless feedback at round
`i : Fin D`, placing `u` in the first `K` coordinates, `yTilde j` for `j < i`, and `0` for
`j ≥ i`. -/
def noiselessRoundInput (K D : ℕ) (i : Fin D) (u : Fin K → ℝ) (yTilde : Fin D → ℝ) :
    Fin (K + D) → ℝ :=
  Fin.append u (causalHistoryPrefix i yTilde)

/-- Definitional equation for `noiselessRoundInput`. -/
theorem noiselessRoundInput_def (K D : ℕ) (i : Fin D) (u : Fin K → ℝ) (yTilde : Fin D → ℝ) :
    noiselessRoundInput K D i u yTilde = Fin.append u (causalHistoryPrefix i yTilde) := rfl

/-- Message coordinates of `noiselessRoundInput` equal `u`. -/
@[simp]
theorem noiselessRoundInput_msg (K D : ℕ) (i : Fin D) (u : Fin K → ℝ) (yTilde : Fin D → ℝ)
    (m : Fin K) :
    noiselessRoundInput K D i u yTilde (Fin.castAdd D m) = u m := by
  rw [noiselessRoundInput_def]
  exact Fin.append_left u (causalHistoryPrefix i yTilde) m

/-- Past feedback coordinates (`k < i`) of `noiselessRoundInput` equal `yTilde k`. -/
theorem noiselessRoundInput_hist_lt (K D : ℕ) (i : Fin D) (u : Fin K → ℝ) (yTilde : Fin D → ℝ)
    (k : Fin D) (hk : k.val < i.val) :
    noiselessRoundInput K D i u yTilde (Fin.natAdd K k) = yTilde k := by
  rw [noiselessRoundInput_def, Fin.append_right, causalHistoryPrefix]
  split_ifs
  rfl

/-- Current and future feedback coordinates (`i ≤ k`) of `noiselessRoundInput` are zero-padded. -/
theorem noiselessRoundInput_hist_ge (K D : ℕ) (i : Fin D) (u : Fin K → ℝ) (yTilde : Fin D → ℝ)
    (k : Fin D) (hk : i.val ≤ k.val) :
    noiselessRoundInput K D i u yTilde (Fin.natAdd K k) = 0 := by
  rw [noiselessRoundInput_def, Fin.append_right, causalHistoryPrefix]
  split_ifs with h
  · exact False.elim ((Nat.not_lt.mpr hk) h)
  · rfl

/-- Causality of `noiselessRoundInput`: round `i` depends only on `yTilde j` with `j < i`. -/
theorem noiselessRoundInput_causal (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (yTilde yTilde' : Fin D → ℝ)
    (hPast : ∀ j : Fin D, j.val < i.val → yTilde j = yTilde' j) :
    noiselessRoundInput K D i u yTilde = noiselessRoundInput K D i u yTilde' := by
  rw [noiselessRoundInput_def, noiselessRoundInput_def]
  congr 1
  ext k
  rw [causalHistoryPrefix, causalHistoryPrefix]
  split_ifs with hk
  · exact hPast k hk
  · rfl

/-- Causal zero-padded encoder input of dimension `K + 2 * D` for noisy feedback at round
`i : Fin D`, placing `u` in the first `K` coordinates, followed by zero-padded `xHist` and
zero-padded `noiseHist` for `j < i`. -/
def noisyRoundInput (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist noiseHist : Fin D → ℝ) : Fin (K + 2 * D) → ℝ :=
  fun idx ↦
    Fin.append u (Fin.append (causalHistoryPrefix i xHist) (causalHistoryPrefix i noiseHist))
      (idx.cast (congrArg (K + ·) (Nat.two_mul D)))

/-- Definitional equation for `noisyRoundInput`. -/
theorem noisyRoundInput_def (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist noiseHist : Fin D → ℝ) :
    noisyRoundInput K D i u xHist noiseHist =
      fun idx ↦
        Fin.append u (Fin.append (causalHistoryPrefix i xHist) (causalHistoryPrefix i noiseHist))
          (idx.cast (congrArg (K + ·) (Nat.two_mul D))) := rfl

/-- Causality of `noisyRoundInput`: round `i` depends only on `xHist j` and `noiseHist j`
for strictly earlier rounds `j < i`. -/
theorem noisyRoundInput_causal (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist xHist' noiseHist noiseHist' : Fin D → ℝ)
    (hX : ∀ j : Fin D, j.val < i.val → xHist j = xHist' j)
    (hN : ∀ j : Fin D, j.val < i.val → noiseHist j = noiseHist' j) :
    noisyRoundInput K D i u xHist noiseHist = noisyRoundInput K D i u xHist' noiseHist' := by
  have hXEq : causalHistoryPrefix i xHist = causalHistoryPrefix i xHist' := by
    ext k
    rw [causalHistoryPrefix, causalHistoryPrefix]
    split_ifs with hk
    · exact hX k hk
    · rfl
  have hNEq : causalHistoryPrefix i noiseHist = causalHistoryPrefix i noiseHist' := by
    ext k
    rw [causalHistoryPrefix, causalHistoryPrefix]
    split_ifs with hk
    · exact hN k hk
    · rfl
  rw [noisyRoundInput_def, noisyRoundInput_def, hXEq, hNEq]

/-- Compact causal prefix of length `D - 1` retaining coordinates `j < i` of `s : Fin D → ℝ` and
zero-padding coordinates `j ≥ i` (round `D - 1` needs at most `D - 1` past feedback values). -/
def causalCompactHistoryPrefix {D : ℕ} (i : Fin D) (s : Fin D → ℝ) : Fin (D - 1) → ℝ :=
  fun j ↦ if hj : j.val < i.val then s ⟨j.val, hj.trans i.isLt⟩ else 0

/-- Coordinate evaluation of `causalCompactHistoryPrefix`. -/
@[simp]
theorem causalCompactHistoryPrefix_apply {D : ℕ} (i : Fin D) (s : Fin D → ℝ)
    (j : Fin (D - 1)) :
    causalCompactHistoryPrefix i s j =
      if hj : j.val < i.val then s ⟨j.val, hj.trans i.isLt⟩ else 0 := rfl

/-- Compact causal encoder input of dimension `K + (D - 1)` for noiseless feedback at round
`i : Fin D`, placing `u` in the first `K` coordinates followed by `D - 1` causal feedback slots. -/
def noiselessCompactRoundInput (K D : ℕ) (i : Fin D) (u : Fin K → ℝ) (yTilde : Fin D → ℝ) :
    Fin (K + (D - 1)) → ℝ :=
  Fin.append u (causalCompactHistoryPrefix i yTilde)

/-- Definitional equation for `noiselessCompactRoundInput`. -/
theorem noiselessCompactRoundInput_def (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (yTilde : Fin D → ℝ) :
    noiselessCompactRoundInput K D i u yTilde =
      Fin.append u (causalCompactHistoryPrefix i yTilde) := rfl

/-- Message coordinates of `noiselessCompactRoundInput` equal `u`. -/
@[simp]
theorem noiselessCompactRoundInput_msg (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (yTilde : Fin D → ℝ) (m : Fin K) :
    noiselessCompactRoundInput K D i u yTilde (Fin.castAdd (D - 1) m) = u m := by
  rw [noiselessCompactRoundInput_def]
  exact Fin.append_left u (causalCompactHistoryPrefix i yTilde) m

/-- Causality of `noiselessCompactRoundInput`: round `i` depends only on `yTilde j` with `j < i`. -/
theorem noiselessCompactRoundInput_causal (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (yTilde yTilde' : Fin D → ℝ)
    (hPast : ∀ j : Fin D, j.val < i.val → yTilde j = yTilde' j) :
    noiselessCompactRoundInput K D i u yTilde =
      noiselessCompactRoundInput K D i u yTilde' := by
  rw [noiselessCompactRoundInput_def, noiselessCompactRoundInput_def]
  congr 1
  ext j
  rw [causalCompactHistoryPrefix_apply, causalCompactHistoryPrefix_apply]
  split_ifs with hj
  · exact hPast ⟨j.val, hj.trans i.isLt⟩ hj
  · rfl

/-- Compact causal encoder input of dimension `K + 2 * (D - 1)` for noisy feedback at round
`i : Fin D`, placing `u` in the first `K` coordinates followed by `D - 1` past transmit slots and
`D - 1` past cumulative-noise slots. -/
def noisyCompactRoundInput (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist noiseHist : Fin D → ℝ) : Fin (K + 2 * (D - 1)) → ℝ :=
  fun idx ↦
    Fin.append u
      (Fin.append (causalCompactHistoryPrefix i xHist) (causalCompactHistoryPrefix i noiseHist))
      (idx.cast (congrArg (K + ·) (Nat.two_mul (D - 1))))

/-- Definitional equation for `noisyCompactRoundInput`. -/
theorem noisyCompactRoundInput_def (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist noiseHist : Fin D → ℝ) :
    noisyCompactRoundInput K D i u xHist noiseHist =
      fun idx ↦
        Fin.append u
          (Fin.append (causalCompactHistoryPrefix i xHist)
            (causalCompactHistoryPrefix i noiseHist))
          (idx.cast (congrArg (K + ·) (Nat.two_mul (D - 1)))) := rfl

/-- Causality of `noisyCompactRoundInput`: round `i` depends only on `xHist j` and `noiseHist j`
for strictly earlier rounds `j < i`. -/
theorem noisyCompactRoundInput_causal (K D : ℕ) (i : Fin D) (u : Fin K → ℝ)
    (xHist xHist' noiseHist noiseHist' : Fin D → ℝ)
    (hX : ∀ j : Fin D, j.val < i.val → xHist j = xHist' j)
    (hN : ∀ j : Fin D, j.val < i.val → noiseHist j = noiseHist' j) :
    noisyCompactRoundInput K D i u xHist noiseHist =
      noisyCompactRoundInput K D i u xHist' noiseHist' := by
  have hXEq : causalCompactHistoryPrefix i xHist = causalCompactHistoryPrefix i xHist' := by
    ext j
    rw [causalCompactHistoryPrefix_apply, causalCompactHistoryPrefix_apply]
    split_ifs with hj
    · exact hX ⟨j.val, hj.trans i.isLt⟩ hj
    · rfl
  have hNEq : causalCompactHistoryPrefix i noiseHist = causalCompactHistoryPrefix i noiseHist' := by
    ext j
    rw [causalCompactHistoryPrefix_apply, causalCompactHistoryPrefix_apply]
    split_ifs with hj
    · exact hN ⟨j.val, hj.trans i.isLt⟩ hj
    · rfl
  rw [noisyCompactRoundInput_def, noisyCompactRoundInput_def, hXEq, hNEq]

/-- Power-reallocated transmitted symbol at round `i : Fin D`: `x_i = α_i * rawTx_i`. -/
def lightcodeRoundTx {D : ℕ} (α : Fin D → ℝ) (rawTx : Fin D → ℝ) (i : Fin D) : ℝ :=
  α i * rawTx i

/-- Definitional equation for `lightcodeRoundTx`. -/
theorem lightcodeRoundTx_def {D : ℕ} (α : Fin D → ℝ) (rawTx : Fin D → ℝ) (i : Fin D) :
    lightcodeRoundTx α rawTx i = α i * rawTx i := rfl

/-- Evaluation of `lightcodeRoundTx` at round `i`. -/
@[simp]
theorem lightcodeRoundTx_apply {D : ℕ} (α : Fin D → ℝ) (rawTx : Fin D → ℝ) (i : Fin D) :
    lightcodeRoundTx α rawTx i = α i * rawTx i := rfl

/-- Sum power conservation across `D` rounds when `∑ i, α i ^ 2 = D` and each normalized raw
encoder output has unit second moment. -/
theorem sum_sq_lightcodeRoundTx_eq {D : ℕ} (α rawSecondMoment : Fin D → ℝ)
    (hAlpha : ∑ i : Fin D, α i ^ 2 = D)
    (hRaw : ∀ i : Fin D, rawSecondMoment i = 1) :
    ∑ i : Fin D, α i ^ 2 * rawSecondMoment i = D := by
  simp [hRaw, hAlpha]

/-! ### Concrete rate-3/9 instantiations and parameter counts -/

/-- Coordinate-projection feature extractor of arbitrary dimensions `(dIn, dHidden, dFeat)`. -/
def projectionFeatureExtractor (dIn dHidden dFeat : ℕ) :
    FeatureExtractor dIn dHidden dFeat where
  w1 := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  b1 := fun _ ↦ 0
  w2 := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  b2 := fun _ ↦ 0
  w3 := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  b3 := fun _ ↦ 0
  w4 := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  b4 := fun _ ↦ 0

/-- Projection feature extractor of hidden width `32` and latent width `16` for input dimension
`dIn`. -/
def canonicalFeatureExtractor (dIn : ℕ) : FeatureExtractor dIn 32 16 :=
  projectionFeatureExtractor dIn 32 16

/-- Rate-`3/9` LightCode encoder (`dHidden = 32`, `dFeat = 16`) parameterized by input dimension
`dIn`, summing the first three latent features. -/
def rate39Encoder (dIn : ℕ) : LightCodeEncoder dIn 32 16 where
  fe := canonicalFeatureExtractor dIn
  wOut := fun j ↦ if j.val < 3 then 1 else 0
  bOut := 0

/-- Rate-`3/9` LightCode decoder (`K = 3`, `dFeat = dDec / 2`) parameterized by input dimension
`dIn`, hidden width `dDec`, and MLP head width `dMlp`. -/
def rate39ScaledDecoder (dIn dDec dMlp : ℕ) :
    LightCodeDecoder dIn dDec (dDec / 2) dMlp 3 where
  fe := projectionFeatureExtractor dIn dDec (dDec / 2)
  w1 := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  b1 := fun _ ↦ 0
  w2 := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  b2 := fun _ ↦ 0

/-- Feature extractor of `rate39Encoder dIn`. -/
@[simp]
theorem rate39Encoder_fe (dIn : ℕ) :
    (rate39Encoder dIn).fe = canonicalFeatureExtractor dIn := rfl

/-- Readout weights of `rate39Encoder dIn`. -/
theorem rate39Encoder_wOut (dIn : ℕ) :
    (rate39Encoder dIn).wOut = fun j : Fin 16 ↦ if j.val < 3 then (1 : ℝ) else 0 := rfl

/-- Readout bias of `rate39Encoder dIn`. -/
@[simp]
theorem rate39Encoder_bOut (dIn : ℕ) :
    (rate39Encoder dIn).bOut = 0 := rfl

/-- Compact `11`-input (`K + (D - 1) = 11`) rate-`3/9` LightCode encoder for noiseless feedback. -/
def figureNoiselessEncoder : LightCodeEncoder 11 32 16 :=
  rate39Encoder 11

/-- Definitional unfolding of `figureNoiselessEncoder`. -/
theorem figureNoiselessEncoder_def :
    figureNoiselessEncoder = rate39Encoder 11 := rfl

/-- Rate-`3/9` `9`-input LightCode decoder with `dHidden = 32`, `dFeat = 16`, and `dMlp = 16`. -/
def figureNoiselessDecoder : LightCodeDecoder 9 32 16 16 3 :=
  rate39ScaledDecoder 9 32 16

/-- Zero-padded `12`-input (`K + D = 12`) rate-`3/9` LightCode encoder for noiseless feedback. -/
def canonicalNoiselessEncoder : LightCodeEncoder 12 32 16 :=
  rate39Encoder 12

/-- Definitional unfolding of `canonicalNoiselessEncoder`. -/
theorem canonicalNoiselessEncoder_def :
    canonicalNoiselessEncoder = rate39Encoder 12 := rfl

/-- Feature extractor of `canonicalNoiselessEncoder`. -/
theorem canonicalNoiselessEncoder_fe :
    canonicalNoiselessEncoder.fe = canonicalFeatureExtractor 12 := rfl

/-- Readout weights of `canonicalNoiselessEncoder`. -/
theorem canonicalNoiselessEncoder_wOut :
    canonicalNoiselessEncoder.wOut = fun j : Fin 16 ↦ if j.val < 3 then (1 : ℝ) else 0 := rfl

/-- Readout bias of `canonicalNoiselessEncoder`. -/
theorem canonicalNoiselessEncoder_bOut :
    canonicalNoiselessEncoder.bOut = 0 := rfl

/-- Rate-`3/9` `9`-input LightCode decoder with `dMlp = 16` paired with the zero-padded `12`-input
encoder. -/
def paddedFigureNoiselessDecoder : LightCodeDecoder 9 32 16 16 3 :=
  rate39ScaledDecoder 9 32 16

/-- Rate-`3/9` `9`-input LightCode decoder with `dHidden = 32`, `dFeat = 16`, and `dMlp = 8`
(`2 ^ K = 8`). -/
def canonicalNoiselessDecoder : LightCodeDecoder 9 32 16 8 3 :=
  rate39ScaledDecoder 9 32 8

/-- Rate-`3/9` `9`-input LightCode decoder with wide MLP head width `dMlp = 32`. -/
def wideMlpNoiselessDecoder : LightCodeDecoder 9 32 16 32 3 :=
  rate39ScaledDecoder 9 32 32

/-- Zero-padded `21`-input (`K + 2 * D = 21`) rate-`3/9` LightCode encoder for noisy passive
feedback. -/
def canonicalNoisyEncoder : LightCodeEncoder 21 32 16 :=
  rate39Encoder 21

/-- Definitional unfolding of `canonicalNoisyEncoder`. -/
theorem canonicalNoisyEncoder_def :
    canonicalNoisyEncoder = rate39Encoder 21 := rfl

/-- Compact `19`-input (`K + 2 * (D - 1) = 19`) rate-`3/9` LightCode encoder for noisy passive
feedback. -/
def figureCompactNoisyEncoder : LightCodeEncoder 19 32 16 :=
  rate39Encoder 19

/-- Definitional unfolding of `figureCompactNoisyEncoder`. -/
theorem figureCompactNoisyEncoder_def :
    figureCompactNoisyEncoder = rate39Encoder 19 := rfl

/-- Exact weight count of `figureNoiselessEncoder` (`3440`). -/
theorem figureNoiselessEncoder_weightCount :
    figureNoiselessEncoder.weightCount = 3440 := by
  decide

/-- Exact parameter count of `figureNoiselessEncoder` (`3553`). -/
theorem figureNoiselessEncoder_paramCount :
    figureNoiselessEncoder.paramCount = 3553 := by
  decide

/-- Exact weight count of `figureNoiselessDecoder` (`3744`). -/
theorem figureNoiselessDecoder_weightCount :
    figureNoiselessDecoder.weightCount = 3744 := by
  decide

/-- Exact parameter count of `figureNoiselessDecoder` (`3880`). -/
theorem figureNoiselessDecoder_paramCount :
    figureNoiselessDecoder.paramCount = 3880 := by
  decide

/-- Combined parameter count of `figureNoiselessEncoder` (`3553`) and `figureNoiselessDecoder`
(`3880`), totaling `7433`. -/
theorem figure_noiseless_paramCount :
    figureNoiselessEncoder.paramCount + figureNoiselessDecoder.paramCount = 7433 := by
  decide

/-- Exact weight count of `canonicalNoiselessEncoder` (`3472`). -/
theorem canonicalNoiselessEncoder_weightCount :
    canonicalNoiselessEncoder.weightCount = 3472 := by
  decide

/-- Exact parameter count of `canonicalNoiselessEncoder` (`3585`). -/
theorem canonicalNoiselessEncoder_paramCount :
    canonicalNoiselessEncoder.paramCount = 3585 := by
  decide

/-- Exact parameter count of `paddedFigureNoiselessDecoder` (`3880`). -/
theorem paddedFigureNoiselessDecoder_paramCount :
    paddedFigureNoiselessDecoder.paramCount = 3880 := by
  decide

/-- Combined parameter count of `canonicalNoiselessEncoder` (`3585`) and
`paddedFigureNoiselessDecoder` (`3880`), totaling `7465`. -/
theorem padded_figure_noiseless_paramCount :
    canonicalNoiselessEncoder.paramCount + paddedFigureNoiselessDecoder.paramCount = 7465 := by
  decide

/-- Exact weight count of `canonicalNoiselessDecoder` (`3552`). -/
theorem canonicalNoiselessDecoder_weightCount :
    canonicalNoiselessDecoder.weightCount = 3552 := by
  decide

/-- Exact parameter count of `canonicalNoiselessDecoder` (`3680`). -/
theorem canonicalNoiselessDecoder_paramCount :
    canonicalNoiselessDecoder.paramCount = 3680 := by
  decide

/-- Combined weight count of `canonicalNoiselessEncoder` (`3472`) and `canonicalNoiselessDecoder`
(`3552`), totaling `7024`. -/
theorem canonical_noiseless_weightCount :
    canonicalNoiselessEncoder.weightCount + canonicalNoiselessDecoder.weightCount = 7024 := by
  decide

/-- Combined parameter count of `canonicalNoiselessEncoder` (`3585`) and
`canonicalNoiselessDecoder` (`3680`), totaling `7265`. -/
theorem canonical_noiseless_paramCount :
    canonicalNoiselessEncoder.paramCount + canonicalNoiselessDecoder.paramCount = 7265 := by
  decide

/-- Exact parameter count of `wideMlpNoiselessDecoder` (`4280`). -/
theorem wideMlpNoiselessDecoder_paramCount :
    wideMlpNoiselessDecoder.paramCount = 4280 := by
  decide

/-- Combined parameter count of `canonicalNoiselessEncoder` (`3585`) and `wideMlpNoiselessDecoder`
(`4280`), totaling `7865`. -/
theorem wide_mlp_noiseless_paramCount :
    canonicalNoiselessEncoder.paramCount + wideMlpNoiselessDecoder.paramCount = 7865 := by
  decide

/-- Exact weight count of `canonicalNoisyEncoder` (`3760`). -/
theorem canonicalNoisyEncoder_weightCount :
    canonicalNoisyEncoder.weightCount = 3760 := by
  decide

/-- Exact parameter count of `canonicalNoisyEncoder` (`3873`). -/
theorem canonicalNoisyEncoder_paramCount :
    canonicalNoisyEncoder.paramCount = 3873 := by
  decide

/-- Exact weight count of `figureCompactNoisyEncoder` (`3696`). -/
theorem figureCompactNoisyEncoder_weightCount :
    figureCompactNoisyEncoder.weightCount = 3696 := by
  decide

/-- Exact parameter count of `figureCompactNoisyEncoder` (`3809`). -/
theorem figureCompactNoisyEncoder_paramCount :
    figureCompactNoisyEncoder.paramCount = 3809 := by
  decide

private theorem sum_ite_nat_eq {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    (∑ j : Fin n, if k = j.val then x j else 0) =
      if h : k < n then x ⟨k, h⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hjNe
      have hValNe : k ≠ j.val := fun hEq ↦ hjNe (Fin.ext hEq.symm)
      simp [hValNe]
    · intro hMem
      exact False.elim (hMem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hValNe : k ≠ j.val := fun hEq ↦ hk (hEq ▸ j.isLt)
    simp [hValNe]

private theorem identity_affineMap_eq {n : ℕ} (x : Fin n → ℝ) :
    affineMap (Matrix.of fun i j : Fin n ↦ if i.val = j.val then (1 : ℝ) else 0)
      (fun _ ↦ 0) x = x := by
  ext k
  simp [affineMap_apply, Matrix.of_apply, ite_mul, sum_ite_nat_eq, k.isLt]

private theorem reluLayer_eq_of_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k : Fin n, 0 ≤ x k) :
    reluLayer x = x := by
  ext k
  rw [reluLayer_apply, max_eq_right (hx k)]

/-- Evaluating `canonicalFeatureExtractor dIn` on a nonnegative vector `v` acts as coordinatewise
identity up to `min 16 dIn` and zero-pads above `dIn`. -/
theorem canonicalFeatureExtractor_eval_of_nonneg (dIn : ℕ) (v : Fin dIn → ℝ)
    (hv : ∀ k : Fin dIn, 0 ≤ v k) (i : Fin 16) :
    (canonicalFeatureExtractor dIn).eval v i =
      if h : i.val < dIn then v ⟨i.val, h⟩ else 0 := by
  rw [FeatureExtractor.eval_apply]
  dsimp only [canonicalFeatureExtractor, projectionFeatureExtractor]
  let z1 : Fin 32 → ℝ :=
    affineMap (Matrix.of fun r c ↦ if r.val = c.val then (1 : ℝ) else 0) (fun _ ↦ 0) v
  have hz1 : ∀ k : Fin 32, z1 k = if h : k.val < dIn then v ⟨k.val, h⟩ else 0 := by
    intro k
    simp [z1, affineMap_apply, Matrix.of_apply, ite_mul, sum_ite_nat_eq]
  have hz1_nn : ∀ k : Fin 32, 0 ≤ z1 k := by
    intro k
    rw [hz1]
    split_ifs with hk
    · exact hv ⟨k.val, hk⟩
    · exact le_rfl
  change reluLayer
    (affineMap (Matrix.of fun r c ↦ if r.val = c.val then (1 : ℝ) else 0) (fun _ ↦ 0)
      (Fin.append
        (reluLayer (affineMap _ _ (reluLayer (affineMap _ _ (reluLayer z1)))))
        (reluLayer (-z1)))) i = _
  rw [reluLayer_eq_of_nonneg hz1_nn, identity_affineMap_eq z1, reluLayer_eq_of_nonneg hz1_nn,
    identity_affineMap_eq z1, reluLayer_eq_of_nonneg hz1_nn]
  rw [reluLayer_apply]
  have hi32 : i.val < 32 := Nat.lt_trans i.isLt (by decide)
  have hi64 : i.val < 32 + 32 := Nat.lt_trans hi32 (by decide)
  simp only [affineMap_apply, Matrix.of_apply, add_zero, ite_mul, one_mul, zero_mul,
    sum_ite_nat_eq, hi64, ↓reduceDIte]
  change max 0 (Fin.append z1 (reluLayer (-z1)) (Fin.castAdd 32 ⟨i.val, hi32⟩)) = _
  rw [Fin.append_left, max_eq_right (hz1_nn ⟨i.val, hi32⟩), hz1]

private theorem canonicalFeatureExtractor_eval_ones (dIn : ℕ) (i : Fin 16) :
    (canonicalFeatureExtractor dIn).eval (fun _ ↦ 1) i =
      if i.val < dIn then 1 else 0 := by
  simpa using canonicalFeatureExtractor_eval_of_nonneg dIn (fun _ ↦ 1) (fun _ ↦ zero_le_one) i

/-- Nontriviality witness: `canonicalNoiselessEncoder` evaluates to `3` on the all-ones vector. -/
theorem canonicalNoiselessEncoder_eval_ones :
    canonicalNoiselessEncoder.eval (fun _ ↦ 1) = 3 := by
  rw [LightCodeEncoder.eval_def]
  simp only [canonicalNoiselessEncoder, rate39Encoder, canonicalFeatureExtractor_eval_ones,
    add_zero]
  have hElem : ∀ j : Fin 16,
      (if j.val < 3 then (1 : ℝ) else 0) * (if j.val < 12 then (1 : ℝ) else 0) =
        if j.val < 3 then 1 else 0 := by
    intro j
    split_ifs with h3 h12
    · norm_num
    · exact False.elim (h12 (Nat.lt_trans h3 (by decide)))
    · norm_num
    · norm_num
  simp only [hElem, Finset.sum_boole]
  have hCard : ({x : Fin 16 | x.val < 3} : Finset (Fin 16)).card = 3 := by
    decide
  rw [hCard]
  norm_num

/-- Nontriviality witness: `canonicalNoiselessDecoder` produces all-ones logits on the all-ones
received vector. -/
theorem canonicalNoiselessDecoder_evalLogits_ones :
    canonicalNoiselessDecoder.evalLogits (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i
  rw [LightCodeDecoder.evalLogits_def]
  simp only [canonicalNoiselessDecoder, rate39ScaledDecoder,
    show projectionFeatureExtractor 9 32 16 = canonicalFeatureExtractor 9 from rfl,
    affineMap_apply, Matrix.of_apply, add_zero, ite_mul, one_mul, zero_mul, sum_ite_nat_eq,
    reluLayer_apply, canonicalFeatureExtractor_eval_ones]
  have hi8 : i.val < 8 := i.isLt
  have hi16 : i.val < 16 := Nat.lt_trans hi8 (by decide)
  have hi9 : i.val < 9 := Nat.lt_trans hi8 (by decide)
  simp only [hi8, ↓reduceDIte, hi16, hi9, ↓reduceIte]
  norm_num

/-! ### Training objective: SoftMax and multi-class cross-entropy loss -/

/-- Training hyperparameters for LightCode optimization. -/
@[ext]
structure TrainingHyperparams where
  /-- Forward channel training SNR in decibels. -/
  snrDb : ℝ
  /-- Mini-batch size `B`. -/
  batchSize : ℕ
  /-- Total number of training epochs `E`. -/
  epochs : ℕ
  /-- Number of mini-batches per epoch. -/
  batchesPerEpoch : ℕ
  /-- Initial optimizer learning rate. -/
  learningRate : ℝ
  /-- Decoupled weight decay coefficient for AdamW. -/
  weightDecay : ℝ
  /-- Elementwise gradient clipping threshold. -/
  gradClip : ℝ

/-- Canonical rate-`3/9` training hyperparameters for LightCode. -/
noncomputable def canonicalTrainingHyperparams : TrainingHyperparams where
  snrDb := -1
  batchSize := 100000
  epochs := 120
  batchesPerEpoch := 1000
  learningRate := 1 / 1000
  weightDecay := 1 / 100
  gradClip := 1 / 2

/-- Definitional equation for `canonicalTrainingHyperparams`. -/
theorem canonicalTrainingHyperparams_def :
    canonicalTrainingHyperparams =
      { snrDb := -1
        batchSize := 100000
        epochs := 120
        batchesPerEpoch := 1000
        learningRate := 1 / 1000
        weightDecay := 1 / 100
        gradClip := 1 / 2 } := rfl

/-- Total number of training mini-batches (`120,000`) for `canonicalTrainingHyperparams`. -/
theorem canonicalTrainingHyperparams_totalBatches :
    canonicalTrainingHyperparams.epochs *
      canonicalTrainingHyperparams.batchesPerEpoch = 120000 := by
  rw [canonicalTrainingHyperparams_def]
  norm_num

/-- SoftMax class probability distribution on `Fin C` for logit vector `z : Fin C → ℝ`,
instantiated directly from `Finset.softmax` on `Finset.univ`. -/
noncomputable def softmaxProb {C : ℕ} (z : Fin C → ℝ) : Fin C → ℝ :=
  (Finset.univ : Finset (Fin C)).softmax z

/-- Unapplied identity connecting `softmaxProb` to `Finset.softmax`. -/
theorem softmaxProb_eq_softmax {C : ℕ} (z : Fin C → ℝ) :
    softmaxProb z = (Finset.univ : Finset (Fin C)).softmax z := rfl

/-- Coordinate formula `exp(z_j) / ∑_m exp(z_m)` for `softmaxProb`. -/
theorem softmaxProb_def {C : ℕ} (z : Fin C → ℝ) (j : Fin C) :
    softmaxProb z j = Real.exp (z j) / ∑ m : Fin C, Real.exp (z m) :=
  Finset.softmax_apply Finset.univ z j

/-- Every SoftMax output probability is strictly positive. -/
theorem softmaxProb_pos {C : ℕ} (z : Fin C → ℝ) (j : Fin C) :
    0 < softmaxProb z j :=
  Finset.softmax_pos ⟨j, Finset.mem_univ j⟩ z j

/-- SoftMax output probabilities sum to `1` across all `C` classes when `0 < C`. -/
theorem sum_softmaxProb_eq_one {C : ℕ} (hC : 0 < C) (z : Fin C → ℝ) :
    ∑ j : Fin C, softmaxProb z j = 1 :=
  Finset.sum_softmax ⟨⟨0, hC⟩, Finset.mem_univ _⟩ z

/-- Every SoftMax output probability is at most `1`. -/
theorem softmaxProb_le_one {C : ℕ} (z : Fin C → ℝ) (j : Fin C) :
    softmaxProb z j ≤ 1 :=
  Finset.softmax_le_one z (Finset.mem_univ j)

/-- Decoder predicted class probabilities obtained by applying `softmaxProb` to `evalLogits`. -/
noncomputable def LightCodeDecoder.evalProbs {dIn dHidden dFeat dMlp K : ℕ}
    (dec : LightCodeDecoder dIn dHidden dFeat dMlp K) (y : Fin dIn → ℝ) : Fin (2 ^ K) → ℝ :=
  softmaxProb (dec.evalLogits y)

/-- Definitional equation for `LightCodeDecoder.evalProbs`. -/
theorem LightCodeDecoder.evalProbs_def {dIn dHidden dFeat dMlp K : ℕ}
    (dec : LightCodeDecoder dIn dHidden dFeat dMlp K) (y : Fin dIn → ℝ) :
    dec.evalProbs y = softmaxProb (dec.evalLogits y) := rfl

/-- Batch multi-class cross-entropy loss `-(1 / B) ∑_i ∑_j c_{i,j} log p_{i,j}`. -/
noncomputable def crossEntropyLoss {B C : ℕ} (c p : Fin B → Fin C → ℝ) : ℝ :=
  -(∑ i : Fin B, ∑ j : Fin C, c i j * Real.log (p i j)) / B

/-- Definitional equation for `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {B C : ℕ} (c p : Fin B → Fin C → ℝ) :
    crossEntropyLoss c p = -(∑ i : Fin B, ∑ j : Fin C, c i j * Real.log (p i j)) / B := rfl

/-- Unnegated cross-entropy expression `(1 / B) ∑_i ∑_j c_{i,j} log p_{i,j}`. -/
noncomputable def printedCrossEntropyLoss {B C : ℕ} (c p : Fin B → Fin C → ℝ) : ℝ :=
  (∑ i : Fin B, ∑ j : Fin C, c i j * Real.log (p i j)) / B

/-- Definitional equation for `printedCrossEntropyLoss`. -/
theorem printedCrossEntropyLoss_def {B C : ℕ} (c p : Fin B → Fin C → ℝ) :
    printedCrossEntropyLoss c p = (∑ i : Fin B, ∑ j : Fin C, c i j * Real.log (p i j)) / B := rfl

/-- `printedCrossEntropyLoss` is the negation of `crossEntropyLoss`. -/
theorem printedCrossEntropyLoss_eq_neg {B C : ℕ} (c p : Fin B → Fin C → ℝ) :
    printedCrossEntropyLoss c p = -crossEntropyLoss c p := by
  rw [printedCrossEntropyLoss_def, crossEntropyLoss_def]
  ring

/-- Multi-class cross-entropy loss is nonnegative whenever `0 ≤ c i j` and `0 < p i j ≤ 1`. -/
theorem crossEntropyLoss_nonneg {B C : ℕ} (c p : Fin B → Fin C → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hpPos : ∀ i j, 0 < p i j) (hpLe : ∀ i j, p i j ≤ 1) :
    0 ≤ crossEntropyLoss c p := by
  rw [crossEntropyLoss_def]
  have hTerm : ∀ i j, c i j * Real.log (p i j) ≤ 0 := fun i j ↦
    mul_nonpos_of_nonneg_of_nonpos (hc i j) (Real.log_nonpos (hpPos i j).le (hpLe i j))
  have hSum : ∑ i : Fin B, ∑ j : Fin C, c i j * Real.log (p i j) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ hTerm i j
  exact div_nonneg (neg_nonneg.mpr hSum) (Nat.cast_nonneg B)

/-- Gibbs' inequality for a single sample: the cross-entropy `-∑ j, c j * log p j` is bounded
below by the Shannon entropy `-∑ j, c j * log c j` for strictly positive probability vectors,
derived directly from `InformationTheory.discreteKLDiv_nonneg`. -/
theorem gibbs_inequality_single {C : ℕ} (c p : Fin C → ℝ)
    (hcPos : ∀ j, 0 < c j) (hpPos : ∀ j, 0 < p j)
    (hcSum : ∑ j : Fin C, c j = 1) (hpSum : ∑ j : Fin C, p j = 1) :
    -(∑ j : Fin C, c j * Real.log (c j)) ≤ -(∑ j : Fin C, c j * Real.log (p j)) := by
  have hKL : 0 ≤ InformationTheory.discreteKLDiv c p :=
    InformationTheory.discreteKLDiv_nonneg
      (fun j ↦ (hcPos j).le) (fun j ↦ (hpPos j).le) hcSum hpSum
      (fun j hp0 ↦ False.elim ((hpPos j).ne' hp0))
  rw [InformationTheory.discreteKLDiv_eq_sum] at hKL
  have hSplit : ∑ j : Fin C, c j * Real.log (c j / p j) =
      (∑ j : Fin C, c j * Real.log (c j)) - ∑ j : Fin C, c j * Real.log (p j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_div (hcPos j).ne' (hpPos j).ne', mul_sub]
  linarith

/-- Bridge from single-sample `crossEntropyLoss` on `p q : PMF (Fin C)` (`p.support ⊆ q.support`)
to `InformationTheory.pmfCrossEntropy` and `InformationTheory.pmfShannonEntropyReal`. -/
theorem pmfShannonEntropyReal_le_singleCrossEntropy {C : ℕ}
    (p q : PMF (Fin C)) (hsub : p.support ⊆ q.support) :
    InformationTheory.pmfCrossEntropy p q =
      ENNReal.ofReal
        (crossEntropyLoss (fun _ : Fin 1 ↦ fun j ↦ (p j).toReal)
          (fun _ : Fin 1 ↦ fun j ↦ (q j).toReal)) ∧
      InformationTheory.pmfShannonEntropyReal p ≤
        crossEntropyLoss (fun _ : Fin 1 ↦ fun j ↦ (p j).toReal)
          (fun _ : Fin 1 ↦ fun j ↦ (q j).toReal) := by
  let ce : ℝ :=
    crossEntropyLoss (fun _ : Fin 1 ↦ fun j ↦ (p j).toReal)
      (fun _ : Fin 1 ↦ fun j ↦ (q j).toReal)
  have hce_eq : ce = ∑ j : Fin C, -(p j).toReal * Real.log (q j).toReal := by
    simp [ce, crossEntropyLoss_def, Finset.sum_neg_distrib]
  have hCross : InformationTheory.pmfCrossEntropy p q = ENNReal.ofReal ce := by
    rw [InformationTheory.pmfCrossEntropy_fintype hsub, hce_eq]
  have hce_nonneg : 0 ≤ ce := by
    rw [hce_eq]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hp_nn : 0 ≤ (p j).toReal := ENNReal.toReal_nonneg
    have hq_le_one : (q j).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one q j)
    rcases eq_or_lt_of_le (@ENNReal.toReal_nonneg (q j)) with hq0 | hq_pos
    · rw [← hq0, Real.log_zero, mul_zero]
    · have hlog : Real.log (q j).toReal ≤ 0 := Real.log_nonpos hq_pos.le hq_le_one
      nlinarith
  have hLe := InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy p q
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, hCross] at hLe
  exact ⟨hCross, (ENNReal.ofReal_le_ofReal_iff hce_nonneg).mp hLe⟩

/-- The unnegated expression `printedCrossEntropyLoss` is always nonpositive for `0 ≤ c i j`
and `0 < p i j ≤ 1`. -/
theorem printedCrossEntropyLoss_nonpos {B C : ℕ} (c p : Fin B → Fin C → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hpPos : ∀ i j, 0 < p i j) (hpLe : ∀ i j, p i j ≤ 1) :
    printedCrossEntropyLoss c p ≤ 0 := by
  rw [printedCrossEntropyLoss_eq_neg]
  exact neg_nonpos.mpr (crossEntropyLoss_nonneg c p hc hpPos hpLe)

/-- For positive batch size, normalized nonnegative targets, and strictly sub-unit positive
probabilities `0 < p i j < 1`, `printedCrossEntropyLoss` is strictly negative. -/
theorem printedCrossEntropyLoss_neg {B C : ℕ} (hB : 0 < B)
    (c p : Fin B → Fin C → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hcSum : ∀ i, ∑ j : Fin C, c i j = 1)
    (hpPos : ∀ i j, 0 < p i j) (hpLt : ∀ i j, p i j < 1) :
    printedCrossEntropyLoss c p < 0 := by
  rw [printedCrossEntropyLoss_def]
  let i0 : Fin B := ⟨0, hB⟩
  have hSumNe : ∑ j : Fin C, c i0 j ≠ 0 := by
    rw [hcSum i0]
    exact one_ne_zero
  obtain ⟨j0, _, hj0Ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNe
  have hj0Pos : 0 < c i0 j0 := lt_of_le_of_ne (hc i0 j0) (Ne.symm hj0Ne)
  have hLogNeg : Real.log (p i0 j0) < 0 := Real.log_neg (hpPos i0 j0) (hpLt i0 j0)
  have hTermNeg : c i0 j0 * Real.log (p i0 j0) < 0 := mul_neg_of_pos_of_neg hj0Pos hLogNeg
  have hTermNonpos : ∀ i j, c i j * Real.log (p i j) ≤ 0 := fun i j ↦
    mul_nonpos_of_nonneg_of_nonpos (hc i j) (Real.log_nonpos (hpPos i j).le (hpLt i j).le)
  have hRowNeg : ∑ j : Fin C, c i0 j * Real.log (p i0 j) < 0 := by
    calc ∑ j : Fin C, c i0 j * Real.log (p i0 j)
        < ∑ _j : Fin C, (0 : ℝ) :=
          Finset.sum_lt_sum (fun j _ ↦ hTermNonpos i0 j) ⟨j0, Finset.mem_univ j0, hTermNeg⟩
      _ = 0 := Finset.sum_const_zero
  have hBatchNeg : ∑ i : Fin B, ∑ j : Fin C, c i j * Real.log (p i j) < 0 := by
    calc ∑ i : Fin B, ∑ j : Fin C, c i j * Real.log (p i j)
        < ∑ _i : Fin B, (0 : ℝ) :=
          Finset.sum_lt_sum (fun i _ ↦ Finset.sum_nonpos fun j _ ↦ hTermNonpos i j)
            ⟨i0, Finset.mem_univ i0, hRowNeg⟩
      _ = 0 := Finset.sum_const_zero
  exact div_neg_of_neg_of_pos hBatchNeg (Nat.cast_pos.mpr hB)

/-- Concrete rate-`3/9` witness on `canonicalNoiselessDecoder.evalProbs (fun _ ↦ 1)`: for a
one-hot target vector on `Fin (2 ^ 3)`, the unnegated expression `printedCrossEntropyLoss` is
strictly negative while `crossEntropyLoss` is strictly positive. -/
theorem printedCrossEntropyLoss_canonical_neg :
    let c : Fin 1 → Fin (2 ^ 3) → ℝ := fun _ j ↦ if j = 0 then 1 else 0
    let p : Fin 1 → Fin (2 ^ 3) → ℝ := fun _ ↦ canonicalNoiselessDecoder.evalProbs (fun _ ↦ 1)
    printedCrossEntropyLoss c p < 0 ∧ 0 < crossEntropyLoss c p := by
  intro c p
  have hp_eq : ∀ j : Fin (2 ^ 3), p 0 j = 1 / 8 := by
    intro j
    dsimp only [p]
    rw [LightCodeDecoder.evalProbs_def, canonicalNoiselessDecoder_evalLogits_ones, softmaxProb_def]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
    norm_num
  have hlt : printedCrossEntropyLoss c p < 0 := by
    refine printedCrossEntropyLoss_neg one_pos c p
      (fun _ j ↦ by dsimp only [c]; split_ifs <;> norm_num)
      (fun _ ↦ by simp [c])
      (fun i j ↦ by fin_cases i; rw [hp_eq]; norm_num)
      (fun i j ↦ by fin_cases i; rw [hp_eq]; norm_num)
  exact ⟨hlt, by rw [printedCrossEntropyLoss_eq_neg] at hlt; linarith⟩

end Papers.arxiv_2403_10751
