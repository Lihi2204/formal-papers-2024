module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Yucong Liu,
   "Attention is a smoothed cubic spline", arXiv:2408.09624 (v1),
   https://arxiv.org/abs/2408.09624v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic

/-!
# Mathematical Description of the Transformer Architecture (`arXiv:2408.09624v1`, Section 2)

This module formalizes Section 2 of Lai, Lim, and Liu,
*Attention is a smoothed cubic spline* (`arXiv:2408.09624v1`):

1. **Columnwise activations**:
   `softMaxVec`, `softMaxMat`, `maskedSoftMaxMat`, `reluMat`, and `maskedReluMat`.
2. **Columnwise feed-forward neural networks**:
   `matRealizeANN`, `IsOneLayerNN`, and `oneLayerNN` built on `NeuralNetwork.ANN` and
   `NeuralNetwork.relu`.
3. **Attention, masked attention, and encoder--decoder attention**:
   `AffineMatLayer`, `AttentionHead`, `MultiHeadAttention`, `EncDecAttentionHead`, and
   `MultiHeadEncDecAttention` with both `SoftMax` and `ReLU` activations.
4. **Encoders, decoders, transformers, and residual connections**:
   `ReluEncoderBlock`, `ReluEncoder`, `ReluDecoderBlock`, `ReluDecoder`, `ReluEncDecBlock`,
   `ReluTransformer`, `addSelfResidual`, and `addTargetResidual`.
5. **Autoregressivity**:
   `IsAutoregressive` and `IsPartiallyAutoregressive`, together with proofs that masked
   attention modules, decoders, encoder--decoder attention modules, and transformers satisfy
   autoregressivity / partial autoregressivity.

## Source correspondence

- `\label{sec:notate}`: `softMaxVec`, `softMaxMat`, `maskedSoftMaxMat`.
- `\label{sec:nn}`: `reluMat`, `matRealizeANN`, `IsOneLayerNN`, `oneLayerNN`.
- `\label{sec:att}`:
  `AffineMatLayer`, `AttentionHead`, `MultiHeadAttention`.
- `\label{sec:enc}`:
  `ReluEncoderBlock`, `ReluEncoder`.
- `\label{sec:mask}`:
  `IsAutoregressive`, `maskedReluMat`, `AttentionHead.evalMaskedSoftMax`,
  `AttentionHead.evalMaskedRelu`, `MultiHeadAttention.evalMaskedSoftMax`,
  `MultiHeadAttention.evalMaskedRelu`, `isAutoregressive_evalMaskedSoftMax`,
  `isAutoregressive_evalMaskedRelu`.
- `\label{sec:dec}`:
  `ReluDecoderBlock`, `ReluDecoder`, `ReluDecoder.isAutoregressive`.
- `\label{sec:encdec}`:
  `EncDecAttentionHead`, `MultiHeadEncDecAttention`, `IsPartiallyAutoregressive`,
  `isPartiallyAutoregressive_evalSoftMax`, `isPartiallyAutoregressive_evalRelu`.
- `\label{sec:trans}`: `ReluEncDecBlock`, `ReluTransformer`,
  `ReluTransformer.isPartiallyAutoregressive_eval`.
- `\label{sec:norm}`: `addSelfResidual`, `addTargetResidual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09624

open NeuralNetwork

/-! ### Columnwise SoftMax, Masked SoftMax, and ReLU -/

section Activations

/-- SoftMax map `ℝ^p → ℝ^p` sending `x ↦ (exp(x_i) / ∑_j exp(x_j))_i`. -/
noncomputable def softMaxVec {p : ℕ} (x : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ Real.exp (x i) / ∑ j : Fin p, Real.exp (x j)

/-- Columnwise SoftMax on matrices `ℝ^{n × p} → ℝ^{n × p}`. -/
noncomputable def softMaxMat {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ softMaxVec (fun r ↦ X r j) i

/-- Columnwise upper-triangular causal-masked SoftMax on `ℝ^{p × p} → ℝ^{p × p}`, corresponding to
`SoftMax(mask(M))` where `mask(M)_{ij} = M_{ij}` for `i ≤ j` and `-∞` for `i > j`
(`exp(-∞) = 0`). -/
noncomputable def maskedSoftMaxMat {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if i ≤ j then
      Real.exp (M i j) / ∑ r ∈ Finset.univ.filter (fun r : Fin p ↦ r ≤ j), Real.exp (M r j)
    else 0

@[simp, grind =]
lemma maskedSoftMaxMat_of_gt {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) {i j : Fin p} (hij : j < i) :
    maskedSoftMaxMat M i j = 0 := by
  simp [maskedSoftMaxMat, not_le.mpr hij]

lemma maskedSoftMaxMat_of_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) {i j : Fin p} (hij : i ≤ j) :
    maskedSoftMaxMat M i j =
      Real.exp (M i j) / ∑ r ∈ Finset.univ.filter (fun r : Fin p ↦ r ≤ j), Real.exp (M r j) := by
  simp [maskedSoftMaxMat, hij]

/-- Entrywise ReLU on matrices `ℝ^{n × p} → ℝ^{n × p}`. -/
noncomputable def reluMat {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ NeuralNetwork.relu (X i j)

@[simp, grind =]
lemma reluMat_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    reluMat X i j = NeuralNetwork.relu (X i j) :=
  rfl

/-- Entrywise upper-triangular causal-masked ReLU `ReLU(mask(M))` on `ℝ^{p × p} → ℝ^{p × p}`,
returning `ReLU(M_{ij})` for `i ≤ j` and `0` (`ReLU(-∞)`) for `i > j`. -/
noncomputable def maskedReluMat {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then NeuralNetwork.relu (M i j) else 0

lemma maskedReluMat_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    maskedReluMat M = Matrix.of fun i j ↦ if i ≤ j then NeuralNetwork.relu (M i j) else 0 :=
  rfl

@[simp, grind =]
lemma maskedReluMat_apply {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    maskedReluMat M i j = if i ≤ j then NeuralNetwork.relu (M i j) else 0 :=
  rfl

end Activations

/-! ### Columnwise Feed-Forward ReLU Neural Networks -/

section MatrixANN

/-- Columnwise realization of a feed-forward ReLU neural network `Φ : NeuralNetwork.ANN` on a
matrix `X : Matrix (Fin Φ.inDim) (Fin p) ℝ`, applying `Φ.realize NeuralNetwork.relu` to each
column of `X`. -/
noncomputable def matRealizeANN (Φ : NeuralNetwork.ANN) {p : ℕ}
    (X : Matrix (Fin Φ.inDim) (Fin p) ℝ) : Matrix (Fin Φ.outDim) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Φ.realize NeuralNetwork.relu (fun r ↦ X r j) i

lemma matRealizeANN_def (Φ : NeuralNetwork.ANN) {p : ℕ}
    (X : Matrix (Fin Φ.inDim) (Fin p) ℝ) :
    matRealizeANN Φ X = Matrix.of fun i j ↦ Φ.realize NeuralNetwork.relu (fun r ↦ X r j) i :=
  rfl

@[simp, grind =]
lemma matRealizeANN_apply (Φ : NeuralNetwork.ANN) {p : ℕ}
    (X : Matrix (Fin Φ.inDim) (Fin p) ℝ) (i : Fin Φ.outDim) (j : Fin p) :
    matRealizeANN Φ X i j = Φ.realize NeuralNetwork.relu (fun r ↦ X r j) i :=
  rfl

/-- Predicate stating that `Φ : NeuralNetwork.ANN` is a one-hidden-layer neural network
`x ↦ W₂ (ReLU (W₁ x + b₁)) + b₂` (`Φ.hiddenLength = 1`, i.e., `Φ.length = 2`). -/
def IsOneLayerNN (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.hiddenLength = 1

lemma isOneLayerNN_def (Φ : NeuralNetwork.ANN) : IsOneLayerNN Φ ↔ Φ.hiddenLength = 1 :=
  Iff.rfl

/-- Construct a one-hidden-layer neural network `x ↦ W₂ (ReLU (W₁ x + b₁)) + b₂` with input
dimension `n`, hidden width `h`, and output dimension `m`. -/
def oneLayerNN {n h m : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin m) (Fin h) ℝ) (b₂ : Fin m → ℝ) : NeuralNetwork.ANN :=
  ⟨n, m, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩

lemma oneLayerNN_def {n h m : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin m) (Fin h) ℝ) (b₂ : Fin m → ℝ) :
    oneLayerNN W₁ b₁ W₂ b₂ = ⟨n, m, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩ :=
  rfl

@[simp, grind =]
lemma oneLayerNN_inDim {n h m : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin m) (Fin h) ℝ) (b₂ : Fin m → ℝ) :
    (oneLayerNN W₁ b₁ W₂ b₂).inDim = n :=
  rfl

@[simp, grind =]
lemma oneLayerNN_outDim {n h m : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin m) (Fin h) ℝ) (b₂ : Fin m → ℝ) :
    (oneLayerNN W₁ b₁ W₂ b₂).outDim = m :=
  rfl

lemma isOneLayerNN_oneLayerNN {n h m : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin m) (Fin h) ℝ) (b₂ : Fin m → ℝ) :
    IsOneLayerNN (oneLayerNN W₁ b₁ W₂ b₂) :=
  rfl

@[simp, grind =]
lemma realize_oneLayerNN {n h m : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin m) (Fin h) ℝ) (b₂ : Fin m → ℝ) (x : Fin n → ℝ) :
    (oneLayerNN W₁ b₁ W₂ b₂).realize NeuralNetwork.relu x =
      W₂.mulVec (multidimAct NeuralNetwork.relu (W₁.mulVec x + b₁)) + b₂ :=
  rfl

end MatrixANN

/-! ### Affine Matrix Layers and Attention Modules -/

section Attention

/-- An affine matrix layer `X ↦ A * X + B` mapping `ℝ^{n × p} → ℝ^{m × p}`. -/
@[ext]
structure AffineMatLayer (n p m : ℕ) where
  /-- Weight matrix `A ∈ ℝ^{m × n}`. -/
  weight : Matrix (Fin m) (Fin n) ℝ
  /-- Bias matrix `B ∈ ℝ^{m × p}`. -/
  bias : Matrix (Fin m) (Fin p) ℝ

namespace AffineMatLayer

/-- Evaluate an `AffineMatLayer` on `X : Matrix (Fin n) (Fin p) ℝ`. -/
def eval {n p m : ℕ} (L : AffineMatLayer n p m) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  L.weight * X + L.bias

lemma eval_def {n p m : ℕ} (L : AffineMatLayer n p m) (X : Matrix (Fin n) (Fin p) ℝ) :
    L.eval X = L.weight * X + L.bias :=
  rfl

@[simp, grind =]
lemma eval_apply {n p m : ℕ} (L : AffineMatLayer n p m) (X : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin m) (j : Fin p) :
    L.eval X i j = (∑ r : Fin n, L.weight i r * X r j) + L.bias i j := by
  simp [eval, Matrix.mul_apply]

end AffineMatLayer

/-- A single-head self-attention module with query, key, and value affine
layers `Q, K : ℝ^{n × p} → ℝ^{d × p}` and `V : ℝ^{n × p} → ℝ^{m × p}`. -/
@[ext]
structure AttentionHead (n p d m : ℕ) where
  /-- Query projection `Q(X) = A_Q X + B_Q`. -/
  qLayer : AffineMatLayer n p d
  /-- Key projection `K(X) = A_K X + B_K`. -/
  kLayer : AffineMatLayer n p d
  /-- Value projection `V(X) = A_V X + B_V`. -/
  vLayer : AffineMatLayer n p m

namespace AttentionHead

/-- SoftMax-activated self-attention `V(X) * SoftMax(K(X)ᵀ * Q(X))`. -/
noncomputable def evalSoftMax {n p d m : ℕ} (H : AttentionHead n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  H.vLayer.eval X * softMaxMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval X)

/-- ReLU-activated self-attention `V(X) * ReLU(K(X)ᵀ * Q(X))`. -/
noncomputable def evalRelu {n p d m : ℕ} (H : AttentionHead n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  H.vLayer.eval X * reluMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval X)

lemma evalRelu_def {n p d m : ℕ} (H : AttentionHead n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    H.evalRelu X =
      H.vLayer.eval X * reluMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval X) :=
  rfl

/-- SoftMax-activated masked self-attention `V(X) * SoftMax(mask(K(X)ᵀ * Q(X)))`. -/
noncomputable def evalMaskedSoftMax {n p d m : ℕ} (H : AttentionHead n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  H.vLayer.eval X * maskedSoftMaxMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval X)

/-- ReLU-activated masked self-attention `V(X) * ReLU(mask(K(X)ᵀ * Q(X)))`. -/
noncomputable def evalMaskedRelu {n p d m : ℕ} (H : AttentionHead n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  H.vLayer.eval X * maskedReluMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval X)

lemma evalMaskedRelu_def {n p d m : ℕ} (H : AttentionHead n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    H.evalMaskedRelu X =
      H.vLayer.eval X * maskedReluMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval X) :=
  rfl

end AttentionHead

/-- An `h`-headed attention module stacking `h` heads vertically into a map
`ℝ^{n × p} → ℝ^{(h * m) × p}`. -/
@[ext]
structure MultiHeadAttention (h n p d m : ℕ) where
  /-- Tuple of `h` single-head attention modules. -/
  heads : Fin h → AttentionHead n p d m

namespace MultiHeadAttention

/-- Vertical stacking of `h` single-head SoftMax attention outputs. -/
noncomputable def evalSoftMax {h n p d m : ℕ} (M : MultiHeadAttention h n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin (h * m)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let pIdx := finProdFinEquiv.symm idx
    (M.heads pIdx.1).evalSoftMax X pIdx.2 j

/-- Vertical stacking of `h` single-head ReLU attention outputs. -/
noncomputable def evalRelu {h n p d m : ℕ} (M : MultiHeadAttention h n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin (h * m)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let pIdx := finProdFinEquiv.symm idx
    (M.heads pIdx.1).evalRelu X pIdx.2 j

lemma evalRelu_def {h n p d m : ℕ} (M : MultiHeadAttention h n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    M.evalRelu X = Matrix.of fun idx j ↦
      let pIdx := finProdFinEquiv.symm idx
      (M.heads pIdx.1).evalRelu X pIdx.2 j :=
  rfl

/-- Vertical stacking of `h` single-head masked SoftMax attention outputs. -/
noncomputable def evalMaskedSoftMax {h n p d m : ℕ} (M : MultiHeadAttention h n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin (h * m)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let pIdx := finProdFinEquiv.symm idx
    (M.heads pIdx.1).evalMaskedSoftMax X pIdx.2 j

/-- Vertical stacking of `h` single-head masked ReLU attention outputs. -/
noncomputable def evalMaskedRelu {h n p d m : ℕ} (M : MultiHeadAttention h n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin (h * m)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let pIdx := finProdFinEquiv.symm idx
    (M.heads pIdx.1).evalMaskedRelu X pIdx.2 j

lemma evalMaskedRelu_def {h n p d m : ℕ} (M : MultiHeadAttention h n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    M.evalMaskedRelu X = Matrix.of fun idx j ↦
      let pIdx := finProdFinEquiv.symm idx
      (M.heads pIdx.1).evalMaskedRelu X pIdx.2 j :=
  rfl

@[simp, grind =]
lemma evalRelu_apply {h n p d m : ℕ} (M : MultiHeadAttention h n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin h) (i : Fin m) (j : Fin p) :
    M.evalRelu X (finProdFinEquiv (a, i)) j = (M.heads a).evalRelu X i j := by
  dsimp only [evalRelu, Matrix.of_apply]
  rw [Equiv.symm_apply_apply]

@[simp, grind =]
lemma evalMaskedRelu_apply {h n p d m : ℕ} (M : MultiHeadAttention h n p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) (a : Fin h) (i : Fin m) (j : Fin p) :
    M.evalMaskedRelu X (finProdFinEquiv (a, i)) j = (M.heads a).evalMaskedRelu X i j := by
  dsimp only [evalMaskedRelu, Matrix.of_apply]
  rw [Equiv.symm_apply_apply]

end MultiHeadAttention

/-- Single-head encoder--decoder attention module taking encoder keys/values
from `X ∈ ℝ^{n × p}` and decoder queries from `Y ∈ ℝ^{r × p}`. -/
@[ext]
structure EncDecAttentionHead (n r p d m : ℕ) where
  /-- Query projection `Q(Y) = A_Q Y + B_Q` on decoder state `Y`. -/
  qLayer : AffineMatLayer r p d
  /-- Key projection `K(X) = A_K X + B_K` on encoder state `X`. -/
  kLayer : AffineMatLayer n p d
  /-- Value projection `V(X) = A_V X + B_V` on encoder state `X`. -/
  vLayer : AffineMatLayer n p m

namespace EncDecAttentionHead

/-- SoftMax-activated encoder--decoder attention `V(X) * SoftMax(K(X)ᵀ * Q(Y))`. -/
noncomputable def evalSoftMax {n r p d m : ℕ} (H : EncDecAttentionHead n r p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  H.vLayer.eval X * softMaxMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval Y)

/-- ReLU-activated encoder--decoder attention `V(X) * ReLU(K(X)ᵀ * Q(Y))`. -/
noncomputable def evalRelu {n r p d m : ℕ} (H : EncDecAttentionHead n r p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  H.vLayer.eval X * reluMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval Y)

lemma evalRelu_def {n r p d m : ℕ} (H : EncDecAttentionHead n r p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    H.evalRelu X Y =
      H.vLayer.eval X * reluMat (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval Y) :=
  rfl

end EncDecAttentionHead

/-- Multihead encoder--decoder attention module stacking `h` encoder--decoder heads vertically. -/
@[ext]
structure MultiHeadEncDecAttention (h n r p d m : ℕ) where
  /-- Tuple of `h` encoder--decoder attention heads. -/
  heads : Fin h → EncDecAttentionHead n r p d m

namespace MultiHeadEncDecAttention

/-- Vertical stacking of `h` SoftMax encoder--decoder attention heads. -/
noncomputable def evalSoftMax {h n r p d m : ℕ} (M : MultiHeadEncDecAttention h n r p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    Matrix (Fin (h * m)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let pIdx := finProdFinEquiv.symm idx
    (M.heads pIdx.1).evalSoftMax X Y pIdx.2 j

/-- Vertical stacking of `h` ReLU encoder--decoder attention heads. -/
noncomputable def evalRelu {h n r p d m : ℕ} (M : MultiHeadEncDecAttention h n r p d m)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    Matrix (Fin (h * m)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let pIdx := finProdFinEquiv.symm idx
    (M.heads pIdx.1).evalRelu X Y pIdx.2 j

end MultiHeadEncDecAttention

end Attention

/-! ### Autoregressivity and Partial Autoregressivity -/

section Autoregressive

/-- A map `f : ℝ^{n × p} → ℝ^{m × p}` is *autoregressive* if the `j`-th
column of `f(X)` depends only on the first `j` columns `X_{·, 0}, ..., X_{·, j}` of `X`. -/
def IsAutoregressive {n m p : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ (X X' : Matrix (Fin n) (Fin p) ℝ) (j : Fin p),
    (∀ k : Fin p, k ≤ j → ∀ i : Fin n, X i k = X' i k) →
    ∀ i : Fin m, f X i j = f X' i j

/-- A map `f : ℝ^{n × p} × ℝ^{r × p} → ℝ^{m × p}` is *partially autoregressive* if `Y ↦ f(X, Y)`
is autoregressive for every fixed `X`. -/
def IsPartiallyAutoregressive {n r m p : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin p) ℝ, IsAutoregressive (f X)

/-- Columnwise neural networks are autoregressive (each output column `j` depends only on input
column `j`). -/
theorem isAutoregressive_matRealizeANN (Φ : NeuralNetwork.ANN) (p : ℕ) :
    IsAutoregressive (matRealizeANN Φ (p := p)) := by
  intro X X' j hcol i
  simp only [matRealizeANN_apply]
  congr 1
  funext r
  exact hcol j (le_refl j) r

/-- Composition of two autoregressive maps is autoregressive. -/
theorem IsAutoregressive.comp {n k m p : ℕ}
    {g : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin k) (Fin p) ℝ}
    {f : Matrix (Fin k) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ}
    (hf : IsAutoregressive f) (hg : IsAutoregressive g) :
    IsAutoregressive (fun X ↦ f (g X)) := by
  intro X X' j hcol i
  exact hf (g X) (g X') j (fun r hr a ↦ hg X X' r (fun s hs b ↦ hcol s (hs.trans hr) b) a) i

private lemma affineMatLayer_col_eq {n p m : ℕ} (L : AffineMatLayer n p m)
    {X X' : Matrix (Fin n) (Fin p) ℝ} {k : Fin p}
    (hk : ∀ i : Fin n, X i k = X' i k) (r : Fin m) :
    L.eval X r k = L.eval X' r k := by
  simp only [AffineMatLayer.eval_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hk i]

/-- Single-head SoftMax-activated masked attention is autoregressive. -/
theorem isAutoregressive_evalMaskedSoftMax_head {n p d m : ℕ} (H : AttentionHead n p d m) :
    IsAutoregressive H.evalMaskedSoftMax := by
  intro X X' j hcol i
  simp only [AttentionHead.evalMaskedSoftMax, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrj : r ≤ j
  · have hV : H.vLayer.eval X i r = H.vLayer.eval X' i r :=
      affineMatLayer_col_eq H.vLayer (hcol r hrj) i
    have hnum : (Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval X) r j =
        (Matrix.transpose (H.kLayer.eval X') * H.qLayer.eval X') r j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [affineMatLayer_col_eq H.kLayer (hcol r hrj) a,
        affineMatLayer_col_eq H.qLayer (hcol j (le_refl j)) a]
    have hden :
        (∑ s ∈ Finset.univ.filter (fun s : Fin p ↦ s ≤ j),
          Real.exp ((Matrix.transpose (H.kLayer.eval X) * H.qLayer.eval X) s j)) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin p ↦ s ≤ j),
          Real.exp ((Matrix.transpose (H.kLayer.eval X') * H.qLayer.eval X') s j)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsj : s ≤ j := (Finset.mem_filter.mp hs).2
      congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [affineMatLayer_col_eq H.kLayer (hcol s hsj) a,
        affineMatLayer_col_eq H.qLayer (hcol j (le_refl j)) a]
    rw [hV, maskedSoftMaxMat_of_le _ hrj, maskedSoftMaxMat_of_le _ hrj, hnum, hden]
  · push Not at hrj
    simp [maskedSoftMaxMat_of_gt _ hrj]

/-- Single-head ReLU-activated masked attention is autoregressive. -/
theorem isAutoregressive_evalMaskedRelu_head {n p d m : ℕ} (H : AttentionHead n p d m) :
    IsAutoregressive H.evalMaskedRelu := by
  intro X X' j hcol i
  simp only [AttentionHead.evalMaskedRelu, Matrix.mul_apply, maskedReluMat_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrj : r ≤ j
  · simp only [hrj, ↓reduceIte]
    have hV : H.vLayer.eval X i r = H.vLayer.eval X' i r :=
      affineMatLayer_col_eq H.vLayer (hcol r hrj) i
    have hS : (∑ a, Matrix.transpose (H.kLayer.eval X) r a * H.qLayer.eval X a j) =
        (∑ a, Matrix.transpose (H.kLayer.eval X') r a * H.qLayer.eval X' a j) := by
      simp only [Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [affineMatLayer_col_eq H.kLayer (hcol r hrj) a,
        affineMatLayer_col_eq H.qLayer (hcol j (le_refl j)) a]
    rw [hV, hS]
  · simp [hrj]

/-- Multihead SoftMax-activated masked attention is autoregressive. -/
theorem isAutoregressive_evalMaskedSoftMax {h n p d m : ℕ} (M : MultiHeadAttention h n p d m) :
    IsAutoregressive M.evalMaskedSoftMax := by
  intro X X' j hcol idx
  exact isAutoregressive_evalMaskedSoftMax_head (M.heads _) X X' j hcol _

/-- Multihead ReLU-activated masked attention is autoregressive. -/
theorem isAutoregressive_evalMaskedRelu {h n p d m : ℕ} (M : MultiHeadAttention h n p d m) :
    IsAutoregressive M.evalMaskedRelu := by
  intro X X' j hcol idx
  exact isAutoregressive_evalMaskedRelu_head (M.heads _) X X' j hcol _

/-- SoftMax-activated encoder--decoder attention is partially autoregressive in `Y`. -/
theorem isPartiallyAutoregressive_evalSoftMax {h n r p d m : ℕ}
    (M : MultiHeadEncDecAttention h n r p d m) :
    IsPartiallyAutoregressive M.evalSoftMax := by
  intro X Y Y' j hcol idx
  simp only [MultiHeadEncDecAttention.evalSoftMax, EncDecAttentionHead.evalSoftMax,
    Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  simp only [softMaxMat, softMaxVec, Matrix.of_apply]
  have hcolj : ∀ (t : Fin p),
      (Matrix.transpose ((M.heads (finProdFinEquiv.symm idx).1).kLayer.eval X) *
        (M.heads (finProdFinEquiv.symm idx).1).qLayer.eval Y) t j =
      (Matrix.transpose ((M.heads (finProdFinEquiv.symm idx).1).kLayer.eval X) *
        (M.heads (finProdFinEquiv.symm idx).1).qLayer.eval Y') t j := by
    intro t
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [affineMatLayer_col_eq _ (hcol j (le_refl j)) a]
  rw [hcolj s]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hcolj t]

/-- ReLU-activated encoder--decoder attention is partially autoregressive in `Y`. -/
theorem isPartiallyAutoregressive_evalRelu {h n r p d m : ℕ}
    (M : MultiHeadEncDecAttention h n r p d m) :
    IsPartiallyAutoregressive M.evalRelu := by
  intro X Y Y' j hcol idx
  simp only [MultiHeadEncDecAttention.evalRelu, EncDecAttentionHead.evalRelu,
    Matrix.of_apply, Matrix.mul_apply, reluMat_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 2
  simp only [Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [affineMatLayer_col_eq _ (hcol j (le_refl j)) a]

end Autoregressive

/-! ### Encoders, Decoders, Transformers, and Residual Connections -/

section Architectures

/-- A ReLU-activated encoder block `ε = φ ∘ α : ℝ^{n × p} → ℝ^{n' × p}`,
consisting of an `h`-headed ReLU attention module `α` followed by a columnwise ReLU neural
network `φ` (optionally required to be one-hidden-layer). -/
structure ReluEncoderBlock (p n n' : ℕ) where
  /-- Number of attention heads `h`. -/
  numHeads : ℕ
  /-- Query/key projection dimension `d`. -/
  qkDim : ℕ
  /-- Value output row dimension `m` per head. -/
  headOutDim : ℕ
  /-- Multihead ReLU attention module `α : ℝ^{n × p} → ℝ^{(h * m) × p}`. -/
  attn : MultiHeadAttention numHeads n p qkDim headOutDim
  /-- Feed-forward ReLU neural network `φ`. -/
  ffn : NeuralNetwork.ANN
  /-- Dimension compatibility `φ.inDim = h * m`. -/
  hin : ffn.inDim = numHeads * headOutDim
  /-- Output dimension compatibility `φ.outDim = n'`. -/
  hout : ffn.outDim = n'

namespace ReluEncoderBlock

/-- Evaluate a `ReluEncoderBlock` on `X : Matrix (Fin n) (Fin p) ℝ`. -/
noncomputable def eval {p n n' : ℕ} (B : ReluEncoderBlock p n n')
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n') (Fin p) ℝ :=
  let Z := Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦
    B.attn.evalRelu X (i.cast B.hin) j
  Matrix.of fun (i : Fin n') (j : Fin p) ↦ matRealizeANN B.ffn Z (i.cast B.hout.symm) j

lemma eval_def {p n n' : ℕ} (B : ReluEncoderBlock p n n')
    (X : Matrix (Fin n) (Fin p) ℝ) :
    B.eval X =
      let Z := Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦
        B.attn.evalRelu X (i.cast B.hin) j
      Matrix.of fun (i : Fin n') (j : Fin p) ↦ matRealizeANN B.ffn Z (i.cast B.hout.symm) j :=
  rfl

/-- Predicate that the feed-forward network inside `B` has a single hidden layer. -/
def HasOneLayerFFN {p n n' : ℕ} (B : ReluEncoderBlock p n n') : Prop :=
  IsOneLayerNN B.ffn

end ReluEncoderBlock

/-- A `t`-layer ReLU encoder `ε_t : ℝ^{n_in × p} → ℝ^{n_out × p}`, defined
inductively as the composition of `t` ReLU encoder blocks. -/
inductive ReluEncoder : ℕ → ℕ → ℕ → ℕ → Type
  | nil {p n : ℕ} : ReluEncoder 0 p n n
  | cons {t p n_in n_mid n_out : ℕ}
      (block : ReluEncoderBlock p n_mid n_out)
      (rest : ReluEncoder t p n_in n_mid) :
      ReluEncoder (t + 1) p n_in n_out

namespace ReluEncoder

/-- Evaluate a `t`-layer ReLU encoder on `X : Matrix (Fin n_in) (Fin p) ℝ`. -/
noncomputable def eval : {t p n_in n_out : ℕ} → ReluEncoder t p n_in n_out →
    Matrix (Fin n_in) (Fin p) ℝ → Matrix (Fin n_out) (Fin p) ℝ
  | 0, _, _, _, .nil, X => X
  | _ + 1, _, _, _, .cons block rest, X => block.eval (rest.eval X)

@[simp]
lemma eval_nil {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (ReluEncoder.nil (p := p) (n := n)).eval X = X :=
  rfl

@[simp]
lemma eval_cons {t p n_in n_mid n_out : ℕ}
    (block : ReluEncoderBlock p n_mid n_out) (rest : ReluEncoder t p n_in n_mid)
    (X : Matrix (Fin n_in) (Fin p) ℝ) :
    (ReluEncoder.cons block rest).eval X = block.eval (rest.eval X) :=
  rfl

/-- Predicate that every encoder block in `E` uses a one-hidden-layer feed-forward network. -/
def HasOneLayerFFNs : {t p n_in n_out : ℕ} → ReluEncoder t p n_in n_out → Prop
  | 0, _, _, _, .nil => True
  | _ + 1, _, _, _, .cons block rest => block.HasOneLayerFFN ∧ rest.HasOneLayerFFNs

end ReluEncoder

/-- A ReLU-activated decoder block `δ = φ ∘ β : ℝ^{n × p} → ℝ^{n' × p}`,
consisting of an `h`-headed masked ReLU attention module `β` followed by a columnwise ReLU neural
network `φ`. -/
structure ReluDecoderBlock (p n n' : ℕ) where
  /-- Number of attention heads `h`. -/
  numHeads : ℕ
  /-- Query/key projection dimension `d`. -/
  qkDim : ℕ
  /-- Value output row dimension `m` per head. -/
  headOutDim : ℕ
  /-- Multihead masked ReLU attention module `β : ℝ^{n × p} → ℝ^{(h * m) × p}`. -/
  maskedAttn : MultiHeadAttention numHeads n p qkDim headOutDim
  /-- Feed-forward ReLU neural network `φ`. -/
  ffn : NeuralNetwork.ANN
  /-- Dimension compatibility `φ.inDim = h * m`. -/
  hin : ffn.inDim = numHeads * headOutDim
  /-- Output dimension compatibility `φ.outDim = n'`. -/
  hout : ffn.outDim = n'

namespace ReluDecoderBlock

/-- Evaluate a `ReluDecoderBlock` on `X : Matrix (Fin n) (Fin p) ℝ`. -/
noncomputable def eval {p n n' : ℕ} (B : ReluDecoderBlock p n n')
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n') (Fin p) ℝ :=
  let Z := Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦
    B.maskedAttn.evalMaskedRelu X (i.cast B.hin) j
  Matrix.of fun (i : Fin n') (j : Fin p) ↦ matRealizeANN B.ffn Z (i.cast B.hout.symm) j

lemma eval_def {p n n' : ℕ} (B : ReluDecoderBlock p n n')
    (X : Matrix (Fin n) (Fin p) ℝ) :
    B.eval X =
      let Z := Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦
        B.maskedAttn.evalMaskedRelu X (i.cast B.hin) j
      Matrix.of fun (i : Fin n') (j : Fin p) ↦ matRealizeANN B.ffn Z (i.cast B.hout.symm) j :=
  rfl

/-- Predicate that the feed-forward network inside `B` has a single hidden layer. -/
def HasOneLayerFFN {p n n' : ℕ} (B : ReluDecoderBlock p n n') : Prop :=
  IsOneLayerNN B.ffn

/-- Every ReLU decoder block is autoregressive. -/
theorem isAutoregressive_eval {p n n' : ℕ} (B : ReluDecoderBlock p n n') :
    IsAutoregressive B.eval := by
  intro X X' j hcol i
  simp only [eval, Matrix.of_apply, matRealizeANN_apply]
  congr 1
  funext r
  exact isAutoregressive_evalMaskedRelu B.maskedAttn X X' j hcol (r.cast B.hin)

end ReluDecoderBlock

/-- A `t`-layer ReLU decoder `δ_t : ℝ^{n_in × p} → ℝ^{n_out × p}`, defined
inductively as the composition of `t` ReLU decoder blocks. -/
inductive ReluDecoder : ℕ → ℕ → ℕ → ℕ → Type
  | nil {p n : ℕ} : ReluDecoder 0 p n n
  | cons {t p n_in n_mid n_out : ℕ}
      (block : ReluDecoderBlock p n_mid n_out)
      (rest : ReluDecoder t p n_in n_mid) :
      ReluDecoder (t + 1) p n_in n_out

namespace ReluDecoder

/-- Evaluate a `t`-layer ReLU decoder on `X : Matrix (Fin n_in) (Fin p) ℝ`. -/
noncomputable def eval : {t p n_in n_out : ℕ} → ReluDecoder t p n_in n_out →
    Matrix (Fin n_in) (Fin p) ℝ → Matrix (Fin n_out) (Fin p) ℝ
  | 0, _, _, _, .nil, X => X
  | _ + 1, _, _, _, .cons block rest, X => block.eval (rest.eval X)

@[simp]
lemma eval_nil {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (ReluDecoder.nil (p := p) (n := n)).eval X = X :=
  rfl

@[simp]
lemma eval_cons {t p n_in n_mid n_out : ℕ}
    (block : ReluDecoderBlock p n_mid n_out) (rest : ReluDecoder t p n_in n_mid)
    (X : Matrix (Fin n_in) (Fin p) ℝ) :
    (ReluDecoder.cons block rest).eval X = block.eval (rest.eval X) :=
  rfl

/-- Predicate that every decoder block in `D` uses a one-hidden-layer feed-forward network. -/
def HasOneLayerFFNs : {t p n_in n_out : ℕ} → ReluDecoder t p n_in n_out → Prop
  | 0, _, _, _, .nil => True
  | _ + 1, _, _, _, .cons block rest => block.HasOneLayerFFN ∧ rest.HasOneLayerFFNs

/-- Every `t`-layer ReLU decoder is autoregressive. -/
theorem isAutoregressive_eval : {t p n_in n_out : ℕ} → (D : ReluDecoder t p n_in n_out) →
    IsAutoregressive D.eval
  | 0, _, _, _, .nil => fun _ _ _ hcol i ↦ hcol _ (le_refl _) i
  | _ + 1, _, _, _, .cons block rest =>
    block.isAutoregressive_eval.comp rest.isAutoregressive_eval

end ReluDecoder

/-- A ReLU encoder--decoder block `τ(X, Y) = φ(γ(X, β(Y))) : ℝ^{n × p} × ℝ^{r × p} → ℝ^{r' × p}`. -/
structure ReluEncDecBlock (p n r r' : ℕ) where
  /-- Number of heads for masked self-attention `β` on `Y`. -/
  selfHeads : ℕ
  /-- Query/key inner dimension for masked self-attention `β`. -/
  selfQkDim : ℕ
  /-- Per-head output row dimension for masked self-attention `β`. -/
  selfOutDim : ℕ
  /-- Masked multi-head self-attention sublayer `β` acting on `Y`. -/
  maskedAttn : MultiHeadAttention selfHeads r p selfQkDim selfOutDim
  /-- Number of heads for encoder--decoder cross-attention `γ` on `(X, β(Y))`. -/
  crossHeads : ℕ
  /-- Query/key inner dimension for encoder--decoder cross-attention `γ`. -/
  crossQkDim : ℕ
  /-- Per-head output row dimension for encoder--decoder cross-attention `γ`. -/
  crossOutDim : ℕ
  /-- Encoder--decoder multi-head cross-attention sublayer `γ` acting on `(X, β(Y))`. -/
  encDecAttn :
    MultiHeadEncDecAttention crossHeads n (selfHeads * selfOutDim) p crossQkDim crossOutDim
  /-- Feed-forward ReLU neural network `φ`. -/
  ffn : NeuralNetwork.ANN
  hin : ffn.inDim = crossHeads * crossOutDim
  hout : ffn.outDim = r'

namespace ReluEncDecBlock

/-- Evaluate a `ReluEncDecBlock` on `(X, Y)`. -/
noncomputable def eval {p n r r' : ℕ} (B : ReluEncDecBlock p n r r')
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    Matrix (Fin r') (Fin p) ℝ :=
  let Y₁ := B.maskedAttn.evalMaskedRelu Y
  let Y₂ := B.encDecAttn.evalRelu X Y₁
  let Z := Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦ Y₂ (i.cast B.hin) j
  Matrix.of fun (i : Fin r') (j : Fin p) ↦ matRealizeANN B.ffn Z (i.cast B.hout.symm) j

lemma eval_def {p n r r' : ℕ} (B : ReluEncDecBlock p n r r')
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    B.eval X Y =
      let Y₁ := B.maskedAttn.evalMaskedRelu Y
      let Y₂ := B.encDecAttn.evalRelu X Y₁
      let Z := Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦ Y₂ (i.cast B.hin) j
      Matrix.of fun (i : Fin r') (j : Fin p) ↦ matRealizeANN B.ffn Z (i.cast B.hout.symm) j :=
  rfl

/-- Every ReLU encoder--decoder block is partially autoregressive in `Y`. -/
theorem isPartiallyAutoregressive_eval {p n r r' : ℕ} (B : ReluEncDecBlock p n r r') :
    IsPartiallyAutoregressive B.eval := by
  intro X
  have h1 : IsAutoregressive B.maskedAttn.evalMaskedRelu :=
    isAutoregressive_evalMaskedRelu B.maskedAttn
  have h2 : IsAutoregressive (B.encDecAttn.evalRelu X) :=
    isPartiallyAutoregressive_evalRelu B.encDecAttn X
  have h12 :
      IsAutoregressive (fun Y ↦ B.encDecAttn.evalRelu X (B.maskedAttn.evalMaskedRelu Y)) :=
    h2.comp h1
  intro Y Y' j hcol i
  simp only [eval, Matrix.of_apply, matRealizeANN_apply]
  congr 1
  funext a
  exact h12 Y Y' j hcol (a.cast B.hin)

end ReluEncDecBlock

/-- A stack of `t` homogeneous ReLU encoder--decoder blocks
`τ_t : ℝ^{n_enc × p} × ℝ^{r × p} → ℝ^{r × p}`. -/
inductive ReluEncDecStack : ℕ → ℕ → ℕ → ℕ → Type
  | nil {p n_enc r : ℕ} : ReluEncDecStack 0 p n_enc r
  | cons {t p n_enc r : ℕ}
      (block : ReluEncDecBlock p n_enc r r)
      (rest : ReluEncDecStack t p n_enc r) :
      ReluEncDecStack (t + 1) p n_enc r

namespace ReluEncDecStack

/-- Recursive evaluation `τ_0(X, Y) = Y`, `τ_i(X, Y) = block_i(X, τ_{i-1}(X, Y))`. -/
noncomputable def eval : {t p n_enc r : ℕ} → ReluEncDecStack t p n_enc r →
    Matrix (Fin n_enc) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ
  | 0, _, _, _, .nil, _, Y => Y
  | _ + 1, _, _, _, .cons block rest, X, Y => block.eval X (rest.eval X Y)

/-- Every `t`-layer encoder--decoder stack is partially autoregressive in `Y`. -/
theorem isPartiallyAutoregressive_eval : {t p n_enc r : ℕ} → (S : ReluEncDecStack t p n_enc r) →
    IsPartiallyAutoregressive S.eval
  | 0, _, _, _, .nil => fun _ _ _ _ hcol i ↦ hcol _ (le_refl _) i
  | _ + 1, _, _, _, .cons block rest => fun X ↦
    (block.isPartiallyAutoregressive_eval X).comp (rest.isPartiallyAutoregressive_eval X)

end ReluEncDecStack

/-- An `(s + t)`-layer ReLU transformer, pairing an `s`-layer encoder
`ε_s : ℝ^{n × p} → ℝ^{n_enc × p}` with `t` encoder--decoder blocks
`τ_t : ℝ^{n_enc × p} × ℝ^{r × p} → ℝ^{r × p}`. -/
structure ReluTransformer (s t p n n_enc r : ℕ) where
  /-- The `s`-layer ReLU encoder `ε_s`. -/
  encoder : ReluEncoder s p n n_enc
  /-- The `t`-layer ReLU encoder--decoder stack `τ_t`. -/
  decStack : ReluEncDecStack t p n_enc r

namespace ReluTransformer

/-- Evaluate the `(s + t)`-layer ReLU transformer `(X, Y) ↦ τ_t(ε_s(X), Y)`. -/
noncomputable def eval {s t p n n_enc r : ℕ} (T : ReluTransformer s t p n n_enc r)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    Matrix (Fin r) (Fin p) ℝ :=
  T.decStack.eval (T.encoder.eval X) Y

/-- Every `(s + t)`-layer ReLU transformer is partially autoregressive in `Y`. -/
theorem isPartiallyAutoregressive_eval {s t p n n_enc r : ℕ}
    (T : ReluTransformer s t p n n_enc r) :
    IsPartiallyAutoregressive T.eval :=
  fun X ↦ T.decStack.isPartiallyAutoregressive_eval (T.encoder.eval X)

end ReluTransformer

/-- Residual connection `f + ι : X ↦ f(X) + X` for self-maps `ℝ^{n × p} → ℝ^{n × p}`. -/
def addSelfResidual {n p : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  f X + X

/-- Residual connection `f + π : (X, Y) ↦ f(X, Y) + Y` for encoder--decoder maps
`ℝ^{n × p} × ℝ^{r × p} → ℝ^{r × p}`. -/
def addTargetResidual {n r p : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin r) (Fin p) ℝ) :
    Matrix (Fin r) (Fin p) ℝ :=
  f X Y + Y

end Architectures

end Papers.arxiv_2408_09624
