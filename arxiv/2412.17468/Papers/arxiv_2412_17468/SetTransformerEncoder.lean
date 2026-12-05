module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Attention

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set Transformer and Combined Deep Set + Set Transformer Encoder

This module formalizes the permutation-invariant multiset attention building blocks (`MAB`, `ISAB`,
`PMA`) and the combined Deep Set + Set Transformer persistence-diagram encoder (`DE_i`, `ST_i`,
`DST_i`, `SetEncoder`) from Shin, Jeon, Cho, Cho, and Gwon (*Line Graph Vietoris-Rips Persistence
Diagram for Topological Graph Representation Learning*, `arXiv:2412.17468v1`), connected directly
to `PaperLib.NumericalAnalysis.Transformer.Attention`, under standard Lean axioms.

## Main declarations

- `multisetAttentionDenom`, `multisetAttentionDenom_pos`, `multisetAttentionHeadEval`,
  `multisetMultiHeadAttentionEval`, `multisetMultiHeadAttentionEval_of_finset_univ`:
  multiset scaled dot-product single-head and multi-head attention on
  `NeuralNetwork.AttentionHead` and `NeuralNetwork.MultiHeadAttention`, together with the exact
  equivalence to sequence-level `MultiHeadAttention.eval (NeuralNetwork.fullMask m n)` when keys
  and values come from `(Finset.univ : Finset (Fin n)).val.map Xkv`.
- `MABBlock`, `ISABBlock`, `PMABlock`: concrete Multihead Attention Block, Induced Set Attention
  Block, and Pooling by Multihead Attention modules acting directly on `Multiset (Fin d → ℝ)`.
- `DiagramSetEncoder`, `DeepSetTransformerEncoder`, `CanonicalDeepSetTransformerEncoder`,
  `deepSetTransformerEncoder_of_diagramSetEncoder`,
  `eval_deepSetTransformerEncoder_of_diagramSetEncoder`, `exists_st0_interaction_sensitive`:
  two-branch persistence-diagram set encoders, the concrete combined Deep Set + Set Transformer
  architecture with positive internal widths, exact subsumption of `DiagramSetEncoder` using
  unit attention weights, and an explicit interaction-sensitivity witness `D₁, D₂` with identical
  Deep Set sums `(enc.de0 D₁).sum = (enc.de0 D₂).sum` separated by `enc.st0 D₁ ≠ enc.st0 D₂`.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 6.2: `DiagramSetEncoder`.
- Appendix C (`\label{subsection:set_encoder}`, Figure `\label{fig:set_encoder}`,
  `main.tex:1134-1179`): `MABBlock`, `ISABBlock`, `PMABlock`, `DeepSetTransformerEncoder`,
  `CanonicalDeepSetTransformerEncoder`, `deepSetTransformerEncoder_of_diagramSetEncoder`,
  `eval_deepSetTransformerEncoder_of_diagramSetEncoder`, `exists_st0_interaction_sensitive`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2412_17468

/-! ### Section 1: Multiset Multi-Head Attention on `NeuralNetwork.MultiHeadAttention` -/

section MultisetAttention

/-- Softmax normalization denominator for an `AttentionHead` queried at `q_in` over a multiset `Y`
of key/value feature vectors. -/
noncomputable def multisetAttentionDenom {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) : ℝ :=
  (Y.map (fun y ↦
    Real.exp (NeuralNetwork.attentionScore d_k (H.wq.eval q_in) (H.wk.eval y)))).sum

lemma multisetAttentionDenom_def {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) :
    multisetAttentionDenom H q_in Y =
      (Y.map (fun y ↦
        Real.exp (NeuralNetwork.attentionScore d_k (H.wq.eval q_in) (H.wk.eval y)))).sum := by rfl

@[simp] lemma multisetAttentionDenom_zero {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v) (q_in : Fin d_model → ℝ) :
    multisetAttentionDenom H q_in 0 = 0 := by
  simp [multisetAttentionDenom_def]

@[simp] lemma multisetAttentionDenom_cons {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v) (q_in y : Fin d_model → ℝ)
    (Y : Multiset (Fin d_model → ℝ)) :
    multisetAttentionDenom H q_in (y ::ₘ Y) =
      Real.exp (NeuralNetwork.attentionScore d_k (H.wq.eval q_in) (H.wk.eval y)) +
        multisetAttentionDenom H q_in Y := by
  simp [multisetAttentionDenom_def]

/-- The multiset attention denominator is nonnegative for every key/value multiset `Y`. -/
theorem multisetAttentionDenom_nonneg {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) :
    0 ≤ multisetAttentionDenom H q_in Y := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons y Y ih => rw [multisetAttentionDenom_cons]; exact add_nonneg (Real.exp_nonneg _) ih

/-- Whenever the key/value multiset `Y` is nonempty (`Y ≠ 0`), the softmax normalization
denominator `multisetAttentionDenom H q_in Y` is strictly positive. -/
theorem multisetAttentionDenom_pos {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v)
    (q_in : Fin d_model → ℝ) {Y : Multiset (Fin d_model → ℝ)} (hY : Y ≠ 0) :
    0 < multisetAttentionDenom H q_in Y := by
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hY
  obtain ⟨Y', rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [multisetAttentionDenom_cons]
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (multisetAttentionDenom_nonneg H q_in Y')

/-- Evaluates a single `NeuralNetwork.AttentionHead` at query vector `q_in` over a multiset `Y` of
key/value vectors via normalized exponential scaled dot-product weights. -/
noncomputable def multisetAttentionHeadEval {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) : Fin d_v → ℝ :=
  fun a ↦
    (Y.map (fun y ↦
      Real.exp (NeuralNetwork.attentionScore d_k (H.wq.eval q_in) (H.wk.eval y)) *
        H.wv.eval y a)).sum /
      multisetAttentionDenom H q_in Y

lemma multisetAttentionHeadEval_def {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) :
    multisetAttentionHeadEval H q_in Y = fun a ↦
      (Y.map (fun y ↦
        Real.exp (NeuralNetwork.attentionScore d_k (H.wq.eval q_in) (H.wk.eval y)) *
          H.wv.eval y a)).sum /
        multisetAttentionDenom H q_in Y := by rfl

@[simp] lemma multisetAttentionHeadEval_apply {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) (a : Fin d_v) :
    multisetAttentionHeadEval H q_in Y a =
      (Y.map (fun y ↦
        Real.exp (NeuralNetwork.attentionScore d_k (H.wq.eval q_in) (H.wk.eval y)) *
          H.wv.eval y a)).sum /
        multisetAttentionDenom H q_in Y := by rfl

@[simp] lemma multisetAttentionHeadEval_zero {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v) (q_in : Fin d_model → ℝ) :
    multisetAttentionHeadEval H q_in 0 = 0 := by
  ext a; simp [multisetAttentionHeadEval_apply]

/-- Attending to a singleton multiset `{y}` returns the projected value `H.wv.eval y`. -/
@[simp] theorem multisetAttentionHeadEval_singleton {d_model d_k d_v : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v) (q_in y : Fin d_model → ℝ) :
    multisetAttentionHeadEval H q_in {y} = H.wv.eval y := by
  ext a
  rw [multisetAttentionHeadEval_apply, multisetAttentionDenom_def]
  simp only [Multiset.map_singleton, Multiset.sum_singleton]
  exact mul_div_cancel_left₀ (H.wv.eval y a) (Real.exp_ne_zero _)

/-- Evaluates a `NeuralNetwork.MultiHeadAttention` layer at query vector `q_in` over a multiset
`Y` of key/value vectors. -/
noncomputable def multisetMultiHeadAttentionEval {h d_model d_k d_v : ℕ}
    (M : NeuralNetwork.MultiHeadAttention h d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) : Fin d_model → ℝ :=
  M.wo.eval (fun r ↦
    let p := finProdFinEquiv.symm r
    multisetAttentionHeadEval (M.heads p.1) q_in Y p.2)

lemma multisetMultiHeadAttentionEval_def {h d_model d_k d_v : ℕ}
    (M : NeuralNetwork.MultiHeadAttention h d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) :
    multisetMultiHeadAttentionEval M q_in Y =
      M.wo.eval (fun r ↦
        let p := finProdFinEquiv.symm r
        multisetAttentionHeadEval (M.heads p.1) q_in Y p.2) := by rfl

@[simp] lemma multisetMultiHeadAttentionEval_apply {h d_model d_k d_v : ℕ}
    (M : NeuralNetwork.MultiHeadAttention h d_model d_k d_v)
    (q_in : Fin d_model → ℝ) (Y : Multiset (Fin d_model → ℝ)) (a : Fin d_model) :
    multisetMultiHeadAttentionEval M q_in Y a =
      M.wo.eval (fun r ↦
        let p := finProdFinEquiv.symm r
        multisetAttentionHeadEval (M.heads p.1) q_in Y p.2) a := by rfl

/-- Single-head multiset attention over `(Finset.univ : Finset (Fin n)).val.map Xkv` agrees
identically with sequence-level `AttentionHead.eval (NeuralNetwork.fullMask m n)` for all
`m n : ℕ` (including `n = 0`). -/
theorem multisetAttentionHeadEval_of_finset_univ {d_model d_k d_v m n : ℕ}
    (H : NeuralNetwork.AttentionHead d_model d_k d_v)
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) (i : Fin m) :
    multisetAttentionHeadEval H (Xq i) ((Finset.univ : Finset (Fin n)).val.map Xkv) =
      H.eval (NeuralNetwork.fullMask m n) Xq Xkv i := by
  ext a
  rw [multisetAttentionHeadEval_apply, multisetAttentionDenom_def,
    NeuralNetwork.AttentionHead.eval_apply, NeuralNetwork.scaledDotProductAttention_apply,
    NeuralNetwork.fullMask_def]
  simp only [Multiset.map_map, Function.comp_apply]
  change (∑ j : Fin n,
      Real.exp (NeuralNetwork.attentionScore d_k (H.wq.eval (Xq i)) (H.wk.eval (Xkv j))) *
        H.wv.eval (Xkv j) a) /
    (∑ r : Fin n,
      Real.exp (NeuralNetwork.attentionScore d_k (H.wq.eval (Xq i)) (H.wk.eval (Xkv r)))) = _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [NeuralNetwork.attentionWeights_of_mem _ _ _ i (NeuralNetwork.mem_fullMask i j),
    NeuralNetwork.fullMask_def, Finset.softmax_apply, mul_div_right_comm]

/-- Multiset multi-head attention over `(Finset.univ : Finset (Fin n)).val.map Xkv` agrees
identically with `MultiHeadAttention.eval (NeuralNetwork.fullMask m n)` for all `m n : ℕ`
(including `n = 0`). -/
theorem multisetMultiHeadAttentionEval_of_finset_univ {h d_model d_k d_v m n : ℕ}
    (M : NeuralNetwork.MultiHeadAttention h d_model d_k d_v)
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) (i : Fin m) :
    multisetMultiHeadAttentionEval M (Xq i) ((Finset.univ : Finset (Fin n)).val.map Xkv) =
      M.eval (NeuralNetwork.fullMask m n) Xq Xkv i := by
  rw [multisetMultiHeadAttentionEval_def, NeuralNetwork.MultiHeadAttention.eval_def]
  dsimp only
  congr 1; ext r
  rw [NeuralNetwork.MultiHeadAttention.concatHeads_apply,
    multisetAttentionHeadEval_of_finset_univ]

end MultisetAttention

/-! ### Section 2: Concrete `MABBlock`, `ISABBlock`, and `PMABlock` on `Multiset` -/

section SetTransformerBlocks

/-- Multihead Attention Block (`MAB`) combining a `NeuralNetwork.MultiHeadAttention` layer with a
residual connection and row-wise feedforward map `rff`. -/
structure MABBlock (h d d_k d_v : ℕ) where
  /-- Multi-head attention sublayer on `ℝ^d`. -/
  mha : NeuralNetwork.MultiHeadAttention h d d_k d_v
  /-- Row-wise feedforward sublayer `rFF : ℝ^d → ℝ^d`. -/
  rff : (Fin d → ℝ) → (Fin d → ℝ)

/-- Evaluates a `MABBlock` at a single query vector `q` attending to key/value multiset `Y`:
`z = q + Multihead(q, Y, Y)` followed by `z + rFF(z)`. -/
noncomputable def MABBlock.evalPoint {h d d_k d_v : ℕ} (mab : MABBlock h d d_k d_v)
    (q : Fin d → ℝ) (Y : Multiset (Fin d → ℝ)) : Fin d → ℝ :=
  let z := q + multisetMultiHeadAttentionEval mab.mha q Y
  z + mab.rff z

lemma MABBlock.evalPoint_def {h d d_k d_v : ℕ} (mab : MABBlock h d d_k d_v)
    (q : Fin d → ℝ) (Y : Multiset (Fin d → ℝ)) :
    mab.evalPoint q Y =
      let z := q + multisetMultiHeadAttentionEval mab.mha q Y
      z + mab.rff z := by rfl

/-- Evaluates a `MABBlock` elementwise across a query multiset `X` attending to `Y`. -/
noncomputable def MABBlock.eval {h d d_k d_v : ℕ} (mab : MABBlock h d d_k d_v)
    (X Y : Multiset (Fin d → ℝ)) : Multiset (Fin d → ℝ) :=
  X.map (fun x ↦ mab.evalPoint x Y)

lemma MABBlock.eval_def {h d d_k d_v : ℕ} (mab : MABBlock h d d_k d_v)
    (X Y : Multiset (Fin d → ℝ)) :
    mab.eval X Y = X.map (fun x ↦ mab.evalPoint x Y) := by rfl

@[simp] lemma MABBlock.card_eval {h d d_k d_v : ℕ} (mab : MABBlock h d d_k d_v)
    (X Y : Multiset (Fin d → ℝ)) :
    (mab.eval X Y).card = X.card := by
  simp [MABBlock.eval_def]

/-- Induced Set Attention Block (`ISAB`) with `m_ind` learned inducing points in `ℝ^d` and two
Multihead Attention Blocks `mab₁`, `mab₂`. -/
structure ISABBlock (m_ind h d d_k d_v : ℕ) where
  /-- Inducing vectors `I_0, …, I_{m_ind - 1} ∈ ℝ^d`. -/
  inducing : Fin m_ind → (Fin d → ℝ)
  /-- First `MAB` attending from the inducing vectors `I` to the input multiset `X`. -/
  mab₁ : MABBlock h d d_k d_v
  /-- Second `MAB` attending from the input multiset `X` to the induced multiset `H`. -/
  mab₂ : MABBlock h d d_k d_v

/-- Evaluates `ISAB(X) = MAB₂(X, H)` where `H = MAB₁(I, X)`. -/
noncomputable def ISABBlock.eval {m_ind h d d_k d_v : ℕ}
    (isab : ISABBlock m_ind h d d_k d_v) (X : Multiset (Fin d → ℝ)) :
    Multiset (Fin d → ℝ) :=
  let H := (Finset.univ : Finset (Fin m_ind)).val.map
    (fun i ↦ isab.mab₁.evalPoint (isab.inducing i) X)
  X.map (fun x ↦ isab.mab₂.evalPoint x H)

lemma ISABBlock.eval_def {m_ind h d d_k d_v : ℕ}
    (isab : ISABBlock m_ind h d d_k d_v) (X : Multiset (Fin d → ℝ)) :
    isab.eval X =
      let H := (Finset.univ : Finset (Fin m_ind)).val.map
        (fun i ↦ isab.mab₁.evalPoint (isab.inducing i) X)
      X.map (fun x ↦ isab.mab₂.evalPoint x H) := by rfl

@[simp] lemma ISABBlock.card_eval {m_ind h d d_k d_v : ℕ}
    (isab : ISABBlock m_ind h d d_k d_v) (X : Multiset (Fin d → ℝ)) :
    (isab.eval X).card = X.card := by
  simp [ISABBlock.eval_def]

/-- Pooling by Multihead Attention (`PMA`) with `k_seed` seed vectors in `ℝ^d`, an input
elementwise feedforward map `rff`, and a Multihead Attention Block `mab`. -/
structure PMABlock (k_seed h d d_k d_v : ℕ) where
  /-- Learned seed query vectors `S_0, …, S_{k_seed - 1} ∈ ℝ^d`. -/
  seeds : Fin k_seed → (Fin d → ℝ)
  /-- Elementwise feedforward transformation applied to `Z` before attention pooling. -/
  rff : (Fin d → ℝ) → (Fin d → ℝ)
  /-- Multihead Attention Block pooling `rFF(Z)` into the seed queries `S`. -/
  mab : MABBlock h d d_k d_v

/-- Evaluates `PMA(Z) = MAB(S, rFF(Z))` flattened into `Fin (k_seed * d) → ℝ` via
`finProdFinEquiv.symm`. -/
noncomputable def PMABlock.eval {k_seed h d d_k d_v : ℕ}
    (pma : PMABlock k_seed h d d_k d_v) (Z : Multiset (Fin d → ℝ)) :
    Fin (k_seed * d) → ℝ :=
  fun r ↦
    let p := finProdFinEquiv.symm r
    pma.mab.evalPoint (pma.seeds p.1) (Z.map pma.rff) p.2

lemma PMABlock.eval_def {k_seed h d d_k d_v : ℕ}
    (pma : PMABlock k_seed h d d_k d_v) (Z : Multiset (Fin d → ℝ)) :
    pma.eval Z = fun r ↦
      let p := finProdFinEquiv.symm r
      pma.mab.evalPoint (pma.seeds p.1) (Z.map pma.rff) p.2 := by rfl

@[simp] lemma PMABlock.eval_apply {k_seed h d d_k d_v : ℕ}
    (pma : PMABlock k_seed h d d_k d_v) (Z : Multiset (Fin d → ℝ)) (r : Fin (k_seed * d)) :
    pma.eval Z r =
      pma.mab.evalPoint (pma.seeds (finProdFinEquiv.symm r).1) (Z.map pma.rff)
        (finProdFinEquiv.symm r).2 := by rfl

lemma PMABlock.eval_finProdFinEquiv {k_seed h d d_k d_v : ℕ}
    (pma : PMABlock k_seed h d d_k d_v) (Z : Multiset (Fin d → ℝ))
    (i : Fin k_seed) (a : Fin d) :
    pma.eval Z (finProdFinEquiv (i, a)) =
      pma.mab.evalPoint (pma.seeds i) (Z.map pma.rff) a := by
  rw [PMABlock.eval_apply, Equiv.symm_apply_apply]

end SetTransformerBlocks

/-! ### Section 3: `DiagramSetEncoder` and Concrete `DeepSetTransformerEncoder` -/

section SetEncoders

/-- Two-branch set encoder `(S₀, S₁, mlp)` acting on a persistence diagram pair `(ph^0, ph^1)` by
`MLP(∑_{x₀ ∈ ph^0} S₀(x₀), ∑_{x₁ ∈ ph^1} S₁(x₁))`. -/
structure DiagramSetEncoder (d₀ d₁ m : ℕ) where
  /-- Elementwise encoder on `0`-dimensional persistence points. -/
  S₀ : ℝ × WithTop ℝ → (Fin d₀ → ℝ)
  /-- Elementwise encoder on `1`-dimensional persistence points. -/
  S₁ : ℝ × WithTop ℝ → (Fin d₁ → ℝ)
  /-- Combining MLP on the two pooled branch vectors. -/
  mlp : (Fin d₀ → ℝ) × (Fin d₁ → ℝ) → (Fin m → ℝ)

/-- Evaluates a `DiagramSetEncoder` on a persistence diagram pair `(ph^0, ph^1)`. -/
def DiagramSetEncoder.eval {d₀ d₁ m : ℕ} (enc : DiagramSetEncoder d₀ d₁ m)
    (D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ)) : Fin m → ℝ :=
  enc.mlp ((D.1.map enc.S₀).sum, (D.2.map enc.S₁).sum)

lemma DiagramSetEncoder.eval_def {d₀ d₁ m : ℕ} (enc : DiagramSetEncoder d₀ d₁ m)
    (D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ)) :
    enc.eval D = enc.mlp ((D.1.map enc.S₀).sum, (D.2.map enc.S₁).sum) := by rfl

/-- Combined Deep Set + Set Transformer persistence-diagram encoder:
elementwise MLPs `mlp0_i` form `DE_i(G)`, three concrete Induced Set Attention Blocks `isab_i`
followed by concrete `PMA_i` and `FC_i` form `ST_i(DE_i(G))`, skip-concatenation with `∑ DE_i(G)`
through `mlp1_i` forms `DST_i(G)`, and concatenation `[DST_0(G) | DST_1(G)]` through `mlp2`
produces `SetEncoder(G)`. -/
structure DeepSetTransformerEncoder
    (m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁ h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁
      s₀ s₁ o₀ o₁ m : ℕ) where
  /-- Elementwise MLP `MLP^0_0` on `ph^0(G)`. -/
  mlp0_0 : ℝ × WithTop ℝ → (Fin h₀ → ℝ)
  /-- Elementwise MLP `MLP^0_1` on `ph^1(G)`. -/
  mlp0_1 : ℝ × WithTop ℝ → (Fin h₁ → ℝ)
  /-- Three Induced Set Attention Blocks `ISAB^0_0, ISAB^1_0, ISAB^2_0` on branch `0`. -/
  isab0 : Fin 3 → ISABBlock m_ind₀ n_head₀ h₀ d_k₀ d_v₀
  /-- Three Induced Set Attention Blocks `ISAB^0_1, ISAB^1_1, ISAB^2_1` on branch `1`. -/
  isab1 : Fin 3 → ISABBlock m_ind₁ n_head₁ h₁ d_k₁ d_v₁
  /-- Pooling by Multihead Attention `PMA_0` on branch `0`. -/
  pma0 : PMABlock k_seed₀ n_head₀ h₀ d_k₀ d_v₀
  /-- Pooling by Multihead Attention `PMA_1` on branch `1`. -/
  pma1 : PMABlock k_seed₁ n_head₁ h₁ d_k₁ d_v₁
  /-- Fully connected decoder layer `FC_0` on branch `0`. -/
  fc0 : (Fin (k_seed₀ * h₀) → ℝ) → (Fin s₀ → ℝ)
  /-- Fully connected decoder layer `FC_1` on branch `1`. -/
  fc1 : (Fin (k_seed₁ * h₁) → ℝ) → (Fin s₁ → ℝ)
  /-- Post-skip-concatenation MLP `MLP^1_0` on branch `0`. -/
  mlp1_0 : (Fin (h₀ + s₀) → ℝ) → (Fin o₀ → ℝ)
  /-- Post-skip-concatenation MLP `MLP^1_1` on branch `1`. -/
  mlp1_1 : (Fin (h₁ + s₁) → ℝ) → (Fin o₁ → ℝ)
  /-- Final diagram-level MLP `MLP^2` on `[DST_0(G) | DST_1(G)]`. -/
  mlp2 : (Fin (o₀ + o₁) → ℝ) → (Fin m → ℝ)

namespace DeepSetTransformerEncoder

variable {m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁ h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁
  s₀ s₁ o₀ o₁ m : ℕ}
variable (enc : DeepSetTransformerEncoder m_ind₀ m_ind₁ k_seed₀ k_seed₁ n_head₀ n_head₁
  h₀ h₁ d_k₀ d_v₀ d_k₁ d_v₁ s₀ s₁ o₀ o₁ m)
variable (D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ))

/-- Elementwise Deep Set encoding `DE_0(G) = MLP^0_0(ph^0(G))`. -/
def de0 : Multiset (Fin h₀ → ℝ) := D.1.map enc.mlp0_0

lemma de0_def : enc.de0 D = D.1.map enc.mlp0_0 := by rfl

/-- Elementwise Deep Set encoding `DE_1(G) = MLP^0_1(ph^1(G))`. -/
def de1 : Multiset (Fin h₁ → ℝ) := D.2.map enc.mlp0_1

lemma de1_def : enc.de1 D = D.2.map enc.mlp0_1 := by rfl

/-- Set Transformer branch `0` output
`ST_0(DE_0(G)) = FC_0(PMA_0(ISAB^2_0(ISAB^1_0(ISAB^0_0(DE_0(G))))))`. -/
noncomputable def st0 : Fin s₀ → ℝ :=
  enc.fc0 (enc.pma0.eval ((enc.isab0 2).eval ((enc.isab0 1).eval ((enc.isab0 0).eval (enc.de0 D)))))

lemma st0_def : enc.st0 D = enc.fc0 (enc.pma0.eval
    ((enc.isab0 2).eval ((enc.isab0 1).eval ((enc.isab0 0).eval (enc.de0 D))))) := by rfl

/-- Set Transformer branch `1` output
`ST_1(DE_1(G)) = FC_1(PMA_1(ISAB^2_1(ISAB^1_1(ISAB^0_1(DE_1(G))))))`. -/
noncomputable def st1 : Fin s₁ → ℝ :=
  enc.fc1 (enc.pma1.eval ((enc.isab1 2).eval ((enc.isab1 1).eval ((enc.isab1 0).eval (enc.de1 D)))))

lemma st1_def : enc.st1 D = enc.fc1 (enc.pma1.eval
    ((enc.isab1 2).eval ((enc.isab1 1).eval ((enc.isab1 0).eval (enc.de1 D))))) := by rfl

/-- Combined branch `0` representation `DST_0(G) = MLP^1_0([∑ DE_0(G) | ST_0(DE_0(G))])`. -/
noncomputable def dst0 : Fin o₀ → ℝ := enc.mlp1_0 (Fin.addCases (enc.de0 D).sum (enc.st0 D))

lemma dst0_def : enc.dst0 D = enc.mlp1_0 (Fin.addCases (enc.de0 D).sum (enc.st0 D)) := by rfl

/-- Combined branch `1` representation `DST_1(G) = MLP^1_1([∑ DE_1(G) | ST_1(DE_1(G))])`. -/
noncomputable def dst1 : Fin o₁ → ℝ := enc.mlp1_1 (Fin.addCases (enc.de1 D).sum (enc.st1 D))

lemma dst1_def : enc.dst1 D = enc.mlp1_1 (Fin.addCases (enc.de1 D).sum (enc.st1 D)) := by rfl

/-- Full set-encoder output `SetEncoder(G) = MLP^2([DST_0(G) | DST_1(G)])`. -/
noncomputable def eval : Fin m → ℝ := enc.mlp2 (Fin.addCases (enc.dst0 D) (enc.dst1 D))

lemma eval_def : enc.eval D = enc.mlp2 (Fin.addCases (enc.dst0 D) (enc.dst1 D)) := by rfl

end DeepSetTransformerEncoder

/-- Positive-width specialization of `DeepSetTransformerEncoder` with unit inducing counts, seed
counts, head counts, key/value head widths, and Set Transformer output widths (`= 1`), and branch
feature widths `(h₀, h₁)` routed to output dimension `m`. -/
abbrev CanonicalDeepSetTransformerEncoder (h₀ h₁ m : ℕ) : Type :=
  DeepSetTransformerEncoder 1 1 1 1 1 1 h₀ h₁ 1 1 1 1 1 1 h₀ h₁ m

private def unitAffineLayer (inDim outDim : ℕ) : NeuralNetwork.AffineLayer inDim outDim :=
  { weight := Matrix.of fun _ _ ↦ 1, bias := 0 }

private def unitAttentionHead (d d_k d_v : ℕ) : NeuralNetwork.AttentionHead d d_k d_v :=
  { wq := unitAffineLayer d d_k, wk := unitAffineLayer d d_k, wv := unitAffineLayer d d_v }

private def unitMultiHeadAttention (h d d_k d_v : ℕ) :
    NeuralNetwork.MultiHeadAttention h d d_k d_v :=
  { heads := fun _ ↦ unitAttentionHead d d_k d_v, wo := unitAffineLayer (h * d_v) d }

private def unitMABBlock (h d d_k d_v : ℕ) : MABBlock h d d_k d_v :=
  { mha := unitMultiHeadAttention h d d_k d_v, rff := id }

private def unitISABBlock (m_ind h d d_k d_v : ℕ) : ISABBlock m_ind h d d_k d_v :=
  { inducing := fun _ _ ↦ 1, mab₁ := unitMABBlock h d d_k d_v, mab₂ := unitMABBlock h d d_k d_v }

private def unitPMABlock (k_seed h d d_k d_v : ℕ) : PMABlock k_seed h d d_k d_v :=
  { seeds := fun _ _ ↦ 1, rff := id, mab := unitMABBlock h d d_k d_v }

/-- Embeds any `DiagramSetEncoder` into a positive-width `CanonicalDeepSetTransformerEncoder`
using non-zero unit attention weights across `isab0`, `isab1`, `pma0`, `pma1`, `fc0`, and `fc1`,
while routing the Deep Set skip-connection coordinates into `mlp2`. -/
def deepSetTransformerEncoder_of_diagramSetEncoder {d₀ d₁ m : ℕ}
    (enc : DiagramSetEncoder d₀ d₁ m) : CanonicalDeepSetTransformerEncoder d₀ d₁ m where
  mlp0_0 := enc.S₀
  mlp0_1 := enc.S₁
  isab0 := fun _ ↦ unitISABBlock 1 1 d₀ 1 1
  isab1 := fun _ ↦ unitISABBlock 1 1 d₁ 1 1
  pma0 := unitPMABlock 1 1 d₀ 1 1
  pma1 := unitPMABlock 1 1 d₁ 1 1
  fc0 := fun v _ ↦ ∑ i, v i
  fc1 := fun v _ ↦ ∑ i, v i
  mlp1_0 := fun v i ↦ v (Fin.castAdd 1 i)
  mlp1_1 := fun v i ↦ v (Fin.castAdd 1 i)
  mlp2 := fun v ↦ enc.mlp (fun i ↦ v (Fin.castAdd d₁ i), fun j ↦ v (Fin.natAdd d₀ j))

/-- The embedded `CanonicalDeepSetTransformerEncoder` computes the exact same persistence-diagram
representation as the underlying `DiagramSetEncoder`. -/
theorem eval_deepSetTransformerEncoder_of_diagramSetEncoder {d₀ d₁ m : ℕ}
    (enc : DiagramSetEncoder d₀ d₁ m)
    (D : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ)) :
    (deepSetTransformerEncoder_of_diagramSetEncoder enc).eval D = enc.eval D := by
  rw [DeepSetTransformerEncoder.eval_def, DiagramSetEncoder.eval_def]
  dsimp only [deepSetTransformerEncoder_of_diagramSetEncoder, DeepSetTransformerEncoder.dst0,
    DeepSetTransformerEncoder.dst1, DeepSetTransformerEncoder.de0, DeepSetTransformerEncoder.de1]
  congr 1
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · dsimp only; rw [Fin.addCases_left, Fin.addCases_left]
  · dsimp only; rw [Fin.addCases_right, Fin.addCases_left]

/-! ### Section 4: Interaction Sensitivity of the Set Transformer Branch (`st0`) -/

private lemma unitAffineLayer_eval_one (x : Fin 1 → ℝ) : (unitAffineLayer 1 1).eval x = x := by
  ext i; rw [Subsingleton.elim i 0]
  simp [unitAffineLayer, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

private lemma unitAttentionScore_one (x y : Fin 1 → ℝ) :
    NeuralNetwork.attentionScore 1 x y = x 0 * y 0 := by
  rw [NeuralNetwork.attentionScore_def]; simp

private lemma unitMultiHead_eval_eq_head (q : Fin 1 → ℝ) (Y : Multiset (Fin 1 → ℝ)) :
    multisetMultiHeadAttentionEval (unitMultiHeadAttention 1 1 1 1) q Y =
      multisetAttentionHeadEval (unitAttentionHead 1 1 1) q Y := by
  ext i; rw [Subsingleton.elim i 0, multisetMultiHeadAttentionEval_apply]
  dsimp only [unitMultiHeadAttention]; change (unitAffineLayer 1 1).eval _ 0 = _
  rw [unitAffineLayer_eval_one]
  exact congrArg (multisetAttentionHeadEval (unitAttentionHead 1 1 1) q Y) (Subsingleton.elim _ _)

private lemma unitMAB_evalPoint_singleton (q y : ℝ) :
    (unitMABBlock 1 1 1 1).evalPoint (fun _ ↦ q) ({(fun _ ↦ y : Fin 1 → ℝ)}) =
      fun _ ↦ 2 * (q + y) := by
  ext i; rw [Subsingleton.elim i 0, MABBlock.evalPoint_def]; dsimp only [unitMABBlock]
  rw [unitMultiHead_eval_eq_head, multisetAttentionHeadEval_singleton]
  dsimp only [unitAttentionHead]; rw [unitAffineLayer_eval_one]
  simp only [Pi.add_apply, id_eq]; ring

private lemma unitHead_eval_pair_one (a b : ℝ) :
    multisetAttentionHeadEval (unitAttentionHead 1 1 1) (fun _ ↦ 1)
      ((fun _ ↦ a) ::ₘ (fun _ ↦ b) ::ₘ 0) 0 =
      (Real.exp a * a + Real.exp b * b) / (Real.exp a + Real.exp b) := by
  rw [multisetAttentionHeadEval_apply, multisetAttentionDenom_def]; dsimp only [unitAttentionHead]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero,
    unitAffineLayer_eval_one, unitAttentionScore_one, one_mul]

private lemma softmax_pair_self (c : ℝ) :
    (Real.exp c * c + Real.exp c * c) / (Real.exp c + Real.exp c) = c := by
  have hpos : (Real.exp c + Real.exp c) ≠ 0 := (add_pos (Real.exp_pos c) (Real.exp_pos c)).ne'
  rw [show Real.exp c * c + Real.exp c * c = (Real.exp c + Real.exp c) * c by ring,
    mul_div_cancel_left₀ c hpos]

private lemma softmax_pair_gt_avg {a b : ℝ} (hab : a ≠ b) :
    (a + b) / 2 < (Real.exp a * a + Real.exp b * b) / (Real.exp a + Real.exp b) := by
  have hden_pos : 0 < Real.exp a + Real.exp b := add_pos (Real.exp_pos a) (Real.exp_pos b)
  have hden_ne : Real.exp a + Real.exp b ≠ 0 := hden_pos.ne'
  have hdiff : (Real.exp a * a + Real.exp b * b) / (Real.exp a + Real.exp b) - (a + b) / 2 =
      (Real.exp a - Real.exp b) * (a - b) / (2 * (Real.exp a + Real.exp b)) := by
    field_simp; ring
  have hnum_pos : 0 < (Real.exp a - Real.exp b) * (a - b) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hgt)) (sub_pos.mpr hgt)
  have hpos : 0 < (Real.exp a * a + Real.exp b * b) / (Real.exp a + Real.exp b) - (a + b) / 2 :=
    hdiff ▸ div_pos hnum_pos (by linarith)
  linarith

private lemma unitMAB_evalPoint_pair_one (a b : ℝ) :
    (unitMABBlock 1 1 1 1).evalPoint (fun _ ↦ 1) ((fun _ ↦ a) ::ₘ (fun _ ↦ b) ::ₘ 0) =
      fun _ ↦ 2 * (1 + (Real.exp a * a + Real.exp b * b) / (Real.exp a + Real.exp b)) := by
  ext i; rw [Subsingleton.elim i 0, MABBlock.evalPoint_def]; dsimp only [unitMABBlock]
  rw [unitMultiHead_eval_eq_head]; simp only [Pi.add_apply, id_eq, unitHead_eval_pair_one]; ring

private lemma unitISAB_eval_pair (a b : ℝ) :
    (unitISABBlock 1 1 1 1 1).eval ((fun _ ↦ a) ::ₘ (fun _ ↦ b) ::ₘ 0) =
      let h := 2 * (1 + (Real.exp a * a + Real.exp b * b) / (Real.exp a + Real.exp b))
      (fun _ ↦ 2 * (a + h)) ::ₘ (fun _ ↦ 2 * (b + h)) ::ₘ 0 := by
  rw [ISABBlock.eval_def]
  have huniv : (Finset.univ : Finset (Fin 1)).val = {0} := rfl
  rw [huniv, Multiset.map_singleton]
  change Multiset.map (fun x ↦ (unitMABBlock 1 1 1 1).evalPoint x
      {(unitMABBlock 1 1 1 1).evalPoint (fun _ ↦ 1) ((fun _ ↦ a) ::ₘ (fun _ ↦ b) ::ₘ 0)})
      ((fun _ ↦ a) ::ₘ (fun _ ↦ b) ::ₘ 0) = _
  rw [unitMAB_evalPoint_pair_one]; simp [unitMAB_evalPoint_singleton]

private lemma unitISAB_eval_const_pair (c : ℝ) :
    (unitISABBlock 1 1 1 1 1).eval ((fun _ ↦ c) ::ₘ (fun _ ↦ c) ::ₘ 0) =
      (fun _ ↦ 6 * c + 4) ::ₘ (fun _ ↦ 6 * c + 4) ::ₘ 0 := by
  rw [unitISAB_eval_pair, softmax_pair_self]; dsimp only
  congr 1; · ext i; ring
  · congr 1; ext i; ring

private lemma unitISAB_eval_tilted_pair {c a b : ℝ} (hab : a ≠ b) (hc : c ≤ (a + b) / 2) :
    ∃ a' b' : ℝ,
      (unitISABBlock 1 1 1 1 1).eval ((fun _ ↦ a) ::ₘ (fun _ ↦ b) ::ₘ 0) =
        (fun _ ↦ a') ::ₘ (fun _ ↦ b') ::ₘ 0 ∧
      a' ≠ b' ∧ 6 * c + 4 < (a' + b') / 2 := by
  let s := (Real.exp a * a + Real.exp b * b) / (Real.exp a + Real.exp b)
  let h := 2 * (1 + s)
  have hs : (a + b) / 2 < s := softmax_pair_gt_avg hab
  refine ⟨2 * (a + h), 2 * (b + h), unitISAB_eval_pair a b, fun heq ↦ hab (by linarith), ?_⟩
  dsimp only [h]; linarith

/-- Concrete positive-width `CanonicalDeepSetTransformerEncoder 1 1 1` and two persistence diagram
pairs `D₁, D₂` of equal cardinality whose Deep Set pooled sums `(enc.de0 D₁).sum` and
`(enc.de0 D₂).sum` coincide, while the Set Transformer branch separates them
(`enc.st0 D₁ ≠ enc.st0 D₂`). -/
theorem exists_st0_interaction_sensitive :
    ∃ (enc : CanonicalDeepSetTransformerEncoder 1 1 1)
      (D₁ D₂ : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ)),
      D₁.1.card = D₂.1.card ∧
      (enc.de0 D₁).sum = (enc.de0 D₂).sum ∧
      enc.st0 D₁ ≠ enc.st0 D₂ := by
  let baseEnc : DiagramSetEncoder 1 1 1 :=
    { S₀ := fun p _ ↦ p.1, S₁ := fun _ _ ↦ 0, mlp := fun p ↦ p.1 }
  let enc : CanonicalDeepSetTransformerEncoder 1 1 1 :=
    deepSetTransformerEncoder_of_diagramSetEncoder baseEnc
  let D₁ : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) :=
    (((0 : ℝ), (⊤ : WithTop ℝ)) ::ₘ ((0 : ℝ), (⊤ : WithTop ℝ)) ::ₘ 0, 0)
  let D₂ : Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) :=
    (((1 : ℝ), (⊤ : WithTop ℝ)) ::ₘ ((-1 : ℝ), (⊤ : WithTop ℝ)) ::ₘ 0, 0)
  refine ⟨enc, D₁, D₂, by simp [D₁, D₂], ?_, ?_⟩
  · ext i; simp [enc, baseEnc, D₁, D₂, deepSetTransformerEncoder_of_diagramSetEncoder,
      DeepSetTransformerEncoder.de0]
  · have hde₁ : enc.de0 D₁ = (fun _ ↦ (0 : ℝ)) ::ₘ (fun _ ↦ (0 : ℝ)) ::ₘ 0 := by
      simp [enc, baseEnc, D₁, deepSetTransformerEncoder_of_diagramSetEncoder,
        DeepSetTransformerEncoder.de0]
    have hde₂ : enc.de0 D₂ = (fun _ ↦ (1 : ℝ)) ::ₘ (fun _ ↦ (-1 : ℝ)) ::ₘ 0 := by
      simp [enc, baseEnc, D₂, deepSetTransformerEncoder_of_diagramSetEncoder,
        DeepSetTransformerEncoder.de0]
    let c₁ : ℝ := 6 * 0 + 4; let c₂ : ℝ := 6 * c₁ + 4; let c₃ : ℝ := 6 * c₂ + 4
    have hisab₁ : (enc.isab0 2).eval ((enc.isab0 1).eval ((enc.isab0 0).eval (enc.de0 D₁))) =
        (fun _ ↦ c₃) ::ₘ (fun _ ↦ c₃) ::ₘ 0 := by
      rw [hde₁]; dsimp only [enc, deepSetTransformerEncoder_of_diagramSetEncoder]
      rw [unitISAB_eval_const_pair 0, unitISAB_eval_const_pair c₁, unitISAB_eval_const_pair c₂]
    obtain ⟨a₁, b₁, hstep₁, hab₁, hc₁⟩ :=
      unitISAB_eval_tilted_pair (c := 0) (a := 1) (b := -1) (by norm_num) (by norm_num)
    obtain ⟨a₂, b₂, hstep₂, hab₂, hc₂⟩ := unitISAB_eval_tilted_pair hab₁ hc₁.le
    obtain ⟨a₃, b₃, hstep₃, hab₃, hc₃⟩ := unitISAB_eval_tilted_pair hab₂ hc₂.le
    have hisab₂ : (enc.isab0 2).eval ((enc.isab0 1).eval ((enc.isab0 0).eval (enc.de0 D₂))) =
        (fun _ ↦ a₃) ::ₘ (fun _ ↦ b₃) ::ₘ 0 := by
      rw [hde₂]; dsimp only [enc, deepSetTransformerEncoder_of_diagramSetEncoder]
      rw [hstep₁, hstep₂, hstep₃]
    have hp : finProdFinEquiv.symm (0 : Fin (1 * 1)) = (0, 0) := Subsingleton.elim _ _
    have hst₁ : enc.st0 D₁ 0 = 2 * (1 + c₃) := by
      rw [DeepSetTransformerEncoder.st0_def, hisab₁]
      dsimp only [enc, deepSetTransformerEncoder_of_diagramSetEncoder]
      rw [Fin.sum_univ_one, PMABlock.eval_apply, hp]; dsimp only [unitPMABlock]
      simp only [Multiset.map_cons, Multiset.map_zero, id_eq]
      rw [unitMAB_evalPoint_pair_one, softmax_pair_self]
    have hst₂ : 2 * (1 + c₃) < enc.st0 D₂ 0 := by
      rw [DeepSetTransformerEncoder.st0_def, hisab₂]
      dsimp only [enc, deepSetTransformerEncoder_of_diagramSetEncoder]
      rw [Fin.sum_univ_one, PMABlock.eval_apply, hp]; dsimp only [unitPMABlock]
      simp only [Multiset.map_cons, Multiset.map_zero, id_eq]; rw [unitMAB_evalPoint_pair_one]
      have hs₃ := softmax_pair_gt_avg hab₃
      linarith
    intro heq
    have hval : enc.st0 D₁ 0 = enc.st0 D₂ 0 := congrFun heq 0
    linarith

end SetEncoders

end Papers.arxiv_2412_17468
