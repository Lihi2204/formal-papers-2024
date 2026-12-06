module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nived Rajaraman, Marco Bondaschi, Kannan
   Ramchandran, Michael Gastpar, Ashok Vardhan Makkuva, "Transformers on Markov Data: Constant
   Depth Suffices", arXiv:2407.17686 (v1), https://arxiv.org/abs/2407.17686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2407_17686.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Modified Transformer Architecture and Softmax Concentration API

This module defines the modified standard transformer with positionwise ReLU feed-forward networks
and coordinatewise layer normalization (`Architecture 2` in `arXiv:2407.17686v1`), together with
both quantitative finite-temperature bounds and asymptotic $\kappa \to \infty$ concentration lemmas
for `Finset.softmax`:

1. **Modified and Standard Pre-LN transformers (`ModifiedLayer`, `ModifiedTransformer`,
   `ModifiedRepresentsCondKGram`, `StandardLayer`, `StandardTransformer`,
   `StandardRepresentsCondKGram`)**: causal relative-position attention with ReLU feed-forward
   sublayers, coordinatewise layer normalization, and two residual connections, in both the
   rearranged Architecture 2 (`constant-depth.tex:8-29`) and the Pre-LN standard architecture
   (`main.tex:476-535`).
2. **Quantitative softmax concentration (`abs_softmax_sub_tilted_le`,
   `abs_softmax_sub_uniform_le`)**: explicit non-asymptotic $O(\exp(-\Delta))$ bounds on the
   deviation of `Finset.softmax` from its tilted or uniform maximizer distribution.
3. **Asymptotic softmax concentration (`tendsto_softmax_tilted_of_gap`,
   `tendsto_softmax_uniform_of_gap`, `tendsto_mul_exp_neg_atTop`, `tendsto_relu_of_nonneg`,
   `exists_uniform_approx_of_tendsto`)**: reusable filter-limit tools for finite-temperature
   attention constructions.

## Main declarations

- `Papers.arxiv_2407_17686.ModifiedLayer`, `Papers.arxiv_2407_17686.ModifiedTransformer`,
  `Papers.arxiv_2407_17686.ModifiedRepresentsCondKGram`.
- `Papers.arxiv_2407_17686.StandardLayer`, `Papers.arxiv_2407_17686.StandardTransformer`,
  `Papers.arxiv_2407_17686.StandardRepresentsCondKGram`.
- `Papers.arxiv_2407_17686.abs_softmax_sub_tilted_le`,
  `Papers.arxiv_2407_17686.abs_softmax_sub_uniform_le`.
- `Papers.arxiv_2407_17686.tendsto_softmax_tilted_of_gap`,
  `Papers.arxiv_2407_17686.tendsto_softmax_uniform_of_gap`,
  `Papers.arxiv_2407_17686.tendsto_mul_exp_neg_atTop`,
  `Papers.arxiv_2407_17686.tendsto_relu_of_nonneg`,
  `Papers.arxiv_2407_17686.exists_uniform_approx_of_tendsto`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `main.tex:476-535` and `constant-depth.tex:6`: `StandardLayer`, `StandardTransformer`,
  `StandardRepresentsCondKGram`.
- `constant-depth.tex:8-29`: `ModifiedLayer`,
  `ModifiedTransformer`, `ModifiedRepresentsCondKGram`.
- `main.tex:602-604` and `appendix.tex:29-55, 198-206, 505-605`: quantitative and asymptotic
  softmax concentration lemmas.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Architecture 2: Modified Transformer with FFN and Layer Normalization (`arch:2`) -/

/-- A single modified transformer layer (`Architecture 2`, `constant-depth.tex:8-29`) combining
causal relative-position multi-head attention + first residual connection, a two-matrix ReLU
feed-forward network $\bm{y}_n = \bm{W}_2 \mathrm{ReLU}(\bm{W}_1 \widetilde{\bm{x}}_n)$, coordinate
layer normalization $\bm{l}_n = (\bm{y}_n - \mu \bm{1}) / \sqrt{\sigma^2 + \varepsilon}$, and a
second residual connection $\bm{x}_n' = \bm{l}_n + \widetilde{\bm{x}}_n$. -/
@[ext]
structure ModifiedLayer (d H : ℕ) where
  /-- Causal multi-head attention sublayer with first residual connection. -/
  attn : AttnOnlyLayer d H
  /-- First FFN matrix $\bm{W}_1 \in \mathbb{R}^{d \times d}$. -/
  w1 : Matrix (Fin d) (Fin d) ℝ
  /-- Second FFN matrix $\bm{W}_2 \in \mathbb{R}^{d \times d}$. -/
  w2 : Matrix (Fin d) (Fin d) ℝ

namespace ModifiedLayer

/-- Positionwise ReLU feed-forward output $\bm{W}_2 \mathrm{ReLU}(\bm{W}_1 \bm{z})$
(`constant-depth.tex:13`). -/
def ffnEval {d H : ℕ} (L : ModifiedLayer d H) (z : Fin d → ℝ) : Fin d → ℝ :=
  L.w2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (L.w1.mulVec z))

lemma ffnEval_def {d H : ℕ} (L : ModifiedLayer d H) (z : Fin d → ℝ) :
    L.ffnEval z =
      L.w2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (L.w1.mulVec z)) := by rfl

@[simp, grind =]
lemma ffnEval_apply {d H : ℕ} (L : ModifiedLayer d H) (z : Fin d → ℝ) (a : Fin d) :
    L.ffnEval z a =
      (L.w2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (L.w1.mulVec z))) a := by rfl

/-- Evaluate a `ModifiedLayer` with variance stabilizer `eps` (`eps = 0` is exact `eq:LN` in
`constant-depth.tex:14, 26`) on `X : Fin T → Fin d → ℝ`. -/
noncomputable def eval {d H T : ℕ} (L : ModifiedLayer d H) (eps : ℝ)
    (X : Fin T → Fin d → ℝ) : Fin T → Fin d → ℝ :=
  fun n ↦
    let xTilde := L.attn.eval X n
    let y := L.ffnEval xTilde
    NeuralNetwork.layerNorm eps 1 0 y + xTilde

lemma eval_def {d H T : ℕ} (L : ModifiedLayer d H) (eps : ℝ) (X : Fin T → Fin d → ℝ) :
    L.eval eps X =
      fun n ↦
        let xTilde := L.attn.eval X n
        let y := L.ffnEval xTilde
        NeuralNetwork.layerNorm eps 1 0 y + xTilde := by rfl

@[simp, grind =]
lemma eval_apply {d H T : ℕ} (L : ModifiedLayer d H) (eps : ℝ) (X : Fin T → Fin d → ℝ)
    (n : Fin T) :
    L.eval eps X n =
      NeuralNetwork.layerNorm eps 1 0 (L.ffnEval (L.attn.eval X n)) + L.attn.eval X n := by rfl

end ModifiedLayer

/-- An $L$-layer modified transformer with relative position encodings, ReLU feed-forward networks,
and layer normalization (`Architecture 2`, `constant-depth.tex:8-29`). -/
@[ext]
structure ModifiedTransformer (S L d : ℕ) (H : Fin L → ℕ) where
  /-- Input symbol embedding $\mathrm{Emb} : [S] \to \mathbb{R}^d$. -/
  emb : Fin S → Fin d → ℝ
  /-- Stack of $L$ modified transformer layers. -/
  layers : ∀ ℓ : Fin L, ModifiedLayer d (H ℓ)
  /-- Final affine readout $\bm{x} \mapsto \bm{A} \bm{x} + \bm{b} \in \mathbb{R}^S$. -/
  outLinear : NeuralNetwork.AffineLayer d S

namespace ModifiedTransformer

/-- Hidden state sequence after $m \le L$ modified layers with variance stabilizer `eps`. -/
noncomputable def hiddenAt {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) :
    ∀ (m : ℕ), m ≤ L → (Fin T → Fin d → ℝ)
  | 0, _ => fun n ↦ M.emb (seq n)
  | m + 1, hm => (M.layers ⟨m, hm⟩).eval eps (M.hiddenAt eps seq m (Nat.le_of_succ_le hm))

@[simp]
lemma hiddenAt_zero {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (h0 : 0 ≤ L) (n : Fin T) :
    M.hiddenAt eps seq 0 h0 n = M.emb (seq n) := by rfl

@[simp]
lemma hiddenAt_succ {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (m : ℕ) (hm : m + 1 ≤ L) :
    M.hiddenAt eps seq (m + 1) hm =
      (M.layers ⟨m, hm⟩).eval eps (M.hiddenAt eps seq m (Nat.le_of_succ_le hm)) := by rfl

/-- Final hidden representations $\bm{x}^{(L + 1)}$ after all $L$ modified layers. -/
noncomputable def finalHidden {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) : Fin T → Fin d → ℝ :=
  M.hiddenAt eps seq L le_rfl

lemma finalHidden_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) :
    M.finalHidden eps seq = M.hiddenAt eps seq L le_rfl := by rfl

/-- Output logits $\bm{A} \bm{x}_n^{(L + 1)} + \bm{b} \in \mathbb{R}^S$ at position `n`. -/
noncomputable def logits {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (n : Fin T) : Fin S → ℝ :=
  M.outLinear.eval (M.finalHidden eps seq n)

lemma logits_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (n : Fin T) :
    M.logits eps seq n = M.outLinear.eval (M.finalHidden eps seq n) := by rfl

@[simp, grind =]
lemma logits_apply {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (n : Fin T) (x : Fin S) :
    M.logits eps seq n x = M.outLinear.eval (M.finalHidden eps seq n) x := by rfl

/-- Predicted next-symbol distribution $\mathrm{ReLU}(\mathrm{logit}_T)$ with stabilizer `eps`
(`eps = 0` is exact `Architecture 2`). -/
noncomputable def predict {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  if hT : 0 < T then
    NeuralNetwork.relu (M.logits eps seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x)
  else 0

lemma predict_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict eps seq x =
      if hT : 0 < T then
        NeuralNetwork.relu (M.logits eps seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x)
      else 0 := by rfl

@[simp]
lemma predict_of_pos {S L d T : ℕ} {H : Fin L → ℕ} (hT : 0 < T)
    (M : ModifiedTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict eps seq x =
      NeuralNetwork.relu (M.logits eps seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x) := by
  rw [M.predict_def]
  simp [hT]

end ModifiedTransformer

/-- Uniform representation of the conditional $k$-gram model by `ModifiedTransformer S L d H` at
exact unregularized layer normalization (`eps = 0`, `constant-depth.tex:14, 130-132`). -/
def ModifiedRepresentsCondKGram (k S L d : ℕ) (H : Fin L → ℕ) : Prop :=
  ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
    ∃ M : ModifiedTransformer S L d H,
      ∀ (seq : Fin T → Fin S),
        (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
        ∀ x : Fin S, |M.predict 0 seq x - condKGram k seq x| < ε

lemma modifiedRepresentsCondKGram_def (k S L d : ℕ) (H : Fin L → ℕ) :
    ModifiedRepresentsCondKGram k S L d H =
      ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
        ∃ M : ModifiedTransformer S L d H,
          ∀ (seq : Fin T → Fin S),
            (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
            ∀ x : Fin S, |M.predict 0 seq x - condKGram k seq x| < ε := by rfl

@[simp, grind =]
lemma modifiedRepresentsCondKGram_iff {k S L d : ℕ} {H : Fin L → ℕ} :
    ModifiedRepresentsCondKGram k S L d H ↔
      ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
        ∃ M : ModifiedTransformer S L d H,
          ∀ (seq : Fin T → Fin S),
            (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
            ∀ x : Fin S, |M.predict 0 seq x - condKGram k seq x| < ε := by rfl

/-! ### Standard Pre-LN Transformer (`fig:1`) -/

/-- A single standard Pre-LN transformer layer (`main.tex:476-535`, `Figure 1`, and
`appendix.tex:989-1000`) applying `ln1` before causal multi-head attention, a first residual
connection $\widetilde{\bm{x}}_n = \bm{x}_n + \mathrm{Attn}(\mathrm{LN}_1(\bm{x}))_n$, `ln2`
before the two-matrix ReLU feed-forward network, and a second residual connection
$\bm{x}_n' = \widetilde{\bm{x}}_n +
  \bm{W}_2 \mathrm{ReLU}(\bm{W}_1 \mathrm{LN}_2(\widetilde{\bm{x}}_n))$. -/
@[ext]
structure StandardLayer (d H : ℕ) where
  /-- Pre-attention coordinatewise affine layer normalization. -/
  ln1 : NeuralNetwork.LayerNormAffine d
  /-- Causal multi-head attention sublayer (relative position encodings). -/
  attn : AttnOnlyLayer d H
  /-- Pre-FFN coordinatewise affine layer normalization. -/
  ln2 : NeuralNetwork.LayerNormAffine d
  /-- First FFN matrix $\bm{W}_1 \in \mathbb{R}^{d \times d}$. -/
  w1 : Matrix (Fin d) (Fin d) ℝ
  /-- Second FFN matrix $\bm{W}_2 \in \mathbb{R}^{d \times d}$. -/
  w2 : Matrix (Fin d) (Fin d) ℝ

namespace StandardLayer

/-- Positionwise ReLU feed-forward output $\bm{W}_2 \mathrm{ReLU}(\bm{W}_1 \bm{z})$. -/
def ffnEval {d H : ℕ} (L : StandardLayer d H) (z : Fin d → ℝ) : Fin d → ℝ :=
  L.w2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (L.w1.mulVec z))

lemma ffnEval_def {d H : ℕ} (L : StandardLayer d H) (z : Fin d → ℝ) :
    L.ffnEval z =
      L.w2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (L.w1.mulVec z)) := by rfl

@[simp, grind =]
lemma ffnEval_apply {d H : ℕ} (L : StandardLayer d H) (z : Fin d → ℝ) (a : Fin d) :
    L.ffnEval z a =
      (L.w2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (L.w1.mulVec z))) a := by rfl

/-- First Pre-LN residual sublayer $\widetilde{\bm{x}}_n = \bm{x}_n +
\mathrm{Attn}(\mathrm{LN}_1(\bm{x}))_n$ (`main.tex:478-522`). -/
noncomputable def attnSublayer {d H T : ℕ} (L : StandardLayer d H) (eps : ℝ)
    (X : Fin T → Fin d → ℝ) : Fin T → Fin d → ℝ :=
  fun n ↦ X n + L.attn.attnOut (fun j ↦ L.ln1.eval eps (X j)) n

lemma attnSublayer_def {d H T : ℕ} (L : StandardLayer d H) (eps : ℝ)
    (X : Fin T → Fin d → ℝ) :
    L.attnSublayer eps X =
      fun n ↦ X n + L.attn.attnOut (fun j ↦ L.ln1.eval eps (X j)) n := by rfl

@[simp, grind =]
lemma attnSublayer_apply {d H T : ℕ} (L : StandardLayer d H) (eps : ℝ)
    (X : Fin T → Fin d → ℝ) (n : Fin T) :
    L.attnSublayer eps X n = X n + L.attn.attnOut (fun j ↦ L.ln1.eval eps (X j)) n := by rfl

/-- Full Pre-LN transformer layer evaluation (`main.tex:478-527`). -/
noncomputable def eval {d H T : ℕ} (L : StandardLayer d H) (eps : ℝ)
    (X : Fin T → Fin d → ℝ) : Fin T → Fin d → ℝ :=
  fun n ↦
    let xTilde := L.attnSublayer eps X n
    xTilde + L.ffnEval (L.ln2.eval eps xTilde)

lemma eval_def {d H T : ℕ} (L : StandardLayer d H) (eps : ℝ) (X : Fin T → Fin d → ℝ) :
    L.eval eps X =
      fun n ↦
        let xTilde := L.attnSublayer eps X n
        xTilde + L.ffnEval (L.ln2.eval eps xTilde) := by rfl

@[simp, grind =]
lemma eval_apply {d H T : ℕ} (L : StandardLayer d H) (eps : ℝ) (X : Fin T → Fin d → ℝ)
    (n : Fin T) :
    L.eval eps X n =
      L.attnSublayer eps X n + L.ffnEval (L.ln2.eval eps (L.attnSublayer eps X n)) := by rfl

end StandardLayer

/-- An $L$-layer standard Pre-LN transformer with relative position encodings, ReLU feed-forward
networks, and pre-normalization layer norms (`main.tex:476-535`, `constant-depth.tex:6`). -/
@[ext]
structure StandardTransformer (S L d : ℕ) (H : Fin L → ℕ) where
  /-- Input symbol embedding $\mathrm{Emb} : [S] \to \mathbb{R}^d$. -/
  emb : Fin S → Fin d → ℝ
  /-- Stack of $L$ standard Pre-LN transformer layers. -/
  layers : ∀ ℓ : Fin L, StandardLayer d (H ℓ)
  /-- Final affine readout $\bm{x} \mapsto \bm{A} \bm{x} + \bm{b} \in \mathbb{R}^S$. -/
  outLinear : NeuralNetwork.AffineLayer d S

namespace StandardTransformer

/-- Hidden state sequence after $m \le L$ standard Pre-LN layers with stabilizer `eps`. -/
noncomputable def hiddenAt {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) :
    ∀ (m : ℕ), m ≤ L → (Fin T → Fin d → ℝ)
  | 0, _ => fun n ↦ M.emb (seq n)
  | m + 1, hm => (M.layers ⟨m, hm⟩).eval eps (M.hiddenAt eps seq m (Nat.le_of_succ_le hm))

@[simp]
lemma hiddenAt_zero {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (h0 : 0 ≤ L) (n : Fin T) :
    M.hiddenAt eps seq 0 h0 n = M.emb (seq n) := by rfl

@[simp]
lemma hiddenAt_succ {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (m : ℕ) (hm : m + 1 ≤ L) :
    M.hiddenAt eps seq (m + 1) hm =
      (M.layers ⟨m, hm⟩).eval eps (M.hiddenAt eps seq m (Nat.le_of_succ_le hm)) := by rfl

/-- Final hidden representations $\bm{x}^{(L + 1)}$ after all $L$ standard Pre-LN layers. -/
noncomputable def finalHidden {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) : Fin T → Fin d → ℝ :=
  M.hiddenAt eps seq L le_rfl

lemma finalHidden_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) :
    M.finalHidden eps seq = M.hiddenAt eps seq L le_rfl := by rfl

/-- Output logits $\bm{A} \bm{x}_n^{(L + 1)} + \bm{b} \in \mathbb{R}^S$ at position `n`. -/
noncomputable def logits {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (n : Fin T) : Fin S → ℝ :=
  M.outLinear.eval (M.finalHidden eps seq n)

lemma logits_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (n : Fin T) :
    M.logits eps seq n = M.outLinear.eval (M.finalHidden eps seq n) := by rfl

@[simp, grind =]
lemma logits_apply {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (n : Fin T) (x : Fin S) :
    M.logits eps seq n x = M.outLinear.eval (M.finalHidden eps seq n) x := by rfl

/-- Predicted next-symbol distribution $\mathrm{ReLU}(\mathrm{logit}_T)$ with stabilizer `eps`
(`eps = 0` is exact unregularized layer normalization). -/
noncomputable def predict {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  if hT : 0 < T then
    NeuralNetwork.relu (M.logits eps seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x)
  else 0

lemma predict_def {S L d T : ℕ} {H : Fin L → ℕ}
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict eps seq x =
      if hT : 0 < T then
        NeuralNetwork.relu (M.logits eps seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x)
      else 0 := by rfl

@[simp]
lemma predict_of_pos {S L d T : ℕ} {H : Fin L → ℕ} (hT : 0 < T)
    (M : StandardTransformer S L d H) (eps : ℝ) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict eps seq x =
      NeuralNetwork.relu (M.logits eps seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ x) := by
  rw [M.predict_def]
  simp [hT]

end StandardTransformer

/-- Uniform representation of the conditional $k$-gram model by `StandardTransformer S L d H` at
exact unregularized layer normalization (`eps = 0`, `main.tex:476-535`, `constant-depth.tex:6`). -/
def StandardRepresentsCondKGram (k S L d : ℕ) (H : Fin L → ℕ) : Prop :=
  ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
    ∃ M : StandardTransformer S L d H,
      ∀ (seq : Fin T → Fin S),
        (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
        ∀ x : Fin S, |M.predict 0 seq x - condKGram k seq x| < ε

lemma standardRepresentsCondKGram_def (k S L d : ℕ) (H : Fin L → ℕ) :
    StandardRepresentsCondKGram k S L d H =
      ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
        ∃ M : StandardTransformer S L d H,
          ∀ (seq : Fin T → Fin S),
            (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
            ∀ x : Fin S, |M.predict 0 seq x - condKGram k seq x| < ε := by rfl

@[simp, grind =]
lemma standardRepresentsCondKGram_iff {k S L d : ℕ} {H : Fin L → ℕ} :
    StandardRepresentsCondKGram k S L d H ↔
      ∀ (T : ℕ) (hT : k + 1 ≤ T) (ε : ℝ), 0 < ε →
        ∃ M : StandardTransformer S L d H,
          ∀ (seq : Fin T → Fin S),
            (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
            ∀ x : Fin S, |M.predict 0 seq x - condKGram k seq x| < ε := by rfl

/-! ### Quantitative and Asymptotic Softmax Concentration API -/

/-- Quantitative finite-temperature softmax concentration for tilted maximizer sets: if `M ⊆ s` is
nonempty, `g m = C + r m` on `M`, and `g j ≤ C - Δ` for all `j ∈ s \ M`, then for every `i ∈ s`,
`|s.softmax g i - (if i ∈ M then exp (r i) / Z else 0)| ≤ ((s \ M).card : ℝ) * exp (-Δ) / Z`,
where `Z = ∑ m ∈ M, exp (r m)`. -/
theorem abs_softmax_sub_tilted_le {ι : Type*} [DecidableEq ι] {s M : Finset ι}
    (hMs : M ⊆ s) (hMne : M.Nonempty) {C Δ : ℝ} {r g : ι → ℝ}
    (h_on : ∀ m ∈ M, g m = C + r m)
    (h_off : ∀ j ∈ s, j ∉ M → g j ≤ C - Δ)
    {i : ι} (hi : i ∈ s) :
    |s.softmax g i - (if i ∈ M then Real.exp (r i) / ∑ m ∈ M, Real.exp (r m) else 0)| ≤
      ((s \ M).card : ℝ) * Real.exp (-Δ) / ∑ m ∈ M, Real.exp (r m) := by
  let h : ι → ℝ := fun j ↦ g j - C
  have hshift : s.softmax g i = s.softmax h i := by
    have heq : (fun j ↦ h j + C) = g := by ext j; simp [h]
    rw [← heq, Finset.softmax_add_const]
  rw [hshift, Finset.softmax_apply]
  set Z : ℝ := ∑ m ∈ M, Real.exp (r m)
  set R : ℝ := ∑ j ∈ s \ M, Real.exp (h j)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun m _ ↦ Real.exp_pos (r m)) hMne
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le
  have hZR_pos : 0 < Z + R := by linarith
  have hden_eq : ∑ j ∈ s, Real.exp (h j) = Z + R := by
    calc ∑ j ∈ s, Real.exp (h j)
        = ∑ j ∈ M ∪ (s \ M), Real.exp (h j) := by rw [Finset.union_sdiff_of_subset hMs]
      _ = (∑ m ∈ M, Real.exp (h m)) + R := Finset.sum_union Finset.disjoint_sdiff
      _ = Z + R := by
          congr 1
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp [h, h_on m hm]
  rw [hden_eq]
  have hR_le : R ≤ ((s \ M).card : ℝ) * Real.exp (-Δ) := by
    calc R = ∑ j ∈ s \ M, Real.exp (h j) := rfl
      _ ≤ ∑ _j ∈ s \ M, Real.exp (-Δ) := by
          refine Finset.sum_le_sum fun j hj ↦ Real.exp_le_exp.mpr ?_
          rcases Finset.mem_sdiff.mp hj with ⟨hjs, hjM⟩
          have hgj := h_off j hjs hjM
          dsimp only [h]
          linarith
      _ = ((s \ M).card : ℝ) * Real.exp (-Δ) := by simp
  by_cases hiM : i ∈ M
  · simp only [hiM, ↓reduceIte]
    have hhi : h i = r i := by simp [h, h_on i hiM]
    rw [hhi]
    have hexp_le_Z : Real.exp (r i) ≤ Z :=
      Finset.single_le_sum (fun m _ ↦ (Real.exp_pos (r m)).le) hiM
    have hdiff : Real.exp (r i) / (Z + R) - Real.exp (r i) / Z =
        -(Real.exp (r i) / (Z + R) * (R / Z)) := by
      field_simp [hZ_pos.ne', hZR_pos.ne']
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
    have hfrac_le : Real.exp (r i) / (Z + R) ≤ 1 :=
      (div_le_one hZR_pos).mpr (by linarith)
    calc Real.exp (r i) / (Z + R) * (R / Z)
        ≤ 1 * (R / Z) := mul_le_mul_of_nonneg_right hfrac_le (by positivity)
      _ = R / Z := one_mul _
      _ ≤ ((s \ M).card : ℝ) * Real.exp (-Δ) / Z :=
          div_le_div_of_nonneg_right hR_le hZ_pos.le
  · simp only [hiM, ↓reduceIte, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have hexp_le_R : Real.exp (h i) ≤ R :=
      Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (h j)).le)
        (Finset.mem_sdiff.mpr ⟨hi, hiM⟩)
    calc Real.exp (h i) / (Z + R)
        ≤ R / (Z + R) := div_le_div_of_nonneg_right hexp_le_R hZR_pos.le
      _ ≤ R / Z := div_le_div_of_nonneg_left hR_nonneg hZ_pos (by linarith)
      _ ≤ ((s \ M).card : ℝ) * Real.exp (-Δ) / Z :=
          div_le_div_of_nonneg_right hR_le hZ_pos.le

/-- Quantitative uniform softmax concentration (`r = 0`): if `g m = C` on `M` and `g j ≤ C - Δ`
off `M`, then `|s.softmax g i - (if i ∈ M then (M.card : ℝ)⁻¹ else 0)| ≤ s.card * exp (-Δ)`. -/
theorem abs_softmax_sub_uniform_le {ι : Type*} [DecidableEq ι] {s M : Finset ι}
    (hMs : M ⊆ s) (hMne : M.Nonempty) {C Δ : ℝ} {g : ι → ℝ}
    (h_on : ∀ m ∈ M, g m = C)
    (h_off : ∀ j ∈ s, j ∉ M → g j ≤ C - Δ)
    {i : ι} (hi : i ∈ s) :
    |s.softmax g i - (if i ∈ M then (M.card : ℝ)⁻¹ else 0)| ≤
      (s.card : ℝ) * Real.exp (-Δ) := by
  have h := abs_softmax_sub_tilted_le hMs hMne (r := fun _ ↦ 0)
    (fun m hm ↦ by simp [h_on m hm]) h_off hi
  simp only [Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, one_div] at h
  have hcard_pos : (1 : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hMne.card_pos
  have hsdiff_le : ((s \ M).card : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  calc |s.softmax g i - (if i ∈ M then (M.card : ℝ)⁻¹ else 0)|
      ≤ ((s \ M).card : ℝ) * Real.exp (-Δ) / (M.card : ℝ) := h
    _ ≤ ((s \ M).card : ℝ) * Real.exp (-Δ) / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hcard_pos
    _ = ((s \ M).card : ℝ) * Real.exp (-Δ) := div_one _
    _ ≤ (s.card : ℝ) * Real.exp (-Δ) :=
        mul_le_mul_of_nonneg_right hsdiff_le (Real.exp_pos _).le

/-- Linear-times-exponential decay `C * κ * exp (-(a * κ)) → 0` as `κ → ∞` for any `a > 0`. -/
theorem tendsto_mul_exp_neg_atTop (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun κ : ℝ ↦ C * κ * Real.exp (-(a * κ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hscale : Filter.Tendsto (fun κ : ℝ ↦ a * κ) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    rw [Filter.eventually_atTop]
    refine ⟨b / a, fun κ hκ ↦ ?_⟩
    have hmul : b ≤ κ * a := (div_le_iff₀ ha).mp hκ
    linarith
  have hcomp : Filter.Tendsto (fun κ : ℝ ↦ (a * κ) * Real.exp (-(a * κ)))
      Filter.atTop (nhds 0) := h1.comp hscale
  have hconst := hcomp.const_mul (C / a)
  rw [mul_zero] at hconst
  refine hconst.congr fun κ ↦ ?_
  field_simp [ha.ne']

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {v : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (v i))) :
    Filter.Tendsto (fun κ ↦ ∑ i ∈ s, f i κ) Filter.atTop (nhds (∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_all_mem_finset {α : Type*} (s : Finset α) {P : α → ℝ → Prop}
    (h : ∀ a ∈ s, ∀ᶠ κ in Filter.atTop, P a κ) :
    ∀ᶠ κ in Filter.atTop, ∀ a ∈ s, P a κ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ ha ↦ False.elim (Finset.notMem_empty _ ha)
  | insert a t ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a t),
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)] with κ hκa hκt b hb
    rcases Finset.mem_insert.mp hb with rfl | hbt
    · exact hκa
    · exact hκt b hbt

/-- General tilted softmax concentration as $\kappa \to \infty$: on a finite set `s` with nonempty
maximizer subset `M ⊆ s`, if `g κ i` approaches `κ * c + r i` on `M` with error `η κ → 0` while
`g κ j ≤ κ * (c - δ) + B` (`0 < δ`) off `M`, then `s.softmax (g κ) i` converges to
`Real.exp (r i) / ∑ m ∈ M, Real.exp (r m)` for `i ∈ M` and `0` for `i ∉ M`. -/
theorem tendsto_softmax_tilted_of_gap {ι : Type*} [DecidableEq ι] {s M : Finset ι}
    (hMs : M ⊆ s) (hMne : M.Nonempty) {c δ B : ℝ} (hδ : 0 < δ) (r : ι → ℝ)
    {g : ℝ → ι → ℝ} {η : ℝ → ℝ} (hη : Filter.Tendsto η Filter.atTop (nhds 0))
    (h_on : ∀ᶠ κ in Filter.atTop, ∀ i ∈ M, |g κ i - (κ * c + r i)| ≤ η κ)
    (h_off : ∀ᶠ κ in Filter.atTop, ∀ j ∈ s, j ∉ M → g κ j ≤ κ * (c - δ) + B)
    (i : ι) (hi : i ∈ s) :
    Filter.Tendsto (fun κ ↦ s.softmax (g κ) i) Filter.atTop
      (nhds (if i ∈ M then Real.exp (r i) / ∑ m ∈ M, Real.exp (r m) else 0)) := by
  let h : ℝ → ι → ℝ := fun κ j ↦ g κ j - κ * c
  have hshift : ∀ κ : ℝ, s.softmax (g κ) i = s.softmax (h κ) i := fun κ ↦ by
    have heq : (fun j ↦ h κ j + κ * c) = g κ := by ext j; simp [h]
    rw [← heq, Finset.softmax_add_const]
  simp_rw [hshift]
  have hexp_on : ∀ m ∈ M,
      Filter.Tendsto (fun κ ↦ Real.exp (h κ m)) Filter.atTop (nhds (Real.exp (r m))) := by
    intro m hm
    refine (Real.continuous_exp.tendsto (r m)).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hη
    filter_upwards [h_on] with κ hκ
    simpa [Real.norm_eq_abs, h, sub_sub] using hκ m hm
  have hexp_off : ∀ j ∈ s \ M,
      Filter.Tendsto (fun κ ↦ Real.exp (h κ j)) Filter.atTop (nhds 0) := by
    intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hjs, hjM⟩
    have hupper : Filter.Tendsto (fun κ : ℝ ↦ Real.exp (-(δ * κ) + B)) Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun κ : ℝ ↦ -(δ * κ) + B) Filter.atTop Filter.atBot := by
        rw [Filter.tendsto_atBot]
        intro L
        rw [Filter.eventually_atTop]
        refine ⟨(B - L) / δ, fun κ hκ ↦ ?_⟩
        have hmul : B - L ≤ κ * δ := (div_le_iff₀ hδ).mp hκ
        linarith
      exact Real.tendsto_exp_atBot.comp hlin
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hupper
    filter_upwards [h_off] with κ hκ
    refine Real.exp_le_exp.mpr ?_
    have h1 := hκ j hjs hjM
    dsimp only [h]
    linarith
  have hden : Filter.Tendsto (fun κ ↦ ∑ j ∈ s, Real.exp (h κ j)) Filter.atTop
      (nhds (∑ m ∈ M, Real.exp (r m))) := by
    have hsplit : ∀ κ : ℝ,
        ∑ j ∈ s, Real.exp (h κ j) =
          (∑ m ∈ M, Real.exp (h κ m)) + ∑ j ∈ s \ M, Real.exp (h κ j) := fun κ ↦ by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hMs]
    simp_rw [hsplit]
    have hon_sum := tendsto_sum_finset M (f := fun m κ ↦ Real.exp (h κ m)) hexp_on
    have hoff_sum : Filter.Tendsto (fun κ ↦ ∑ j ∈ s \ M, Real.exp (h κ j))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_sum_finset (s \ M) (f := fun j κ ↦ Real.exp (h κ j)) hexp_off
    simpa only [add_zero] using hon_sum.add hoff_sum
  have hden_ne : (∑ m ∈ M, Real.exp (r m)) ≠ 0 :=
    (Finset.sum_pos (fun m _ ↦ Real.exp_pos (r m)) hMne).ne'
  simp only [Finset.softmax_apply]
  by_cases hiM : i ∈ M
  · simp only [hiM, ↓reduceIte]
    exact Filter.Tendsto.div (hexp_on i hiM) hden hden_ne
  · simp only [hiM, ↓reduceIte]
    have hdiv := Filter.Tendsto.div (hexp_off i (Finset.mem_sdiff.mpr ⟨hi, hiM⟩)) hden hden_ne
    rwa [zero_div] at hdiv

/-- Uniform softmax concentration as $\kappa \to \infty$: when `r = 0`, `s.softmax (g κ) i`
converges to `(M.card : ℝ)⁻¹` for `i ∈ M` and `0` for `i ∉ M`. -/
theorem tendsto_softmax_uniform_of_gap {ι : Type*} [DecidableEq ι] {s M : Finset ι}
    (hMs : M ⊆ s) (hMne : M.Nonempty) {c δ B : ℝ} (hδ : 0 < δ)
    {g : ℝ → ι → ℝ} {η : ℝ → ℝ} (hη : Filter.Tendsto η Filter.atTop (nhds 0))
    (h_on : ∀ᶠ κ in Filter.atTop, ∀ i ∈ M, |g κ i - κ * c| ≤ η κ)
    (h_off : ∀ᶠ κ in Filter.atTop, ∀ j ∈ s, j ∉ M → g κ j ≤ κ * (c - δ) + B)
    (i : ι) (hi : i ∈ s) :
    Filter.Tendsto (fun κ ↦ s.softmax (g κ) i) Filter.atTop
      (nhds (if i ∈ M then (M.card : ℝ)⁻¹ else 0)) := by
  have h := tendsto_softmax_tilted_of_gap hMs hMne hδ (fun _ ↦ 0) hη
    (by simpa using h_on) h_off i hi
  simpa [one_div] using h

/-- If `f κ → v` as `κ → ∞` and `0 ≤ v`, then `NeuralNetwork.relu (f κ) → v`. -/
theorem tendsto_relu_of_nonneg {f : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hf : Filter.Tendsto f Filter.atTop (nhds v)) :
    Filter.Tendsto (fun κ ↦ NeuralNetwork.relu (f κ)) Filter.atTop (nhds v) := by
  rw [← NeuralNetwork.relu_eq_self_of_nonneg hv]
  exact (NeuralNetwork.continuous_relu.tendsto v).comp hf

/-- Uniform finite-domain extraction from pointwise `atTop` convergence: if for every input `a : α`
in a subset `P : α → Prop` of a finite type `α`, `F κ a → G a` as `κ → ∞`, then for every `ε > 0`
there exists `κ : ℝ` such that `|F κ a - G a| < ε` for all `a` satisfying `P a`. -/
theorem exists_uniform_approx_of_tendsto {α : Type*} [Finite α] {P : α → Prop}
    {F : ℝ → α → ℝ} {G : α → ℝ}
    (hconv : ∀ a : α, P a → Filter.Tendsto (fun κ ↦ F κ a) Filter.atTop (nhds (G a)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, ∀ a : α, P a → |F κ a - G a| < ε := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hev : ∀ a ∈ Finset.univ.filter P,
      ∀ᶠ κ in Filter.atTop, |F κ a - G a| < ε := by
    intro a ha
    exact (Metric.tendsto_nhds.mp (hconv a (Finset.mem_filter.mp ha).2)) ε hε
  have hall : ∀ᶠ κ in Filter.atTop, ∀ a ∈ Finset.univ.filter P, |F κ a - G a| < ε :=
    eventually_all_mem_finset (Finset.univ.filter P) hev
  rcases hall.exists with ⟨κ, hκ⟩
  exact ⟨κ, fun a ha ↦ hκ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)⟩

end Papers.arxiv_2407_17686
