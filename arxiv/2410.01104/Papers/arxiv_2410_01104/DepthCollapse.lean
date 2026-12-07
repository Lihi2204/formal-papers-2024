module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Veličković, Christos
   Perivolaropoulos, Federico Barbero, Razvan Pascanu, "Softmax is not Enough (for Sharp Size
   Generalisation)", arXiv:2410.01104 (v3), https://arxiv.org/abs/2410.01104v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01104.Dispersion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BERT Depth Collapse and Near-Uniform Contraction

Formalization of Appendix C (Remark C.1) of Veličković, Perivolaropoulos, Barbero, and Pascanu
("Softmax is not Enough (for Sharp Size Generalisation)", `arXiv:2410.01104v3`) in Lean with
standard Lean axioms:

1. **BERT-style layer and stack definitions**: `BertLayer`, `BertStack`,
   `BertStack.UniformAcrossLayers`.
2. **Depth collapse and quantitative near-uniform contraction**:
   `bert_depth_collapse_of_uniform`, `norm_bert_output_sub_avg_le`, and the counterexample
   `exists_bert_lt_eps_nonuniform_positive_spread`.

## Main declarations

- `Papers.arxiv_2410_01104.BertLayer`,
  `Papers.arxiv_2410_01104.BertLayer.logits`,
  `Papers.arxiv_2410_01104.BertLayer.attnWeights`,
  `Papers.arxiv_2410_01104.BertLayer.eval`,
  `Papers.arxiv_2410_01104.BertLayer.toVocabAttentionLayer`,
  `Papers.arxiv_2410_01104.BertStack`,
  `Papers.arxiv_2410_01104.BertStack.depth`,
  `Papers.arxiv_2410_01104.BertStack.eval`,
  `Papers.arxiv_2410_01104.BertStack.UniformAcrossLayers`.
- `Papers.arxiv_2410_01104.bert_depth_collapse_of_uniform`,
  `Papers.arxiv_2410_01104.norm_bert_output_sub_avg_le`,
  `Papers.arxiv_2410_01104.exists_bert_lt_eps_nonuniform_positive_spread`,
  `Papers.arxiv_2410_01104.exists_residual_bert_uniform_positive_spread`,
  `Papers.arxiv_2410_01104.exists_causal_gpt_uniform_positive_spread`.

## Source correspondence

- Appendix C: `BertLayer`, `BertStack`,
  `bert_depth_collapse_of_uniform`, `norm_bert_output_sub_avg_le`,
  `exists_bert_lt_eps_nonuniform_positive_spread`,
  `exists_residual_bert_uniform_positive_spread`,
  `exists_causal_gpt_uniform_positive_spread`.

## Formalization Notes

- In `arXiv:2410.01104v3`, Appendix C, the remark states that if all
  attention weights in a BERT-style layer without residual connections satisfy
  $\alpha_{ij}^{(n)} < \epsilon$ (where $\epsilon > 0$ is machine epsilon), then every output
  embedding equals the value average $\frac{1}{n} \sum_{j=1}^n \mathbf{V}\mathbf{h}_j^{(n)}$
  and the next layer's logit spread equals $\tilde{\delta} = 0$. In exact real arithmetic,
  $\alpha_{ij}^{(n)} < \epsilon$ alone does not force output embeddings to equal the average or
  next-layer logit spread to vanish: for every $\epsilon > 0$, taking $n = 2m > \frac{2}{\epsilon}$
  with $m$ tokens equal to $+1$ and $m$ tokens equal to $-1$ ($Q = K = V = 1$, $\theta = 1$,
  $f = \mathrm{id}$) gives $0 < \alpha_{ij}^{(n)} < \epsilon$, average value $0$, nonzero output
  embeddings $\tilde{h}_i = \pm \tanh(1)$ with $\|\tilde{h}_0\| = \tanh(1) > 0$, and next-layer
  logit spread $\tilde{\delta} = 2\tanh(1)^2 > 0$ (`exists_bert_lt_eps_nonuniform_positive_spread`).
  The conclusion holds under uniform weights $\alpha_{ij}^{(n)} = 1/n$
  (`bert_depth_collapse_of_uniform`), and near-uniform deviation is bounded by
  $(e^{\delta/\theta} - e^{-\delta/\theta}) \max_j \|\mathbf{v}_j\|$
  (`norm_bert_output_sub_avg_le`).
-/

@[expose] public section

namespace Papers.arxiv_2410_01104

/-! ### 1. Depth Collapse and Near-Uniform Contraction -/

section AppendixCRemark1

/-- A BERT-style self-attention layer without residual connections. -/
structure BertLayer (dIn dOut : ℕ) where
  /-- Hidden dimension after the positionwise feedforward map. -/
  dMid : ℕ
  /-- Query/key projection dimension. -/
  dKey : ℕ
  /-- Continuous positionwise feedforward map `f`. -/
  ffn : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dMid)
  /-- Continuity of `ffn`. -/
  continuous_ffn : Continuous ffn
  /-- Query projection matrix `Q`. -/
  queryProj : Matrix (Fin dKey) (Fin dMid) ℝ
  /-- Key projection matrix `K`. -/
  keyProj : Matrix (Fin dKey) (Fin dMid) ℝ
  /-- Value projection matrix `V`. -/
  valProj : Matrix (Fin dOut) (Fin dMid) ℝ
  /-- Softmax temperature `θ`. -/
  θ : ℝ
  /-- Strict positivity of `θ`. -/
  θ_pos : 0 < θ

namespace BertLayer

/-- Attention logits `e_{ij} = ⟪Q (ffn h_i), K (ffn h_j)⟫`. -/
noncomputable def logits {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i j : Fin n) : ℝ :=
  @inner ℝ _ _
    (WithLp.toLp 2 (B.queryProj.mulVec (B.ffn (h i)).ofLp))
    (WithLp.toLp 2 (B.keyProj.mulVec (B.ffn (h j)).ofLp))

/-- Definitional expansion of `BertLayer.logits`. -/
lemma logits_def {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i j : Fin n) : B.logits h i j =
      @inner ℝ _ _
        (WithLp.toLp 2 (B.queryProj.mulVec (B.ffn (h i)).ofLp))
        (WithLp.toLp 2 (B.keyProj.mulVec (B.ffn (h j)).ofLp)) := rfl

/-- Pointwise evaluation formula for `BertLayer.logits`. -/
@[simp, grind =] lemma logits_apply {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i j : Fin n) : B.logits h i j =
      @inner ℝ _ _
        (WithLp.toLp 2 (B.queryProj.mulVec (B.ffn (h i)).ofLp))
        (WithLp.toLp 2 (B.keyProj.mulVec (B.ffn (h j)).ofLp)) := rfl

/-- Attention weights `α_{ij} = softmax_θ(e_i)_j`. -/
noncomputable def attnWeights {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i j : Fin n) : ℝ :=
  softmaxTemp B.θ (B.logits h i) j

/-- Definitional expansion of `BertLayer.attnWeights`. -/
lemma attnWeights_def {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i j : Fin n) :
    B.attnWeights h i j = softmaxTemp B.θ (B.logits h i) j := rfl

/-- Pointwise evaluation formula for `BertLayer.attnWeights`. -/
@[simp, grind =] lemma attnWeights_apply {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i j : Fin n) :
    B.attnWeights h i j = softmaxTemp B.θ (B.logits h i) j := rfl

/-- Output node embeddings `h̃_i = ∑ j, α_{ij} • (V *ᵥ ffn (h_j))`. -/
noncomputable def eval {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : EuclideanSpace ℝ (Fin dOut) :=
  ∑ j : Fin n, B.attnWeights h i j • WithLp.toLp 2 (B.valProj.mulVec (B.ffn (h j)).ofLp)

/-- Definitional expansion of `BertLayer.eval`. -/
lemma eval_def {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : B.eval h i =
      ∑ j : Fin n, B.attnWeights h i j • WithLp.toLp 2 (B.valProj.mulVec (B.ffn (h j)).ofLp) := rfl

/-- Pointwise evaluation formula for `BertLayer.eval`. -/
@[simp, grind =] lemma eval_apply {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : B.eval h i =
      ∑ j : Fin n, B.attnWeights h i j • WithLp.toLp 2 (B.valProj.mulVec (B.ffn (h j)).ofLp) := rfl

/-- Convert a `BertLayer` to a `VocabAttentionLayer`. -/
def toVocabAttentionLayer {dIn dOut : ℕ} (B : BertLayer dIn dOut) :
    VocabAttentionLayer dIn dOut where
  dMid := B.dMid
  ffn := B.ffn
  continuous_ffn := B.continuous_ffn
  val := fun x ↦ WithLp.toLp 2 (B.valProj.mulVec x.ofLp)
  continuous_val :=
    (PiLp.continuous_toLp 2 fun _ : Fin dOut ↦ ℝ).comp
      (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 fun _ : Fin B.dMid ↦ ℝ))

/-- `toVocabAttentionLayer` preserves `dMid`. -/
@[simp, grind =] lemma toVocabAttentionLayer_dMid {dIn dOut : ℕ} (B : BertLayer dIn dOut) :
    B.toVocabAttentionLayer.dMid = B.dMid := rfl

/-- `toVocabAttentionLayer` preserves `ffn`. -/
@[simp, grind =] lemma toVocabAttentionLayer_ffn {dIn dOut : ℕ} (B : BertLayer dIn dOut) :
    B.toVocabAttentionLayer.ffn = B.ffn := rfl

/-- `toVocabAttentionLayer` evaluates `val` via `B.valProj.mulVec`. -/
@[simp, grind =] lemma toVocabAttentionLayer_val {dIn dOut : ℕ} (B : BertLayer dIn dOut)
    (x : EuclideanSpace ℝ (Fin B.dMid)) :
    B.toVocabAttentionLayer.val x = WithLp.toLp 2 (B.valProj.mulVec x.ofLp) := rfl

end BertLayer

/-- Multi-layer BERT-style Transformer without residual connections. -/
inductive BertStack : ℕ → ℕ → Type
  /-- Zero-layer identity stack. -/
  | nil {d : ℕ} : BertStack d d
  /-- Prepending a `BertLayer` before a downstream `BertStack`. -/
  | cons {dIn dMid dOut : ℕ} (head : BertLayer dIn dMid) (tail : BertStack dMid dOut) :
      BertStack dIn dOut

namespace BertStack

/-- Number of layers in a `BertStack`. -/
@[reducible] def depth : {dIn dOut : ℕ} → BertStack dIn dOut → ℕ
  | _, _, nil => 0
  | _, _, cons _ tail => tail.depth + 1

/-- Evaluate a `BertStack` on input embeddings `h`. -/
noncomputable def eval : {dIn dOut : ℕ} → (S : BertStack dIn dOut) →
    {n : ℕ} → (Fin n → EuclideanSpace ℝ (Fin dIn)) → Fin n → EuclideanSpace ℝ (Fin dOut)
  | _, _, nil => fun h ↦ h
  | _, _, cons head tail => fun h ↦ tail.eval (head.eval h)

/-- Evaluation of an empty `BertStack` is the identity. -/
lemma eval_nil {d n : ℕ} (h : Fin n → EuclideanSpace ℝ (Fin d)) :
    (nil : BertStack d d).eval h = h := rfl

/-- Evaluation of `cons head tail` applies `head.eval` followed by `tail.eval`. -/
lemma eval_cons {dIn dMid dOut n : ℕ} (head : BertLayer dIn dMid)
    (tail : BertStack dMid dOut) (h : Fin n → EuclideanSpace ℝ (Fin dIn)) :
    (cons head tail).eval h = tail.eval (head.eval h) := rfl

/-- Recursive property stating that every layer in `S` has zero logit spread and uniform weights. -/
def UniformAcrossLayers {dIn dOut n : ℕ} (hn : 0 < n) :
    BertStack dIn dOut → (Fin n → EuclideanSpace ℝ (Fin dIn)) → Prop
  | .nil, _ => True
  | .cons head tail, h =>
      (∀ i : Fin n, logitSpread hn (head.logits h i) = 0) ∧
      (∀ i j : Fin n, head.attnWeights h i j = (n : ℝ)⁻¹) ∧
      UniformAcrossLayers hn tail (head.eval h)

end BertStack

private lemma logitSpread_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    logitSpread hn (fun _ : Fin n ↦ c) = 0 := by
  rw [logitSpread_def, Finset.sup'_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩ c,
    Finset.inf'_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩ c, sub_self]

private lemma softmaxTemp_eq_inv_iff_logitSpread_eq_zero {n : ℕ} (hn : 0 < n)
    {θ : ℝ} (hθ : 0 < θ) (e : Fin n → ℝ) :
    (∀ j : Fin n, softmaxTemp θ e j = (n : ℝ)⁻¹) ↔ logitSpread hn e = 0 := by
  constructor
  · intro huni
    have he_fun : e = fun _ ↦ e ⟨0, hn⟩ := funext fun j ↦ by
      have hsum_pos : 0 < ∑ k : Fin n, Real.exp (e k / θ) :=
        Finset.sum_exp_pos ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k ↦ e k / θ)
      have h0 := huni ⟨0, hn⟩; have hj := huni j
      rw [softmaxTemp_apply, Finset.softmax_apply] at h0 hj
      exact (div_left_inj₀ hθ.ne').mp
        (Real.exp_injective ((div_left_inj₀ hsum_pos.ne').mp (hj.trans h0.symm)))
    rw [he_fun]; exact logitSpread_const hn _
  · intro hδ j
    have he_fun : e = fun _ ↦ e ⟨0, hn⟩ := funext fun k ↦ by
      linarith [sub_le_logitSpread hn e k ⟨0, hn⟩, sub_le_logitSpread hn e ⟨0, hn⟩ k]
    rw [he_fun]; exact softmaxTemp_const hn θ (e ⟨0, hn⟩) j

private lemma bertLayer_collapse_of_const_input {dIn dOut n : ℕ} (hn : 0 < n)
    (B : BertLayer dIn dOut) (h : Fin n → EuclideanSpace ℝ (Fin dIn))
    (hconst : ∀ i₁ i₂ : Fin n, h i₁ = h i₂) :
    (∀ i : Fin n, logitSpread hn (B.logits h i) = 0) ∧
    (∀ i j : Fin n, B.attnWeights h i j = (n : ℝ)⁻¹) ∧
    (∀ i₁ i₂ : Fin n, B.eval h i₁ = B.eval h i₂) := by
  have hspread : ∀ i : Fin n, logitSpread hn (B.logits h i) = 0 := fun i ↦ by
    have hrow : B.logits h i = fun _ ↦ B.logits h i ⟨0, hn⟩ := by
      ext j; rw [BertLayer.logits_apply, BertLayer.logits_apply, hconst j ⟨0, hn⟩]
    rw [hrow]; exact logitSpread_const hn _
  have huni : ∀ i j : Fin n, B.attnWeights h i j = (n : ℝ)⁻¹ := fun i ↦
    (softmaxTemp_eq_inv_iff_logitSpread_eq_zero hn B.θ_pos (B.logits h i)).mpr (hspread i)
  have heval_const : ∀ i₁ i₂ : Fin n, B.eval h i₁ = B.eval h i₂ := fun i₁ i₂ ↦ by
    rw [BertLayer.eval_apply, BertLayer.eval_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [huni i₁ j, huni i₂ j]
  exact ⟨hspread, huni, heval_const⟩

private lemma bertStack_uniform_of_const_input {dIn dOut n : ℕ} (hn : 0 < n) :
    ∀ (S : BertStack dIn dOut) (h : Fin n → EuclideanSpace ℝ (Fin dIn)),
      (∀ i₁ i₂ : Fin n, h i₁ = h i₂) → S.UniformAcrossLayers hn h
  | .nil, _, _ => trivial
  | .cons head tail, h, hconst => by
    obtain ⟨hspread, huni, heval_const⟩ := bertLayer_collapse_of_const_input hn head h hconst
    exact ⟨hspread, huni, bertStack_uniform_of_const_input hn tail (head.eval h) heval_const⟩

/-- **Sharp depth-collapse theorem**: uniform attention in `B` forces
output embeddings to equal the value average `(n : ℝ)⁻¹ • ∑ j, V *ᵥ ffn (h j)`, next-layer keys,
queries, and logits to be token-independent (`logitSpread = 0` and `(n : ℝ)⁻¹` weights), and all
subsequent layers of `S` to collapse across depth `d`. -/
theorem bert_depth_collapse_of_uniform {dIn dMid dNext dOut n : ℕ} (hn : 0 < n)
    (B : BertLayer dIn dMid) (B' : BertLayer dMid dNext) (S : BertStack dMid dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn))
    (huni : ∀ i j : Fin n, B.attnWeights h i j = (n : ℝ)⁻¹) :
    (∀ i : Fin n, B.eval h i =
        (n : ℝ)⁻¹ • ∑ j : Fin n, WithLp.toLp 2 (B.valProj.mulVec (B.ffn (h j)).ofLp)) ∧
    (∀ i₁ i₂ : Fin n,
      WithLp.toLp 2 (B'.keyProj.mulVec (B'.ffn (B.eval h i₁)).ofLp) =
        WithLp.toLp 2 (B'.keyProj.mulVec (B'.ffn (B.eval h i₂)).ofLp)) ∧
    (∀ i₁ i₂ : Fin n,
      WithLp.toLp 2 (B'.queryProj.mulVec (B'.ffn (B.eval h i₁)).ofLp) =
        WithLp.toLp 2 (B'.queryProj.mulVec (B'.ffn (B.eval h i₂)).ofLp)) ∧
    (∀ i₁ j₁ i₂ j₂ : Fin n, B'.logits (B.eval h) i₁ j₁ = B'.logits (B.eval h) i₂ j₂) ∧
    (∀ i : Fin n, logitSpread hn (B'.logits (B.eval h) i) = 0) ∧
    (∀ i j : Fin n, B'.attnWeights (B.eval h) i j = (n : ℝ)⁻¹) ∧
    S.UniformAcrossLayers hn (B.eval h) := by
  have havg : ∀ i : Fin n, B.eval h i =
      (n : ℝ)⁻¹ • ∑ j : Fin n, WithLp.toLp 2 (B.valProj.mulVec (B.ffn (h j)).ofLp) := fun i ↦ by
    rw [BertLayer.eval_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [huni i j]
  have hconst : ∀ i₁ i₂ : Fin n, B.eval h i₁ = B.eval h i₂ := fun i₁ i₂ ↦
    (havg i₁).trans (havg i₂).symm
  have hK : ∀ i₁ i₂ : Fin n,
      WithLp.toLp 2 (B'.keyProj.mulVec (B'.ffn (B.eval h i₁)).ofLp) =
        WithLp.toLp 2 (B'.keyProj.mulVec (B'.ffn (B.eval h i₂)).ofLp) := fun i₁ i₂ ↦ by
    rw [hconst i₁ i₂]
  have hQ : ∀ i₁ i₂ : Fin n,
      WithLp.toLp 2 (B'.queryProj.mulVec (B'.ffn (B.eval h i₁)).ofLp) =
        WithLp.toLp 2 (B'.queryProj.mulVec (B'.ffn (B.eval h i₂)).ofLp) := fun i₁ i₂ ↦ by
    rw [hconst i₁ i₂]
  have hlog : ∀ i₁ j₁ i₂ j₂ : Fin n,
      B'.logits (B.eval h) i₁ j₁ = B'.logits (B.eval h) i₂ j₂ := fun i₁ j₁ i₂ j₂ ↦ by
    rw [BertLayer.logits_apply, BertLayer.logits_apply, hQ i₁ i₂, hK j₁ j₂]
  obtain ⟨hspread', huni', _⟩ := bertLayer_collapse_of_const_input hn B' (B.eval h) hconst
  exact ⟨havg, hK, hQ, hlog, hspread', huni',
    bertStack_uniform_of_const_input hn S (B.eval h) hconst⟩

/-- **Quantitative near-uniform contraction**: if row `i` of logits `e`
has spread `δ = logitSpread hn e`, the attention-weighted value sum differs from
`(n : ℝ)⁻¹ • ∑ j, v j` in norm by at most `(exp (δ / θ) - exp (-(δ / θ))) * sup_j ‖v j‖`. -/
theorem norm_bert_output_sub_avg_le {d n : ℕ} (hn : 0 < n)
    {θ : ℝ} (hθ : 0 < θ) (e : Fin n → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let δ := logitSpread hn e
    ‖(∑ j : Fin n, softmaxTemp θ e j • v j) - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ≤
      (Real.exp (δ / θ) - Real.exp (-(δ / θ))) * Finset.univ.sup' hnne (fun j ↦ ‖v j‖) := by
  intro hnne
  have hbounds : ∀ j : Fin n,
      (1 / (n : ℝ)) * Real.exp (-(logitSpread hn e / θ)) ≤ softmaxTemp θ e j ∧
        softmaxTemp θ e j ≤ (1 / (n : ℝ)) * Real.exp (logitSpread hn e / θ) :=
    fun j ↦ softmaxTemp_bounds_of_logitSpread hn hθ e j
  have hδ_nn : 0 ≤ logitSpread hn e := logitSpread_nonneg hn e
  generalize logitSpread hn e = δ at hbounds hδ_nn ⊢
  have hexp_lo : Real.exp (-(δ / θ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hδ_nn hθ.le))
  have hexp_hi : 1 ≤ Real.exp (δ / θ) := Real.one_le_exp (div_nonneg hδ_nn hθ.le)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw_diff : ∀ j : Fin n,
      |softmaxTemp θ e j - (n : ℝ)⁻¹| ≤
        (n : ℝ)⁻¹ * (Real.exp (δ / θ) - Real.exp (-(δ / θ))) := fun j ↦ by
    obtain ⟨hlo, hhi⟩ := hbounds j
    rw [one_div] at hlo hhi
    have hmul_lo := mul_le_mul_of_nonneg_left hexp_lo (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    have hmul_hi := mul_le_mul_of_nonneg_left hexp_hi (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    rw [mul_one] at hmul_lo hmul_hi; rw [mul_sub, abs_le]; exact ⟨by linarith, by linarith⟩
  have hsub :
      (∑ j : Fin n, softmaxTemp θ e j • v j) - (n : ℝ)⁻¹ • ∑ j : Fin n, v j =
        ∑ j : Fin n, (softmaxTemp θ e j - (n : ℝ)⁻¹) • v j := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
  set M_v : ℝ := Finset.univ.sup' hnne (fun j ↦ ‖v j‖)
  calc
    ‖(∑ j : Fin n, softmaxTemp θ e j • v j) - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖
      = ‖∑ j : Fin n, (softmaxTemp θ e j - (n : ℝ)⁻¹) • v j‖ := by rw [hsub]
    _ ≤ ∑ j : Fin n, ‖(softmaxTemp θ e j - (n : ℝ)⁻¹) • v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |softmaxTemp θ e j - (n : ℝ)⁻¹| * ‖v j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _ : Fin n, ((n : ℝ)⁻¹ * (Real.exp (δ / θ) - Real.exp (-(δ / θ)))) * M_v :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hw_diff j) (Finset.le_sup' (fun k ↦ ‖v k‖) (Finset.mem_univ j))
            (norm_nonneg (v j)) (mul_nonneg (by positivity) (by linarith))
    _ = (Real.exp (δ / θ) - Real.exp (-(δ / θ))) * M_v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

private lemma sum_fin_two_mul_ite {M : Type*} [AddCommMonoid M] (m : ℕ) (a b : M) :
    (∑ j : Fin (2 * m), if j.val < m then a else b) = m • a + m • b := by
  have hsum : (∑ j : Fin (2 * m), if j.val < m then a else b) =
      ∑ k : Fin (m + m), (fun j : Fin (2 * m) ↦ if j.val < m then a else b)
        (finCongr (by omega : m + m = 2 * m) k) :=
    (Equiv.sum_comp (finCongr (by omega : m + m = 2 * m)) _).symm
  rw [hsum, Fin.sum_univ_add]
  have hleft : (∑ j : Fin m, (fun x : Fin (2 * m) ↦ if x.val < m then a else b)
      (finCongr (by omega) (Fin.castAdd m j))) = ∑ _ : Fin m, a :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hj : (finCongr (by omega : m + m = 2 * m) (Fin.castAdd m j)).val < m := j.isLt
      simp only [hj, ↓reduceIte]
  have hright : (∑ j : Fin m, (fun x : Fin (2 * m) ↦ if x.val < m then a else b)
      (finCongr (by omega) (Fin.natAdd m j))) = ∑ _ : Fin m, b :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hj : ¬ (finCongr (by omega : m + m = 2 * m) (Fin.natAdd m j)).val < m := by
        simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
      simp only [hj, ↓reduceIte]
  rw [hleft, hright, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private noncomputable def erratum2BertLayer : BertLayer 1 1 where
  dMid := 1; dKey := 1; ffn := id; continuous_ffn := continuous_id
  queryProj := 1; keyProj := 1; valProj := 1; θ := 1; θ_pos := zero_lt_one

private lemma erratum2_inner_one (a b : ℝ) :
    @inner ℝ _ _
      (WithLp.toLp 2
        (erratum2BertLayer.queryProj.mulVec (erratum2BertLayer.ffn (WithLp.toLp 2 ![a])).ofLp))
      (WithLp.toLp 2
        (erratum2BertLayer.keyProj.mulVec (erratum2BertLayer.ffn (WithLp.toLp 2 ![b])).ofLp)) =
      a * b := by
  change @inner ℝ (EuclideanSpace ℝ (Fin 1)) _
    (WithLp.toLp 2 (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![a]))
    (WithLp.toLp 2 (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![b])) = a * b
  rw [Matrix.one_mulVec, Matrix.one_mulVec, PiLp.inner_apply, Fin.sum_univ_one]
  simp [mul_comm]

private lemma erratum2_part (m : ℕ) (i : Fin (2 * m)) :
    let h : Fin (2 * m) → EuclideanSpace ℝ (Fin 1) := fun j ↦
      WithLp.toLp 2 ![if j.val < m then (1 : ℝ) else -1]
    (∑ j : Fin (2 * m), Real.exp (erratum2BertLayer.logits h i j / 1)) =
      (m : ℝ) * (Real.exp 1 + Real.exp (-1)) := by
  intro h
  set s : Fin (2 * m) → ℝ := fun j ↦ if j.val < m then 1 else -1
  have hcongr : (∑ j : Fin (2 * m), Real.exp (erratum2BertLayer.logits h i j / 1)) =
      ∑ j : Fin (2 * m), if j.val < m then Real.exp (s i) else Real.exp (-s i) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [BertLayer.logits_apply]; dsimp only [h]; rw [erratum2_inner_one]
      by_cases hj : j.val < m <;> simp [s, hj]
  rw [hcongr, sum_fin_two_mul_ite, nsmul_eq_mul, nsmul_eq_mul]
  by_cases hi : i.val < m
  · simp [s, hi]; ring
  · simp [s, hi]; ring

private lemma erratum2_eval_eq (m : ℕ) (hm : 0 < m) :
    let h : Fin (2 * m) → EuclideanSpace ℝ (Fin 1) := fun j ↦
      WithLp.toLp 2 ![if j.val < m then (1 : ℝ) else -1]
    ∀ i : Fin (2 * m),
      erratum2BertLayer.eval h i =
        WithLp.toLp 2 ![if i.val < m then Real.tanh 1 else -Real.tanh 1] := by
  intro h i
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set s : Fin (2 * m) → ℝ := fun j ↦ if j.val < m then 1 else -1
  have hval : ∀ j : Fin (2 * m),
      WithLp.toLp 2 (erratum2BertLayer.valProj.mulVec (erratum2BertLayer.ffn (h j)).ofLp) =
        h j := fun j ↦ by
    ext c; fin_cases c
    change (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![s j]) 0 = s j
    dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_one]; simp
  have hcongr :
      (∑ j : Fin (2 * m), erratum2BertLayer.attnWeights h i j •
        WithLp.toLp 2 (erratum2BertLayer.valProj.mulVec (erratum2BertLayer.ffn (h j)).ofLp)) =
        ∑ j : Fin (2 * m), if j.val < m
          then (Real.exp (s i) / ((m : ℝ) * (Real.exp 1 + Real.exp (-1)))) •
            (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))
          else (Real.exp (-s i) / ((m : ℝ) * (Real.exp 1 + Real.exp (-1)))) •
            (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hval j, BertLayer.attnWeights_apply, softmaxTemp_apply, Finset.softmax_apply]
      change (Real.exp (erratum2BertLayer.logits h i j / 1) /
          ∑ k : Fin (2 * m), Real.exp (erratum2BertLayer.logits h i k / 1)) • h j = _
      rw [erratum2_part m i, BertLayer.logits_apply]; dsimp only [h]; rw [erratum2_inner_one]
      by_cases hj : j.val < m <;> simp [s, hj]
  rw [BertLayer.eval_apply, hcongr, sum_fin_two_mul_ite]
  ext c; fin_cases c
  simp only [PiLp.add_apply, PiLp.smul_apply, Fin.zero_eta, Matrix.cons_val_zero,
    smul_eq_mul, nsmul_eq_mul]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  by_cases hi : i.val < m
  · simp only [s, hi, ↓reduceIte]; field_simp [hm_pos.ne']; ring
  · simp only [s, hi, ↓reduceIte]; field_simp [hm_pos.ne']; ring

/-- **Non-uniform contraction counterexample**: `∀ i j, α_{ij}^{(n)} < ε` alone does
not force output embeddings to equal the value average or next-layer logit spread to vanish. -/
theorem exists_bert_lt_eps_nonuniform_positive_spread {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (hm : 0 < m) (B : BertLayer 1 1)
      (h : Fin (2 * m) → EuclideanSpace ℝ (Fin 1)),
      (∀ j : Fin (2 * m), h j = WithLp.toLp 2 ![if j.val < m then (1 : ℝ) else -1]) ∧
      (∀ i j : Fin (2 * m), 0 < B.attnWeights h i j ∧ B.attnWeights h i j < ε) ∧
      (((2 * m : ℕ) : ℝ)⁻¹ •
        ∑ j : Fin (2 * m), WithLp.toLp 2 (B.valProj.mulVec (B.ffn (h j)).ofLp) = 0 ∧
        ‖B.eval h ⟨0, by omega⟩‖ = Real.tanh 1 ∧ 0 < Real.tanh 1 ∧
        B.eval h ⟨0, by omega⟩ ≠ 0) ∧
      (∀ i : Fin (2 * m),
        logitSpread (by omega : 0 < 2 * m) (B.logits (B.eval h) i) =
          2 * (Real.tanh 1) ^ 2 ∧ 0 < 2 * (Real.tanh 1) ^ 2) := by
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / ε)
  have hm : 0 < m := Nat.cast_pos.mp ((div_pos zero_lt_one hε).trans hm_gt)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn : 0 < 2 * m := by omega
  let h : Fin (2 * m) → EuclideanSpace ℝ (Fin 1) := fun j ↦
    WithLp.toLp 2 ![if j.val < m then (1 : ℝ) else -1]
  refine ⟨m, hm, erratum2BertLayer, h, fun j ↦ rfl, ?_, ?_, ?_⟩
  · intro i j
    refine ⟨softmaxTemp_pos hn _ _ j, ?_⟩
    rw [BertLayer.attnWeights_apply, softmaxTemp_apply, Finset.softmax_apply]
    change Real.exp (erratum2BertLayer.logits h i j / 1) /
        (∑ k : Fin (2 * m), Real.exp (erratum2BertLayer.logits h i k / 1)) < ε
    rw [erratum2_part m i, BertLayer.logits_apply]; dsimp only [h]; rw [erratum2_inner_one]
    have hnum_lt :
        Real.exp ((if i.val < m then (1 : ℝ) else -1) *
            (if j.val < m then (1 : ℝ) else -1) / 1) <
          Real.exp 1 + Real.exp (-1) := by split_ifs <;> simp [Real.exp_pos]
    have hdiv_lt := div_lt_div_of_pos_right hnum_lt
      (by positivity : 0 < (m : ℝ) * (Real.exp 1 + Real.exp (-1)))
    have hsimp :
        (Real.exp 1 + Real.exp (-1)) / ((m : ℝ) * (Real.exp 1 + Real.exp (-1))) = (m : ℝ)⁻¹ := by
      have hne : Real.exp 1 + Real.exp (-1) ≠ 0 := by positivity
      field_simp [hne, hm_pos.ne']
    have hm_inv_lt : (m : ℝ)⁻¹ < ε := by
      rw [one_div] at hm_gt
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hε) hm_gt
    exact (hdiv_lt.trans_eq hsimp).trans hm_inv_lt
  · have hval_sum :
        (∑ j : Fin (2 * m),
          WithLp.toLp 2 (erratum2BertLayer.valProj.mulVec (erratum2BertLayer.ffn (h j)).ofLp)) =
          0 := by
      have hcongr :
          (∑ j : Fin (2 * m),
            WithLp.toLp 2 (erratum2BertLayer.valProj.mulVec (erratum2BertLayer.ffn (h j)).ofLp)) =
            ∑ j : Fin (2 * m),
              if j.val < m then (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))
              else (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          ext c; fin_cases c
          change (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
            ![if j.val < m then (1 : ℝ) else -1]) 0 = _
          dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_one]; split_ifs <;> simp
      rw [hcongr, sum_fin_two_mul_ite]; ext c; fin_cases c; simp
    have htanh1_pos : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      exact div_pos (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)])
        (by positivity)
    have heval0 : erratum2BertLayer.eval h ⟨0, hn⟩ = WithLp.toLp 2 ![Real.tanh 1] := by
      rw [erratum2_eval_eq m hm ⟨0, hn⟩]; simp [hm]
    have hnorm0 : ‖erratum2BertLayer.eval h ⟨0, hn⟩‖ = Real.tanh 1 := by
      rw [heval0, PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq htanh1_pos.le]
    have hne0 : erratum2BertLayer.eval h ⟨0, hn⟩ ≠ 0 := fun hz ↦ by
      rw [hz, norm_zero] at hnorm0; linarith
    exact ⟨by rw [hval_sum, smul_zero], hnorm0, htanh1_pos, hne0⟩
  · have htanh1_pos : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      exact div_pos (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)])
        (by positivity)
    have hnext_logit : ∀ i j : Fin (2 * m),
        erratum2BertLayer.logits (erratum2BertLayer.eval h) i j =
          if i.val < m then
            (if j.val < m then (Real.tanh 1) ^ 2 else -((Real.tanh 1) ^ 2))
          else
            (if j.val < m then -((Real.tanh 1) ^ 2) else (Real.tanh 1) ^ 2) := fun i j ↦ by
      rw [BertLayer.logits_apply, erratum2_eval_eq m hm i, erratum2_eval_eq m hm j,
        erratum2_inner_one]
      split_ifs <;> ring
    have htanh_sq_pos : 0 < (Real.tanh 1) ^ 2 := sq_pos_of_pos htanh1_pos
    intro i
    let hnne : (Finset.univ : Finset (Fin (2 * m))).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hle_all : ∀ j : Fin (2 * m),
        -((Real.tanh 1) ^ 2) ≤ erratum2BertLayer.logits (erratum2BertLayer.eval h) i j ∧
          erratum2BertLayer.logits (erratum2BertLayer.eval h) i j ≤ (Real.tanh 1) ^ 2 := fun j ↦ by
      rw [hnext_logit i j]; split_ifs <;> constructor <;> linarith
    set j₀ : Fin (2 * m) := ⟨0, hn⟩
    set j₁ : Fin (2 * m) := ⟨m, by omega⟩
    have hj₀_lt : j₀.val < m := hm
    have hj₁_ge : ¬ j₁.val < m := by simp [j₁]
    have hsup : Finset.univ.sup' hnne (erratum2BertLayer.logits (erratum2BertLayer.eval h) i) =
        (Real.tanh 1) ^ 2 := by
      refine le_antisymm (Finset.sup'_le hnne _ fun j _ ↦ (hle_all j).2) ?_
      by_cases hi : i.val < m
      · rw [← show erratum2BertLayer.logits (erratum2BertLayer.eval h) i j₀ = (Real.tanh 1) ^ 2
          by rw [hnext_logit i j₀, ite_eq_left hi, ite_eq_left hj₀_lt]]
        exact Finset.le_sup' _ (Finset.mem_univ j₀)
      · rw [← show erratum2BertLayer.logits (erratum2BertLayer.eval h) i j₁ = (Real.tanh 1) ^ 2
          by rw [hnext_logit i j₁, ite_eq_right hi, ite_eq_right hj₁_ge]]
        exact Finset.le_sup' _ (Finset.mem_univ j₁)
    have hinf : Finset.univ.inf' hnne (erratum2BertLayer.logits (erratum2BertLayer.eval h) i) =
        -((Real.tanh 1) ^ 2) := by
      refine le_antisymm ?_ (Finset.le_inf' hnne _ fun j _ ↦ (hle_all j).1)
      by_cases hi : i.val < m
      · rw [← show erratum2BertLayer.logits (erratum2BertLayer.eval h) i j₁ = -((Real.tanh 1) ^ 2)
          by rw [hnext_logit i j₁, ite_eq_left hi, ite_eq_right hj₁_ge]]
        exact Finset.inf'_le _ (Finset.mem_univ j₁)
      · rw [← show erratum2BertLayer.logits (erratum2BertLayer.eval h) i j₀ = -((Real.tanh 1) ^ 2)
          by rw [hnext_logit i j₀, ite_eq_right hi, ite_eq_left hj₀_lt]]
        exact Finset.inf'_le _ (Finset.mem_univ j₀)
    refine ⟨?_, by linarith⟩
    rw [logitSpread_def]
    change Finset.univ.sup' hnne (erratum2BertLayer.logits (erratum2BertLayer.eval h) i) -
      Finset.univ.inf' hnne (erratum2BertLayer.logits (erratum2BertLayer.eval h) i) =
      2 * (Real.tanh 1) ^ 2
    rw [hsup, hinf]
    ring

private noncomputable def zeroQueryBertLayer : BertLayer 1 1 where
  dMid := 1
  dKey := 1
  ffn := id
  continuous_ffn := continuous_id
  queryProj := 0
  keyProj := 0
  valProj := 1
  θ := 1
  θ_pos := zero_lt_one

/-- **Residual-connection escape from immediate depth collapse**: in a BERT-style layer equipped
with a residual skip connection `h̃_i = h_i + B₁.eval h i`, even exact uniform attention weights
(`logitSpread = 0`, `α_{ij} = 1 / n`) allow non-constant output embeddings and strictly positive
next-layer logit spread `δ̃ = 2 > 0`. -/
theorem exists_residual_bert_uniform_positive_spread :
    ∃ (B₁ B₂ : BertLayer 1 1) (h : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let hn : 0 < 2 := by omega
      let hRes : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ h i + B₁.eval h i
      (∀ i : Fin 2, logitSpread hn (B₁.logits h i) = 0) ∧
      (∀ i j : Fin 2, B₁.attnWeights h i j = (2 : ℝ)⁻¹) ∧
      hRes 0 ≠ hRes 1 ∧
      (∀ i : Fin 2,
        logitSpread hn (B₂.logits hRes i) = 2 ∧ 0 < logitSpread hn (B₂.logits hRes i)) := by
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  refine ⟨zeroQueryBertLayer, erratum2BertLayer, h, ?_⟩
  intro hn hRes
  have hlog0 : ∀ i : Fin 2, zeroQueryBertLayer.logits h i = fun _ ↦ 0 := fun i ↦ by
    ext j
    rw [BertLayer.logits_apply]
    change @inner ℝ (EuclideanSpace ℝ (Fin 1)) _
      (WithLp.toLp 2 (Matrix.mulVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (h i).ofLp))
      (WithLp.toLp 2 (Matrix.mulVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (h j).ofLp)) = 0
    simp
  have hspread1 : ∀ i : Fin 2, logitSpread hn (zeroQueryBertLayer.logits h i) = 0 := fun i ↦ by
    rw [hlog0 i]
    exact logitSpread_const hn 0
  have huni1 : ∀ i j : Fin 2, zeroQueryBertLayer.attnWeights h i j = (2 : ℝ)⁻¹ := fun i j ↦ by
    rw [BertLayer.attnWeights_apply, hlog0 i]
    simpa using softmaxTemp_const hn zeroQueryBertLayer.θ 0 j
  have heval1 : ∀ i : Fin 2, zeroQueryBertLayer.eval h i = 0 := fun i ↦ by
    rw [BertLayer.eval_apply, Fin.sum_univ_two, huni1 i 0, huni1 i 1]
    ext c
    fin_cases c
    change (2 : ℝ)⁻¹ * (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]) 0 +
      (2 : ℝ)⁻¹ * (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![-1]) 0 = 0
    simp
  have hRes_eq : hRes = h := by
    ext i c
    dsimp only [hRes]
    rw [heval1 i, add_zero]
  have hne : hRes 0 ≠ hRes 1 := by
    rw [hRes_eq]
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    norm_num [h] at hc
  refine ⟨hspread1, huni1, hne, fun i ↦ ?_⟩
  rw [hRes_eq]
  let hnne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hl00 : erratum2BertLayer.logits h 0 0 = 1 := by
    rw [BertLayer.logits_apply]
    simpa [h] using erratum2_inner_one 1 1
  have hl01 : erratum2BertLayer.logits h 0 1 = -1 := by
    rw [BertLayer.logits_apply]
    simpa [h] using erratum2_inner_one 1 (-1)
  have hl10 : erratum2BertLayer.logits h 1 0 = -1 := by
    rw [BertLayer.logits_apply]
    simpa [h] using erratum2_inner_one (-1) 1
  have hl11 : erratum2BertLayer.logits h 1 1 = 1 := by
    rw [BertLayer.logits_apply]
    simpa [h] using erratum2_inner_one (-1) (-1)
  have hsp : logitSpread hn (erratum2BertLayer.logits h i) = 2 := by
    rw [logitSpread_def]
    fin_cases i
    · have hsup : Finset.univ.sup' hnne (erratum2BertLayer.logits h 0) = 1 := by
        refine le_antisymm (Finset.sup'_le hnne _ fun j _ ↦ ?_) ?_
        · fin_cases j
          · change erratum2BertLayer.logits h 0 0 ≤ 1
            exact hl00.le
          · change erratum2BertLayer.logits h 0 1 ≤ 1
            linarith [hl01]
        · have h0 := Finset.le_sup' (erratum2BertLayer.logits h 0) (Finset.mem_univ 0)
          linarith [hl00]
      have hinf : Finset.univ.inf' hnne (erratum2BertLayer.logits h 0) = -1 := by
        refine le_antisymm ?_ (Finset.le_inf' hnne _ fun j _ ↦ ?_)
        · have h1 := Finset.inf'_le (erratum2BertLayer.logits h 0) (Finset.mem_univ 1)
          linarith [hl01]
        · fin_cases j
          · change -1 ≤ erratum2BertLayer.logits h 0 0
            linarith [hl00]
          · change -1 ≤ erratum2BertLayer.logits h 0 1
            exact hl01.ge
      change Finset.univ.sup' hnne (erratum2BertLayer.logits h 0) -
        Finset.univ.inf' hnne (erratum2BertLayer.logits h 0) = 2
      linarith
    · have hsup : Finset.univ.sup' hnne (erratum2BertLayer.logits h 1) = 1 := by
        refine le_antisymm (Finset.sup'_le hnne _ fun j _ ↦ ?_) ?_
        · fin_cases j
          · change erratum2BertLayer.logits h 1 0 ≤ 1
            linarith [hl10]
          · change erratum2BertLayer.logits h 1 1 ≤ 1
            exact hl11.le
        · have h1 := Finset.le_sup' (erratum2BertLayer.logits h 1) (Finset.mem_univ 1)
          linarith [hl11]
      have hinf : Finset.univ.inf' hnne (erratum2BertLayer.logits h 1) = -1 := by
        refine le_antisymm ?_ (Finset.le_inf' hnne _ fun j _ ↦ ?_)
        · have h0 := Finset.inf'_le (erratum2BertLayer.logits h 1) (Finset.mem_univ 0)
          linarith [hl10]
        · fin_cases j
          · change -1 ≤ erratum2BertLayer.logits h 1 0
            exact hl10.ge
          · change -1 ≤ erratum2BertLayer.logits h 1 1
            linarith [hl11]
      change Finset.univ.sup' hnne (erratum2BertLayer.logits h 1) -
        Finset.univ.inf' hnne (erratum2BertLayer.logits h 1) = 2
      linarith
  exact ⟨hsp, by rw [hsp]; norm_num⟩

/-- **Causal-masking escape from immediate depth collapse**: in a GPT-style causally masked layer
without residual connections, even when every first-layer logit vanishes (`logitSpread = 0`, so each
token's causal attention is uniform over its prefix `{j ≤ i}`), prefix averages can vary across
tokens and yield strictly positive next-layer logit spread `δ̃ = 1 > 0`. -/
theorem exists_causal_gpt_uniform_positive_spread :
    ∃ (B₁ B₂ : BertLayer 1 1) (h : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let hn : 0 < 2 := by omega
      let wCausal : Fin 2 → Fin 2 → ℝ := fun i j ↦
        maskedSoftmaxTemp (Finset.univ.filter fun k : Fin 2 ↦ k.val ≤ i.val)
          B₁.θ (B₁.logits h i) j
      let hCausal : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦
        ∑ j : Fin 2, wCausal i j • WithLp.toLp 2 (B₁.valProj.mulVec (B₁.ffn (h j)).ofLp)
      (∀ i : Fin 2, logitSpread hn (B₁.logits h i) = 0) ∧
      hCausal 0 ≠ hCausal 1 ∧
      logitSpread hn (B₂.logits hCausal 0) = 1 ∧
      0 < logitSpread hn (B₂.logits hCausal 0) := by
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  refine ⟨zeroQueryBertLayer, erratum2BertLayer, h, ?_⟩
  intro hn wCausal hCausal
  have hlog0 : ∀ i : Fin 2, zeroQueryBertLayer.logits h i = fun _ ↦ 0 := fun i ↦ by
    ext j
    rw [BertLayer.logits_apply]
    change @inner ℝ (EuclideanSpace ℝ (Fin 1)) _
      (WithLp.toLp 2 (Matrix.mulVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (h i).ofLp))
      (WithLp.toLp 2 (Matrix.mulVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (h j).ofLp)) = 0
    simp
  have hspread1 : ∀ i : Fin 2, logitSpread hn (zeroQueryBertLayer.logits h i) = 0 := fun i ↦ by
    rw [hlog0 i]
    exact logitSpread_const hn 0
  have hfilt0 : (Finset.univ.filter fun k : Fin 2 ↦ k.val ≤ (0 : Fin 2).val) = {0} := by
    ext k
    fin_cases k <;> decide
  have hw00 : wCausal 0 0 = 1 := by
    dsimp only [wCausal]
    rw [hfilt0, maskedSoftmaxTemp_of_mem {0} _ _ (Finset.mem_singleton_self 0), hlog0 0]
    simp [Finset.softmax_apply]
  have hw01 : wCausal 0 1 = 0 := by
    dsimp only [wCausal]
    rw [hfilt0, maskedSoftmaxTemp_of_notMem {0} _ _ (by decide)]
  have hw1 : ∀ j : Fin 2, wCausal 1 j = (2 : ℝ)⁻¹ := fun j ↦ by
    have hlast := causalLastSoftmaxTemp_eq_softmaxTemp hn zeroQueryBertLayer.θ
      (zeroQueryBertLayer.logits h 1)
    have hj := congrFun hlast j
    dsimp only [wCausal]
    change maskedSoftmaxTemp
      (Finset.univ.filter fun k : Fin 2 ↦ k.val ≤ (⟨2 - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin 2).val)
      zeroQueryBertLayer.θ (zeroQueryBertLayer.logits h 1) j = (2 : ℝ)⁻¹
    rw [hj, hlog0 1]
    simpa using softmaxTemp_const hn zeroQueryBertLayer.θ 0 j
  have hc0 : hCausal 0 = WithLp.toLp 2 ![1] := by
    ext c
    fin_cases c
    dsimp only [hCausal]
    rw [Fin.sum_univ_two, hw00, hw01]
    change 1 * (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]) 0 +
      0 * (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![-1]) 0 = 1
    simp
  have hc1 : hCausal 1 = WithLp.toLp 2 ![0] := by
    ext c
    fin_cases c
    dsimp only [hCausal]
    rw [Fin.sum_univ_two, hw1 0, hw1 1]
    change (2 : ℝ)⁻¹ * (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]) 0 +
      (2 : ℝ)⁻¹ * (Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) ![-1]) 0 = 0
    simp
  have hne : hCausal 0 ≠ hCausal 1 := by
    rw [hc0, hc1]
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    norm_num at hc
  let hnne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hl00 : erratum2BertLayer.logits hCausal 0 0 = 1 := by
    rw [BertLayer.logits_apply, hc0]
    simpa using erratum2_inner_one 1 1
  have hl01 : erratum2BertLayer.logits hCausal 0 1 = 0 := by
    rw [BertLayer.logits_apply, hc0, hc1]
    simpa using erratum2_inner_one 1 0
  have hsp : logitSpread hn (erratum2BertLayer.logits hCausal 0) = 1 := by
    rw [logitSpread_def]
    have hsup : Finset.univ.sup' hnne (erratum2BertLayer.logits hCausal 0) = 1 := by
      refine le_antisymm (Finset.sup'_le hnne _ fun j _ ↦ ?_) ?_
      · fin_cases j
        · change erratum2BertLayer.logits hCausal 0 0 ≤ 1
          exact hl00.le
        · change erratum2BertLayer.logits hCausal 0 1 ≤ 1
          linarith [hl01]
      · have h0 := Finset.le_sup' (erratum2BertLayer.logits hCausal 0) (Finset.mem_univ 0)
        linarith [hl00]
    have hinf : Finset.univ.inf' hnne (erratum2BertLayer.logits hCausal 0) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' hnne _ fun j _ ↦ ?_)
      · have h1 := Finset.inf'_le (erratum2BertLayer.logits hCausal 0) (Finset.mem_univ 1)
        linarith [hl01]
      · fin_cases j
        · change 0 ≤ erratum2BertLayer.logits hCausal 0 0
          linarith [hl00]
        · change 0 ≤ erratum2BertLayer.logits hCausal 0 1
          exact hl01.ge
    change Finset.univ.sup' hnne (erratum2BertLayer.logits hCausal 0) -
      Finset.univ.inf' hnne (erratum2BertLayer.logits hCausal 0) = 1
    linarith
  exact ⟨hspread1, hne, hsp, by rw [hsp]; norm_num⟩

end AppendixCRemark1

end Papers.arxiv_2410_01104
