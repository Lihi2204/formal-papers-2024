module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Dor Tsur, Haim Permuter,
   "TREET: TRansfer Entropy Estimation via Transformers", arXiv:2402.06919 (v1),
   https://arxiv.org/abs/2402.06919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Data.Matrix.Mul

/-!
# Transformer Function Classes and Fixed-Past Causal Attention

Formalizes the dot-product attention, causal transformer classes, and Fixed Past Causal Attention
(FPCA / Modified FPCA) architectures of `arXiv:2402.06919v1` under standard Lean axioms on
canonical `Mathlib` and `PaperLib` carriers (`dotProduct`, `Finset.softmax`, `Real.relu`).

## Main declarations
* Attention & causal transformers: `dotProductAttention`, `multiHeadAttention`, `TransformerBlock`,
  `TransformerBlock.IsWeightBounded`, `TransformerBlock.blockWeightEquiv`,
  `UnprojectedTransformerBlock`, `transformerClass`, `transformerUnionClass`, `IsCausalSeqMap`,
  `causalSoftmaxWeight`, `TransformerBlock.causalEval`, `isCausalSeqMap_causalEval`,
  `exists_finite_eps_net_causalEval_of_isCompact`, `causalTransformerClass`,
  `causalTransformerUnionClass`, `seqFinalReadout`, `causalScalarTransformerClass`,
  `causalScalarTransformerUnionClass`, `boundedCausalScalarTransformerClass`,
  `exists_finite_eps_net_boundedCausalScalarTransformerClass`.
* FPCA & Reference Sampling: `fpcaWeight`, `fpcaOutput`, `fpcaOutput_eq_of_prefix_eq`,
  `fpcaSeqMap`, `isCausalSeqMap_fpcaOutput`, `modifiedFpcaDenom`, `modifiedFpcaWeight`,
  `modifiedFpcaOutput`.

## Source correspondence
* `arXiv:2402.06919v1`: Section II-D (`\label{def:attention_dotproduct}`,
  `Figures/TREET_transformer.tex`), Section III-C.

## Formalization Notes
* Formalization note (`\label{def:transformer_func_class}` vs `Figures/TREET_transformer.tex`):
  `\label{def:transformer_func_class}` sets $Y = \mathsf{FF}(X_{\mathrm{PE}})$ ($d_e = d_o$), while
  `Figures/TREET_transformer.tex` includes a `Dense` readout; both `TransformerBlock` and
  `UnprojectedTransformerBlock` ($d_e = d_o$) are provided.
-/

@[expose] public section

namespace Papers.arxiv_2402_06919
open Real Set
open scoped BigOperators Topology

/-! ### Section II-D: Attention, Transformer Function Class, and Causal Transformers -/

section Attention
variable {n d d_v : ℕ} (Q K : Fin n → Fin d → ℝ)
/-- Single-head dot-product attention $\sum_j \mathsf{softmax}(Q_i K^\top)_j V_{j, r}$. -/
noncomputable def dotProductAttention (V : Fin n → Fin d_v → ℝ) (i : Fin n) (r : Fin d_v) : ℝ :=
  ∑ j, (Finset.univ : Finset (Fin n)).softmax (fun m ↦ dotProduct (Q i) (K m)) j * V j r
theorem dotProductAttention_def (V : Fin n → Fin d_v → ℝ) (i : Fin n) (r : Fin d_v) :
    dotProductAttention Q K V i r =
      ∑ j, (Finset.univ : Finset (Fin n)).softmax (fun m ↦ dotProduct (Q i) (K m)) j * V j r := rfl
@[simp, grind =] theorem dotProductAttention_zero_values (i : Fin n) (r : Fin d_v) :
    dotProductAttention Q K (0 : Fin n → Fin d_v → ℝ) i r = 0 := by simp [dotProductAttention]
end Attention

/-- Multi-head dot-product attention projecting $h$ heads into embedding dimension $d_e$. -/
noncomputable def multiHeadAttention {h n d_m d_e : ℕ} (Q K V : Fin h → Fin n → Fin d_m → ℝ)
    (wO : Fin h → Fin d_e → Fin d_m → ℝ) (t : Fin n) (e : Fin d_e) : ℝ :=
  ∑ i, ∑ m, wO i e m * dotProductAttention (Q i) (K i) (V i) t m
theorem multiHeadAttention_def {h n d_m d_e : ℕ} (Q K V : Fin h → Fin n → Fin d_m → ℝ)
    (wO : Fin h → Fin d_e → Fin d_m → ℝ) (t : Fin n) (e : Fin d_e) : multiHeadAttention Q K V wO t e
      = ∑ i, ∑ m, wO i e m * dotProductAttention (Q i) (K i) (V i) t m := rfl

section CausalSoftmax
variable {l : ℕ} (scores : Fin l → Fin l → ℝ)
/-- Causally masked softmax weight equal to `(Finset.univ.filter (· ≤ t)).softmax` on $j \le t$. -/
noncomputable def causalSoftmaxWeight (t j : Fin l) : ℝ :=
  if j ≤ t then (Finset.univ.filter (· ≤ t)).softmax (fun m ↦ scores m t) j else 0
theorem causalSoftmaxWeight_def (t j : Fin l) : causalSoftmaxWeight scores t j =
    if j ≤ t then (Finset.univ.filter (· ≤ t)).softmax (fun m ↦ scores m t) j else 0 := rfl
/-- On $j \le t$, `causalSoftmaxWeight` agrees with `Finset.softmax` over `{m | m ≤ t}`. -/
theorem causalSoftmaxWeight_of_le {t j : Fin l} (h : j ≤ t) :
    causalSoftmaxWeight scores t j = (Finset.univ.filter (· ≤ t)).softmax (fun m ↦ scores m t) j :=
  ite_eq_left_iff.mpr fun h' ↦ absurd h h'
@[simp, grind =] theorem causalSoftmaxWeight_of_gt {t j : Fin l} (h : t < j) :
    causalSoftmaxWeight scores t j = 0 := ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)
/-- Every causally masked softmax weight is nonnegative. -/
theorem causalSoftmaxWeight_nonneg (t j : Fin l) : 0 ≤ causalSoftmaxWeight scores t j := by
  rw [causalSoftmaxWeight_def]; split_ifs <;> [exact Finset.softmax_nonneg _ _ _; exact le_rfl]
/-- Every causally masked softmax weight is at most `1`. -/
theorem causalSoftmaxWeight_le_one (t j : Fin l) : causalSoftmaxWeight scores t j ≤ 1 := by
  rw [causalSoftmaxWeight_def]; split_ifs with h
  · exact Finset.softmax_le_one _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  · exact zero_le_one
@[simp, grind =] theorem sum_filter_causalSoftmaxWeight_eq_one (t : Fin l) :
    ∑ j ∈ Finset.univ.filter (· ≤ t), causalSoftmaxWeight scores t j = 1 := by
  have ht : (Finset.univ.filter (· ≤ t)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_rfl⟩⟩
  rw [Finset.sum_congr rfl fun j hj ↦ causalSoftmaxWeight_of_le scores (Finset.mem_filter.mp hj).2]
  exact Finset.sum_softmax ht _
@[simp, grind =] theorem sum_causalSoftmaxWeight_eq_one (t : Fin l) :
    ∑ j : Fin l, causalSoftmaxWeight scores t j = 1 := by
  rw [← sum_filter_causalSoftmaxWeight_eq_one scores t]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ causalSoftmaxWeight_of_gt scores
    (lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩))
end CausalSoftmax

private lemma csum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma csumU {α ι : Type*} [TopologicalSpace α] [Fintype ι] {f : ι → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun a ↦ ∑ i, f i a := csum Finset.univ fun i _ ↦ hf i
private lemma continuous_softmax_comp {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {F : α → ι → ℝ} (hF : ∀ m ∈ s, Continuous fun a ↦ F a m) {j : ι}
    (hj : Continuous fun a ↦ F a j) : Continuous fun a ↦ s.softmax (F a) j := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.softmax_empty, Pi.zero_apply]; exact continuous_const
  · simp only [Finset.softmax_apply]
    exact (Real.continuous_exp.comp hj).div (csum s fun m hm ↦ Real.continuous_exp.comp (hF m hm))
      fun a ↦ (s.sum_exp_pos hs (F a)).ne'

/-- Single-block transformer mapping $\mathbb{R}^{d_i \times l}$ to $\mathbb{R}^{d_o \times l}$. -/
@[ext] structure TransformerBlock (d_i d_o l d_e h d_m d_r : ℕ) where
  /-- Input embedding weight matrix $W_1 \in \mathbb{R}^{d_e \times d_i}$. -/
  w1 : Fin d_e → Fin d_i → ℝ
  /-- Additive positional encoding matrix $E \in \mathbb{R}^{d_e \times l}$. -/
  posEnc : Fin d_e → Fin l → ℝ
  /-- Multi-head output projection weights $W_O^i \in \mathbb{R}^{d_e \times d_m}$. -/
  wO : Fin h → Fin d_e → Fin d_m → ℝ
  /-- Per-head query projection weights $W_Q^i \in \mathbb{R}^{d_m \times d_e}$. -/
  wQ : Fin h → Fin d_m → Fin d_e → ℝ
  /-- Per-head key projection weights $W_K^i \in \mathbb{R}^{d_m \times d_e}$. -/
  wK : Fin h → Fin d_m → Fin d_e → ℝ
  /-- Per-head value projection weights $W_V^i \in \mathbb{R}^{d_m \times d_e}$. -/
  wV : Fin h → Fin d_m → Fin d_e → ℝ
  /-- First feed-forward weight matrix $W_2 \in \mathbb{R}^{d_r \times d_e}$. -/
  w2 : Fin d_r → Fin d_e → ℝ
  /-- Second feed-forward weight matrix $W_3 \in \mathbb{R}^{d_e \times d_r}$. -/
  w3 : Fin d_e → Fin d_r → ℝ
  /-- First feed-forward bias vector $b_1 \in \mathbb{R}^{d_r}$. -/
  b1 : Fin d_r → ℝ
  /-- Second feed-forward bias vector $b_2 \in \mathbb{R}^{d_e}$. -/
  b2 : Fin d_e → ℝ
  /-- Readout projection matrix $W_{\mathrm{out}} \in \mathbb{R}^{d_o \times d_e}$. -/
  wOut : Fin d_o → Fin d_e → ℝ
  /-- Readout bias vector $b_{\mathrm{out}} \in \mathbb{R}^{d_o}$. -/
  bOut : Fin d_o → ℝ

namespace TransformerBlock
variable {d_i d_o l d_e h d_m d_r : ℕ}
section LayerOps
variable (p : TransformerBlock d_i d_o l d_e h d_m d_r)
section PosEnc
variable (X : Fin d_i → Fin l → ℝ) (e : Fin d_e) (t : Fin l)
/-- Positional-encoded input $X_{\mathrm{PE}} = W_1 X + E \in \mathbb{R}^{d_e \times l}$. -/
def posEncoded : ℝ := (∑ k, p.w1 e k * X k t) + p.posEnc e t
theorem posEncoded_def : p.posEncoded X e t = (∑ k, p.w1 e k * X k t) + p.posEnc e t := rfl
end PosEnc
section HeadOps
variable (Xpe : Fin d_e → Fin l → ℝ) (i : Fin h)
/-- Query vector $(W_Q^i X_{\mathrm{PE}})_{\cdot, t} \in \mathbb{R}^{d_m}$ for head $i$ at $t$. -/
def headQuery (t : Fin l) (m : Fin d_m) : ℝ := ∑ e, p.wQ i m e * Xpe e t
theorem headQuery_def (t : Fin l) (m : Fin d_m) : p.headQuery Xpe i t m = ∑ e, p.wQ i m e * Xpe e t
  := rfl
/-- Key vector $(W_K^i X_{\mathrm{PE}})_{\cdot, t} \in \mathbb{R}^{d_m}$ for head $i$ at $t$. -/
def headKey (t : Fin l) (m : Fin d_m) : ℝ := ∑ e, p.wK i m e * Xpe e t
theorem headKey_def (t : Fin l) (m : Fin d_m) : p.headKey Xpe i t m = ∑ e, p.wK i m e * Xpe e t :=
  rfl
/-- Value vector $(W_V^i X_{\mathrm{PE}})_{\cdot, t} \in \mathbb{R}^{d_m}$ for head $i$ at $t$. -/
def headValue (t : Fin l) (m : Fin d_m) : ℝ := ∑ e, p.wV i m e * Xpe e t
theorem headValue_def (t : Fin l) (m : Fin d_m) : p.headValue Xpe i t m = ∑ e, p.wV i m e * Xpe e t
  := rfl
/-- Dot-product attention score $\langle k_j^{(i)}, q_t^{(i)} \rangle$ for head $i$. -/
def headScore (j t : Fin l) : ℝ := dotProduct (p.headKey Xpe i j) (p.headQuery Xpe i t)
theorem headScore_def (j t : Fin l) :
    p.headScore Xpe i j t = dotProduct (p.headKey Xpe i j) (p.headQuery Xpe i t) := rfl
end HeadOps
section AttnFF
variable (Xpe : Fin d_e → Fin l → ℝ) (e : Fin d_e) (t : Fin l)
/-- Residual multi-head self-attention layer using `Finset.softmax` over `Finset.univ`. -/
noncomputable def attnLayer : ℝ := Xpe e t + ∑ i, ∑ j,
  (∑ m, p.wO i e m * p.headValue Xpe i j m) *
    (Finset.univ : Finset (Fin l)).softmax (fun j' ↦ p.headScore Xpe i j' t) j
theorem attnLayer_def : p.attnLayer Xpe e t = Xpe e t + ∑ i, ∑ j,
    (∑ m, p.wO i e m * p.headValue Xpe i j m) *
      (Finset.univ : Finset (Fin l)).softmax (fun j' ↦ p.headScore Xpe i j' t) j := rfl
/-- Causally masked residual multi-head attention layer. -/
noncomputable def causalAttnLayer : ℝ := Xpe e t + ∑ i, ∑ j,
  (∑ m, p.wO i e m * p.headValue Xpe i j m) * causalSoftmaxWeight (p.headScore Xpe i) t j
theorem causalAttnLayer_def : p.causalAttnLayer Xpe e t = Xpe e t + ∑ i, ∑ j,
    (∑ m, p.wO i e m * p.headValue Xpe i j m) * causalSoftmaxWeight (p.headScore Xpe i) t j := rfl
end AttnFF
/-- Time-wise residual ReLU feed-forward layer $\mathsf{FF}(A)$ built on `Real.relu`. -/
def ffLayer (A : Fin d_e → Fin l → ℝ) (e : Fin d_e) (t : Fin l) : ℝ :=
  A e t + (∑ r, p.w3 e r * Real.relu ((∑ e', p.w2 r e' * A e' t) + p.b1 r)) + p.b2 e
theorem ffLayer_def (A : Fin d_e → Fin l → ℝ) (e : Fin d_e) (t : Fin l) : p.ffLayer A e t =
    A e t + (∑ r, p.w3 e r * Real.relu ((∑ e', p.w2 r e' * A e' t) + p.b1 r)) + p.b2 e := rfl
/-- Time-wise affine output projection $W_{\mathrm{out}} H + b_{\mathrm{out}} \mathbf{1}_l^\top$. -/
def outProj (H : Fin d_e → Fin l → ℝ) (o : Fin d_o) (t : Fin l) : ℝ :=
  (∑ e, p.wOut o e * H e t) + p.bOut o
theorem outProj_def (H : Fin d_e → Fin l → ℝ) (o : Fin d_o) (t : Fin l) :
    p.outProj H o t = (∑ e, p.wOut o e * H e t) + p.bOut o := rfl
section EvalOps
variable (X : Fin d_i → Fin l → ℝ)
/-- End-to-end sequence-to-sequence evaluation of a transformer block. -/
noncomputable def eval : Fin d_o → Fin l → ℝ := p.outProj (p.ffLayer (p.attnLayer (p.posEncoded X)))
theorem eval_def : p.eval X = p.outProj (p.ffLayer (p.attnLayer (p.posEncoded X))) := rfl
/-- End-to-end sequence-to-sequence evaluation of a causally masked transformer block. -/
noncomputable def causalEval : Fin d_o → Fin l → ℝ :=
  p.outProj (p.ffLayer (p.causalAttnLayer (p.posEncoded X)))
theorem causalEval_def :
    p.causalEval X = p.outProj (p.ffLayer (p.causalAttnLayer (p.posEncoded X))) := rfl
end EvalOps
/-- Entrywise $\ell_\infty$ weight bound $|w| \le B$ across all twelve weight and bias arrays. -/
def IsWeightBounded (B : ℝ) : Prop :=
  (∀ e k, |p.w1 e k| ≤ B) ∧ (∀ e t, |p.posEnc e t| ≤ B) ∧ (∀ i e m, |p.wO i e m| ≤ B) ∧
  (∀ i m e, |p.wQ i m e| ≤ B) ∧ (∀ i m e, |p.wK i m e| ≤ B) ∧ (∀ i m e, |p.wV i m e| ≤ B) ∧
  (∀ r e, |p.w2 r e| ≤ B) ∧ (∀ e r, |p.w3 e r| ≤ B) ∧ (∀ r, |p.b1 r| ≤ B) ∧
  (∀ e, |p.b2 e| ≤ B) ∧ (∀ o e, |p.wOut o e| ≤ B) ∧ (∀ o, |p.bOut o| ≤ B)
end LayerOps

@[simp, grind =] theorem isWeightBounded_iff {p : TransformerBlock d_i d_o l d_e h d_m d_r}
    {B : ℝ} : p.IsWeightBounded B ↔
      (∀ e k, |p.w1 e k| ≤ B) ∧ (∀ e t, |p.posEnc e t| ≤ B) ∧ (∀ i e m, |p.wO i e m| ≤ B) ∧
      (∀ i m e, |p.wQ i m e| ≤ B) ∧ (∀ i m e, |p.wK i m e| ≤ B) ∧ (∀ i m e, |p.wV i m e| ≤ B) ∧
      (∀ r e, |p.w2 r e| ≤ B) ∧ (∀ e r, |p.w3 e r| ≤ B) ∧ (∀ r, |p.b1 r| ≤ B) ∧
      (∀ e, |p.b2 e| ≤ B) ∧ (∀ o e, |p.wOut o e| ≤ B) ∧ (∀ o, |p.bOut o| ≤ B) := Iff.rfl
/-- Monotonicity of `IsWeightBounded` in the bound `B`. -/
theorem IsWeightBounded.mono {p : TransformerBlock d_i d_o l d_e h d_m d_r} {B₁ B₂ : ℝ}
    (hp : p.IsWeightBounded B₁) (h : B₁ ≤ B₂) : p.IsWeightBounded B₂ := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨fun e k ↦ (h1 e k).trans h, fun e t ↦ (h2 e t).trans h, fun i e m ↦ (h3 i e m).trans h,
    fun i m e ↦ (h4 i m e).trans h, fun i m e ↦ (h5 i m e).trans h, fun i m e ↦ (h6 i m e).trans h,
    fun r e ↦ (h7 r e).trans h, fun e r ↦ (h8 e r).trans h, fun r ↦ (h9 r).trans h,
    fun e ↦ (h10 e).trans h, fun o e ↦ (h11 o e).trans h, fun o ↦ (h12 o).trans h⟩

private lemma n1 {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : |f i| ≤ ‖f‖ :=
  Real.norm_eq_abs (f i) ▸ norm_le_pi_norm f i
private lemma n2 {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) (a : α) (b : β) :
    |f a b| ≤ ‖f‖ := (n1 (f a) b).trans (norm_le_pi_norm f a)
private lemma n3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) (a : α)
    (b : β) (c : γ) : |f a b c| ≤ ‖f‖ := (n2 (f a) b c).trans (norm_le_pi_norm f a)
/-- Every `TransformerBlock` admits a finite nonnegative entrywise weight bound `B ≥ 0`. -/
theorem exists_isWeightBounded (p : TransformerBlock d_i d_o l d_e h d_m d_r) :
    ∃ B : ℝ, 0 ≤ B ∧ p.IsWeightBounded B := by
  have := norm_nonneg p.w1; have := norm_nonneg p.posEnc; have := norm_nonneg p.wO
  have := norm_nonneg p.wQ; have := norm_nonneg p.wK; have := norm_nonneg p.wV
  have := norm_nonneg p.w2; have := norm_nonneg p.w3; have := norm_nonneg p.b1
  have := norm_nonneg p.b2; have := norm_nonneg p.wOut; have := norm_nonneg p.bOut
  exact ⟨‖p.w1‖ + ‖p.posEnc‖ + ‖p.wO‖ + ‖p.wQ‖ + ‖p.wK‖ + ‖p.wV‖ + ‖p.w2‖ + ‖p.w3‖ + ‖p.b1‖ +
    ‖p.b2‖ + ‖p.wOut‖ + ‖p.bOut‖, by linarith,
    fun e k ↦ by linarith [n2 p.w1 e k], fun e t ↦ by linarith [n2 p.posEnc e t],
    fun i e m ↦ by linarith [n3 p.wO i e m], fun i m e ↦ by linarith [n3 p.wQ i m e],
    fun i m e ↦ by linarith [n3 p.wK i m e], fun i m e ↦ by linarith [n3 p.wV i m e],
    fun r e ↦ by linarith [n2 p.w2 r e], fun e r ↦ by linarith [n2 p.w3 e r],
    fun r ↦ by linarith [n1 p.b1 r], fun e ↦ by linarith [n1 p.b2 e],
    fun o e ↦ by linarith [n2 p.wOut o e], fun o ↦ by linarith [n1 p.bOut o]⟩

/-- Twelve-factor product space of weight and bias arrays underlying `TransformerBlock`. -/
abbrev BlockWeightSpace (d_i d_o l d_e h d_m d_r : ℕ) : Type :=
  (Fin d_e → Fin d_i → ℝ) × (Fin d_e → Fin l → ℝ) × (Fin h → Fin d_e → Fin d_m → ℝ) ×
  (Fin h → Fin d_m → Fin d_e → ℝ) × (Fin h → Fin d_m → Fin d_e → ℝ) ×
  (Fin h → Fin d_m → Fin d_e → ℝ) × (Fin d_r → Fin d_e → ℝ) × (Fin d_e → Fin d_r → ℝ) ×
  (Fin d_r → ℝ) × (Fin d_e → ℝ) × (Fin d_o → Fin d_e → ℝ) × (Fin d_o → ℝ)
/-- Canonical bijection between `TransformerBlock` and `BlockWeightSpace`. -/
def blockWeightEquiv (d_i d_o l d_e h d_m d_r : ℕ) :
    TransformerBlock d_i d_o l d_e h d_m d_r ≃ BlockWeightSpace d_i d_o l d_e h d_m d_r where
  toFun p := (p.w1, p.posEnc, p.wO, p.wQ, p.wK, p.wV, p.w2, p.w3, p.b1, p.b2, p.wOut, p.bOut)
  invFun θ := ⟨θ.1, θ.2.1, θ.2.2.1, θ.2.2.2.1, θ.2.2.2.2.1, θ.2.2.2.2.2.1, θ.2.2.2.2.2.2.1,
    θ.2.2.2.2.2.2.2.1, θ.2.2.2.2.2.2.2.2.1, θ.2.2.2.2.2.2.2.2.2.1, θ.2.2.2.2.2.2.2.2.2.2.1,
    θ.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

private abbrev EvalDom (d_i d_o l d_e h d_m d_r : ℕ) : Type :=
  BlockWeightSpace d_i d_o l d_e h d_m d_r × (Fin d_i → Fin l → ℝ)
private lemma ap1 {α ι β : Type*} [TopologicalSpace α] [TopologicalSpace β] {f : α → ι → β}
    (hf : Continuous f) (i : ι) : Continuous fun a ↦ f a i := (continuous_apply i).comp hf
private lemma ap2 {α ι₁ ι₂ β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → ι₁ → ι₂ → β} (hf : Continuous f) (i : ι₁) (j : ι₂) : Continuous fun a ↦ f a i j :=
  ap1 (ap1 hf i) j
private lemma ap3 {α ι₁ ι₂ ι₃ β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → ι₁ → ι₂ → ι₃ → β} (hf : Continuous f) (i : ι₁) (j : ι₂) (k : ι₃) :
    Continuous fun a ↦ f a i j k := ap1 (ap2 hf i j) k
private lemma continuous_block_of_weights {W : (Fin l → Fin l → ℝ) → Fin l → Fin l → ℝ}
    (hW : ∀ {S : EvalDom d_i d_o l d_e h d_m d_r → Fin l → Fin l → ℝ},
      (∀ m t, Continuous fun z ↦ S z m t) → ∀ t j, Continuous fun z ↦ W (S z) t j) :
    Continuous fun z : EvalDom d_i d_o l d_e h d_m d_r ↦
      let p := (blockWeightEquiv d_i d_o l d_e h d_m d_r).symm z.1; let xpe := p.posEncoded z.2
      p.outProj (p.ffLayer fun e t ↦ xpe e t + ∑ i, ∑ j,
        (∑ m, p.wO i e m * p.headValue xpe i j m) * W (p.headScore xpe i) t j) := by
  let eqv := (blockWeightEquiv d_i d_o l d_e h d_m d_r).symm
  have t0 : Continuous fun z : EvalDom d_i d_o l d_e h d_m d_r ↦ z.1 := continuous_fst
  have cw1 := t0.fst; have cpe := t0.snd.fst; have t2 := t0.snd.snd; have cwO := t2.fst
  have t3 := t2.snd; have cwQ := t3.fst; have cwK := t3.snd.fst; have t5 := t3.snd.snd
  have cwV := t5.fst; have t6 := t5.snd; have cw2 := t6.fst; have t7 := t6.snd; have cw3 := t7.fst
  have t8 := t7.snd; have cb1 := t8.fst; have t9 := t8.snd; have cb2 := t9.fst
  have t10 := t9.snd; have cwOut := t10.fst; have cbOut := t10.snd
  have hpe : Continuous fun z : EvalDom d_i d_o l d_e h d_m d_r ↦ (eqv z.1).posEncoded z.2 :=
    continuous_pi fun e ↦ continuous_pi fun s ↦
      (csumU fun k ↦ (ap2 cw1 e k).mul (ap2 continuous_snd k s)).add (ap2 cpe e s)
  have hsc : ∀ i m t, Continuous fun z : EvalDom d_i d_o l d_e h d_m d_r ↦
      (eqv z.1).headScore ((eqv z.1).posEncoded z.2) i m t := fun i m t ↦
    csumU fun q ↦ (csumU fun e ↦ (ap3 cwK i q e).mul (ap2 hpe e m)).mul
      (csumU fun e ↦ (ap3 cwQ i q e).mul (ap2 hpe e t))
  let L (z : EvalDom d_i d_o l d_e h d_m d_r) (e : Fin d_e) (t : Fin l) : ℝ :=
    let p := eqv z.1; let xpe := p.posEncoded z.2
    xpe e t + ∑ i, ∑ j, (∑ m, p.wO i e m * p.headValue xpe i j m) * W (p.headScore xpe i) t j
  have hL : Continuous L := continuous_pi fun e ↦ continuous_pi fun t ↦ (ap2 hpe e t).add
    (csumU fun i ↦ csumU fun j ↦ (csumU fun m ↦ (ap3 cwO i e m).mul
      (csumU fun e' ↦ (ap3 cwV i m e').mul (ap2 hpe e' j))).mul (hW (hsc i) t j))
  have hff : Continuous fun z : EvalDom d_i d_o l d_e h d_m d_r ↦ (eqv z.1).ffLayer (L z) :=
    continuous_pi fun e ↦ continuous_pi fun t ↦ (((ap2 hL e t).add (csumU fun r ↦
      (ap2 cw3 e r).mul (Real.continuous_relu.comp ((csumU fun e' ↦
        (ap2 cw2 r e').mul (ap2 hL e' t)).add (ap1 cb1 r))))).add (ap1 cb2 e))
  exact continuous_pi fun o ↦ continuous_pi fun t ↦
    (csumU fun e ↦ (ap2 cwOut o e).mul (ap2 hff e t)).add (ap1 cbOut o)

/-- Joint continuity of `(θ, X) ↦ ((blockWeightEquiv ...).symm θ).eval X`. -/
theorem continuous_blockWeightEquiv_eval :
    Continuous fun z : BlockWeightSpace d_i d_o l d_e h d_m d_r × (Fin d_i → Fin l → ℝ) ↦
      ((blockWeightEquiv d_i d_o l d_e h d_m d_r).symm z.1).eval z.2 :=
  continuous_block_of_weights (W := fun s t j ↦ (Finset.univ : Finset (Fin l)).softmax (s · t) j)
    fun hS t j ↦ continuous_softmax_comp Finset.univ (fun m _ ↦ hS m t) (hS j t)
/-- Joint continuity of `(θ, X) ↦ ((blockWeightEquiv ...).symm θ).causalEval X`. -/
theorem continuous_blockWeightEquiv_causalEval :
    Continuous fun z : BlockWeightSpace d_i d_o l d_e h d_m d_r × (Fin d_i → Fin l → ℝ) ↦
      ((blockWeightEquiv d_i d_o l d_e h d_m d_r).symm z.1).causalEval z.2 :=
  continuous_block_of_weights (W := causalSoftmaxWeight) fun hS t j ↦ by
    by_cases hjt : j ≤ t
    · simp only [causalSoftmaxWeight_of_le _ hjt]
      exact continuous_softmax_comp (Finset.univ.filter (· ≤ t)) (fun m _ ↦ hS m t) (hS j t)
    · simp only [causalSoftmaxWeight_of_gt _ (lt_of_not_ge hjt)]; exact continuous_const
/-- Every transformer block `p.eval` is continuous on `Fin d_i → Fin l → ℝ`. -/
@[fun_prop] theorem continuous_eval (p : TransformerBlock d_i d_o l d_e h d_m d_r) :
    Continuous p.eval := continuous_blockWeightEquiv_eval.comp
  (continuous_const (y := blockWeightEquiv d_i d_o l d_e h d_m d_r p) |>.prodMk continuous_id)
/-- Every causal transformer block `p.causalEval` is continuous on `Fin d_i → Fin l → ℝ`. -/
@[fun_prop] theorem continuous_causalEval (p : TransformerBlock d_i d_o l d_e h d_m d_r) :
    Continuous p.causalEval := continuous_blockWeightEquiv_causalEval.comp
  (continuous_const (y := blockWeightEquiv d_i d_o l d_e h d_m d_r p) |>.prodMk continuous_id)

private lemma cp1 {ι : Type*} (B : ℝ) : IsCompact {f : ι → ℝ | ∀ i, |f i| ≤ B} := by
  have h : {f : ι → ℝ | ∀ i, |f i| ≤ B} = Set.pi Set.univ fun _ ↦ Set.Icc (-B) B := by
    ext; simp only [mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
  exact h ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
private lemma cp2 {ι₁ ι₂ : Type*} (B : ℝ) : IsCompact {f : ι₁ → ι₂ → ℝ | ∀ i j, |f i j| ≤ B} := by
  have h : {f : ι₁ → ι₂ → ℝ | ∀ i j, |f i j| ≤ B} =
      Set.pi Set.univ fun _ ↦ {g : ι₂ → ℝ | ∀ j, |g j| ≤ B} := by ext; simp
  exact h ▸ isCompact_univ_pi fun _ ↦ cp1 B
private lemma cp3 {ι₁ ι₂ ι₃ : Type*} (B : ℝ) :
    IsCompact {f : ι₁ → ι₂ → ι₃ → ℝ | ∀ i j k, |f i j k| ≤ B} := by
  have h : {f : ι₁ → ι₂ → ι₃ → ℝ | ∀ i j k, |f i j k| ≤ B} =
      Set.pi Set.univ fun _ ↦ {g : ι₂ → ι₃ → ℝ | ∀ j k, |g j k| ≤ B} := by ext; simp
  exact h ▸ isCompact_univ_pi fun _ ↦ cp2 B
/-- The `B`-bounded weight box in `BlockWeightSpace` is compact for every `B : ℝ`. -/
theorem isCompact_blockWeightSpace_isWeightBounded (B : ℝ) :
    IsCompact {θ : BlockWeightSpace d_i d_o l d_e h d_m d_r |
      ((blockWeightEquiv d_i d_o l d_e h d_m d_r).symm θ).IsWeightBounded B} :=
  (cp2 B).prod <| (cp2 B).prod <| (cp3 B).prod <| (cp3 B).prod <| (cp3 B).prod <| (cp3 B).prod <|
    (cp2 B).prod <| (cp2 B).prod <| (cp1 B).prod <| (cp1 B).prod <| (cp2 B).prod (cp1 B)
end TransformerBlock

/-- Unprojected single-block transformer ($d_e = d_o$) without readout projection layer. -/
@[ext] structure UnprojectedTransformerBlock (d_i d_o l h d_m d_r : ℕ) where
  /-- Input embedding weight matrix $W_1 \in \mathbb{R}^{d_o \times d_i}$. -/
  w1 : Fin d_o → Fin d_i → ℝ
  /-- Additive positional encoding matrix $E \in \mathbb{R}^{d_o \times l}$. -/
  posEnc : Fin d_o → Fin l → ℝ
  /-- Multi-head output projection weights $W_O^i \in \mathbb{R}^{d_o \times d_m}$. -/
  wO : Fin h → Fin d_o → Fin d_m → ℝ
  /-- Per-head query projection weights $W_Q^i \in \mathbb{R}^{d_m \times d_o}$. -/
  wQ : Fin h → Fin d_m → Fin d_o → ℝ
  /-- Per-head key projection weights $W_K^i \in \mathbb{R}^{d_m \times d_o}$. -/
  wK : Fin h → Fin d_m → Fin d_o → ℝ
  /-- Per-head value projection weights $W_V^i \in \mathbb{R}^{d_m \times d_o}$. -/
  wV : Fin h → Fin d_m → Fin d_o → ℝ
  /-- First feed-forward weight matrix $W_2 \in \mathbb{R}^{d_r \times d_o}$. -/
  w2 : Fin d_r → Fin d_o → ℝ
  /-- Second feed-forward weight matrix $W_3 \in \mathbb{R}^{d_o \times d_r}$. -/
  w3 : Fin d_o → Fin d_r → ℝ
  /-- First feed-forward bias vector $b_1 \in \mathbb{R}^{d_r}$. -/
  b1 : Fin d_r → ℝ
  /-- Second feed-forward bias vector $b_2 \in \mathbb{R}^{d_o}$. -/
  b2 : Fin d_o → ℝ

namespace UnprojectedTransformerBlock
variable {d_i d_o l h d_m d_r : ℕ} (p : UnprojectedTransformerBlock d_i d_o l h d_m d_r)
/-- Embed `UnprojectedTransformerBlock` into `TransformerBlock` with $W_{\mathrm{out}} = I$. -/
def toTransformerBlock : TransformerBlock d_i d_o l d_o h d_m d_r :=
  ⟨p.w1, p.posEnc, p.wO, p.wQ, p.wK, p.wV, p.w2, p.w3, p.b1, p.b2,
    fun o e ↦ if o = e then 1 else 0, 0⟩
/-- Direct evaluation of an unprojected transformer block. -/
noncomputable def eval (X : Fin d_i → Fin l → ℝ) : Fin d_o → Fin l → ℝ :=
  let q := p.toTransformerBlock; q.ffLayer (q.attnLayer (q.posEncoded X))
theorem eval_def (X : Fin d_i → Fin l → ℝ) : p.eval X = p.toTransformerBlock.ffLayer
    (p.toTransformerBlock.attnLayer (p.toTransformerBlock.posEncoded X)) := rfl
@[simp, grind =] theorem toTransformerBlock_eval (X : Fin d_i → Fin l → ℝ) :
    p.toTransformerBlock.eval X = p.eval X := by
  ext o t; simp [TransformerBlock.eval, TransformerBlock.outProj, toTransformerBlock, eval]
end UnprojectedTransformerBlock

section TransformerClasses
variable {d_i d_o l v : ℕ} {g : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
/-- The $v$-neuron transformer function class $\mathcal{G}_{\mathsf{TF}}^{(d_i, d_o, l, v)}$. -/
def transformerClass (d_i d_o l v : ℕ) : Set ((Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)) :=
  {g | ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
    (p : TransformerBlock d_i d_o l d_e h d_m d_r), g = p.eval}
theorem transformerClass_def (d_i d_o l v : ℕ) : transformerClass d_i d_o l v =
    {g | ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
      (p : TransformerBlock d_i d_o l d_e h d_m d_r), g = p.eval} := rfl
@[simp, grind =] theorem mem_transformerClass_iff : g ∈ transformerClass d_i d_o l v ↔
    ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
      (p : TransformerBlock d_i d_o l d_e h d_m d_r), g = p.eval := Iff.rfl
/-- Monotonicity of `transformerClass` in the architectural budget `v`. -/
theorem transformerClass_mono {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂) :
    transformerClass d_i d_o l v₁ ⊆ transformerClass d_i d_o l v₂ := by
  rintro f ⟨d_e, h, d_m, d_r, hbud, p, rfl⟩; exact ⟨d_e, h, d_m, d_r, hbud.trans hv, p, rfl⟩
/-- Union $\mathcal{G}_{\mathsf{TF}}^{(d_i, d_o, l)}$ over all neuron budgets $v \in \mathbb{N}$. -/
def transformerUnionClass (d_i d_o l : ℕ) : Set ((Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)) :=
  ⋃ v : ℕ, transformerClass d_i d_o l v
theorem transformerUnionClass_def (d_i d_o l : ℕ) :
    transformerUnionClass d_i d_o l = ⋃ v : ℕ, transformerClass d_i d_o l v := rfl
@[simp, grind =] theorem mem_transformerUnionClass_iff :
    g ∈ transformerUnionClass d_i d_o l ↔ ∃ v : ℕ, g ∈ transformerClass d_i d_o l v := mem_iUnion
end TransformerClasses

/-- A sequence map is causal if output at $t_0$ depends only on inputs at $t \le t_0$. -/
def IsCausalSeqMap {d_u d_z L : ℕ} (F : (Fin d_u → Fin L → ℝ) → (Fin d_z → Fin L → ℝ)) : Prop :=
  ∀ (U U' : Fin d_u → Fin L → ℝ) (t₀ : Fin L),
    (∀ i (t : Fin L), t ≤ t₀ → U i t = U' i t) → ∀ j, F U j t₀ = F U' j t₀
theorem isCausalSeqMap_def {d_u d_z L : ℕ} (F : (Fin d_u → Fin L → ℝ) → (Fin d_z → Fin L → ℝ)) :
    IsCausalSeqMap F ↔ ∀ (U U' : Fin d_u → Fin L → ℝ) (t₀ : Fin L),
      (∀ i (t : Fin L), t ≤ t₀ → U i t = U' i t) → ∀ j, F U j t₀ = F U' j t₀ := Iff.rfl
/-- Composition of causal sequence-to-sequence maps is causal. -/
theorem IsCausalSeqMap.comp {d₁ d₂ d₃ L : ℕ} {G : (Fin d₂ → Fin L → ℝ) → (Fin d₃ → Fin L → ℝ)}
    {F : (Fin d₁ → Fin L → ℝ) → (Fin d₂ → Fin L → ℝ)}
    (hG : IsCausalSeqMap G) (hF : IsCausalSeqMap F) : IsCausalSeqMap (G ∘ F) :=
  fun U U' t₀ hU j ↦
    hG (F U) (F U') t₀ (fun i t ht ↦ hF U U' t (fun k s hs ↦ hU k s (hs.trans ht)) i) j

/-- Every causally masked transformer block `p.causalEval` is a causal sequence-to-sequence map. -/
theorem isCausalSeqMap_causalEval {d_i d_o l d_e h d_m d_r : ℕ}
    (p : TransformerBlock d_i d_o l d_e h d_m d_r) : IsCausalSeqMap p.causalEval := by
  intro U U' t₀ hU o
  have hpe : ∀ (t : Fin l), t ≤ t₀ → ∀ e, p.posEncoded U e t = p.posEncoded U' e t :=
    fun t ht e ↦ congrArg (· + p.posEnc e t) (Finset.sum_congr rfl fun k _ ↦ by rw [hU k t ht])
  have hsc : ∀ i (j : Fin l), j ≤ t₀ →
      p.headScore (p.posEncoded U) i j t₀ = p.headScore (p.posEncoded U') i j t₀ := fun i j hj ↦ by
    have hk : p.headKey (p.posEncoded U) i j = p.headKey (p.posEncoded U') i j := by
      ext m; simp [TransformerBlock.headKey, hpe j hj]
    have hq : p.headQuery (p.posEncoded U) i t₀ = p.headQuery (p.posEncoded U') i t₀ := by
      ext m; simp [TransformerBlock.headQuery, hpe t₀ le_rfl]
    simp [TransformerBlock.headScore, hk, hq]
  have hw : ∀ i j, causalSoftmaxWeight (p.headScore (p.posEncoded U) i) t₀ j =
      causalSoftmaxWeight (p.headScore (p.posEncoded U') i) t₀ j := fun i j ↦ by
    by_cases hj : j ≤ t₀
    · simp only [causalSoftmaxWeight_of_le _ hj, Finset.softmax_apply, hsc i j hj]; congr 1
      exact Finset.sum_congr rfl fun m hm ↦ by rw [hsc i m (Finset.mem_filter.mp hm).2]
    · simp [causalSoftmaxWeight_of_gt _ (lt_of_not_ge hj)]
  have hattn : ∀ e, p.causalAttnLayer (p.posEncoded U) e t₀ =
      p.causalAttnLayer (p.posEncoded U') e t₀ := fun e ↦ by
    simp only [TransformerBlock.causalAttnLayer, TransformerBlock.headValue, hpe t₀ le_rfl]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ≤ t₀
    · simp only [hw i j, hpe j hj]
    · simp [causalSoftmaxWeight_of_gt _ (lt_of_not_ge hj)]
  simp only [TransformerBlock.causalEval, TransformerBlock.outProj, TransformerBlock.ffLayer,
    hattn]

/-- Finite uniform `ε`-net theorem for `B`-bounded causal transformers on compact `K`. -/
theorem exists_finite_eps_net_causalEval_of_isCompact {d_i d_o l d_e h d_m d_r : ℕ} (B : ℝ)
    {K : Set (Fin d_i → Fin l → ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (TransformerBlock d_i d_o l d_e h d_m d_r),
      (∀ q ∈ S, q.IsWeightBounded B) ∧
      ∀ p : TransformerBlock d_i d_o l d_e h d_m d_r, p.IsWeightBounded B →
        ∃ q ∈ S, ∀ X ∈ K, ∀ o t, |p.causalEval X o t - q.causalEval X o t| < ε := by
  let e := TransformerBlock.blockWeightEquiv d_i d_o l d_e h d_m d_r
  let Θ := {θ | (e.symm θ).IsWeightBounded B}
  let Φ (z : _ × (Fin d_i → Fin l → ℝ)) := (e.symm z.1).causalEval z.2
  have hΦ : Continuous Φ := TransformerBlock.continuous_blockWeightEquiv_causalEval
  let N θ₀ := ⋂ (o : Fin d_o) (t : Fin l), {z | |Φ z o t - (e.symm θ₀).causalEval z.2 o t| < ε}
  have htube : ∀ θ₀, ∃ U, IsOpen U ∧ θ₀ ∈ U ∧ U ×ˢ K ⊆ N θ₀ := fun θ₀ ↦ by
    have hNo : IsOpen (N θ₀) := isOpen_iInter_of_finite fun o ↦ isOpen_iInter_of_finite fun t ↦
      isOpen_lt (continuous_abs.comp <| ((continuous_apply t).comp ((continuous_apply o).comp
        hΦ)).sub ((continuous_apply t).comp ((continuous_apply o).comp
        ((e.symm θ₀).continuous_causalEval.comp continuous_snd)))) continuous_const
    have hNs : ({θ₀} : Set _) ×ˢ K ⊆ N θ₀ := by
      rintro ⟨θ, X⟩ ⟨hθ, _⟩; obtain rfl : θ = θ₀ := mem_singleton_iff.mp hθ; simp [N, Φ, hε]
    obtain ⟨U, V, hUo, _, hθU, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hNo hNs
    exact ⟨U, hUo, singleton_subset_iff.mp hθU, (prod_mono Subset.rfl hKV).trans hUV⟩
  choose U hUo hθU hUK using htube
  obtain ⟨T, hTΘ, hTfin, hTcov⟩ :=
    (TransformerBlock.isCompact_blockWeightSpace_isWeightBounded B).elim_finite_subcover_image
      (fun θ₀ _ ↦ hUo θ₀) (fun θ hθ ↦ mem_iUnion₂.mpr ⟨θ, hθ, hθU θ⟩)
  refine ⟨hTfin.toFinset.map e.symm.toEmbedding, fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨θ, hθT, rfl⟩ := Finset.mem_map.mp hq; exact hTΘ (hTfin.mem_toFinset.mp hθT)
  · obtain ⟨θ₀, hθ₀T, hpU⟩ := mem_iUnion₂.mp (hTcov (by simpa [Θ] using hp : e p ∈ Θ))
    refine ⟨e.symm θ₀, Finset.mem_map.mpr ⟨θ₀, hTfin.mem_toFinset.mpr hθ₀T, rfl⟩,
      fun X hX o t ↦ ?_⟩
    have hmem : (e p, X) ∈ N θ₀ := hUK θ₀ ⟨hpU, hX⟩
    simp only [N, mem_iInter, mem_ofPred_eq, Φ, Equiv.symm_apply_apply] at hmem; exact hmem o t

section CausalSeqClasses
variable {d_i d_o l v : ℕ} {g : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
/-- The $v$-neuron causal transformer class $\mathcal{G}_{\mathsf{CTF}}^{(d_i, d_o, l, v)}$. -/
def causalTransformerClass (d_i d_o l v : ℕ) :
    Set ((Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)) :=
  {g | ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
    (p : TransformerBlock d_i d_o l d_e h d_m d_r), g = p.causalEval}
theorem causalTransformerClass_def (d_i d_o l v : ℕ) : causalTransformerClass d_i d_o l v =
    {g | ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
      (p : TransformerBlock d_i d_o l d_e h d_m d_r), g = p.causalEval} := rfl
@[simp, grind =] theorem mem_causalTransformerClass_iff : g ∈ causalTransformerClass d_i d_o l v ↔
    ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
      (p : TransformerBlock d_i d_o l d_e h d_m d_r), g = p.causalEval := Iff.rfl
/-- Monotonicity of `causalTransformerClass` in the neuron budget `v`. -/
theorem causalTransformerClass_mono {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂) :
    causalTransformerClass d_i d_o l v₁ ⊆ causalTransformerClass d_i d_o l v₂ := by
  rintro f ⟨d_e, h, d_m, d_r, hbud, p, rfl⟩; exact ⟨d_e, h, d_m, d_r, hbud.trans hv, p, rfl⟩
/-- Every map in `causalTransformerClass` is causal. -/
theorem isCausalSeqMap_of_mem_causalTransformerClass
    (hg : g ∈ causalTransformerClass d_i d_o l v) : IsCausalSeqMap g := by
  rcases hg with ⟨_, _, _, _, _, p, rfl⟩; exact isCausalSeqMap_causalEval p
/-- Union $\mathcal{G}_{\mathsf{CTF}}^{(d_i, d_o, l)}$ over all causal transformer budgets. -/
def causalTransformerUnionClass (d_i d_o l : ℕ) :
    Set ((Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)) :=
  ⋃ v : ℕ, causalTransformerClass d_i d_o l v
theorem causalTransformerUnionClass_def (d_i d_o l : ℕ) :
    causalTransformerUnionClass d_i d_o l = ⋃ v : ℕ, causalTransformerClass d_i d_o l v := rfl
@[simp, grind =] theorem mem_causalTransformerUnionClass_iff :
    g ∈ causalTransformerUnionClass d_i d_o l ↔
      ∃ v : ℕ, g ∈ causalTransformerClass d_i d_o l v := mem_iUnion
end CausalSeqClasses

section CausalScalarClasses
variable {d_i l v : ℕ} {B : ℝ} {g : (Fin d_i → Fin (l + 1) → ℝ) → ℝ}
/-- Final-time scalar readout $U \mapsto F(U)_{0, l}$ on sequences of length $l + 1$. -/
def seqFinalReadout (F : (Fin d_i → Fin (l + 1) → ℝ) → (Fin 1 → Fin (l + 1) → ℝ))
    (U : Fin d_i → Fin (l + 1) → ℝ) : ℝ := F U 0 (Fin.last l)
theorem seqFinalReadout_def (F : (Fin d_i → Fin (l + 1) → ℝ) → (Fin 1 → Fin (l + 1) → ℝ))
    (U : Fin d_i → Fin (l + 1) → ℝ) : seqFinalReadout F U = F U 0 (Fin.last l) := rfl
/-- Scalar-valued $v$-neuron causal transformer potentials on sequences of length $l + 1$. -/
def causalScalarTransformerClass (d_i l v : ℕ) : Set ((Fin d_i → Fin (l + 1) → ℝ) → ℝ) :=
  seqFinalReadout '' causalTransformerClass d_i 1 (l + 1) v
theorem causalScalarTransformerClass_def (d_i l v : ℕ) : causalScalarTransformerClass d_i l v =
    seqFinalReadout '' causalTransformerClass d_i 1 (l + 1) v := rfl
/-- Every potential in `causalScalarTransformerClass` is continuous. -/
theorem continuous_of_mem_causalScalarTransformerClass
    (hg : g ∈ causalScalarTransformerClass d_i l v) : Continuous g := by
  rcases hg with ⟨_, ⟨_, _, _, _, _, p, rfl⟩, rfl⟩
  exact (continuous_apply (Fin.last l)).comp ((continuous_apply 0).comp p.continuous_causalEval)
/-- Union over all neuron budgets $v \in \mathbb{N}$ of scalar causal transformer potentials. -/
def causalScalarTransformerUnionClass (d_i l : ℕ) : Set ((Fin d_i → Fin (l + 1) → ℝ) → ℝ) :=
  seqFinalReadout '' causalTransformerUnionClass d_i 1 (l + 1)
theorem causalScalarTransformerUnionClass_def (d_i l : ℕ) :
    causalScalarTransformerUnionClass d_i l =
      seqFinalReadout '' causalTransformerUnionClass d_i 1 (l + 1) := rfl
/-- Weight-bounded scalar causal transformer potentials of budget `≤ v` and bound `B`. -/
def boundedCausalScalarTransformerClass (d_i l v : ℕ) (B : ℝ) :
    Set ((Fin d_i → Fin (l + 1) → ℝ) → ℝ) :=
  {f | ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
    (p : TransformerBlock d_i 1 (l + 1) d_e h d_m d_r),
    p.IsWeightBounded B ∧ f = seqFinalReadout p.causalEval}
theorem boundedCausalScalarTransformerClass_def (d_i l v : ℕ) (B : ℝ) :
    boundedCausalScalarTransformerClass d_i l v B =
      {f | ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
        (p : TransformerBlock d_i 1 (l + 1) d_e h d_m d_r),
        p.IsWeightBounded B ∧ f = seqFinalReadout p.causalEval} := rfl
@[simp, grind =] theorem mem_boundedCausalScalarTransformerClass_iff :
    g ∈ boundedCausalScalarTransformerClass d_i l v B ↔
      ∃ (d_e h d_m d_r : ℕ) (_ : d_e + h + d_m + d_r ≤ v)
        (p : TransformerBlock d_i 1 (l + 1) d_e h d_m d_r),
        p.IsWeightBounded B ∧ g = seqFinalReadout p.causalEval := Iff.rfl
/-- Inclusion `boundedCausalScalarTransformerClass ⊆ causalScalarTransformerClass`. -/
theorem boundedCausalScalarTransformerClass_subset :
    boundedCausalScalarTransformerClass d_i l v B ⊆ causalScalarTransformerClass d_i l v := by
  rintro f ⟨d_e, h, d_m, d_r, hbud, p, _, rfl⟩
  exact ⟨p.causalEval, ⟨d_e, h, d_m, d_r, hbud, p, rfl⟩, rfl⟩
/-- For `0 ≤ B`, the zero potential belongs to `boundedCausalScalarTransformerClass d_i l v B`. -/
theorem zero_mem_boundedCausalScalarTransformerClass (hb : 0 ≤ B) :
    (0 : (Fin d_i → Fin (l + 1) → ℝ) → ℝ) ∈ boundedCausalScalarTransformerClass d_i l v B := by
  refine ⟨0, 0, 0, 0, Nat.zero_le v, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, by simp [hb], ?_⟩
  ext X; simp [seqFinalReadout, TransformerBlock.causalEval, TransformerBlock.outProj]
/-- Every potential in `causalScalarTransformerClass` has a finite weight bound `B ≥ 0`. -/
theorem exists_mem_boundedCausalScalarTransformerClass_of_mem
    (hg : g ∈ causalScalarTransformerClass d_i l v) :
    ∃ B : ℝ, 0 ≤ B ∧ g ∈ boundedCausalScalarTransformerClass d_i l v B := by
  rcases hg with ⟨_, ⟨d_e, h, d_m, d_r, hbud, p, rfl⟩, rfl⟩
  obtain ⟨B, hB0, hpB⟩ := p.exists_isWeightBounded
  exact ⟨B, hB0, d_e, h, d_m, d_r, hbud, p, hpB, rfl⟩
end CausalScalarClasses

/-- Finite uniform `ε`-net theorem for `boundedCausalScalarTransformerClass` on compact `K`. -/
theorem exists_finite_eps_net_boundedCausalScalarTransformerClass {d_i l v : ℕ} (B : ℝ)
    {K : Set (Fin d_i → Fin (l + 1) → ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ((Fin d_i → Fin (l + 1) → ℝ) → ℝ),
      (∀ g ∈ S, g ∈ boundedCausalScalarTransformerClass d_i l v B) ∧
      ∀ f ∈ boundedCausalScalarTransformerClass d_i l v B,
        ∃ g ∈ S, ∀ X ∈ K, |f X - g X| < ε := by
  classical
  let U := ((Finset.Iic v ×ˢ Finset.Iic v) ×ˢ (Finset.Iic v ×ˢ Finset.Iic v)).filter
    fun u ↦ u.1.1 + u.1.2 + u.2.1 + u.2.2 ≤ v
  choose Su hSu_bd hSu_cov using fun u : (ℕ × ℕ) × (ℕ × ℕ) ↦
    exists_finite_eps_net_causalEval_of_isCompact (d_i := d_i) (d_o := 1) (l := l + 1)
      (d_e := u.1.1) (h := u.1.2) (d_m := u.2.1) (d_r := u.2.2) B hK hε
  refine ⟨U.biUnion fun u ↦ (Su u).image fun q ↦ seqFinalReadout q.causalEval, ?_, ?_⟩
  · intro g hg; obtain ⟨u, huU, hgu⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨q, hqSu, rfl⟩ := Finset.mem_image.mp hgu
    exact ⟨u.1.1, u.1.2, u.2.1, u.2.2, (Finset.mem_filter.mp huU).2, q, hSu_bd u q hqSu, rfl⟩
  · rintro f ⟨d_e, h, d_m, d_r, hbud, p, hpB, rfl⟩
    have hle : d_e ≤ v ∧ h ≤ v ∧ d_m ≤ v ∧ d_r ≤ v := by omega
    have huU : ((d_e, h), (d_m, d_r)) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hle.1, Finset.mem_Iic.mpr hle.2.1⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hle.2.2.1, Finset.mem_Iic.mpr hle.2.2.2⟩⟩, hbud⟩
    obtain ⟨q, hqSu, hqapprox⟩ := hSu_cov ((d_e, h), (d_m, d_r)) p hpB
    exact ⟨seqFinalReadout q.causalEval,
      Finset.mem_biUnion.mpr ⟨((d_e, h), (d_m, d_r)), huU, Finset.mem_image.mpr ⟨q, hqSu, rfl⟩⟩,
      fun X hX ↦ hqapprox X hX 0 (Fin.last l)⟩

/-! ### Section III-C: Fixed Past Causal Attention (FPCA) and Reference Sampling -/

section FPCA
variable {d d_v : ℕ} (l : ℕ) (q k : ℕ → Fin d → ℝ)
/-- Fixed Past Causal Attention (FPCA) weight $\mathcal{R}_{(i, j)}$ on `Finset.Icc (i - l) i`. -/
noncomputable def fpcaWeight (i j : ℕ) : ℝ := if j ∈ Finset.Icc (i - l) i then
    (Finset.Icc (i - l) i).softmax (fun m ↦ dotProduct (q i) (k m)) j else 0
theorem fpcaWeight_def (i j : ℕ) : fpcaWeight l q k i j = if j ∈ Finset.Icc (i - l) i then
    (Finset.Icc (i - l) i).softmax (fun m ↦ dotProduct (q i) (k m)) j else 0 := rfl
/-- Inside `Finset.Icc (i - l) i`, `fpcaWeight` agrees with `Finset.softmax`. -/
theorem fpcaWeight_of_mem_Icc {i j : ℕ} (hj : j ∈ Finset.Icc (i - l) i) :
    fpcaWeight l q k i j = (Finset.Icc (i - l) i).softmax (fun m ↦ dotProduct (q i) (k m)) j :=
  ite_eq_left_iff.mpr fun h' ↦ absurd hj h'
@[simp, grind =] theorem fpcaWeight_of_notMem_Icc {i j : ℕ} (hj : j ∉ Finset.Icc (i - l) i) :
    fpcaWeight l q k i j = 0 := ite_eq_right_iff.mpr fun h' ↦ absurd h' hj
/-- Every FPCA weight is nonnegative. -/
theorem fpcaWeight_nonneg (i j : ℕ) : 0 ≤ fpcaWeight l q k i j := by
  rw [fpcaWeight_def]; split_ifs <;> [exact Finset.softmax_nonneg _ _ _; exact le_rfl]
/-- Every FPCA weight is at most `1`. -/
theorem fpcaWeight_le_one (i j : ℕ) : fpcaWeight l q k i j ≤ 1 := by
  rw [fpcaWeight_def]; split_ifs with hj <;> [exact Finset.softmax_le_one _ hj; exact zero_le_one]
@[simp, grind =] theorem sum_fpcaWeight_eq_one (i : ℕ) :
    ∑ j ∈ Finset.Icc (i - l) i, fpcaWeight l q k i j = 1 := by
  rw [Finset.sum_congr rfl fun j hj ↦ fpcaWeight_of_mem_Icc l q k hj]
  exact Finset.sum_softmax ⟨i, Finset.mem_Icc.mpr ⟨Nat.sub_le i l, le_rfl⟩⟩ _
/-- FPCA output vector $\mathsf{FPCA}_t = \sum_{j = t - l}^t \mathcal{R}_{(t, j)} v_j$. -/
noncomputable def fpcaOutput (v : ℕ → Fin d_v → ℝ) (t : ℕ) (r : Fin d_v) : ℝ :=
  ∑ j ∈ Finset.Icc (t - l) t, fpcaWeight l q k t j * v j r
theorem fpcaOutput_def (v : ℕ → Fin d_v → ℝ) (t : ℕ) (r : Fin d_v) :
    fpcaOutput l q k v t r = ∑ j ∈ Finset.Icc (t - l) t, fpcaWeight l q k t j * v j r := rfl
@[simp, grind =] theorem fpcaOutput_zero_values (t : ℕ) (r : Fin d_v) :
    fpcaOutput l q k (0 : ℕ → Fin d_v → ℝ) t r = 0 := by simp [fpcaOutput]
/-- FPCA output at time `t` depends only on `q t` and historical `(k j, v j)` for `j ≤ t`. -/
theorem fpcaOutput_eq_of_prefix_eq {q' k' : ℕ → Fin d → ℝ} {v v' : ℕ → Fin d_v → ℝ} (t : ℕ)
    (hq : q t = q' t) (hk : ∀ j ≤ t, k j = k' j) (hv : ∀ j ≤ t, v j = v' j) (r : Fin d_v) :
    fpcaOutput l q k v t r = fpcaOutput l q' k' v' t r := by
  rw [fpcaOutput_def, fpcaOutput_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt : j ≤ t := (Finset.mem_Icc.mp hj).2
  have hw : fpcaWeight l q k t j = fpcaWeight l q' k' t j := by
    rw [fpcaWeight_of_mem_Icc l q k hj, fpcaWeight_of_mem_Icc l q' k' hj, Finset.softmax_apply,
      Finset.softmax_apply, hq, hk j hjt]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by rw [hk m (Finset.mem_Icc.mp hm).2]
  rw [hw, hv j hjt]
/-- Finite-length FPCA self-attention sequence map with identity projections `q = k = v = U`. -/
noncomputable def fpcaSeqMap {d L : ℕ} (l : ℕ) (U : Fin d → Fin L → ℝ) : Fin d → Fin L → ℝ :=
  let uSeq : ℕ → Fin d → ℝ := fun t c ↦ if ht : t < L then U c ⟨t, ht⟩ else 0
  fun r i ↦ fpcaOutput l uSeq uSeq uSeq i.1 r
theorem fpcaSeqMap_def {d L : ℕ} (l : ℕ) (U : Fin d → Fin L → ℝ) (r : Fin d) (i : Fin L) :
    fpcaSeqMap l U r i = fpcaOutput l (fun t c ↦ if ht : t < L then U c ⟨t, ht⟩ else 0)
      (fun t c ↦ if ht : t < L then U c ⟨t, ht⟩ else 0)
      (fun t c ↦ if ht : t < L then U c ⟨t, ht⟩ else 0) i.1 r := rfl
/-- Repaired Fixed Past Causal Attention (`fpcaSeqMap l`) is a causal sequence map. -/
theorem isCausalSeqMap_fpcaOutput {d L : ℕ} (l : ℕ) :
    IsCausalSeqMap (fpcaSeqMap (d := d) (L := L) l) := by
  intro U U' t₀ hU r
  have hpref : ∀ j ≤ t₀.1, (fun c ↦ if hj : j < L then U c ⟨j, hj⟩ else 0) =
      (fun c ↦ if hj : j < L then U' c ⟨j, hj⟩ else 0) := fun j hj ↦ funext fun c ↦ by
    split_ifs with hjL
    · exact hU c ⟨j, hjL⟩ (Fin.mk_le_mk.mpr hj)
    · rfl
  exact fpcaOutput_eq_of_prefix_eq l _ _ t₀.1 (hpref t₀.1 le_rfl) hpref hpref r
end FPCA

section ModifiedFPCA
variable {d d_v : ℕ} (l : ℕ) (qTilde k kTilde : ℕ → Fin d → ℝ)
/-- Normalization denominator of Modified FPCA. -/
noncomputable def modifiedFpcaDenom (i : ℕ) : ℝ := Real.exp (dotProduct (qTilde i) (kTilde i)) +
  ∑ m ∈ Finset.Ico (i - l) i, Real.exp (dotProduct (qTilde i) (k m))
theorem modifiedFpcaDenom_def (i : ℕ) : modifiedFpcaDenom l qTilde k kTilde i =
    Real.exp (dotProduct (qTilde i) (kTilde i)) +
      ∑ m ∈ Finset.Ico (i - l) i, Real.exp (dotProduct (qTilde i) (k m)) := rfl
/-- The Modified FPCA normalization denominator is strictly positive. -/
theorem modifiedFpcaDenom_pos (i : ℕ) : 0 < modifiedFpcaDenom l qTilde k kTilde i :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
/-- Modified FPCA softmax weight $\tilde{\mathcal{R}}_{(i, j)}$ for reference sampling. -/
noncomputable def modifiedFpcaWeight (i j : ℕ) : ℝ :=
  if j ∈ Finset.Ico (i - l) i then
    Real.exp (dotProduct (qTilde i) (k j)) / modifiedFpcaDenom l qTilde k kTilde i
  else if j = i then
    Real.exp (dotProduct (qTilde i) (kTilde i)) / modifiedFpcaDenom l qTilde k kTilde i else 0
theorem modifiedFpcaWeight_def (i j : ℕ) : modifiedFpcaWeight l qTilde k kTilde i j =
    if j ∈ Finset.Ico (i - l) i then
      Real.exp (dotProduct (qTilde i) (k j)) / modifiedFpcaDenom l qTilde k kTilde i
    else if j = i then
      Real.exp (dotProduct (qTilde i) (kTilde i)) / modifiedFpcaDenom l qTilde k kTilde i else 0 :=
  rfl
/-- Evaluation of `modifiedFpcaWeight` at a strict past index `j ∈ Finset.Ico (i - l) i`. -/
theorem modifiedFpcaWeight_of_mem_Ico {i j : ℕ} (hj : j ∈ Finset.Ico (i - l) i) :
    modifiedFpcaWeight l qTilde k kTilde i j =
      Real.exp (dotProduct (qTilde i) (k j)) / modifiedFpcaDenom l qTilde k kTilde i :=
  ite_eq_left_iff.mpr fun h' ↦ absurd hj h'
@[simp, grind =] theorem modifiedFpcaWeight_self (i : ℕ) :
    modifiedFpcaWeight l qTilde k kTilde i i =
      Real.exp (dotProduct (qTilde i) (kTilde i)) / modifiedFpcaDenom l qTilde k kTilde i := by
  simp [modifiedFpcaWeight, (by simp : i ∉ Finset.Ico (i - l) i)]
/-- Every Modified FPCA weight is nonnegative. -/
theorem modifiedFpcaWeight_nonneg (i j : ℕ) : 0 ≤ modifiedFpcaWeight l qTilde k kTilde i j := by
  have hd := (modifiedFpcaDenom_pos l qTilde k kTilde i).le
  rw [modifiedFpcaWeight_def]; split_ifs <;>
    [exact div_nonneg (Real.exp_pos _).le hd; exact div_nonneg (Real.exp_pos _).le hd; exact le_rfl]
/-- Modified FPCA weight equals standard FPCA weight on `Function.update k i (kTilde i)`. -/
theorem modifiedFpcaWeight_eq_fpcaWeight_update (i j : ℕ) :
    modifiedFpcaWeight l qTilde k kTilde i j =
      fpcaWeight l qTilde (Function.update k i (kTilde i)) i j := by
  have hdenom : ∑ m ∈ Finset.Icc (i - l) i,
      Real.exp (dotProduct (qTilde i) (Function.update k i (kTilde i) m)) =
      modifiedFpcaDenom l qTilde k kTilde i := by
    rw [← Finset.insert_right_Ico (Nat.sub_le i l),
      Finset.sum_insert (by simp : i ∉ Finset.Ico (i - l) i), Function.update_self,
      modifiedFpcaDenom_def]; congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.mem_Ico.mp hm).2.ne]
  rw [modifiedFpcaWeight_def, fpcaWeight_def]; simp only [Finset.softmax_apply, hdenom]
  by_cases hj_ico : j ∈ Finset.Ico (i - l) i
  · simp [hj_ico, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj_ico).1,
      (Finset.mem_Ico.mp hj_ico).2.le⟩, Function.update_of_ne (Finset.mem_Ico.mp hj_ico).2.ne]
  · by_cases hji : j = i
    · subst hji; simp [hj_ico, Finset.mem_Icc.mpr ⟨Nat.sub_le j l, le_rfl⟩]
    · have hj_not : j ∉ Finset.Icc (i - l) i := by
        rw [← Finset.insert_right_Ico (Nat.sub_le i l), Finset.mem_insert]
        exact not_or.mpr ⟨hji, hj_ico⟩
      simp [hj_ico, hji, hj_not]
@[simp, grind =] theorem sum_Icc_modifiedFpcaWeight_eq_one (i : ℕ) :
    ∑ j ∈ Finset.Icc (i - l) i, modifiedFpcaWeight l qTilde k kTilde i j = 1 := by
  simp_rw [modifiedFpcaWeight_eq_fpcaWeight_update]
  exact sum_fpcaWeight_eq_one l qTilde (Function.update k i (kTilde i)) i
/-- Modified FPCA weights over `[i - l, i)` plus the present weight at `i` sum to `1`. -/
@[grind =] theorem sum_modifiedFpcaWeight_eq_one (i : ℕ) :
    (∑ j ∈ Finset.Ico (i - l) i, modifiedFpcaWeight l qTilde k kTilde i j) +
      modifiedFpcaWeight l qTilde k kTilde i i = 1 := by
  rw [add_comm, ← Finset.sum_insert (by simp : i ∉ Finset.Ico (i - l) i),
    Finset.insert_right_Ico (Nat.sub_le i l), sum_Icc_modifiedFpcaWeight_eq_one]
/-- Modified FPCA output reusing historical keys/values and reference present query/key/value. -/
noncomputable def modifiedFpcaOutput (v vTilde : ℕ → Fin d_v → ℝ) (t : ℕ) (r : Fin d_v) : ℝ :=
  (∑ j ∈ Finset.Ico (t - l) t, modifiedFpcaWeight l qTilde k kTilde t j * v j r) +
    modifiedFpcaWeight l qTilde k kTilde t t * vTilde t r
theorem modifiedFpcaOutput_def (v vTilde : ℕ → Fin d_v → ℝ) (t : ℕ) (r : Fin d_v) :
    modifiedFpcaOutput l qTilde k kTilde v vTilde t r =
      (∑ j ∈ Finset.Ico (t - l) t, modifiedFpcaWeight l qTilde k kTilde t j * v j r) +
        modifiedFpcaWeight l qTilde k kTilde t t * vTilde t r := rfl
/-- Modified FPCA output equals standard FPCA output under `Function.update` at time `t`. -/
theorem modifiedFpcaOutput_eq_fpcaOutput_update (v vTilde : ℕ → Fin d_v → ℝ) (t : ℕ) (r : Fin d_v) :
    modifiedFpcaOutput l qTilde k kTilde v vTilde t r = fpcaOutput l qTilde
      (Function.update k t (kTilde t)) (Function.update v t (vTilde t)) t r := by
  rw [fpcaOutput_def, ← Finset.insert_right_Ico (Nat.sub_le t l),
    Finset.sum_insert (by simp : t ∉ Finset.Ico (t - l) t), add_comm, modifiedFpcaOutput_def]
  simp_rw [modifiedFpcaWeight_eq_fpcaWeight_update]; congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_Ico.mp hj).2.ne]
  · rw [Function.update_self]
end ModifiedFPCA

end Papers.arxiv_2402_06919
