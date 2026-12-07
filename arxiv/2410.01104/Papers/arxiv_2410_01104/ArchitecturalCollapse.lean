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
public import Papers.arxiv_2410_01104.DepthCollapse

import Papers.arxiv_2410_01104.SingleHeadFailure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deep Transformer Architectural Collapse and Logarithmic Decay Impossibility

Formalization of Remarks B.2 and B.3 of Veličković, Perivolaropoulos, Barbero, and Pascanu
("Softmax is not Enough (for Sharp Size Generalisation)", `arXiv:2410.01104v3`) in Lean with
standard Lean axioms:

1. **Deep BERT, causal GPT, and residual collapse**: `bert_layer_eq_of_weights_eq`,
   `vocabStack_eq_of_layer_eq`, `bert_layer_twoPoint_diff_eq`,
   `tendsto_bert_layer_twoPoint_diff_zero`, `causalAttentionWeights`,
   `causalAttentionWeights_nonneg`, `sum_causalAttentionWeights`,
   `exists_forall_causalLast_lt_of_finite_vocab`, `gpt_causal_prefix_eq`,
   `gpt_causal_last_diff_le`, `gpt_causal_last_diff_isBigO_inv`, `residual_final_readout_diff_le`,
   `residual_final_readout_misclassification`, `bertStack_misclassification_of_finite_vocab`,
   `BertLayer.evalCausal`, `BertStack.evalCausal`, `BertStack.evalCausal_prefix_eq`,
   `bertStack_causal_misclassification_of_finite_vocab`.
2. **Slow $\Theta(\log n / n)$ decay and vocabulary-Transformer impossibility**:
   `tendsto_zero_of_isBigO_log_div`, `singleHead_failure_of_isBigO_log_div`,
   `not_isTheta_log_div_of_finite_vocab`.

## Main declarations

- `Papers.arxiv_2410_01104.bert_layer_eq_of_weights_eq`,
  `Papers.arxiv_2410_01104.vocabStack_eq_of_layer_eq`,
  `Papers.arxiv_2410_01104.bert_layer_twoPoint_diff_eq`,
  `Papers.arxiv_2410_01104.tendsto_bert_layer_twoPoint_diff_zero`,
  `Papers.arxiv_2410_01104.causalAttentionWeights`,
  `Papers.arxiv_2410_01104.causalAttentionWeights_nonneg`,
  `Papers.arxiv_2410_01104.sum_causalAttentionWeights`,
  `Papers.arxiv_2410_01104.exists_forall_causalLast_lt_of_finite_vocab`,
  `Papers.arxiv_2410_01104.gpt_causal_prefix_eq`,
  `Papers.arxiv_2410_01104.gpt_causal_last_diff_le`,
  `Papers.arxiv_2410_01104.gpt_causal_last_diff_isBigO_inv`,
  `Papers.arxiv_2410_01104.residual_final_readout_diff_le`,
  `Papers.arxiv_2410_01104.residual_final_readout_misclassification`,
  `Papers.arxiv_2410_01104.BertStack.evalPoint`,
  `Papers.arxiv_2410_01104.BertStack.eval_const`,
  `Papers.arxiv_2410_01104.bertStack_misclassification_of_finite_vocab`,
  `Papers.arxiv_2410_01104.BertLayer.evalCausal`,
  `Papers.arxiv_2410_01104.BertStack.evalCausal`,
  `Papers.arxiv_2410_01104.BertStack.evalCausal_prefix_eq`,
  `Papers.arxiv_2410_01104.bertStack_causal_misclassification_of_finite_vocab`.
- `Papers.arxiv_2410_01104.tendsto_zero_of_isBigO_log_div`,
  `Papers.arxiv_2410_01104.singleHead_failure_of_isBigO_log_div`,
  `Papers.arxiv_2410_01104.not_isTheta_log_div_of_finite_vocab`.

## Source correspondence

- Section 1 (`example_paper.tex:300–308`) and Section 2:
  `causalAttentionWeights`, `causalAttentionWeights_nonneg`, `sum_causalAttentionWeights`,
  `exists_forall_causalLast_lt_of_finite_vocab`.
- Appendix B, Remark B.2: `bert_layer_eq_of_weights_eq`,
  `vocabStack_eq_of_layer_eq`, `bert_layer_twoPoint_diff_eq`,
  `tendsto_bert_layer_twoPoint_diff_zero`, `gpt_causal_prefix_eq`, `gpt_causal_last_diff_le`,
  `gpt_causal_last_diff_isBigO_inv`, `residual_final_readout_diff_le`,
  `residual_final_readout_misclassification`, `bertStack_misclassification_of_finite_vocab`,
  `BertStack.evalCausal_prefix_eq`, `bertStack_causal_misclassification_of_finite_vocab`.
- Appendix B, Remark B.3: `tendsto_zero_of_isBigO_log_div`,
  `singleHead_failure_of_isBigO_log_div`, `not_isTheta_log_div_of_finite_vocab`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_01104

/-! ### 1. Deep BERT, Causal GPT, and Residual Collapse -/

section AppendixBRemark2

/-- Equal attention weights and value vectors yield identical `VocabAttentionLayer` outputs. -/
theorem bert_layer_eq_of_weights_eq {dIn dOut n : ℕ} (L : VocabAttentionLayer dIn dOut)
    (w w' : Fin n → Fin n → ℝ) (X X' : Fin n → EuclideanSpace ℝ (Fin dIn))
    (hw : ∀ r c, w r c = w' r c)
    (hval : ∀ c, L.val (L.ffn (X c)) = L.val (L.ffn (X' c))) : L.eval w X = L.eval w' X' := by
  ext r i; simp only [VocabAttentionLayer.eval_apply, hw, hval]

/-- Agreement after the first layer with identical downstream weights yields identical stack
outputs. -/
theorem vocabStack_eq_of_layer_eq {dIn dMid dOut n : ℕ}
    (head : VocabAttentionLayer dIn dMid) (tail : VocabAttentionStack dMid dOut)
    (α α' : Fin (VocabAttentionStack.cons head tail).depth → Fin n → Fin n → ℝ)
    (X X' : Fin n → EuclideanSpace ℝ (Fin dIn))
    (hhead : head.eval (α 0) X = head.eval (α' 0) X')
    (htail : ∀ i : Fin tail.depth, α i.succ = α' i.succ) :
    (VocabAttentionStack.cons head tail).eval α X =
      (VocabAttentionStack.cons head tail).eval α' X' := by
  rw [VocabAttentionStack.eval_cons, VocabAttentionStack.eval_cons, hhead]
  congr 1; exact funext htail

private lemma bert_layer_twoPoint_sub_eq {dIn dOut n : ℕ} (hn : 0 < n)
    (L : VocabAttentionLayer dIn dOut) (w w' : Fin n → Fin n → ℝ) (r : Fin n)
    (hw1 : ∑ c : Fin n, w r c = 1) (hw'1 : ∑ c : Fin n, w' r c = 1)
    {v_a v_b : EuclideanSpace ℝ (Fin dIn)} {X_a X_b : Fin n → EuclideanSpace ℝ (Fin dIn)}
    (ha0 : X_a ⟨0, hn⟩ = v_a) (harest : ∀ c : Fin n, c ≠ ⟨0, hn⟩ → X_a c = v_b)
    (hb : ∀ c : Fin n, X_b c = v_b) :
    L.eval w X_a r - L.eval w' X_b r = w r ⟨0, hn⟩ • (L.val (L.ffn v_a) - L.val (L.ffn v_b)) := by
  have ha := sum_smul_twoPoint_eq ⟨0, hn⟩ (w r) hw1
    (fun c ↦ L.val (L.ffn (X_a c))) (L.val (L.ffn v_a)) (L.val (L.ffn v_b))
    (by rw [ha0]) (fun c hc ↦ by rw [harest c hc])
  have hb_eq : L.eval w' X_b r = L.val (L.ffn v_b) := by
    rw [VocabAttentionLayer.eval_apply,
      Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) ↦ by rw [hb c]),
      ← Finset.sum_smul, hw'1, one_smul]
  rw [VocabAttentionLayer.eval_apply, ha, hb_eq]; module

/-- Sharp BERT-layer output difference between `X_a` (`v_a` at `0`, `v_b` elsewhere) and `X_b`
(constant `v_b`) under row-stochastic attention weights `w` and `w'`:
`‖L.eval w X_a r - L.eval w' X_b r‖ = w r 0 * ‖u_a - u_b‖`. -/
theorem bert_layer_twoPoint_diff_eq {dIn dOut n : ℕ} (hn : 0 < n)
    (L : VocabAttentionLayer dIn dOut) (w w' : Fin n → Fin n → ℝ) (r : Fin n)
    (hw0 : 0 ≤ w r ⟨0, hn⟩) (hw1 : ∑ c : Fin n, w r c = 1) (hw'1 : ∑ c : Fin n, w' r c = 1)
    {v_a v_b : EuclideanSpace ℝ (Fin dIn)} {X_a X_b : Fin n → EuclideanSpace ℝ (Fin dIn)}
    (ha0 : X_a ⟨0, hn⟩ = v_a) (harest : ∀ c : Fin n, c ≠ ⟨0, hn⟩ → X_a c = v_b)
    (hb : ∀ c : Fin n, X_b c = v_b) :
    let i₀ : Fin n := ⟨0, hn⟩
    let u_a := L.val (L.ffn v_a)
    let u_b := L.val (L.ffn v_b)
    ‖L.eval w X_a r - L.eval w' X_b r‖ = w r i₀ * ‖u_a - u_b‖ := by
  intro i₀ u_a u_b
  rw [bert_layer_twoPoint_sub_eq hn L w w' r hw1 hw'1 ha0 harest hb, norm_smul,
    Real.norm_of_nonneg hw0]

/-- As `w_n(r_n, 0) → 0`, `‖L.eval w_n X_{a,n} r_n - L.eval w'_n X_{b,n} r_n‖ → 0`. -/
theorem tendsto_bert_layer_twoPoint_diff_zero {dIn dOut : ℕ}
    (L : VocabAttentionLayer dIn dOut)
    (w w' : (n : ℕ) → Fin n → Fin n → ℝ) (r : (n : ℕ) → 0 < n → Fin n)
    {v_a v_b : EuclideanSpace ℝ (Fin dIn)} (X_a X_b : (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin dIn))
    (hw0 : ∀ (n : ℕ) (hn : 0 < n), 0 ≤ w n (r n hn) ⟨0, hn⟩)
    (hw1 : ∀ (n : ℕ) (hn : 0 < n), ∑ c : Fin n, w n (r n hn) c = 1)
    (hw'1 : ∀ (n : ℕ) (hn : 0 < n), ∑ c : Fin n, w' n (r n hn) c = 1)
    (ha0 : ∀ (n : ℕ) (hn : 0 < n), X_a n ⟨0, hn⟩ = v_a)
    (harest : ∀ (n : ℕ) (hn : 0 < n) (c : Fin n), c ≠ ⟨0, hn⟩ → X_a n c = v_b)
    (hb : ∀ (n : ℕ) (c : Fin n), X_b n c = v_b)
    (htend :
      Filter.Tendsto (fun n : ℕ ↦ if hn : 0 < n then w n (r n hn) ⟨0, hn⟩ else 0)
        Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        ‖L.eval (w n) (X_a n) (r n hn) - L.eval (w' n) (X_b n) (r n hn)‖ else 0)
      Filter.atTop (nhds 0) := by
  have hprod := htend.mul_const ‖L.val (L.ffn v_a) - L.val (L.ffn v_b)‖
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn : 0 < n := hn1
  rw [dite_eq_left hn, dite_eq_left hn,
    bert_layer_twoPoint_diff_eq hn L (w n) (w' n) (r n hn) (hw0 n hn) (hw1 n hn) (hw'1 n hn)
      (ha0 n hn) (harest n hn) (hb n)]

/-- Causally masked dot-product attention weights at row `i`, restricting keys to `j ≤ i`. -/
noncomputable def causalAttentionWeights {n dK : ℕ} (θ : ℝ)
    (Q K : Fin n → EuclideanSpace ℝ (Fin dK)) (i j : Fin n) : ℝ :=
  maskedSoftmaxTemp (Finset.univ.filter fun k : Fin n ↦ k.val ≤ i.val) θ
    (fun k ↦ @inner ℝ _ _ (Q i) (K k)) j

/-- Definitional expansion of `causalAttentionWeights`. -/
lemma causalAttentionWeights_def {n dK : ℕ} (θ : ℝ)
    (Q K : Fin n → EuclideanSpace ℝ (Fin dK)) (i : Fin n) :
    causalAttentionWeights θ Q K i =
      maskedSoftmaxTemp (Finset.univ.filter fun k : Fin n ↦ k.val ≤ i.val) θ
        (fun k ↦ @inner ℝ _ _ (Q i) (K k)) := rfl

/-- Pointwise evaluation formula for `causalAttentionWeights`. -/
@[simp, grind =] lemma causalAttentionWeights_apply {n dK : ℕ} (θ : ℝ)
    (Q K : Fin n → EuclideanSpace ℝ (Fin dK)) (i j : Fin n) :
    causalAttentionWeights θ Q K i j =
      maskedSoftmaxTemp (Finset.univ.filter fun k : Fin n ↦ k.val ≤ i.val) θ
        (fun k ↦ @inner ℝ _ _ (Q i) (K k)) j := rfl

/-- **GPT-style causal prefix invariance**: under causal masking every
non-final token `i < n - 1` produces identical outputs on `X_a` and `X_b`. -/
theorem gpt_causal_prefix_eq {dIn dK dOut n : ℕ}
    (L : VocabAttentionLayer dIn dOut)
    (qMap kMap : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dK))
    (θ : ℝ) {v_b : EuclideanSpace ℝ (Fin dIn)} {X_a X_b : Fin n → EuclideanSpace ℝ (Fin dIn)}
    (ha_init : ∀ j : Fin n, j.val < n - 1 → X_a j = v_b) (hb : ∀ j : Fin n, X_b j = v_b)
    {i : Fin n} (hi : i.val < n - 1) :
    L.eval (causalAttentionWeights θ (qMap ∘ X_a) (kMap ∘ X_a)) X_a i =
      L.eval (causalAttentionWeights θ (qMap ∘ X_b) (kMap ∘ X_b)) X_b i := by
  set allowed : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val ≤ i.val
  have hw_eq :
      causalAttentionWeights θ (qMap ∘ X_a) (kMap ∘ X_a) i =
        causalAttentionWeights θ (qMap ∘ X_b) (kMap ∘ X_b) i := by
    ext j; rw [causalAttentionWeights_apply, causalAttentionWeights_apply]
    by_cases hj : j ∈ allowed
    · rw [maskedSoftmaxTemp_of_mem allowed θ _ hj, maskedSoftmaxTemp_of_mem allowed θ _ hj,
        Finset.softmax_apply, Finset.softmax_apply]
      have hinner : ∀ k ∈ allowed,
          @inner ℝ _ _ ((qMap ∘ X_a) i) ((kMap ∘ X_a) k) =
            @inner ℝ _ _ ((qMap ∘ X_b) i) ((kMap ∘ X_b) k) := fun k hk ↦ by
        simp only [Function.comp_apply]
        rw [ha_init i hi, ha_init k ((Finset.mem_filter.mp hk).2.trans_lt hi), hb i, hb k]
      rw [hinner j hj, Finset.sum_congr rfl fun k hk ↦ by rw [hinner k hk]]
    · rw [maskedSoftmaxTemp_of_notMem allowed θ _ hj, maskedSoftmaxTemp_of_notMem allowed θ _ hj]
  rw [VocabAttentionLayer.eval_apply, VocabAttentionLayer.eval_apply, hw_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ allowed
  · rw [ha_init j ((Finset.mem_filter.mp hj).2.trans_lt hi), hb j]
  · rw [causalAttentionWeights_apply, maskedSoftmaxTemp_of_notMem allowed θ _ hj, zero_smul,
      zero_smul]

/-- **GPT-style final-token contraction**: at `iLast = ⟨n - 1, _⟩`,
causal masking coincides with unmasked softmax and
`‖out_a iLast - out_b iLast‖ ≤ α_last * (‖v(f v_a)‖ + ‖v(f v_b)‖)`. -/
theorem gpt_causal_last_diff_le {dIn dK dOut n : ℕ} (hn : 0 < n)
    (L : VocabAttentionLayer dIn dOut)
    (qMap kMap : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dK))
    (θ : ℝ) {v_a v_b : EuclideanSpace ℝ (Fin dIn)} {X_a X_b : Fin n → EuclideanSpace ℝ (Fin dIn)}
    (ha_init : ∀ j : Fin n, j.val < n - 1 → X_a j = v_b)
    (ha_last : X_a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = v_a) (hb : ∀ j : Fin n, X_b j = v_b) :
    let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let w_a := causalAttentionWeights θ (qMap ∘ X_a) (kMap ∘ X_a)
    let w_b := causalAttentionWeights θ (qMap ∘ X_b) (kMap ∘ X_b)
    let u_a := L.val (L.ffn v_a)
    let u_b := L.val (L.ffn v_b)
    w_a iLast = softmaxTemp θ (fun j ↦ @inner ℝ _ _ (qMap (X_a iLast)) (kMap (X_a j))) ∧
      ‖L.eval w_a X_a iLast - L.eval w_b X_b iLast‖ ≤ w_a iLast iLast * (‖u_a‖ + ‖u_b‖) := by
  intro iLast w_a w_b u_a u_b
  have hw_unmasked :
      w_a iLast = softmaxTemp θ (fun j ↦ @inner ℝ _ _ (qMap (X_a iLast)) (kMap (X_a j))) :=
    causalLastSoftmaxTemp_eq_softmaxTemp hn θ _
  have hw_b_unmasked :
      w_b iLast = softmaxTemp θ (fun j ↦ @inner ℝ _ _ (qMap (X_b iLast)) (kMap (X_b j))) :=
    causalLastSoftmaxTemp_eq_softmaxTemp hn θ _
  have hw_a_nn : 0 ≤ w_a iLast iLast := by rw [hw_unmasked]; exact softmaxTemp_nonneg θ _ iLast
  have hw_a_sum : ∑ j : Fin n, w_a iLast j = 1 := by rw [hw_unmasked]; exact sum_softmaxTemp hn θ _
  have hw_b_sum : ∑ j : Fin n, w_b iLast j = 1 := by
    rw [hw_b_unmasked]; exact sum_softmaxTemp hn θ _
  have ha_eval := sum_smul_twoPoint_eq iLast (w_a iLast) hw_a_sum
    (fun j ↦ L.val (L.ffn (X_a j))) u_a u_b (by rw [ha_last]) fun j hj ↦ by
      have hj_lt : j.val < n - 1 := by
        have hne : j.val ≠ n - 1 := fun heq ↦ hj (Fin.ext heq)
        omega
      rw [ha_init j hj_lt]
  have hb_eval : L.eval w_b X_b iLast = u_b := by
    rw [VocabAttentionLayer.eval_apply,
      Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ by rw [hb j]),
      ← Finset.sum_smul, hw_b_sum, one_smul]
  have hdiff : L.eval w_a X_a iLast - L.eval w_b X_b iLast = w_a iLast iLast • (u_a - u_b) := by
    rw [VocabAttentionLayer.eval_apply, ha_eval, hb_eval]; module
  refine ⟨hw_unmasked, ?_⟩
  rw [hdiff, norm_smul, Real.norm_of_nonneg hw_a_nn]
  exact mul_le_mul_of_nonneg_left (norm_sub_le u_a u_b) hw_a_nn

/-- Asymptotic $O(1/n)$ decay of the GPT final-token representation difference as `n → ∞`. -/
theorem gpt_causal_last_diff_isBigO_inv {dIn dK dOut : ℕ}
    (L : VocabAttentionLayer dIn dOut)
    (qMap kMap : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dK))
    {θ : ℝ} (hθ : 0 < θ) {v_a v_b : EuclideanSpace ℝ (Fin dIn)}
    (X_a X_b : (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin dIn))
    (ha_init : ∀ (n : ℕ) (j : Fin n), j.val < n - 1 → X_a n j = v_b)
    (ha_last : ∀ (n : ℕ) (hn : 0 < n), X_a n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = v_a)
    (hb : ∀ (n : ℕ) (j : Fin n), X_b n j = v_b) :
    (fun n : ℕ ↦ if hn : 0 < n then
      let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      ‖L.eval (causalAttentionWeights θ (qMap ∘ X_a n) (kMap ∘ X_a n)) (X_a n) iLast -
        L.eval (causalAttentionWeights θ (qMap ∘ X_b n) (kMap ∘ X_b n)) (X_b n) iLast‖
      else 0) =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  set m_lo : ℝ := min (@inner ℝ _ _ (qMap v_a) (kMap v_a)) (@inner ℝ _ _ (qMap v_a) (kMap v_b))
  set M_hi : ℝ := max (@inner ℝ _ _ (qMap v_a) (kMap v_a)) (@inner ℝ _ _ (qMap v_a) (kMap v_b))
  set C : ℝ := Real.exp ((M_hi - m_lo) / θ) * (‖L.val (L.ffn v_a)‖ + ‖L.val (L.ffn v_b)‖)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn : 0 < n := hn1; rw [dite_eq_left hn]
  set iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hgpt := gpt_causal_last_diff_le hn L qMap kMap θ (ha_init n) (ha_last n hn) (hb n)
  dsimp only at hgpt
  have he_bounds : ∀ j : Fin n,
      m_lo ≤ @inner ℝ _ _ (qMap (X_a n iLast)) (kMap (X_a n j)) ∧
        @inner ℝ _ _ (qMap (X_a n iLast)) (kMap (X_a n j)) ≤ M_hi := fun j ↦ by
    rw [ha_last n hn]
    by_cases hj : j = iLast
    · rw [hj, ha_last n hn]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    · have hj_lt : j.val < n - 1 := by
        have hne : j.val ≠ n - 1 := fun heq ↦ hj (Fin.ext heq)
        omega
      rw [ha_init n j hj_lt]; exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hsoftmax_le : causalAttentionWeights θ (qMap ∘ X_a n) (kMap ∘ X_a n) iLast iLast ≤
      (1 / (n : ℝ)) * Real.exp ((M_hi - m_lo) / θ) := by
    rw [hgpt.1]; exact softmaxTemp_le_inv_mul_exp hn hθ he_bounds iLast
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hsoftmax_le
    (by positivity : 0 ≤ ‖L.val (L.ffn v_a)‖ + ‖L.val (L.ffn v_b)‖)
  exact hgpt.2.trans (hmul.trans_eq (by dsimp [C]; ring))

/-- **Residual final-readout difference bound**: if `Z_a` and `Z_b`
agree away from index `0` and `0 ≤ α 0`, the readout difference is bounded by
`α 0 * ‖L.val (L.ffn (Z_a 0)) - L.val (L.ffn (Z_b 0))‖`. -/
theorem residual_final_readout_diff_le {d dOut n : ℕ} (hn : 0 < n)
    (L : VocabAttentionLayer d dOut) (α : Fin n → ℝ) (hα0 : 0 ≤ α ⟨0, hn⟩)
    (Z_a Z_b : Fin n → EuclideanSpace ℝ (Fin d))
    (hZ : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → Z_a j = Z_b j) :
    ‖(∑ j : Fin n, α j • L.val (L.ffn (Z_a j))) -
        (∑ j : Fin n, α j • L.val (L.ffn (Z_b j)))‖ ≤
      α ⟨0, hn⟩ * ‖L.val (L.ffn (Z_a ⟨0, hn⟩)) - L.val (L.ffn (Z_b ⟨0, hn⟩))‖ := by
  set i₀ : Fin n := ⟨0, hn⟩
  have hsub : (∑ j : Fin n, α j • L.val (L.ffn (Z_a j))) -
      (∑ j : Fin n, α j • L.val (L.ffn (Z_b j))) =
      α i₀ • (L.val (L.ffn (Z_a i₀)) - L.val (L.ffn (Z_b i₀))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hzero : (∑ j ∈ Finset.univ.erase i₀,
        (α j • L.val (L.ffn (Z_a j)) - α j • L.val (L.ffn (Z_b j)))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hZ j (Finset.ne_of_mem_erase hj), sub_self]
    rw [hzero, add_zero, smul_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg hα0]

/-- **Residual stack final-readout misclassification dichotomy**: under
dispersion `α_a n 0 → 0` and a tie-free readout head at `L.val (L.ffn z_b)`, either `Z_b n` is
classified into `c_a` over `c_b` for all `n > 0`, or `Z_a n` is classified into `c_b` over `c_a`
for all `n ≥ N`. -/
theorem residual_final_readout_misclassification {d dEmb K : ℕ}
    (L : VocabAttentionLayer d dEmb)
    (headMLP : EuclideanSpace ℝ (Fin dEmb) → EuclideanSpace ℝ (Fin K)) (hhead : Continuous headMLP)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) (z_b : EuclideanSpace ℝ (Fin d))
    (c_a c_b : Fin K) (Z_a Z_b : (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin d))
    (α_a α_b : (n : ℕ) → Fin n → ℝ)
    (hZa0 : ∀ (n : ℕ) (hn : 0 < n), Z_a n ⟨0, hn⟩ ∈ C)
    (hZarest : ∀ (n : ℕ) (hn : 0 < n) (j : Fin n), j ≠ ⟨0, hn⟩ → Z_a n j = z_b)
    (hZb : ∀ (n : ℕ) (j : Fin n), Z_b n j = z_b)
    (hαa0 : ∀ (n : ℕ) (hn : 0 < n), 0 ≤ α_a n ⟨0, hn⟩)
    (hαa1 : ∀ n : ℕ, 0 < n → ∑ j : Fin n, α_a n j = 1)
    (hαb1 : ∀ n : ℕ, 0 < n → ∑ j : Fin n, α_b n j = 1)
    (hdisp : Filter.Tendsto (fun n : ℕ ↦ if hn : 0 < n then α_a n ⟨0, hn⟩ else 0)
      Filter.atTop (nhds 0))
    (htie : headMLP (L.val (L.ffn z_b)) c_a ≠ headMLP (L.val (L.ffn z_b)) c_b) :
    let readout : (n : ℕ) → (Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin dEmb) := fun _ α Z ↦ ∑ j : Fin _, α j • L.val (L.ffn (Z j))
    ∃ N : ℕ, 0 < N ∧
      ((∀ n : ℕ, 0 < n →
          headMLP (readout n (α_b n) (Z_b n)) c_b <
            headMLP (readout n (α_b n) (Z_b n)) c_a) ∨
       (∀ n : ℕ, 0 < n → N ≤ n →
          headMLP (readout n (α_a n) (Z_a n)) c_a <
            headMLP (readout n (α_a n) (Z_a n)) c_b)) := by
  intro readout
  set u_b : EuclideanSpace ℝ (Fin dEmb) := L.val (L.ffn z_b)
  have hread_b : ∀ n : ℕ, 0 < n → readout n (α_b n) (Z_b n) = u_b := fun n hn ↦ by
    dsimp [readout]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ by rw [hZb n j]),
      ← Finset.sum_smul, hαb1 n hn, one_smul]
  rcases lt_or_gt_of_ne htie with hlt | hgt
  · obtain ⟨η, hη, hball⟩ := headMLP_lt_of_norm_sub_lt hhead hlt
    have hD_comp : IsCompact ((fun z ↦ ‖L.val (L.ffn z) - u_b‖) '' C) :=
      hC.image ((L.continuous_val.comp L.continuous_ffn).sub continuous_const).norm
    obtain ⟨B, hB⟩ := hD_comp.bddAbove
    have hB_nn : 0 ≤ B :=
      (norm_nonneg _).trans (hB ⟨Z_a 1 ⟨0, zero_lt_one⟩, hZa0 1 zero_lt_one, rfl⟩)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hdisp) (η / (B + 1)) (div_pos hη (by linarith)))
    refine ⟨max N₀ 1, by positivity, Or.inr fun n hn hNn ↦ ?_⟩
    have hα_lt : α_a n ⟨0, hn⟩ < η / (B + 1) := by
      have hdist := hN₀ n ((le_max_left _ _).trans hNn)
      rwa [dite_eq_left hn, Real.dist_eq, sub_zero, abs_of_nonneg (hαa0 n hn)] at hdist
    have ha_sum := sum_smul_twoPoint_eq ⟨0, hn⟩ (α_a n) (hαa1 n hn)
      (fun j ↦ L.val (L.ffn (Z_a n j))) (L.val (L.ffn (Z_a n ⟨0, hn⟩))) u_b rfl
      (fun j hj ↦ by rw [hZarest n hn j hj])
    have hread_a : readout n (α_a n) (Z_a n) - u_b =
        α_a n ⟨0, hn⟩ • (L.val (L.ffn (Z_a n ⟨0, hn⟩)) - u_b) := by
      dsimp [readout]; rw [ha_sum]; module
    have hnorm_sub : ‖readout n (α_a n) (Z_a n) - u_b‖ < η := by
      rw [hread_a, norm_smul, Real.norm_of_nonneg (hαa0 n hn)]
      have hB_le : ‖L.val (L.ffn (Z_a n ⟨0, hn⟩)) - u_b‖ ≤ B + 1 :=
        (hB ⟨Z_a n ⟨0, hn⟩, hZa0 n hn, rfl⟩).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hB_le (hαa0 n hn)).trans_lt
        ((lt_div_iff₀ (by linarith)).mp hα_lt)
    exact hball (readout n (α_a n) (Z_a n)) hnorm_sub
  · refine ⟨1, zero_lt_one, Or.inl fun n hn ↦ ?_⟩
    rw [hread_b n hn]
    exact hgt

/-- Causal attention weights are always nonnegative. -/
theorem causalAttentionWeights_nonneg {n dK : ℕ} (θ : ℝ)
    (Q K : Fin n → EuclideanSpace ℝ (Fin dK)) (i j : Fin n) :
    0 ≤ causalAttentionWeights θ Q K i j := by
  rw [causalAttentionWeights_apply]
  exact maskedSoftmaxTemp_nonneg _ θ _ j

/-- Causal attention weights sum to `1` across each row `i : Fin n`. -/
theorem sum_causalAttentionWeights {n dK : ℕ} (θ : ℝ)
    (Q K : Fin n → EuclideanSpace ℝ (Fin dK)) (i : Fin n) :
    ∑ j : Fin n, causalAttentionWeights θ Q K i j = 1 := by
  let allowed : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val ≤ i.val
  have hallowed : allowed.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  simp_rw [causalAttentionWeights_apply]
  exact sum_maskedSoftmaxTemp hallowed θ (fun k ↦ @inner ℝ _ _ (Q i) (K k))

/-- **GPT-style causal final-token dispersion over finite vocabularies**: in any multi-layer
continuous feedforward + row-stochastic attention stack (including causally masked intermediate
layers), causal attention weights at the final token `⟨n - 1, _⟩` disperse below any `ε > 0` for
all sufficiently large sequence lengths `n ≥ N`. -/
theorem exists_forall_causalLast_lt_of_finite_vocab {m k : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin m)))
    (queryNet keyNet : VocabAttentionStack m k)
    {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      ∀ (X : Fin n → EuclideanSpace ℝ (Fin m)), (∀ j, X j ∈ V) →
        ∀ (αQ : Fin queryNet.depth → Fin n → Fin n → ℝ),
          (∀ i r c, 0 ≤ αQ i r c) → (∀ i r, ∑ c, αQ i r c = 1) →
        ∀ (αK : Fin keyNet.depth → Fin n → Fin n → ℝ),
          (∀ i r c, 0 ≤ αK i r c) → (∀ i r, ∑ c, αK i r c = 1) →
          let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          ∀ j : Fin n,
            causalAttentionWeights θ (queryNet.eval αQ X) (keyNet.eval αK X) iLast j < ε := by
  obtain ⟨N, hN_pos, hdisp⟩ :=
    exists_forall_softmaxTemp_lt_of_finite_vocab V queryNet keyNet hθ hε
  refine ⟨N, hN_pos, fun n hn hNn X hX αQ hαQ0 hαQ1 αK hαK0 hαK1 ↦ ?_⟩
  intro iLast j
  rw [causalAttentionWeights_apply]
  have heq := congrFun (causalLastSoftmaxTemp_eq_softmaxTemp hn θ
    (fun k ↦ @inner ℝ _ _ (queryNet.eval αQ X iLast) (keyNet.eval αK X k))) j
  rw [heq]
  exact hdisp n hNn X hX αQ hαQ0 hαQ1 αK hαK0 hαK1 iLast j

/-- Single-vector evaluation of a `BertStack` on a constant sequence. -/
noncomputable def BertStack.evalPoint : {dIn dOut : ℕ} → BertStack dIn dOut →
    EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dOut)
  | _, _, .nil => id
  | _, _, .cons head tail => fun z ↦
      tail.evalPoint (WithLp.toLp 2 (head.valProj.mulVec (head.ffn z).ofLp))

/-- On any nonempty constant sequence `fun _ ↦ z`, `S.eval` is the constant sequence
`fun _ ↦ S.evalPoint z`. -/
theorem BertStack.eval_const :
    ∀ {dIn dOut n : ℕ} (_hn : 0 < n) (S : BertStack dIn dOut) (z : EuclideanSpace ℝ (Fin dIn)),
      S.eval (fun _ : Fin n ↦ z) = fun _ ↦ S.evalPoint z
  | _, _, _, _, .nil, _ => rfl
  | _, _, n, hn, .cons head tail, z => by
      have hhead :
          head.eval (fun _ : Fin n ↦ z) =
            fun _ ↦ WithLp.toLp 2 (head.valProj.mulVec (head.ffn z).ofLp) := by
        ext i
        rw [BertLayer.eval_apply, ← Finset.sum_smul]
        simp_rw [BertLayer.attnWeights_apply]
        rw [sum_softmaxTemp hn, one_smul]
      rw [BertStack.eval_cons, hhead, BertStack.eval_const hn tail]
      rfl

private lemma bertStack_eventually_norm_eval_sub_lt :
    ∀ {dIn dOut : ℕ} (S : BertStack dIn dOut) (z₀ : EuclideanSpace ℝ (Fin dIn))
      (Y : (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin dIn)),
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Fin n, ‖Y n i - z₀‖ < δ) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Fin n, ‖S.eval (Y n) i - S.evalPoint z₀‖ < ε
  | _, _, .nil, _, _, hY, ε, hε => hY ε hε
  | _, _, .cons head tail, z₀, Y, hY, ε, hε => by
      apply bertStack_eventually_norm_eval_sub_lt tail
        (WithLp.toLp 2 (head.valProj.mulVec (head.ffn z₀).ofLp))
        (fun n ↦ head.eval (Y n)) _ ε hε
      intro δ hδ
      let vMap : EuclideanSpace ℝ (Fin _) → EuclideanSpace ℝ (Fin _) :=
        head.toVocabAttentionLayer.val ∘ head.ffn
      have hv_cont : Continuous vMap :=
        head.toVocabAttentionLayer.continuous_val.comp head.continuous_ffn
      obtain ⟨δ₀, hδ₀_pos, hball⟩ :=
        Metric.continuousAt_iff.mp hv_cont.continuousAt (δ / 2) (half_pos hδ)
      filter_upwards [Filter.eventually_ge_atTop 1, hY δ₀ hδ₀_pos] with n hn1 hnY i
      have hn : 0 < n := hn1
      have hw_sum : ∑ j : Fin n, head.attnWeights (Y n) i j = 1 :=
        sum_softmaxTemp hn head.θ (head.logits (Y n) i)
      have hsub :
          head.eval (Y n) i - vMap z₀ =
            ∑ j : Fin n, head.attnWeights (Y n) i j • (vMap (Y n j) - vMap z₀) := by
        rw [BertLayer.eval_apply]
        change (∑ j : Fin n, head.attnWeights (Y n) i j • vMap (Y n j)) - vMap z₀ = _
        conv_lhs => rhs; rw [← one_smul ℝ (vMap z₀), ← hw_sum, Finset.sum_smul]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
      have hterm_le : ∀ j : Fin n,
          ‖head.attnWeights (Y n) i j • (vMap (Y n j) - vMap z₀)‖ ≤
            head.attnWeights (Y n) i j * (δ / 2) := fun j ↦ by
        have hw_nn : 0 ≤ head.attnWeights (Y n) i j :=
          softmaxTemp_nonneg head.θ (head.logits (Y n) i) j
        have hdist : ‖vMap (Y n j) - vMap z₀‖ < δ / 2 := by
          simpa [dist_eq_norm] using hball (by simpa [dist_eq_norm] using hnY j)
        rw [norm_smul, Real.norm_of_nonneg hw_nn]
        exact mul_le_mul_of_nonneg_left hdist.le hw_nn
      calc
        ‖head.eval (Y n) i - vMap z₀‖
          = ‖∑ j : Fin n, head.attnWeights (Y n) i j • (vMap (Y n j) - vMap z₀)‖ := by
              rw [hsub]
        _ ≤ ∑ j : Fin n, ‖head.attnWeights (Y n) i j • (vMap (Y n j) - vMap z₀)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j : Fin n, head.attnWeights (Y n) i j * (δ / 2) :=
              Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = δ / 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
        _ < δ := half_lt_self hδ

/-- **End-to-end multi-layer BERT misclassification**: for any nonempty `BertStack` (`cons head
tail`) of arbitrary depth and continuous readout `headMLP` with no tie at `(cons head
tail).evalPoint v_b`, either constant `v_b` sequences are misclassified into `c_a` for all `n > 0`,
or two-point sequences `(v_a, v_b, ..., v_b)` are misclassified into `c_b` at every token position
`r` for all sufficiently large `n ≥ N`. -/
theorem bertStack_misclassification_of_finite_vocab {dIn dMid dEmb K : ℕ}
    (head : BertLayer dIn dMid) (tail : BertStack dMid dEmb)
    (headMLP : EuclideanSpace ℝ (Fin dEmb) → EuclideanSpace ℝ (Fin K)) (hhead : Continuous headMLP)
    (v_a v_b : EuclideanSpace ℝ (Fin dIn)) (c_a c_b : Fin K)
    (htie :
      headMLP ((BertStack.cons head tail).evalPoint v_b) c_a ≠
        headMLP ((BertStack.cons head tail).evalPoint v_b) c_b) :
    let S := BertStack.cons head tail
    ∃ N : ℕ, 0 < N ∧
      ((∀ (n : ℕ), 0 < n → ∀ (r : Fin n),
          let X_b : Fin n → EuclideanSpace ℝ (Fin dIn) := fun _ ↦ v_b
          headMLP (S.eval X_b r) c_b < headMLP (S.eval X_b r) c_a) ∨
       (∀ (n : ℕ) (hn : 0 < n), N ≤ n →
          ∀ (X_a : Fin n → EuclideanSpace ℝ (Fin dIn)), X_a ⟨0, hn⟩ = v_a →
            (∀ j : Fin n, j ≠ ⟨0, hn⟩ → X_a j = v_b) →
            ∀ r : Fin n, headMLP (S.eval X_a r) c_a < headMLP (S.eval X_a r) c_b)) := by
  intro S
  rcases lt_or_gt_of_ne htie with hlt | hgt
  · obtain ⟨η, hη, hball⟩ := headMLP_lt_of_norm_sub_lt hhead hlt
    let u_a := WithLp.toLp 2 (head.valProj.mulVec (head.ffn v_a).ofLp)
    let u_b := WithLp.toLp 2 (head.valProj.mulVec (head.ffn v_b).ofLp)
    let q_a := WithLp.toLp 2 (head.queryProj.mulVec (head.ffn v_a).ofLp)
    let q_b := WithLp.toLp 2 (head.queryProj.mulVec (head.ffn v_b).ofLp)
    let k_a := WithLp.toLp 2 (head.keyProj.mulVec (head.ffn v_a).ofLp)
    let k_b := WithLp.toLp 2 (head.keyProj.mulVec (head.ffn v_b).ofLp)
    let m_lo : ℝ :=
      min (min (@inner ℝ _ _ q_a k_a) (@inner ℝ _ _ q_a k_b))
        (min (@inner ℝ _ _ q_b k_a) (@inner ℝ _ _ q_b k_b))
    let M_hi : ℝ :=
      max (max (@inner ℝ _ _ q_a k_a) (@inner ℝ _ _ q_a k_b))
        (max (@inner ℝ _ _ q_b k_a) (@inner ℝ _ _ q_b k_b))
    let canonicalXa : (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin dIn) := fun n j ↦
      if j.val = 0 then v_a else v_b
    have hfirst_conv :
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
          ∀ i : Fin n, ‖head.eval (canonicalXa n) i - u_b‖ < δ := by
      intro δ hδ
      set B_const : ℝ := Real.exp ((M_hi - m_lo) / head.θ) * (‖u_a - u_b‖ + 1)
      have hB_pos : 0 < B_const := mul_pos (Real.exp_pos _) (by positivity)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B_const / δ)
      filter_upwards [Filter.eventually_ge_atTop (max N₁ 1)] with n hn_max i
      have hn : 0 < n := (le_max_right N₁ 1).trans hn_max
      have ha0 : canonicalXa n ⟨0, hn⟩ = v_a := by simp [canonicalXa]
      have harest : ∀ j : Fin n, j ≠ ⟨0, hn⟩ → canonicalXa n j = v_b := fun j hj ↦ by
        have hjv : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
        simp [canonicalXa, hjv]
      have he_bounds : ∀ j : Fin n,
          m_lo ≤ head.logits (canonicalXa n) i j ∧
            head.logits (canonicalXa n) i j ≤ M_hi := fun j ↦ by
        rw [BertLayer.logits_apply]
        dsimp only [canonicalXa]
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · simp only [hi, hj, ↓reduceIte]
          exact ⟨(min_le_left _ _).trans (min_le_left _ _),
            (le_max_left _ _).trans (le_max_left _ _)⟩
        · simp only [hi, hj, ↓reduceIte]
          exact ⟨(min_le_left _ _).trans (min_le_right _ _),
            (le_max_right _ _).trans (le_max_left _ _)⟩
        · simp only [hi, hj, ↓reduceIte]
          exact ⟨(min_le_right _ _).trans (min_le_left _ _),
            (le_max_left _ _).trans (le_max_right _ _)⟩
        · simp only [hi, hj, ↓reduceIte]
          exact ⟨(min_le_right _ _).trans (min_le_right _ _),
            (le_max_right _ _).trans (le_max_right _ _)⟩
      have hw_le : head.attnWeights (canonicalXa n) i ⟨0, hn⟩ ≤
          (1 / (n : ℝ)) * Real.exp ((M_hi - m_lo) / head.θ) :=
        softmaxTemp_le_inv_mul_exp hn head.θ_pos he_bounds ⟨0, hn⟩
      have hw_nn : 0 ≤ head.attnWeights (canonicalXa n) i ⟨0, hn⟩ :=
        softmaxTemp_nonneg head.θ _ ⟨0, hn⟩
      have hw_sum : ∑ j : Fin n, head.attnWeights (canonicalXa n) i j = 1 :=
        sum_softmaxTemp hn head.θ _
      have htwo := sum_smul_twoPoint_eq ⟨0, hn⟩ (head.attnWeights (canonicalXa n) i) hw_sum
        (fun j ↦ WithLp.toLp 2 (head.valProj.mulVec (head.ffn (canonicalXa n j)).ofLp))
        u_a u_b (by rw [ha0]) (fun j hj ↦ by rw [harest j hj])
      have hsub : head.eval (canonicalXa n) i - u_b =
          head.attnWeights (canonicalXa n) i ⟨0, hn⟩ • (u_a - u_b) := by
        rw [BertLayer.eval_apply, htwo]
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg hw_nn]
      have hprod :
          head.attnWeights (canonicalXa n) i ⟨0, hn⟩ * ‖u_a - u_b‖ ≤ B_const / (n : ℝ) := by
        calc
          head.attnWeights (canonicalXa n) i ⟨0, hn⟩ * ‖u_a - u_b‖
            ≤ ((1 / (n : ℝ)) * Real.exp ((M_hi - m_lo) / head.θ)) * (‖u_a - u_b‖ + 1) :=
              mul_le_mul hw_le (by linarith) (norm_nonneg _) (by positivity)
          _ = B_const / (n : ℝ) := by dsimp [B_const]; ring
      have hlt_n : B_const / δ < (n : ℝ) :=
        hN₁.trans_le (Nat.cast_le.mpr ((le_max_left N₁ 1).trans hn_max))
      have hB_lt : B_const / (n : ℝ) < δ := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
        have h1 := (div_lt_iff₀ hδ).mp hlt_n
        linarith
      exact hprod.trans_lt hB_lt
    have htail_ev := bertStack_eventually_norm_eval_sub_lt tail u_b
      (fun n ↦ head.eval (canonicalXa n)) hfirst_conv η hη
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp htail_ev
    refine ⟨max N₀ 1, by positivity, Or.inr fun n hn hNn X_a ha0 harest r ↦ ?_⟩
    have hX_eq : X_a = canonicalXa n := by
      ext j c
      by_cases hj : j = ⟨0, hn⟩
      · subst hj
        simp [ha0, canonicalXa]
      · have hjv : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
        simp [harest j hj, canonicalXa, hjv]
    rw [hX_eq]
    have hnorm := hN₀ n ((le_max_left N₀ 1).trans hNn) r
    exact hball (S.eval (canonicalXa n) r) hnorm
  · refine ⟨1, zero_lt_one, Or.inl fun n hn r ↦ ?_⟩
    intro X_b
    change headMLP (S.eval (fun _ : Fin n ↦ v_b) r) c_b <
      headMLP (S.eval (fun _ : Fin n ↦ v_b) r) c_a
    rw [BertStack.eval_const hn S v_b]
    exact hgt

/-- Causally masked evaluation of a `BertLayer` (GPT-style decoder self-attention without residual
connections). -/
noncomputable def BertLayer.evalCausal {dIn dOut n : ℕ} (B : BertLayer dIn dOut)
    (h : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : EuclideanSpace ℝ (Fin dOut) :=
  B.toVocabAttentionLayer.eval
    (causalAttentionWeights B.θ
      (fun r ↦ WithLp.toLp 2 (B.queryProj.mulVec (B.ffn (h r)).ofLp))
      (fun c ↦ WithLp.toLp 2 (B.keyProj.mulVec (B.ffn (h c)).ofLp)))
    h i

/-- Causally masked evaluation of a multi-layer `BertStack`. -/
noncomputable def BertStack.evalCausal : {dIn dOut : ℕ} → BertStack dIn dOut →
    {n : ℕ} → (Fin n → EuclideanSpace ℝ (Fin dIn)) → Fin n → EuclideanSpace ℝ (Fin dOut)
  | _, _, .nil => fun h ↦ h
  | _, _, .cons head tail => fun h ↦ tail.evalCausal (head.evalCausal h)

/-- Convert a `BertStack` into its underlying `VocabAttentionStack`. -/
def BertStack.toVocabAttentionStack : {dIn dOut : ℕ} → BertStack dIn dOut →
    VocabAttentionStack dIn dOut
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons head.toVocabAttentionLayer tail.toVocabAttentionStack

/-- On any constant sequence `fun _ ↦ z`, causally masked `BertStack.evalCausal` coincides with
`fun _ ↦ S.evalPoint z`. -/
theorem BertStack.evalCausal_const :
    ∀ {dIn dOut n : ℕ} (S : BertStack dIn dOut) (z : EuclideanSpace ℝ (Fin dIn)),
      S.evalCausal (fun _ : Fin n ↦ z) = fun _ ↦ S.evalPoint z
  | _, _, _, .nil, _ => rfl
  | _, _, n, .cons head tail, z => by
      have hhead :
          head.evalCausal (fun _ : Fin n ↦ z) =
            fun _ ↦ WithLp.toLp 2 (head.valProj.mulVec (head.ffn z).ofLp) := by
        ext i c
        simp only [BertLayer.evalCausal, VocabAttentionLayer.eval_apply,
          BertLayer.toVocabAttentionLayer_ffn, BertLayer.toVocabAttentionLayer_val]
        rw [← Finset.sum_smul, sum_causalAttentionWeights, one_smul]
      change tail.evalCausal (head.evalCausal (fun _ : Fin n ↦ z)) = _
      rw [hhead, BertStack.evalCausal_const tail]
      rfl

/-- **Multi-layer GPT causal prefix invariance**: across any depth of causally masked layers, if
`X_a` and `X_b` agree on all non-final positions `j < n - 1`, then `S.evalCausal X_a` and
`S.evalCausal X_b` agree at every non-final position `i < n - 1`. -/
theorem BertStack.evalCausal_prefix_eq :
    ∀ {dIn dOut n : ℕ} (S : BertStack dIn dOut)
      {v_b : EuclideanSpace ℝ (Fin dIn)}
      {X_a X_b : Fin n → EuclideanSpace ℝ (Fin dIn)},
      (∀ j : Fin n, j.val < n - 1 → X_a j = v_b) →
      (∀ j : Fin n, X_b j = v_b) →
      ∀ {i : Fin n}, i.val < n - 1 → S.evalCausal X_a i = S.evalCausal X_b i
  | _, _, _, .nil, _, X_a, X_b, ha_init, hb, i, hi => by
      change X_a i = X_b i
      rw [ha_init i hi, hb i]
  | _, _, n, .cons head tail, v_b, X_a, X_b, ha_init, hb, i, hi => by
      have hhead_b :
          head.evalCausal X_b =
            fun _ ↦ WithLp.toLp 2 (head.valProj.mulVec (head.ffn v_b).ofLp) := by
        rw [show X_b = fun _ ↦ v_b from funext hb]
        exact BertStack.evalCausal_const (.cons head .nil) v_b
      have hhead_pref : ∀ j : Fin n, j.val < n - 1 →
          head.evalCausal X_a j =
            WithLp.toLp 2 (head.valProj.mulVec (head.ffn v_b).ofLp) := fun j hj ↦ by
        have h1 := gpt_causal_prefix_eq head.toVocabAttentionLayer
          (fun x ↦ WithLp.toLp 2 (head.queryProj.mulVec (head.ffn x).ofLp))
          (fun x ↦ WithLp.toLp 2 (head.keyProj.mulVec (head.ffn x).ofLp))
          head.θ ha_init hb hj
        change head.evalCausal X_a j = head.evalCausal X_b j at h1
        rw [h1, hhead_b]
      exact BertStack.evalCausal_prefix_eq tail hhead_pref (fun j ↦ congrFun hhead_b j) hi

private lemma exists_compact_mem_bertStack_evalCausal :
    ∀ {dIn dOut : ℕ} (S : BertStack dIn dOut)
      {C : Set (EuclideanSpace ℝ (Fin dIn))}, IsCompact C →
      ∃ C' : Set (EuclideanSpace ℝ (Fin dOut)), IsCompact C' ∧
        ∀ (n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin dIn)), (∀ j, X j ∈ C) →
          ∀ j : Fin n, S.evalCausal X j ∈ C'
  | _, _, .nil, C, hC => ⟨C, hC, fun _ _ hX j ↦ hX j⟩
  | _, _, .cons head tail, C, hC => by
      obtain ⟨C₁, hC₁, hhead_mem⟩ :=
        exists_compact_mem_vocabAttentionStack
          (VocabAttentionStack.cons head.toVocabAttentionLayer .nil) hC
      obtain ⟨C', hC', htail_mem⟩ := exists_compact_mem_bertStack_evalCausal tail hC₁
      refine ⟨C', hC', fun n X hX j ↦ htail_mem n (head.evalCausal X) (fun r ↦ ?_) j⟩
      let α : Fin 1 → Fin n → Fin n → ℝ := fun _ ↦
        causalAttentionWeights head.θ
          (fun u ↦ WithLp.toLp 2 (head.queryProj.mulVec (head.ffn (X u)).ofLp))
          (fun v ↦ WithLp.toLp 2 (head.keyProj.mulVec (head.ffn (X v)).ofLp))
      exact hhead_mem n X hX α
        (fun _ u v ↦ causalAttentionWeights_nonneg _ _ _ u v)
        (fun _ u ↦ sum_causalAttentionWeights _ _ _ u) r

/-- **End-to-end multi-layer GPT causal misclassification**: for any causal prefix stack
`initStack : BertStack dIn dMid` followed by a final causal layer `lastLayer : BertLayer dMid dEmb`
and continuous final-token readout `headMLP` over a finite vocabulary `V` (`v_a, v_b ∈ V`) with no
tie at the constant-`v_b` representation, either constant `v_b` sequences are misclassified into
`c_a` for all `n > 0`, or suffix-outlier sequences `(v_b, ..., v_b, v_a)` are misclassified into
`c_b` at the final token `⟨n - 1, _⟩` for all sufficiently large `n ≥ N`. -/
theorem bertStack_causal_misclassification_of_finite_vocab {dIn dMid dEmb K : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin dIn)))
    {v_a v_b : EuclideanSpace ℝ (Fin dIn)} (hva : v_a ∈ V) (hvb : v_b ∈ V)
    (initStack : BertStack dIn dMid) (lastLayer : BertLayer dMid dEmb)
    (headMLP : EuclideanSpace ℝ (Fin dEmb) → EuclideanSpace ℝ (Fin K)) (hhead : Continuous headMLP)
    (c_a c_b : Fin K)
    (htie :
      headMLP ((BertStack.cons lastLayer .nil).evalPoint (initStack.evalPoint v_b)) c_a ≠
        headMLP ((BertStack.cons lastLayer .nil).evalPoint (initStack.evalPoint v_b)) c_b) :
    ∃ N : ℕ, 0 < N ∧
      ((∀ (n : ℕ) (hn : 0 < n),
          let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          let X_b : Fin n → EuclideanSpace ℝ (Fin dIn) := fun _ ↦ v_b
          headMLP (lastLayer.evalCausal (initStack.evalCausal X_b) iLast) c_b <
            headMLP (lastLayer.evalCausal (initStack.evalCausal X_b) iLast) c_a) ∨
       (∀ (n : ℕ) (hn : 0 < n), N ≤ n →
          ∀ (X_a : Fin n → EuclideanSpace ℝ (Fin dIn)),
            (∀ j : Fin n, j.val < n - 1 → X_a j = v_b) →
            X_a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = v_a →
            let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            headMLP (lastLayer.evalCausal (initStack.evalCausal X_a) iLast) c_a <
              headMLP (lastLayer.evalCausal (initStack.evalCausal X_a) iLast) c_b)) := by
  let z_b : EuclideanSpace ℝ (Fin dMid) := initStack.evalPoint v_b
  let u_b : EuclideanSpace ℝ (Fin dEmb) :=
    WithLp.toLp 2 (lastLayer.valProj.mulVec (lastLayer.ffn z_b).ofLp)
  have hu_b_eq : (BertStack.cons lastLayer .nil).evalPoint (initStack.evalPoint v_b) = u_b := rfl
  rw [hu_b_eq] at htie
  rcases lt_or_gt_of_ne htie with hlt | hgt
  · obtain ⟨η, hη, hball⟩ := headMLP_lt_of_norm_sub_lt hhead hlt
    obtain ⟨C_mid, hC_mid, hmem_mid⟩ :=
      exists_compact_mem_bertStack_evalCausal initStack V.finite_toSet.isCompact
    let qMap : EuclideanSpace ℝ (Fin dMid) → EuclideanSpace ℝ (Fin lastLayer.dKey) :=
      fun z ↦ WithLp.toLp 2 (lastLayer.queryProj.mulVec (lastLayer.ffn z).ofLp)
    let kMap : EuclideanSpace ℝ (Fin dMid) → EuclideanSpace ℝ (Fin lastLayer.dKey) :=
      fun z ↦ WithLp.toLp 2 (lastLayer.keyProj.mulVec (lastLayer.ffn z).ofLp)
    let vMap : EuclideanSpace ℝ (Fin dMid) → EuclideanSpace ℝ (Fin dEmb) :=
      lastLayer.toVocabAttentionLayer.val ∘ lastLayer.ffn
    have hq_cont : Continuous qMap :=
      (PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp
        (continuous_const.matrix_mulVec
          ((PiLp.continuous_ofLp 2 fun _ ↦ ℝ).comp lastLayer.continuous_ffn))
    have hk_cont : Continuous kMap :=
      (PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp
        (continuous_const.matrix_mulVec
          ((PiLp.continuous_ofLp 2 fun _ ↦ ℝ).comp lastLayer.continuous_ffn))
    have hv_cont : Continuous vMap :=
      lastLayer.toVocabAttentionLayer.continuous_val.comp lastLayer.continuous_ffn
    let S_log : Set ℝ :=
      (fun p : EuclideanSpace ℝ (Fin dMid) × EuclideanSpace ℝ (Fin dMid) ↦
        @inner ℝ _ _ (qMap p.1) (kMap p.2)) '' (C_mid ×ˢ C_mid)
    have hS_log : IsCompact S_log :=
      (hC_mid.prod hC_mid).image
        (continuous_inner.comp ((hq_cont.comp continuous_fst).prodMk (hk_cont.comp continuous_snd)))
    obtain ⟨M_hi, hM_hi⟩ := hS_log.bddAbove
    obtain ⟨m_lo, hm_lo⟩ := hS_log.bddBelow
    have hD_comp : IsCompact ((fun z ↦ ‖vMap z - u_b‖) '' C_mid) :=
      hC_mid.image (hv_cont.sub continuous_const).norm
    obtain ⟨B_v, hB_v⟩ := hD_comp.bddAbove
    have hzb_mem : z_b ∈ C_mid := by
      have hm := hmem_mid 1 (fun _ ↦ v_b) (fun _ ↦ hvb) ⟨0, zero_lt_one⟩
      rwa [BertStack.evalCausal_const initStack v_b] at hm
    have hBv_nn : 0 ≤ B_v := (norm_nonneg _).trans (hB_v ⟨z_b, hzb_mem, rfl⟩)
    set C_num : ℝ := Real.exp ((M_hi - m_lo) / lastLayer.θ) * (B_v + 1)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (C_num / η)
    have hN_pos : 0 < N :=
      Nat.cast_pos.mp ((div_pos (mul_pos (Real.exp_pos _) (by linarith)) hη).trans hN_gt)
    refine ⟨N, hN_pos, Or.inr fun n hn hNn X_a ha_init ha_last ↦ ?_⟩
    intro iLast
    have hX_mem : ∀ j : Fin n, X_a j ∈ V := fun j ↦ by
      by_cases hj : j = iLast
      · rw [hj, ha_last]
        exact hva
      · have hj_lt : j.val < n - 1 := by
          have hne : j.val ≠ n - 1 := fun heq ↦ hj (Fin.ext heq)
          omega
        rw [ha_init j hj_lt]
        exact hvb
    let Z_a := initStack.evalCausal X_a
    have hZa_mem : ∀ j : Fin n, Z_a j ∈ C_mid := hmem_mid n X_a hX_mem
    have hZa_pref : ∀ j : Fin n, j ≠ iLast → Z_a j = z_b := fun j hj ↦ by
      have hj_lt : j.val < n - 1 := by
        have hne : j.val ≠ n - 1 := fun heq ↦ hj (Fin.ext heq)
        omega
      have h1 := BertStack.evalCausal_prefix_eq initStack ha_init
        (fun _ : Fin n ↦ rfl) hj_lt
      rwa [BertStack.evalCausal_const initStack v_b] at h1
    have hw_last :
        causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast =
          softmaxTemp lastLayer.θ (fun j ↦ @inner ℝ _ _ (qMap (Z_a iLast)) (kMap (Z_a j))) :=
      causalLastSoftmaxTemp_eq_softmaxTemp hn lastLayer.θ _
    have he_bounds : ∀ j : Fin n,
        m_lo ≤ @inner ℝ _ _ (qMap (Z_a iLast)) (kMap (Z_a j)) ∧
          @inner ℝ _ _ (qMap (Z_a iLast)) (kMap (Z_a j)) ≤ M_hi := fun j ↦
      ⟨hm_lo ⟨(Z_a iLast, Z_a j), ⟨hZa_mem iLast, hZa_mem j⟩, rfl⟩,
       hM_hi ⟨(Z_a iLast, Z_a j), ⟨hZa_mem iLast, hZa_mem j⟩, rfl⟩⟩
    have hα_le :
        causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast iLast ≤
          (1 / (n : ℝ)) * Real.exp ((M_hi - m_lo) / lastLayer.θ) := by
      rw [hw_last]
      exact softmaxTemp_le_inv_mul_exp hn lastLayer.θ_pos he_bounds iLast
    have hα_nn : 0 ≤ causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast iLast :=
      causalAttentionWeights_nonneg _ _ _ iLast iLast
    have hw_sum : ∑ j : Fin n,
        causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast j = 1 :=
      sum_causalAttentionWeights _ _ _ iLast
    have htwo := sum_smul_twoPoint_eq iLast
      (causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast) hw_sum
      (fun j ↦ vMap (Z_a j)) (vMap (Z_a iLast)) u_b rfl
      (fun j hj ↦ by
        rw [hZa_pref j hj]
        exact lastLayer.toVocabAttentionLayer_val (lastLayer.ffn z_b))
    have hsub :
        lastLayer.evalCausal Z_a iLast - u_b =
          causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast iLast •
            (vMap (Z_a iLast) - u_b) := by
      change (∑ j : Fin n,
          causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast j • vMap (Z_a j)) -
        u_b = _
      rw [htwo]
      module
    have hnorm : ‖lastLayer.evalCausal Z_a iLast - u_b‖ < η := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hα_nn]
      have hv_le : ‖vMap (Z_a iLast) - u_b‖ ≤ B_v + 1 :=
        (hB_v ⟨Z_a iLast, hZa_mem iLast, rfl⟩).trans (by linarith)
      have hprod :
          causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast iLast *
            ‖vMap (Z_a iLast) - u_b‖ ≤ C_num / (n : ℝ) := by
        calc
          causalAttentionWeights lastLayer.θ (qMap ∘ Z_a) (kMap ∘ Z_a) iLast iLast *
              ‖vMap (Z_a iLast) - u_b‖
            ≤ ((1 / (n : ℝ)) * Real.exp ((M_hi - m_lo) / lastLayer.θ)) * (B_v + 1) :=
              mul_le_mul hα_le hv_le (norm_nonneg _) (by positivity)
          _ = C_num / (n : ℝ) := by dsimp [C_num]; ring
      have hn_lt : C_num / η < (n : ℝ) := hN_gt.trans_le (Nat.cast_le.mpr hNn)
      have hdiv_lt : C_num / (n : ℝ) < η := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
        have h1 := (div_lt_iff₀ hη).mp hn_lt
        linarith
      exact hprod.trans_lt hdiv_lt
    exact hball (lastLayer.evalCausal Z_a iLast) hnorm
  · refine ⟨1, zero_lt_one, Or.inl fun n hn ↦ ?_⟩
    intro iLast X_b
    change headMLP (lastLayer.evalCausal (initStack.evalCausal (fun _ : Fin n ↦ v_b)) iLast) c_b <
      headMLP (lastLayer.evalCausal (initStack.evalCausal (fun _ : Fin n ↦ v_b)) iLast) c_a
    have hc := BertStack.evalCausal_const (BertStack.cons lastLayer .nil) z_b (n := n)
    rw [BertStack.evalCausal_const initStack v_b]
    have hlast : lastLayer.evalCausal (fun _ : Fin n ↦ z_b) iLast = u_b :=
      congrFun hc iLast
    rw [hlast]
    exact hgt

end AppendixBRemark2

/-! ### 2. $\Theta(\log n / n)$ Decay and Impossibility in Vocabulary Transformers -/

section AppendixBRemark3

/-- Any sequence `f : ℕ → ℝ` with `f =O[atTop] (fun n ↦ Real.log n / n)` converges to `0`. -/
theorem tendsto_zero_of_isBigO_log_div {f : ℕ → ℝ}
    (hf : f =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x ↦ by simp
  exact hf.trans_tendsto (hreal.comp tendsto_natCast_atTop_atTop)

/-- **Misclassification under $O(\log n / n)$ decay**: if
`α₀ =O[atTop] (fun n ↦ Real.log n / n)`, then eventually `|α₀ n| < ε` and any tie-free
continuous readout head exhibits the misclassification dichotomy. -/
theorem singleHead_failure_of_isBigO_log_div {dEmb K : ℕ} {α₀ : ℕ → ℝ}
    (hO : α₀ =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)))
    (u_a u_b : EuclideanSpace ℝ (Fin dEmb))
    (headMLP : EuclideanSpace ℝ (Fin dEmb) → EuclideanSpace ℝ (Fin K)) (hhead : Continuous headMLP)
    (c_a c_b : Fin K) (htie : headMLP u_b c_a ≠ headMLP u_b c_b) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, |α₀ n| < ε) ∧
      ∃ N : ℕ, 0 < N ∧
        ((∀ n : ℕ, 0 < n → ∀ β : Fin n → ℝ,
            (∀ i, 0 ≤ β i) → ∑ i : Fin n, β i = 1 →
            headMLP (∑ i : Fin n, β i • u_b) c_b < headMLP (∑ i : Fin n, β i • u_b) c_a) ∨
         (∀ n ≥ N,
            headMLP (α₀ n • u_a + (1 - α₀ n) • u_b) c_a <
              headMLP (α₀ n • u_a + (1 - α₀ n) • u_b) c_b)) := by
  have hlim := tendsto_zero_of_isBigO_log_div hO
  have heps : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, |α₀ n| < ε := fun ε hε ↦ by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hlim) ε hε
  refine ⟨heps, ?_⟩
  rcases lt_or_gt_of_ne htie with hlt | hgt
  · obtain ⟨η, hη, hball⟩ := headMLP_lt_of_norm_sub_lt hhead hlt
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp (heps (η / (‖u_a - u_b‖ + 1)) (div_pos hη (by positivity)))
    refine ⟨max N₀ 1, by positivity, Or.inr fun n hn ↦ ?_⟩
    have hα_lt := hN₀ n ((le_max_left _ _).trans hn)
    have hsub : (α₀ n • u_a + (1 - α₀ n) • u_b) - u_b = α₀ n • (u_a - u_b) := by module
    have hnorm : ‖(α₀ n • u_a + (1 - α₀ n) • u_b) - u_b‖ < η := by
      rw [hsub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (by linarith : ‖u_a - u_b‖ ≤ ‖u_a - u_b‖ + 1)
        (abs_nonneg (α₀ n))).trans_lt ((lt_div_iff₀ (by positivity)).mp hα_lt)
    exact hball (α₀ n • u_a + (1 - α₀ n) • u_b) hnorm
  · refine ⟨1, zero_lt_one, Or.inl fun n _ β _ hβ1 ↦ ?_⟩
    rw [← Finset.sum_smul, hβ1, one_smul]; exact hgt

/-- **Impossibility of $\Theta(\log n / n)$ decay in vocabulary-based Transformers**: in any
`VocabAttentionStack` over a finite vocabulary `V`, `softmaxTemp θ (e n) k`
cannot be `Θ(Real.log n / n)`. -/
theorem not_isTheta_log_div_of_finite_vocab {m dimK : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin m))) (queryNet keyNet : VocabAttentionStack m dimK)
    {θ : ℝ} (hθ : 0 < θ) (X : (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin m)) (hX : ∀ n j, X n j ∈ V)
    (αQ : (n : ℕ) → Fin queryNet.depth → Fin n → Fin n → ℝ)
    (hαQ0 : ∀ n i r c, 0 ≤ αQ n i r c) (hαQ1 : ∀ n i r, ∑ c, αQ n i r c = 1)
    (αK : (n : ℕ) → Fin keyNet.depth → Fin n → Fin n → ℝ)
    (hαK0 : ∀ n i r c, 0 ≤ αK n i r c) (hαK1 : ∀ n i r, ∑ c, αK n i r c = 1)
    (qIdx keyIdx : (n : ℕ) → 0 < n → Fin n) :
    let e : (n : ℕ) → 0 < n → Fin n → ℝ := fun n hn j ↦
      @inner ℝ _ _ (queryNet.eval (αQ n) (X n) (qIdx n hn)) (keyNet.eval (αK n) (X n) j)
    let α : ℕ → ℝ := fun n ↦
      if hn : 0 < n then softmaxTemp θ (e n hn) (keyIdx n hn) else 0
    (∀ c : ℝ, 0 < c → ¬ (∀ᶠ n : ℕ in Filter.atTop,
        c * (Real.log (n : ℝ) / (n : ℝ)) ≤ α n)) ∧
      ¬ Asymptotics.IsTheta Filter.atTop α (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) := by
  intro e α
  obtain ⟨CQ, hCQ, hQ⟩ := exists_compact_mem_vocabAttentionStack queryNet V.finite_toSet.isCompact
  obtain ⟨CK, hCK, hK⟩ := exists_compact_mem_vocabAttentionStack keyNet V.finite_toSet.isCompact
  let S : Set ℝ := (fun p : EuclideanSpace ℝ (Fin dimK) × EuclideanSpace ℝ (Fin dimK) ↦
    @inner ℝ _ _ p.1 p.2) '' (CQ ×ˢ CK)
  have hS : IsCompact S := (hCQ.prod hCK).image continuous_inner
  obtain ⟨M_hi, hM_hi⟩ := hS.bddAbove; obtain ⟨m_lo, hm_lo⟩ := hS.bddBelow
  have hnot_ev : ∀ c : ℝ, 0 < c → ¬ (∀ᶠ n : ℕ in Filter.atTop,
      c * (Real.log (n : ℝ) / (n : ℝ)) ≤ α n) := by
    intro c hc hev
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    set B : ℝ := Real.exp ((M_hi - m_lo) / θ) / c
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.exp B)
    set n : ℕ := max (max N₀ N₁) 2
    have hn_pos : 0 < n := by omega
    have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hlow :
        c * (Real.log (n : ℝ) / (n : ℝ)) ≤ softmaxTemp θ (e n hn_pos) (keyIdx n hn_pos) := by
      have h := hN₀ n ((le_max_left _ _).trans (le_max_left _ _))
      dsimp only [α] at h
      rwa [dite_eq_left hn_pos] at h
    have he_bounds : ∀ r : Fin n, m_lo ≤ e n hn_pos r ∧ e n hn_pos r ≤ M_hi := fun r ↦ by
      have hrS : e n hn_pos r ∈ S :=
        ⟨(queryNet.eval (αQ n) (X n) (qIdx n hn_pos), keyNet.eval (αK n) (X n) r),
          ⟨hQ n (X n) (hX n) (αQ n) (hαQ0 n) (hαQ1 n) (qIdx n hn_pos),
           hK n (X n) (hX n) (αK n) (hαK0 n) (hαK1 n) r⟩, rfl⟩
      exact ⟨hm_lo hrS, hM_hi hrS⟩
    have hup := softmaxTemp_le_inv_mul_exp hn_pos hθ he_bounds (keyIdx n hn_pos)
    have hlog_le : Real.log (n : ℝ) ≤ B := by
      have hmul_n : c * Real.log (n : ℝ) ≤ Real.exp ((M_hi - m_lo) / θ) := calc
        c * Real.log (n : ℝ)
          = (c * (Real.log (n : ℝ) / (n : ℝ))) * (n : ℝ) := by field_simp [hn_real_pos.ne']
        _ ≤ softmaxTemp θ (e n hn_pos) (keyIdx n hn_pos) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hlow hn_real_pos.le
        _ ≤ ((1 / (n : ℝ)) * Real.exp ((M_hi - m_lo) / θ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hup hn_real_pos.le
        _ = Real.exp ((M_hi - m_lo) / θ) := by field_simp [hn_real_pos.ne']
      rwa [le_div_iff₀ hc, mul_comm]
    have hB_lt_log : B < Real.log (n : ℝ) := by
      rw [← Real.log_exp B]
      exact Real.log_lt_log (Real.exp_pos B)
        (hN₁.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _))))
    linarith
  refine ⟨hnot_ev, fun htheta ↦ ?_⟩
  obtain ⟨C, hC_pos, hC_bound⟩ := htheta.2.exists_pos
  refine hnot_ev C⁻¹ (inv_pos.mpr hC_pos) ?_
  filter_upwards [hC_bound.bound, Filter.eventually_ge_atTop 1] with n hn_bound hn1
  have hn_pos : 0 < n := hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn1)) (by positivity)
  have hα_nn : 0 ≤ α n := by
    dsimp only [α]
    rw [dite_eq_left hn_pos]
    exact softmaxTemp_nonneg θ (e n hn_pos) (keyIdx n hn_pos)
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hα_nn] at hn_bound
  rwa [inv_mul_le_iff₀ hC_pos]

end AppendixBRemark3

end Papers.arxiv_2410_01104
