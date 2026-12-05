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

public import PaperLib.Computability.CommunicationComplexity.SetDisjointness
public import Papers.arxiv_2407_17686.Defs

/-!
# Communication-Protocol Reduction for $p$-Bit $1$-Layer Transformers

This module formalizes Yao's set-disjointness lower bound, the sequence-level $p$-bit $1$-layer
transformer carrier, the repeating set-disjointness motif sequence, and the deterministic
interactive communication protocol simulation for `arXiv:2407.17686v1` under standard Lean axioms:

1. **Yao's set-disjointness lower bound (`theorem_yao_lb`, `theorem_yao_lb_nonempty`)**: any
   $c$-bit deterministic two-party interactive protocol computing `setDisjointness n` satisfies
   $n \le c$, including when Alice's input is restricted to nonempty indicator vectors so that the
   empirical $k$-gram denominator in the reduction is strictly positive.
2. **Sequence-level $p$-bit $1$-layer transformer (`QuantizedOneLayerTransformer`,
   `QuantizedOneLayerTransformer.FitsInPBits`)**: causal multi-head relative-position self-attention
   with $p$-bit unsigned fixed-point unnormalized attention weights and projected value
   coordinates, coordinatewise layer normalization, two-matrix ReLU feed-forward network, residual
   connections, affine readout, and output map.
3. **Repeating motif reduction and communication protocol (`disjointnessSeq`,
   `condKGram_disjointnessSeq_one`, `exists_protocol_of_quantizedOneLayerTransformer`)**: for every
   Markov order $k \ge 2$, any $p$-bit $1$-layer transformer approximating `condKGram k` on ternary
   sequences of length $T$ (`m * (k + 1) + k ≤ T`) to additive error at most $1 / (3 T)$ induces an
   explicit $(2 p H + d p + 1)$-bit deterministic interactive protocol for set disjointness.

## Main declarations

- `Papers.arxiv_2407_17686.theorem_yao_lb`,
  `Papers.arxiv_2407_17686.theorem_yao_lb_nonempty`.
- `Papers.arxiv_2407_17686.QuantizedOneLayerTransformer`,
  `Papers.arxiv_2407_17686.QuantizedOneLayerTransformer.FitsInPBits`.
- `Papers.arxiv_2407_17686.disjointnessSeq`,
  `Papers.arxiv_2407_17686.mem_matchIndices_disjointnessSeq_iff`,
  `Papers.arxiv_2407_17686.matchIndices_disjointnessSeq_nonempty`,
  `Papers.arxiv_2407_17686.condKGram_disjointnessSeq_one`,
  `Papers.arxiv_2407_17686.exists_protocol_of_quantizedOneLayerTransformer`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `appendix.tex:673-675`: `theorem_yao_lb`, `theorem_yao_lb_nonempty`.
- `constant-depth.tex:193-199` and `appendix.tex:679-722`: `QuantizedOneLayerTransformer`,
  `QuantizedOneLayerTransformer.FitsInPBits`, `disjointnessSeq`,
  `mem_matchIndices_disjointnessSeq_iff`, `condKGram_disjointnessSeq_one`,
  `exists_protocol_of_quantizedOneLayerTransformer`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Part 1: Yao's Set-Disjointness Communication Lower Bound -/

/-- Yao's deterministic communication complexity lower bound: any `c`-bit deterministic two-party
interactive protocol computing `CommunicationComplexity.setDisjointness n` requires at least `n`
bits of communication. -/
theorem theorem_yao_lb {n c : ℕ}
    {P : CommunicationComplexity.InteractiveProtocol (Fin n → Bool) (Fin n → Bool) Bool c}
    (hP : P.Computes (CommunicationComplexity.setDisjointness n)) :
    n ≤ c :=
  P.le_of_computes_setDisjointness hP

/-- Nonempty-input strengthening of Yao's set-disjointness lower bound: when Alice's input is
restricted to nonempty indicator vectors `{a : Fin n → Bool // ∃ i, a i = true}`, any `c`-bit
deterministic interactive protocol computing `CommunicationComplexity.setDisjointness n` still
satisfies `n ≤ c`. -/
theorem theorem_yao_lb_nonempty {n c : ℕ}
    {P : CommunicationComplexity.InteractiveProtocol
      {a : Fin n → Bool // ∃ i, a i = true} (Fin n → Bool) Bool c}
    (hP : P.Computes (fun p ↦ CommunicationComplexity.setDisjointness n (p.1.1, p.2))) :
    n ≤ c :=
  P.le_of_computes_nonemptySetDisjointness hP

/-! ### Part 2: Sequence-Level $p$-Bit $1$-Layer Transformer -/

/-- A sequence-level $1$-layer transformer over alphabet `Fin S` with `H` causal relative-position
attention heads, embedding dimension `d`, layer normalization, two-matrix ReLU feed-forward
sublayer, affine readout, output map, and $p$-bit unsigned fixed-point quantization of per-token
unnormalized attention weights and projected value coordinates. -/
@[ext]
structure QuantizedOneLayerTransformer (S H d p : ℕ) where
  /-- Input token embedding $\mathrm{Emb} : \mathrm{Fin}\,S \to \mathbb{R}^d$. -/
  emb : Fin S → Fin d → ℝ
  /-- Parallel causal relative-position attention heads. -/
  heads : Fin H → RelPosHead d
  /-- Output projection matrix $\bm{W}_O \in \mathbb{R}^{d \times (H d)}$. -/
  wO : Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Unsigned $p$-bit fixed-point quantization of exponentiated pre-softmax scores per head. -/
  quantScoreExp : Fin H → ℝ → Fin (2 ^ p)
  /-- Unsigned $p$-bit fixed-point quantization of per-token projected value coordinates. -/
  quantValueCoord : Fin d → ℝ → Fin (2 ^ p)
  /-- Per-coordinate fixed-point dequantization offset in $\mathbb{R}^d$. -/
  valueZeroPt : Fin d → ℝ
  /-- Fixed-point dequantization scale factor for accumulated $p$-bit value coordinates. -/
  valueScale : ℝ
  /-- Coordinatewise layer normalization gain vector $\bm{\gamma} \in \mathbb{R}^d$. -/
  lnGain : Fin d → ℝ
  /-- Coordinatewise layer normalization bias vector $\bm{\beta} \in \mathbb{R}^d$. -/
  lnBias : Fin d → ℝ
  /-- Layer normalization variance stabilizer $\varepsilon \in \mathbb{R}$. -/
  lnEps : ℝ
  /-- First ReLU feed-forward weight matrix $\bm{W}_1 \in \mathbb{R}^{d \times d}$. -/
  ffnW1 : Matrix (Fin d) (Fin d) ℝ
  /-- Second ReLU feed-forward weight matrix $\bm{W}_2 \in \mathbb{R}^{d \times d}$. -/
  ffnW2 : Matrix (Fin d) (Fin d) ℝ
  /-- Final affine readout layer mapping $\mathbb{R}^d$ to $\mathbb{R}^S$. -/
  outLinear : NeuralNetwork.AffineLayer d S
  /-- Final output map $\mathbb{R}^S \to \mathbb{R}^S$ (covering both ReLU and softmax readouts). -/
  outAct : (Fin S → ℝ) → (Fin S → ℝ)

namespace QuantizedOneLayerTransformer

/-- Underlying multi-head attention sublayer bundling `M.heads` and `M.wO`. -/
def attnLayer {S H d p : ℕ} (M : QuantizedOneLayerTransformer S H d p) : AttnOnlyLayer d H where
  heads := M.heads
  wO := M.wO

lemma attnLayer_def {S H d p : ℕ} (M : QuantizedOneLayerTransformer S H d p) :
    M.attnLayer = { heads := M.heads, wO := M.wO } := by rfl

/-- Unnormalized $p$-bit attention weight of head `h` at token position `i` when predicting from
the final position `T - 1`. -/
def unnormWeight {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (h : Fin H) (i : Fin T) : ℕ :=
  (M.quantScoreExp h
    ((M.heads h).score (fun t ↦ M.emb (seq t))
      ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i)).val

lemma unnormWeight_def {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) :
    M.unnormWeight seq = fun h i ↦
      (M.quantScoreExp h
        ((M.heads h).score (fun t ↦ M.emb (seq t))
          ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i)).val := by rfl

@[simp, grind =]
lemma unnormWeight_apply {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (h : Fin H) (i : Fin T) :
    M.unnormWeight seq h i =
      (M.quantScoreExp h
        ((M.heads h).score (fun t ↦ M.emb (seq t))
          ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i)).val := by rfl

/-- Total $p$-bit attention partition sum $\sum_{i=0}^{T-1} w_i^{(h)}$ for head `h`. -/
def partSum {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (h : Fin H) : ℕ :=
  ∑ i : Fin T, M.unnormWeight seq h i

lemma partSum_def {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) :
    M.partSum seq = fun h ↦ ∑ i : Fin T, M.unnormWeight seq h i := by rfl

@[simp, grind =]
lemma partSum_apply {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (h : Fin H) :
    M.partSum seq h = ∑ i : Fin T, M.unnormWeight seq h i := by rfl

/-- Quantized $p$-bit coordinate `a` of token `i`'s normalized multi-head value contribution given
partition sums `Z : Fin H → ℕ`. -/
noncomputable def tokenValueQuant {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (Z : Fin H → ℕ) (i : Fin T) (a : Fin d) : ℕ :=
  (M.quantValueCoord a
    (∑ h : Fin H,
      ((M.unnormWeight seq h i : ℝ) / (Z h : ℝ)) *
        ((M.attnLayer.wOBlock h).mulVec
          ((M.heads h).wV.mulVec
            (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a)).val

lemma tokenValueQuant_def {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (Z : Fin H → ℕ) :
    M.tokenValueQuant seq Z = fun i a ↦
      (M.quantValueCoord a
        (∑ h : Fin H,
          ((M.unnormWeight seq h i : ℝ) / (Z h : ℝ)) *
            ((M.attnLayer.wOBlock h).mulVec
              ((M.heads h).wV.mulVec
                (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a)).val := by rfl

@[simp, grind =]
lemma tokenValueQuant_apply {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (Z : Fin H → ℕ) (i : Fin T) (a : Fin d) :
    M.tokenValueQuant seq Z i a =
      (M.quantValueCoord a
        (∑ h : Fin H,
          ((M.unnormWeight seq h i : ℝ) / (Z h : ℝ)) *
            ((M.attnLayer.wOBlock h).mulVec
              ((M.heads h).wV.mulVec
                (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a)).val := by rfl

/-- Accumulated $p$-bit integer attention output coordinate `a` summed across `Fin T`. -/
noncomputable def attnAccum {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (a : Fin d) : ℕ :=
  ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a

lemma attnAccum_def {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) :
    M.attnAccum seq = fun a ↦ ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a := by rfl

@[simp, grind =]
lemma attnAccum_apply {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (a : Fin d) :
    M.attnAccum seq a = ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a := by rfl

/-- Dequantized attention sublayer output vector in $\mathbb{R}^d$ at the final position. -/
noncomputable def attnVec {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (a : Fin d) : ℝ :=
  M.valueZeroPt a + M.valueScale * (M.attnAccum seq a : ℝ)

lemma attnVec_def {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) :
    M.attnVec seq = fun a ↦ M.valueZeroPt a + M.valueScale * (M.attnAccum seq a : ℝ) := by rfl

@[simp, grind =]
lemma attnVec_apply {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (a : Fin d) :
    M.attnVec seq a = M.valueZeroPt a + M.valueScale * (M.attnAccum seq a : ℝ) := by rfl

/-- Final hidden representation $\bm{x}_T' \in \mathbb{R}^d$ after the first residual connection,
two-matrix ReLU feed-forward network, coordinatewise layer normalization, and second residual
connection. -/
noncomputable def finalHidden {S H d p T : ℕ} (hT : 0 < T)
    (M : QuantizedOneLayerTransformer S H d p) (seq : Fin T → Fin S) : Fin d → ℝ :=
  let xTilde := M.emb (seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) + M.attnVec seq
  let y := M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
  NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde

lemma finalHidden_def {S H d p T : ℕ} (hT : 0 < T)
    (M : QuantizedOneLayerTransformer S H d p) (seq : Fin T → Fin S) :
    M.finalHidden hT seq =
      let xTilde := M.emb (seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) + M.attnVec seq
      let y :=
        M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
      NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde := by rfl

/-- Next-symbol prediction `M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x` at `0 < T`
(returning `0` when `T = 0`). -/
noncomputable def predict {S H d p T : ℕ}
    (M : QuantizedOneLayerTransformer S H d p) (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  if hT : 0 < T then
    M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x
  else 0

lemma predict_def {S H d p T : ℕ}
    (M : QuantizedOneLayerTransformer S H d p) (seq : Fin T → Fin S) :
    M.predict seq = fun x ↦
      if hT : 0 < T then
        M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x
      else 0 := by rfl

@[simp]
lemma predict_of_pos {S H d p T : ℕ} (hT : 0 < T)
    (M : QuantizedOneLayerTransformer S H d p) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict seq x = M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x := by
  simp [predict_def, hT]

/-- Sequence-level $p$-bit precision condition on sequences of length `T`: every head's partition
sum is strictly positive (preventing division by zero) and fits in a $p$-bit unsigned word
(`< 2 ^ p`), and every coordinate's accumulated attention sum fits in a $p$-bit unsigned word
(`< 2 ^ p`). -/
def FitsInPBits {S H d p : ℕ} (M : QuantizedOneLayerTransformer S H d p) (T : ℕ) : Prop :=
  ∀ seq : Fin T → Fin S,
    (∀ h : Fin H, 0 < M.partSum seq h ∧ M.partSum seq h < 2 ^ p) ∧
      (∀ a : Fin d, M.attnAccum seq a < 2 ^ p)

lemma fitsInPBits_def {S H d p : ℕ} (M : QuantizedOneLayerTransformer S H d p) (T : ℕ) :
    M.FitsInPBits T =
      ∀ seq : Fin T → Fin S,
        (∀ h : Fin H, 0 < M.partSum seq h ∧ M.partSum seq h < 2 ^ p) ∧
          (∀ a : Fin d, M.attnAccum seq a < 2 ^ p) := by rfl

@[simp, grind =]
lemma fitsInPBits_iff {S H d p T : ℕ} {M : QuantizedOneLayerTransformer S H d p} :
    M.FitsInPBits T ↔
      ∀ seq : Fin T → Fin S,
        (∀ h : Fin H, 0 < M.partSum seq h ∧ M.partSum seq h < 2 ^ p) ∧
          (∀ a : Fin d, M.attnAccum seq a < 2 ^ p) := by rfl

private lemma unnormWeight_congr {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    {seq₁ seq₂ : Fin T → Fin S} (h : Fin H) (i : Fin T)
    (hi : seq₁ i = seq₂ i)
    (hlast : seq₁ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ =
      seq₂ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩) :
    M.unnormWeight seq₁ h i = M.unnormWeight seq₂ h i := by
  simp only [unnormWeight_apply, RelPosHead.score_apply, hi, hlast]

private lemma tokenValueQuant_congr {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    {seq₁ seq₂ : Fin T → Fin S} (Z : Fin H → ℕ) (i : Fin T) (a : Fin d)
    (hi : seq₁ i = seq₂ i)
    (hlast : seq₁ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ =
      seq₂ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩) :
    M.tokenValueQuant seq₁ Z i a = M.tokenValueQuant seq₂ Z i a := by
  have hw : ∀ h : Fin H, M.unnormWeight seq₁ h i = M.unnormWeight seq₂ h i :=
    fun h ↦ M.unnormWeight_congr h i hi hlast
  simp only [tokenValueQuant_apply, hw, hi]

end QuantizedOneLayerTransformer

/-! ### Part 3: Repeating Motif Sequence and Conditional $k$-Gram Intersection Formula -/

private lemma block_idx_lt {k m T j r : ℕ} (hT : m * (k + 1) + k ≤ T) (hj : j < m)
    (hr : r < k + 1) :
    T - (m * (k + 1) + k) + j * (k + 1) + r < T := by
  have hmul : j * (k + 1) + (k + 1) ≤ m * (k + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) hj
  omega

/-- Repeating motif sequence in `Fin T → Fin 3` encoding two `m`-bit indicator strings
`a, b : Fin m → Bool` for order `k`:
- leading `pad = T - (m * (k + 1) + k)` positions equal `0`;
- each block `j : Fin m` of length `k + 1` consists of `k - 1` copies of `2`, followed by
  `if a j then 1 else 0`, followed by `if b j then 1 else 0`;
- the final length-`k` query suffix consists of `k - 1` copies of `2` followed by `1` at `T - 1`. -/
def disjointnessSeq (k m T : ℕ) (a b : Fin m → Bool) (t : Fin T) : Fin 3 :=
  if hpad : t.val < T - (m * (k + 1) + k) then 0
  else if hm : t.val < T - (m * (k + 1) + k) + m * (k + 1) then
    let off := t.val - (T - (m * (k + 1) + k))
    let j : Fin m := ⟨off / (k + 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
    let r := off % (k + 1)
    if r < k - 1 then 2
    else if r = k - 1 then (if a j then 1 else 0)
    else (if b j then 1 else 0)
  else
    if t.val < T - 1 then 2 else 1

lemma disjointnessSeq_def (k m T : ℕ) (a b : Fin m → Bool) :
    disjointnessSeq k m T a b = fun t ↦
      if hpad : t.val < T - (m * (k + 1) + k) then 0
      else if hm : t.val < T - (m * (k + 1) + k) + m * (k + 1) then
        let off := t.val - (T - (m * (k + 1) + k))
        let j : Fin m := ⟨off / (k + 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
        let r := off % (k + 1)
        if r < k - 1 then 2
        else if r = k - 1 then (if a j then 1 else 0)
        else (if b j then 1 else 0)
      else
        if t.val < T - 1 then 2 else 1 := by rfl

/-- Position `pad + j * (k + 1) + (k - 1)` holding Alice's bit `a j` in `disjointnessSeq`. -/
def aliceMotifIdx (k m T : ℕ) (hT : m * (k + 1) + k ≤ T) (hk : 1 ≤ k) (j : Fin m) : Fin T :=
  ⟨T - (m * (k + 1) + k) + j.val * (k + 1) + (k - 1), block_idx_lt hT j.isLt (by omega)⟩

/-- Position `pad + j * (k + 1) + k` holding Bob's bit `b j` in `disjointnessSeq`. -/
def bobMotifIdx (k m T : ℕ) (hT : m * (k + 1) + k ≤ T) (j : Fin m) : Fin T :=
  ⟨T - (m * (k + 1) + k) + j.val * (k + 1) + k, block_idx_lt hT j.isLt (by omega)⟩

private lemma bobMotifIdx_injective {k m T : ℕ} (hT : m * (k + 1) + k ≤ T) :
    Function.Injective (bobMotifIdx k m T hT) := by
  intro j₁ j₂ h
  have hval := congrArg Fin.val h
  dsimp only [bobMotifIdx] at hval
  have hmul : j₁.val * (k + 1) = j₂.val * (k + 1) := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k + 1) hmul)

private lemma disjointnessSeq_last {k m T : ℕ} (hk : 1 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) :
    disjointnessSeq k m T a b ⟨T - 1, by omega⟩ = 1 := by
  dsimp only [disjointnessSeq]
  split_ifs <;> first | rfl | omega

private lemma disjointnessSeq_suffix_two {k m T : ℕ} (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) {u : ℕ} (hu1 : 1 ≤ u) (huk : u < k) :
    disjointnessSeq k m T a b ⟨T - 1 - u, by omega⟩ = 2 := by
  dsimp only [disjointnessSeq]
  split_ifs <;> first | rfl | omega

private lemma div_mod_block (k j r : ℕ) (hr : r < k + 1) :
    (j * (k + 1) + r) / (k + 1) = j ∧ (j * (k + 1) + r) % (k + 1) = r := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm j (k + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  · rw [Nat.mul_comm j (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma disjointnessSeq_block {k m T : ℕ} (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) (j : Fin m) {r : ℕ} (hr : r < k + 1) :
    disjointnessSeq k m T a b
      ⟨T - (m * (k + 1) + k) + j.val * (k + 1) + r, block_idx_lt hT j.isLt hr⟩ =
      if r < k - 1 then 2
      else if r = k - 1 then (if a j then 1 else 0)
      else (if b j then 1 else 0) := by
  have hmul : j.val * (k + 1) + (k + 1) ≤ m * (k + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) j.isLt
  rcases div_mod_block k j.val r hr with ⟨hdiv, hmod⟩
  have h1 : ¬ (T - (m * (k + 1) + k) + j.val * (k + 1) + r < T - (m * (k + 1) + k)) := by omega
  have h2 : T - (m * (k + 1) + k) + j.val * (k + 1) + r <
      T - (m * (k + 1) + k) + m * (k + 1) := by omega
  have hoff : T - (m * (k + 1) + k) + j.val * (k + 1) + r - (T - (m * (k + 1) + k)) =
      j.val * (k + 1) + r := by omega
  dsimp only [disjointnessSeq]
  simp only [h1, h2, ↓reduceDIte, hoff, hdiv, hmod, Fin.eta]

private lemma disjointnessSeq_aliceMotifIdx {k m T : ℕ} (hk : 1 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) (j : Fin m) :
    disjointnessSeq k m T a b (aliceMotifIdx k m T hT hk j) = if a j then 1 else 0 := by
  rw [aliceMotifIdx, disjointnessSeq_block hT a b j (by omega : k - 1 < k + 1)]
  simp

private lemma disjointnessSeq_bobMotifIdx {k m T : ℕ} (hk : 1 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) (j : Fin m) :
    disjointnessSeq k m T a b (bobMotifIdx k m T hT j) = if b j then 1 else 0 := by
  rw [bobMotifIdx, disjointnessSeq_block hT a b j (by omega : k < k + 1)]
  have h1 : ¬ (k < k - 1) := by omega
  have h2 : k ≠ k - 1 := by omega
  simp [h1, h2]

private lemma eq_two_imp_block_lt {k m T : ℕ} (hT : m * (k + 1) + k ≤ T)
    (a b : Fin m → Bool) {t : Fin T}
    (ht_lt : t.val < T - k)
    (h2 : disjointnessSeq k m T a b t = 2) :
    T - (m * (k + 1) + k) ≤ t.val ∧
      (t.val - (T - (m * (k + 1) + k))) % (k + 1) < k - 1 := by
  have hpad_not : ¬ t.val < T - (m * (k + 1) + k) := by
    intro hlt
    dsimp only [disjointnessSeq] at h2
    simp only [hlt, ↓reduceDIte] at h2
    exact absurd h2 (by decide)
  have h_in_motif : t.val < T - (m * (k + 1) + k) + m * (k + 1) := by omega
  refine ⟨by omega, ?_⟩
  by_contra hrem
  dsimp only [disjointnessSeq] at h2
  simp only [hpad_not, h_in_motif, ↓reduceDIte, hrem, ↓reduceIte] at h2
  split_ifs at h2 <;> exact absurd h2 (by decide)

/-- Exact characterization of `matchIndices k` on `disjointnessSeq`: the causal matching positions
at `T - 1` are in bijection with `{j : Fin m | a j = true}` via `bobMotifIdx`. -/
theorem mem_matchIndices_disjointnessSeq_iff {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) (a b : Fin m → Bool) (i : Fin T) :
    i ∈ matchIndices k (disjointnessSeq k m T a b) ⟨T - 1, by omega⟩ ↔
      ∃ j : Fin m, a j = true ∧ i = bobMotifIdx k m T hT j := by
  constructor
  · intro hi
    rcases mem_matchIndices_iff.mp hi with ⟨hi_le, hhm⟩
    rcases historyMatches_iff.mp hhm with ⟨hki, _, hmatch⟩
    dsimp only at hi_le hmatch
    have h_ik_two : disjointnessSeq k m T a b ⟨i.val - k, by omega⟩ = 2 := by
      have hm1 := hmatch ⟨k - 1, by omega⟩
      dsimp only at hm1
      have hidx1 : (⟨i.val - (k - 1 + 1), by omega⟩ : Fin T) = ⟨i.val - k, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx1] at hm1
      exact hm1.trans (disjointnessSeq_suffix_two hT a b (by omega) (by omega))
    rcases eq_two_imp_block_lt hT a b (t := ⟨i.val - k, by omega⟩) (by dsimp only; omega)
      h_ik_two with ⟨hpad_le, hrem_lt⟩
    dsimp only at hpad_le hrem_lt
    have hoff_lt : i.val - k - (T - (m * (k + 1) + k)) < m * (k + 1) := by omega
    let j : Fin m :=
      ⟨(i.val - k - (T - (m * (k + 1) + k))) / (k + 1),
        (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff_lt⟩
    let r₀ := (i.val - k - (T - (m * (k + 1) + k))) % (k + 1)
    have hr₀_lt : r₀ < k - 1 := hrem_lt
    have hoff_eq : i.val - k - (T - (m * (k + 1) + k)) = j.val * (k + 1) + r₀ := by
      simpa [j, r₀, Nat.mul_comm] using
        (Nat.div_add_mod (i.val - k - (T - (m * (k + 1) + k))) (k + 1)).symm
    have hi_eq : i.val = T - (m * (k + 1) + k) + j.val * (k + 1) + r₀ + k := by omega
    have hr₀_zero : r₀ = 0 := by
      by_contra hr₀_ne
      have hm_r := hmatch ⟨r₀, by omega⟩
      dsimp only at hm_r
      have hrhs : disjointnessSeq k m T a b ⟨T - 1 - r₀, by omega⟩ = 2 :=
        disjointnessSeq_suffix_two hT a b (by omega) (by omega)
      have hlhs_idx : (⟨i.val - (r₀ + 1), by omega⟩ : Fin T) =
          aliceMotifIdx k m T hT (by omega) j := by
        ext; dsimp only [aliceMotifIdx]; omega
      rw [hlhs_idx, hrhs, disjointnessSeq_aliceMotifIdx (by omega) hT a b j] at hm_r
      by_cases haj : a j = true <;> simp [haj] at hm_r
    have hi_bob : i = bobMotifIdx k m T hT j := by
      ext; dsimp only [bobMotifIdx]; omega
    have ha_true : a j = true := by
      have hm0 := hmatch ⟨0, by omega⟩
      dsimp only at hm0
      have hlhs_idx : (⟨i.val - 1, by omega⟩ : Fin T) = aliceMotifIdx k m T hT (by omega) j := by
        ext; dsimp only [aliceMotifIdx]; omega
      rw [hlhs_idx, show (⟨T - 1 - 0, by omega⟩ : Fin T) = ⟨T - 1, by omega⟩ by rfl,
        disjointnessSeq_aliceMotifIdx (by omega) hT a b j,
        disjointnessSeq_last (by omega) hT a b] at hm0
      by_cases haj : a j = true
      · exact haj
      · simp [haj] at hm0
    exact ⟨j, ha_true, hi_bob⟩
  · rintro ⟨j, haj, rfl⟩
    have hmul : j.val * (k + 1) + (k + 1) ≤ m * (k + 1) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) j.isLt
    rw [mem_matchIndices_iff]
    refine ⟨by dsimp only [bobMotifIdx]; omega, ?_⟩
    rw [historyMatches_iff]
    refine ⟨by dsimp only [bobMotifIdx]; omega, by dsimp only; omega, fun u ↦ ?_⟩
    by_cases hu0 : u.val = 0
    · have hlhs : (⟨(bobMotifIdx k m T hT j).val - (u.val + 1), by omega⟩ : Fin T) =
          aliceMotifIdx k m T hT (by omega) j := by
        ext; dsimp only [bobMotifIdx, aliceMotifIdx]; omega
      have hrhs : (⟨T - 1 - u.val, by omega⟩ : Fin T) = ⟨T - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hlhs, hrhs, disjointnessSeq_aliceMotifIdx (by omega) hT a b j,
        disjointnessSeq_last (by omega) hT a b, haj]
      simp
    · have hu1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
      have hrhs : disjointnessSeq k m T a b ⟨T - 1 - u.val, by omega⟩ = 2 :=
        disjointnessSeq_suffix_two hT a b hu1 u.isLt
      have hlhs_eq : (⟨(bobMotifIdx k m T hT j).val - (u.val + 1), by omega⟩ : Fin T) =
          ⟨T - (m * (k + 1) + k) + j.val * (k + 1) + (k - 1 - u.val),
            block_idx_lt hT j.isLt (by omega)⟩ := by
        ext; dsimp only [bobMotifIdx]; omega
      have hr_lt : k - 1 - u.val < k - 1 := by omega
      rw [show (⟨(T - 1) - u.val, _⟩ : Fin T) = ⟨T - 1 - u.val, by omega⟩ from rfl,
        hrhs, hlhs_eq, disjointnessSeq_block hT a b j (r := k - 1 - u.val) (by omega)]
      simp [hr_lt]

/-- Whenever `a` is nonempty (`∃ j, a j = true`), `matchIndices k` on `disjointnessSeq` at `T - 1`
is nonempty. -/
theorem matchIndices_disjointnessSeq_nonempty {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) {a : Fin m → Bool} (ha : ∃ j : Fin m, a j = true)
    (b : Fin m → Bool) :
    (matchIndices k (disjointnessSeq k m T a b) ⟨T - 1, by omega⟩).Nonempty := by
  rcases ha with ⟨j, hj⟩
  exact ⟨bobMotifIdx k m T hT j,
    (mem_matchIndices_disjointnessSeq_iff hk hT a b _).mpr ⟨j, hj, rfl⟩⟩

/-- Empirical conditional $k$-gram probability of symbol `1` on `disjointnessSeq` equals
`|{j | a j = true ∧ b j = true}| / |{j | a j = true}|`. -/
theorem condKGram_disjointnessSeq_one {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) (a b : Fin m → Bool) :
    condKGram k (disjointnessSeq k m T a b) 1 =
      ((Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true)).card : ℝ) /
        ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) := by
  have hT_pos : 0 < T := by omega
  rw [condKGram_of_pos k hT_pos]
  let emb : Fin m ↪ Fin T := ⟨bobMotifIdx k m T hT, bobMotifIdx_injective hT⟩
  have hM_eq : matchIndices k (disjointnessSeq k m T a b) ⟨T - 1, by omega⟩ =
      (Finset.univ.filter (fun j : Fin m ↦ a j = true)).map emb := by
    ext i
    simp only [mem_matchIndices_disjointnessSeq_iff hk hT a b i, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨j, hj, hi⟩ ↦ ⟨j, hj, hi.symm⟩, fun ⟨j, hj, hi⟩ ↦ ⟨j, hj, hi.symm⟩⟩
  have hN_eq : (matchIndices k (disjointnessSeq k m T a b) ⟨T - 1, by omega⟩).filter
        (fun i ↦ disjointnessSeq k m T a b i = 1) =
      (Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true)).map emb := by
    ext i
    simp only [Finset.mem_filter, mem_matchIndices_disjointnessSeq_iff hk hT a b i,
      Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨j, haj, rfl⟩, hbi⟩
      rw [disjointnessSeq_bobMotifIdx (by omega) hT a b j] at hbi
      by_cases hbj : b j = true
      · exact ⟨j, ⟨haj, hbj⟩, rfl⟩
      · simp [hbj] at hbi
    · rintro ⟨j, ⟨haj, hbj⟩, rfl⟩
      refine ⟨⟨j, haj, rfl⟩, ?_⟩
      rw [disjointnessSeq_bobMotifIdx (by omega) hT a b j, hbj]
      simp
  rw [hN_eq, hM_eq, Finset.card_map, Finset.card_map]

private lemma condKGram_disjointnessSeq_eq_zero_of_false {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) {a b : Fin m → Bool}
    (hdisj : CommunicationComplexity.setDisjointness m (a, b) = false) :
    condKGram k (disjointnessSeq k m T a b) 1 = 0 := by
  rw [condKGram_disjointnessSeq_one hk hT a b]
  have hemp : Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ ⟨haj, hbj⟩
    have hbf := CommunicationComplexity.setDisjointness_eq_false_iff.mp hdisj j haj
    exact Bool.false_ne_true (hbf.symm.trans hbj)
  simp [hemp]

private lemma one_div_le_condKGram_disjointnessSeq_of_true {k m T : ℕ} (hk : 2 ≤ k)
    (hT : m * (k + 1) + k ≤ T) {a b : Fin m → Bool}
    (hinter : CommunicationComplexity.setDisjointness m (a, b) = true) :
    1 / (T : ℝ) ≤ condKGram k (disjointnessSeq k m T a b) 1 := by
  rw [condKGram_disjointnessSeq_one hk hT a b]
  rcases CommunicationComplexity.setDisjointness_eq_true_iff.mp hinter with ⟨j₀, hj₀⟩
  have hnum_pos : 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true)).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hden_pos : 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ a j = true)).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.1⟩⟩
  have hden_le_m : (Finset.univ.filter (fun j : Fin m ↦ a j = true)).card ≤ m :=
    (Finset.card_le_univ _).trans (by simp)
  have hm_le_mul : m ≤ m * (k + 1) := by simpa using Nat.mul_le_mul_left m (by omega : 1 ≤ k + 1)
  have hm_lt_T : m < T := by omega
  have hden_pos_real : (0 : ℝ) < ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) :=
    by exact_mod_cast (show 0 < _ by omega)
  have hden_le_T : ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) ≤ (T : ℝ) :=
    by exact_mod_cast (hden_le_m.trans hm_lt_T.le)
  calc 1 / (T : ℝ)
      ≤ 1 / ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) :=
        one_div_le_one_div_of_le hden_pos_real hden_le_T
    _ ≤ ((Finset.univ.filter (fun j : Fin m ↦ a j = true ∧ b j = true)).card : ℝ) /
          ((Finset.univ.filter (fun j : Fin m ↦ a j = true)).card : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hden_pos_real.le
        exact_mod_cast hnum_pos

/-! ### Part 4: Binary Word Encoding, Interactive Protocol Simulation, and Lower Bounds -/

private def encodeNatBits (p x : ℕ) : Fin p → Bool :=
  fun r ↦ x.testBit r.val

private def decodeNatBits (p : ℕ) (bits : Fin p → Bool) : ℕ :=
  ∑ r : Fin p, if bits r then 2 ^ r.val else 0

private lemma decodeNatBits_encodeNatBits {p x : ℕ} (hx : x < 2 ^ p) :
    decodeNatBits p (encodeNatBits p x) = x := by
  induction p generalizing x with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx
    subst hx
    simp [decodeNatBits]
  | succ p ih =>
    rw [decodeNatBits, Fin.sum_univ_succ]
    have h0 : (if encodeNatBits (p + 1) x 0 then 2 ^ (0 : Fin (p + 1)).val else 0) = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod <;>
        simp [encodeNatBits, Nat.testBit_zero, hmod]
    have hrest :
        (∑ i : Fin p,
          if encodeNatBits (p + 1) x i.succ then 2 ^ i.succ.val else 0) =
          2 * decodeNatBits p (encodeNatBits p (x / 2)) := by
      rw [decodeNatBits, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [encodeNatBits, Fin.val_succ, Nat.testBit_succ]
      by_cases hb : (x / 2).testBit i.val = true <;> simp [hb, pow_succ']
    have hdiv_lt : x / 2 < 2 ^ p := by
      rw [pow_succ'] at hx
      omega
    rw [h0, hrest, ih hdiv_lt]
    omega

private lemma partialTranscript_le {X Y Z : Type*} {c : ℕ}
    (P : CommunicationComplexity.InteractiveProtocol X Y Z c) (x : X) (y : Y)
    {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ c) (i : Fin m₁) :
    P.partialTranscript x y m₂ hm₂ ⟨i.val, lt_of_lt_of_le i.isLt h₁₂⟩ =
      P.partialTranscript x y m₁ (h₁₂.trans hm₂) i := by
  induction m₂ with
  | zero =>
    have hm₁ : m₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
    subst hm₁
    exact Fin.elim0 i
  | succ r ih =>
    by_cases heq : m₁ = r + 1
    · subst heq
      rfl
    · have hm₁r : m₁ ≤ r := by omega
      have hi_lt : i.val < r := lt_of_lt_of_le i.isLt hm₁r
      rw [P.partialTranscript_succ_lt x y r hm₂ hi_lt]
      exact ih hm₁r (Nat.le_of_succ_le hm₂)

private lemma transcript_apply_eq_stepBit {X Y Z : Type*} {c : ℕ}
    (P : CommunicationComplexity.InteractiveProtocol X Y Z c) (x : X) (y : Y) (t : Fin c) :
    P.transcript x y t = P.stepBit x y t (P.partialTranscript x y t.val t.isLt.le) := by
  rw [CommunicationComplexity.InteractiveProtocol.transcript_eq]
  have h := partialTranscript_le P x y (m₁ := t.val + 1) (m₂ := c) t.isLt le_rfl
    ⟨t.val, Nat.lt_succ_self t.val⟩
  exact h.trans (P.partialTranscript_succ_self x y t.val t.isLt)

private lemma partialTranscript_eq_transcript {X Y Z : Type*} {c : ℕ}
    (P : CommunicationComplexity.InteractiveProtocol X Y Z c) (x : X) (y : Y)
    {m : ℕ} (hm : m ≤ c) (s : Fin m) :
    P.partialTranscript x y m hm s =
      P.transcript x y ⟨s.val, lt_of_lt_of_le s.isLt hm⟩ := by
  symm
  rw [CommunicationComplexity.InteractiveProtocol.transcript_eq]
  exact partialTranscript_le P x y hm le_rfl s

private lemma disjointnessSeq_eq_on_aliceSet {k m T : ℕ} (hk : 1 ≤ k)
    (hT : m * (k + 1) + k ≤ T) (a b₁ b₂ : Fin m → Bool) {i : Fin T}
    (hi : i ∈ Finset.univ.image (aliceMotifIdx k m T hT hk)) :
    disjointnessSeq k m T a b₁ i = disjointnessSeq k m T a b₂ i := by
  rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
  rw [disjointnessSeq_aliceMotifIdx hk hT a b₁ j, disjointnessSeq_aliceMotifIdx hk hT a b₂ j]

private lemma disjointnessSeq_eq_off_aliceSet {k m T : ℕ} (hk : 1 ≤ k)
    (hT : m * (k + 1) + k ≤ T) (a₁ a₂ b : Fin m → Bool) {i : Fin T}
    (hi : i ∉ Finset.univ.image (aliceMotifIdx k m T hT hk)) :
    disjointnessSeq k m T a₁ b i = disjointnessSeq k m T a₂ b i := by
  dsimp only [disjointnessSeq]
  by_cases h1 : i.val < T - (m * (k + 1) + k)
  · simp [h1]
  · by_cases h2 : i.val < T - (m * (k + 1) + k) + m * (k + 1)
    · simp only [h1, h2, ↓reduceDIte]
      let off := i.val - (T - (m * (k + 1) + k))
      by_cases h3 : off % (k + 1) < k - 1
      · simp [off, h3]
      · by_cases h4 : off % (k + 1) = k - 1
        · exfalso
          let j : Fin m := ⟨off / (k + 1), (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
          have hoff_eq : off = j.val * (k + 1) + (k - 1) := by
            have hdiv := (Nat.div_add_mod off (k + 1)).symm
            rw [h4, Nat.mul_comm (k + 1)] at hdiv
            exact hdiv
          have hi_eq : i = aliceMotifIdx k m T hT hk j := by
            ext; dsimp only [aliceMotifIdx]; omega
          exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hi_eq.symm⟩)
        · simp [off, h3, h4]
    · simp [h1, h2]

private lemma bit_idx_lt_pH {H p h r : ℕ} (hh : h < H) (hr : r < p) :
    h * p + r < p * H := by
  have hmul : h * p + p ≤ p * H := by
    calc h * p + p = (h + 1) * p := (Nat.succ_mul h p).symm
      _ ≤ H * p := Nat.mul_le_mul_right p hh
      _ = p * H := Nat.mul_comm H p
  omega

private lemma bit_idx_lt_dp {d p coord r : ℕ} (hc : coord < d) (hr : r < p) :
    coord * p + r < d * p := by
  have hmul : coord * p + p ≤ d * p := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right p hc
  omega

/-- Deterministic interactive communication protocol simulation: any $p$-bit $1$-layer transformer
`M : QuantizedOneLayerTransformer 3 H d p` satisfying `M.FitsInPBits T` and approximating
`condKGram k` (`k ≥ 2`) on nonempty-denominator ternary sequences of length `T`
(`m * (k + 1) + k ≤ T`) within additive error `1 / (3 * T)` induces an explicit
`(2 * p * H + d * p + 1)`-bit deterministic interactive protocol computing
`CommunicationComplexity.setDisjointness m` on nonempty Alice subsets. -/
theorem exists_protocol_of_quantizedOneLayerTransformer {k m H d p T : ℕ}
    (hk : 2 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (M : QuantizedOneLayerTransformer 3 H d p)
    (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    ∃ P : CommunicationComplexity.InteractiveProtocol
        {a : Fin m → Bool // ∃ i, a i = true} (Fin m → Bool) Bool (2 * p * H + d * p + 1),
      P.Computes (fun q ↦ CommunicationComplexity.setDisjointness m (q.1.1, q.2)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hT_pos : 0 < T := by omega
  have h2pH : 2 * p * H = 2 * (p * H) := Nat.mul_assoc 2 p H
  have hpH_comm : H * p = p * H := Nat.mul_comm H p
  let aliceSet : Finset (Fin T) := Finset.univ.image (aliceMotifIdx k m T hT hk1)
  let bobSet : Finset (Fin T) := Finset.univ \ aliceSet
  let seqA (a : Fin m → Bool) : Fin T → Fin 3 := disjointnessSeq k m T a (fun _ ↦ false)
  let seqB (b : Fin m → Bool) : Fin T → Fin 3 := disjointnessSeq k m T (fun _ ↦ false) b
  let aliceSum1 (a : Fin m → Bool) (h : Fin H) : ℕ :=
    ∑ i ∈ aliceSet, M.unnormWeight (seqA a) h i
  let bobSum1 (b : Fin m → Bool) (h : Fin H) : ℕ :=
    ∑ i ∈ bobSet, M.unnormWeight (seqB b) h i
  let aliceSum2 (a : Fin m → Bool) (Z : Fin H → ℕ) (coord : Fin d) : ℕ :=
    ∑ i ∈ aliceSet, M.tokenValueQuant (seqA a) Z i coord
  let bobSum2 (b : Fin m → Bool) (Z : Fin H → ℕ) (coord : Fin d) : ℕ :=
    ∑ i ∈ bobSet, M.tokenValueQuant (seqB b) Z i coord
  let evalPost (accum : Fin d → ℕ) : ℝ :=
    let attn : Fin d → ℝ := fun coord ↦ M.valueZeroPt coord + M.valueScale * (accum coord : ℝ)
    let xTilde : Fin d → ℝ := M.emb 1 + attn
    let y : Fin d → ℝ :=
      M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
    let xOut : Fin d → ℝ := NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde
    M.outAct (M.outLinear.eval xOut) 1
  let c := 2 * p * H + d * p + 1
  let aliceSpeaksFn (t : Fin c) : Bool :=
    decide (t.val < p * H ∨ (2 * p * H ≤ t.val ∧ t.val < 2 * p * H + d * p))
  let aliceBitFn (t : Fin c) (aSub : {a : Fin m → Bool // ∃ i, a i = true})
      (hist : Fin t.val → Bool) : Bool :=
    if ht1 : t.val < p * H then
      have hp : 0 < p := by
        by_contra hp0; simp [Nat.eq_zero_of_not_pos hp0] at ht1
      let h : Fin H := ⟨t.val / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩
      encodeNatBits p (aliceSum1 aSub.1 h) ⟨t.val % p, Nat.mod_lt _ hp⟩
    else if ht3 : 2 * p * H ≤ t.val ∧ t.val < 2 * p * H + d * p then
      let v := t.val - 2 * p * H
      have hp : 0 < p := by
        by_contra hp0; simp [Nat.eq_zero_of_not_pos hp0] at ht3
      let coord : Fin d := ⟨v / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩
      let Z : Fin H → ℕ := fun h ↦
        decodeNatBits p (fun r ↦ hist ⟨p * H + h.val * p + r.val, by
          have hbnd := bit_idx_lt_pH h.isLt r.isLt
          omega⟩)
      encodeNatBits p (aliceSum2 aSub.1 Z coord) ⟨v % p, Nat.mod_lt _ hp⟩
    else false
  let bobBitFn (t : Fin c) (b : Fin m → Bool) (hist : Fin t.val → Bool) : Bool :=
    if ht2 : p * H ≤ t.val ∧ t.val < 2 * p * H then
      let u := t.val - p * H
      have hp : 0 < p := by
        by_contra hp0; simp [Nat.eq_zero_of_not_pos hp0] at ht2
      let h : Fin H := ⟨u / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩
      let aSum : ℕ := decodeNatBits p (fun r ↦ hist ⟨h.val * p + r.val, by
        have hbnd := bit_idx_lt_pH h.isLt r.isLt
        omega⟩)
      encodeNatBits p (aSum + bobSum1 b h) ⟨u % p, Nat.mod_lt _ hp⟩
    else if ht4 : t.val = 2 * p * H + d * p then
      let Z : Fin H → ℕ := fun h ↦
        decodeNatBits p (fun r ↦ hist ⟨p * H + h.val * p + r.val, by
          have hbnd := bit_idx_lt_pH h.isLt r.isLt
          omega⟩)
      let accum : Fin d → ℕ := fun coord ↦
        decodeNatBits p (fun r ↦ hist ⟨2 * p * H + coord.val * p + r.val, by
          have hbnd := bit_idx_lt_dp coord.isLt r.isLt
          omega⟩) + bobSum2 b Z coord
      decide (1 / (2 * (T : ℝ)) < evalPost accum)
    else false
  let P : CommunicationComplexity.InteractiveProtocol
      {a : Fin m → Bool // ∃ i, a i = true} (Fin m → Bool) Bool c :=
    { aliceSpeaks := aliceSpeaksFn
      aliceBit := aliceBitFn
      bobBit := bobBitFn
      out := fun τ ↦ τ ⟨2 * p * H + d * p, Nat.lt_succ_self _⟩ }
  refine ⟨P, fun aSub b ↦ ?_⟩
  let a := aSub.1
  let seq := disjointnessSeq k m T a b
  have hlast_A : seqA a ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
      seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
    (disjointnessSeq_last hk1 hT a _).trans (disjointnessSeq_last hk1 hT a b).symm
  have hlast_B : seqB b ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ =
      seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ :=
    (disjointnessSeq_last hk1 hT _ b).trans (disjointnessSeq_last hk1 hT a b).symm
  have hpart_eq : ∀ h : Fin H, aliceSum1 a h + bobSum1 b h = M.partSum seq h := fun h ↦ by
    have ha_eq : aliceSum1 a h = ∑ i ∈ aliceSet, M.unnormWeight seq h i :=
      Finset.sum_congr rfl fun i hi ↦
        M.unnormWeight_congr h i (disjointnessSeq_eq_on_aliceSet hk1 hT a _ b hi) hlast_A
    have hb_eq : bobSum1 b h = ∑ i ∈ bobSet, M.unnormWeight seq h i :=
      Finset.sum_congr rfl fun i hi ↦
        M.unnormWeight_congr h i
          (disjointnessSeq_eq_off_aliceSet hk1 hT _ a b (Finset.mem_sdiff.mp hi).2) hlast_B
    rw [ha_eq, hb_eq, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _),
      QuantizedOneLayerTransformer.partSum_apply]
  have haccum_eq : ∀ coord : Fin d,
      aliceSum2 a (M.partSum seq) coord + bobSum2 b (M.partSum seq) coord =
        M.attnAccum seq coord := fun coord ↦ by
    have ha_eq : aliceSum2 a (M.partSum seq) coord =
        ∑ i ∈ aliceSet, M.tokenValueQuant seq (M.partSum seq) i coord :=
      Finset.sum_congr rfl fun i hi ↦
        M.tokenValueQuant_congr (M.partSum seq) i coord
          (disjointnessSeq_eq_on_aliceSet hk1 hT a _ b hi) hlast_A
    have hb_eq : bobSum2 b (M.partSum seq) coord =
        ∑ i ∈ bobSet, M.tokenValueQuant seq (M.partSum seq) i coord :=
      Finset.sum_congr rfl fun i hi ↦
        M.tokenValueQuant_congr (M.partSum seq) i coord
          (disjointnessSeq_eq_off_aliceSet hk1 hT _ a b (Finset.mem_sdiff.mp hi).2) hlast_B
    rw [ha_eq, hb_eq, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _),
      QuantizedOneLayerTransformer.attnAccum_apply]
  have hfit_seq := QuantizedOneLayerTransformer.fitsInPBits_iff.mp hFit seq
  have halice1_lt : ∀ h : Fin H, aliceSum1 a h < 2 ^ p := fun h ↦ by
    have hle : aliceSum1 a h ≤ M.partSum seq h := by rw [← hpart_eq h]; omega
    exact lt_of_le_of_lt hle (hfit_seq.1 h).2
  have hpart_lt : ∀ h : Fin H, M.partSum seq h < 2 ^ p := fun h ↦ (hfit_seq.1 h).2
  have halice2_lt : ∀ coord : Fin d, aliceSum2 a (M.partSum seq) coord < 2 ^ p := fun coord ↦ by
    have hle : aliceSum2 a (M.partSum seq) coord ≤ M.attnAccum seq coord := by
      rw [← haccum_eq coord]; omega
    exact lt_of_le_of_lt hle (hfit_seq.2 coord)
  have hphase1 : ∀ (h : Fin H) (r : Fin p),
      P.transcript aSub b ⟨h.val * p + r.val, by
        have hbnd := bit_idx_lt_pH h.isLt r.isLt; dsimp only [c]; omega⟩ =
        encodeNatBits p (aliceSum1 a h) r := by
    intro h r
    have hp : 0 < p := Nat.zero_lt_of_lt r.isLt
    let tVal := h.val * p + r.val
    have ht1 : tVal < p * H := bit_idx_lt_pH h.isLt r.isLt
    have ht_lt_c : tVal < c := by dsimp only [tVal, c]; omega
    rw [transcript_apply_eq_stepBit P aSub b ⟨tVal, ht_lt_c⟩,
      CommunicationComplexity.InteractiveProtocol.stepBit_eq]
    have hsp : P.aliceSpeaks ⟨tVal, ht_lt_c⟩ = true := decide_eq_true (Or.inl ht1)
    rw [hsp]
    change aliceBitFn ⟨tVal, ht_lt_c⟩ aSub (P.partialTranscript aSub b tVal ht_lt_c.le) = _
    dsimp only [aliceBitFn]
    simp only [ht1, ↓reduceDIte]
    rcases div_mod_block (p - 1) h.val r.val (by have := r.isLt; omega) with ⟨hdiv, hmod⟩
    have hp1 : p - 1 + 1 = p := by omega
    simp only [hp1] at hdiv hmod
    have hh_eq : (⟨tVal / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩ : Fin H) = h := by
      ext; simp [tVal, hdiv]
    have hr_eq : (⟨tVal % p, Nat.mod_lt _ hp⟩ : Fin p) = r := by
      ext; simp [tVal, hmod]
    simp only [hh_eq, hr_eq]
    rfl
  have hphase2 : ∀ (h : Fin H) (r : Fin p),
      P.transcript aSub b ⟨p * H + h.val * p + r.val, by
        have hbnd := bit_idx_lt_pH h.isLt r.isLt; dsimp only [c]; omega⟩ =
        encodeNatBits p (M.partSum seq h) r := by
    intro h r
    have hp : 0 < p := Nat.zero_lt_of_lt r.isLt
    have hbnd := bit_idx_lt_pH h.isLt r.isLt
    let tVal := p * H + h.val * p + r.val
    have ht2 : p * H ≤ tVal ∧ tVal < 2 * p * H := ⟨by dsimp only [tVal]; omega,
      by dsimp only [tVal]; omega⟩
    have ht_lt_c : tVal < c := by dsimp only [tVal, c]; omega
    rw [transcript_apply_eq_stepBit P aSub b ⟨tVal, ht_lt_c⟩,
      CommunicationComplexity.InteractiveProtocol.stepBit_eq]
    have hsp : P.aliceSpeaks ⟨tVal, ht_lt_c⟩ = false := by
      dsimp only [P, aliceSpeaksFn]; rw [decide_eq_false_iff_not]; dsimp only [tVal]; omega
    rw [hsp]
    change bobBitFn ⟨tVal, ht_lt_c⟩ b (P.partialTranscript aSub b tVal ht_lt_c.le) = _
    dsimp only [bobBitFn]
    simp only [ht2, and_self, ↓reduceDIte]
    have hu : tVal - p * H = h.val * p + r.val := by dsimp only [tVal]; omega
    rcases div_mod_block (p - 1) h.val r.val (by have := r.isLt; omega) with ⟨hdiv, hmod⟩
    have hp1 : p - 1 + 1 = p := by omega
    simp only [hp1] at hdiv hmod
    have hh_eq : (⟨(tVal - p * H) / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩ : Fin H) = h :=
      by ext; simp [hu, hdiv]
    have hr_eq : (⟨(tVal - p * H) % p, Nat.mod_lt _ hp⟩ : Fin p) = r := by ext; simp [hu, hmod]
    simp only [hh_eq, hr_eq]
    have hhist : (fun r' : Fin p ↦
        P.partialTranscript aSub b tVal ht_lt_c.le ⟨(tVal - p * H) / p * p + r'.val, by
          have := bit_idx_lt_pH ((Nat.div_lt_iff_lt_mul hp).mpr (by omega) : (tVal - p * H) / p < H)
            r'.isLt
          omega⟩) =
        encodeNatBits p (aliceSum1 a h) := by
      ext r'
      rw [partialTranscript_eq_transcript]
      convert hphase1 h r' using 2
      ext
      simp [hu, hdiv]
    rw [hhist, decodeNatBits_encodeNatBits (halice1_lt h), hpart_eq h]
  have hphase3 : ∀ (coord : Fin d) (r : Fin p),
      P.transcript aSub b ⟨2 * p * H + coord.val * p + r.val, by
        have hbnd := bit_idx_lt_dp coord.isLt r.isLt; dsimp only [c]; omega⟩ =
        encodeNatBits p (aliceSum2 a (M.partSum seq) coord) r := by
    intro coord r
    have hp : 0 < p := Nat.zero_lt_of_lt r.isLt
    have hbnd := bit_idx_lt_dp coord.isLt r.isLt
    let tVal := 2 * p * H + coord.val * p + r.val
    have ht1_not : ¬ tVal < p * H := by dsimp only [tVal]; omega
    have ht3 : 2 * p * H ≤ tVal ∧ tVal < 2 * p * H + d * p := ⟨by dsimp only [tVal]; omega,
      by dsimp only [tVal]; omega⟩
    have ht_lt_c : tVal < c := by dsimp only [tVal, c]; omega
    rw [transcript_apply_eq_stepBit P aSub b ⟨tVal, ht_lt_c⟩,
      CommunicationComplexity.InteractiveProtocol.stepBit_eq]
    have hsp : P.aliceSpeaks ⟨tVal, ht_lt_c⟩ = true := decide_eq_true (Or.inr ht3)
    rw [hsp]
    change aliceBitFn ⟨tVal, ht_lt_c⟩ aSub (P.partialTranscript aSub b tVal ht_lt_c.le) = _
    dsimp only [aliceBitFn]
    simp only [ht1_not, ht3, and_self, ↓reduceDIte]
    have hv : tVal - 2 * p * H = coord.val * p + r.val := by dsimp only [tVal]; omega
    rcases div_mod_block (p - 1) coord.val r.val (by have := r.isLt; omega) with ⟨hdiv, hmod⟩
    have hp1 : p - 1 + 1 = p := by omega
    simp only [hp1] at hdiv hmod
    have hcoord_eq :
        (⟨(tVal - 2 * p * H) / p, (Nat.div_lt_iff_lt_mul hp).mpr (by omega)⟩ : Fin d) = coord := by
      ext; simp [hv, hdiv]
    have hr_eq : (⟨(tVal - 2 * p * H) % p, Nat.mod_lt _ hp⟩ : Fin p) = r := by
      ext; simp [hv, hmod]
    simp only [hcoord_eq, hr_eq]
    have hZ_eq : (fun h : Fin H ↦
        decodeNatBits p (fun r' : Fin p ↦
          P.partialTranscript aSub b tVal ht_lt_c.le ⟨p * H + h.val * p + r'.val, by
            have := bit_idx_lt_pH h.isLt r'.isLt; dsimp only [tVal]; omega⟩)) = M.partSum seq := by
      ext h
      have hbits : (fun r' : Fin p ↦
          P.partialTranscript aSub b tVal ht_lt_c.le ⟨p * H + h.val * p + r'.val, by
            have := bit_idx_lt_pH h.isLt r'.isLt; dsimp only [tVal]; omega⟩) =
          encodeNatBits p (M.partSum seq h) := by
        ext r'
        rw [partialTranscript_eq_transcript, hphase2 h r']
      rw [hbits, decodeNatBits_encodeNatBits (hpart_lt h)]
    rw [hZ_eq]
  let tFinal : Fin c := ⟨2 * p * H + d * p, Nat.lt_succ_self _⟩
  change P.transcript aSub b tFinal = CommunicationComplexity.setDisjointness m (a, b)
  rw [transcript_apply_eq_stepBit P aSub b tFinal,
    CommunicationComplexity.InteractiveProtocol.stepBit_eq]
  have hsp_final : P.aliceSpeaks tFinal = false := by
    dsimp only [P, aliceSpeaksFn, tFinal]; rw [decide_eq_false_iff_not]; omega
  rw [hsp_final]
  change bobBitFn tFinal b (P.partialTranscript aSub b tFinal.val tFinal.isLt.le) = _
  dsimp only [bobBitFn, tFinal]
  have ht2_not : ¬ (p * H ≤ 2 * p * H + d * p ∧ 2 * p * H + d * p < 2 * p * H) := by omega
  simp only [ht2_not, ↓reduceDIte]
  have hZ_final : (fun h : Fin H ↦
      decodeNatBits p (fun r' : Fin p ↦
        P.partialTranscript aSub b (2 * p * H + d * p) (Nat.le_succ _)
          ⟨p * H + h.val * p + r'.val, by
            have := bit_idx_lt_pH h.isLt r'.isLt; omega⟩)) = M.partSum seq := by
    ext h
    have hbits : (fun r' : Fin p ↦
        P.partialTranscript aSub b (2 * p * H + d * p) (Nat.le_succ _)
          ⟨p * H + h.val * p + r'.val, by have := bit_idx_lt_pH h.isLt r'.isLt; omega⟩) =
        encodeNatBits p (M.partSum seq h) := by
      ext r'
      rw [partialTranscript_eq_transcript, hphase2 h r']
    rw [hbits, decodeNatBits_encodeNatBits (hpart_lt h)]
  rw [hZ_final]
  have haccum_final : (fun coord : Fin d ↦
      decodeNatBits p (fun r' : Fin p ↦
        P.partialTranscript aSub b (2 * p * H + d * p) (Nat.le_succ _)
          ⟨2 * p * H + coord.val * p + r'.val, by
            have := bit_idx_lt_dp coord.isLt r'.isLt; omega⟩) +
        bobSum2 b (M.partSum seq) coord) = M.attnAccum seq := by
    ext coord
    have hbits : (fun r' : Fin p ↦
        P.partialTranscript aSub b (2 * p * H + d * p) (Nat.le_succ _)
          ⟨2 * p * H + coord.val * p + r'.val, by
            have := bit_idx_lt_dp coord.isLt r'.isLt; omega⟩) =
        encodeNatBits p (aliceSum2 a (M.partSum seq) coord) := by
      ext r'
      rw [partialTranscript_eq_transcript, hphase3 coord r']
    rw [hbits, decodeNatBits_encodeNatBits (halice2_lt coord), haccum_eq coord]
  rw [haccum_final]
  have heval_eq : evalPost (M.attnAccum seq) = M.predict seq 1 := by
    rw [QuantizedOneLayerTransformer.predict_of_pos hT_pos,
      QuantizedOneLayerTransformer.finalHidden_def]
    have hseq_last : seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩ = 1 :=
      disjointnessSeq_last hk1 hT a b
    simp only [evalPost, hseq_last, QuantizedOneLayerTransformer.attnVec_def]
  rw [heval_eq]
  have hne : (matchIndices k seq ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩).Nonempty :=
    matchIndices_disjointnessSeq_nonempty hk hT aSub.2 b
  have herr := hApprox seq hne 1
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  cases hdisj : CommunicationComplexity.setDisjointness m (a, b)
  · rw [condKGram_disjointnessSeq_eq_zero_of_false hk hT hdisj, sub_zero] at herr
    have hpred_le : M.predict seq 1 ≤ 1 / (3 * (T : ℝ)) := (abs_le.mp herr).2
    have hthresh : ¬ (1 / (2 * (T : ℝ)) < M.predict seq 1) := by
      have hgap : 1 / (3 * (T : ℝ)) < 1 / (2 * (T : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    exact decide_eq_false hthresh
  · have hge : 1 / (T : ℝ) ≤ condKGram k seq 1 :=
      one_div_le_condKGram_disjointnessSeq_of_true hk hT hdisj
    have hpred_ge : condKGram k seq 1 - 1 / (3 * (T : ℝ)) ≤ M.predict seq 1 := by
      linarith [(abs_le.mp herr).1]
    have hthresh : 1 / (2 * (T : ℝ)) < M.predict seq 1 := by
      have hcalc : 1 / (2 * (T : ℝ)) < 1 / (T : ℝ) - 1 / (3 * (T : ℝ)) := by
        have h1 : 1 / (T : ℝ) - 1 / (3 * (T : ℝ)) = 2 / (3 * (T : ℝ)) := by
          field_simp [hT_real_pos.ne']
          ring
        have h2 : 1 / (2 * (T : ℝ)) < 2 / (3 * (T : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      linarith
    exact decide_eq_true hthresh


end Papers.arxiv_2407_17686
