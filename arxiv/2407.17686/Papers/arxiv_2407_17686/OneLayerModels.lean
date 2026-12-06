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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2407_17686.Defs

/-!
# Sequence-Level $p$-Bit $1$-Layer Transformer Models

This module defines sequence-level $p$-bit $1$-layer transformer architectures for
`arXiv:2407.17686v1` across general finite commutative accumulators, signed two's-complement
fixed-point arithmetic, arbitrary real-valued $p$-bit codebooks, IEEE-style binary floating-point
arithmetic, and unsigned fixed-point arithmetic:

1. `QuantizedOneLayerTransformer` and `QuantizedOneLayerTransformer.FitsInPBits`: unsigned $p$-bit
   fixed-point integers with non-overflowing summation.
2. `PBitsOneLayerTransformer`: arbitrary finite commutative monoid accumulators `(Z h, V a)` with
   no overflow restriction.
3. `signedDecode` and `SignedOneLayerTransformer`: two's-complement modular arithmetic over
   `ZMod (2 ^ p)` with signed decoding and no overflow restriction.
4. `CodebookOneLayerTransformer` and `CodebookOneLayerTransformer.FitsInCodebook`: arbitrary
   $2^p$-element real-valued score and attention-sum codebooks closed under partial sums.
5. `BitFloat`, `FloatOneLayerTransformer`, and `FloatOneLayerTransformer.FitsInFloat`: IEEE-style
   binary floating-point arithmetic with `1` sign bit, `e` exponent bits, and `m` mantissa bits.

## Source correspondence

From `arXiv:2407.17686v1` (`constant-depth.tex:193-199`, `appendix.tex:679-722`).
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Part 1: Unsigned $p$-Bit Fixed-Point $1$-Layer Transformer -/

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
  rw [congrFun (M.predict_def seq) x]
  simp [hT]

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

end QuantizedOneLayerTransformer

/-! ### Part 2: General Commutative $p$-Bit Accumulators and Signed Modular Arithmetic -/

/-- A sequence-level $1$-layer transformer with general finite commutative monoid accumulators
`(Z h, V a)` for per-head exponentiated attention weights and per-coordinate value accumulation,
covering arbitrary unsigned/signed modular arithmetic (`ZMod (2 ^ p)`) with no overflow
restriction. -/
@[ext]
structure PBitsOneLayerTransformer (S H d : ℕ) (Z : Fin H → Type) (V : Fin d → Type) where
  /-- Input token embedding $\mathrm{Emb} : \mathrm{Fin}\,S \to \mathbb{R}^d$. -/
  emb : Fin S → Fin d → ℝ
  /-- Parallel causal relative-position attention heads. -/
  heads : Fin H → RelPosHead d
  /-- Output projection matrix $\bm{W}_O \in \mathbb{R}^{d \times (H d)}$. -/
  wO : Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Quantizer from raw attention scores into the $p$-bit head accumulator type `Z h`. -/
  quantScoreExp : ∀ h : Fin H, ℝ → Z h
  /-- Decoder from head accumulator `Z h` to real-valued attention weights / partition sums. -/
  decodeScore : ∀ h : Fin H, Z h → ℝ
  /-- Quantizer from projected value coordinates into the $p$-bit value accumulator type `V a`. -/
  quantValueCoord : ∀ a : Fin d, ℝ → V a
  /-- Decoder from accumulated value state `V a` to real-valued attention output coordinates. -/
  dequantAttn : ∀ a : Fin d, V a → ℝ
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
  /-- Final output map $\mathbb{R}^S \to \mathbb{R}^S$. -/
  outAct : (Fin S → ℝ) → (Fin S → ℝ)

namespace PBitsOneLayerTransformer

/-- Underlying multi-head attention sublayer bundling `M.heads` and `M.wO`. -/
def attnLayer {S H d : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    (M : PBitsOneLayerTransformer S H d Z V) : AttnOnlyLayer d H where
  heads := M.heads
  wO := M.wO

lemma attnLayer_def {S H d : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    (M : PBitsOneLayerTransformer S H d Z V) :
    M.attnLayer = ⟨M.heads, M.wO⟩ := by rfl

/-- Unnormalized quantized attention weight of head `h` at position `i` in `Z h`. -/
noncomputable def unnormWeight {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (h : Fin H) (i : Fin T) :
    Z h :=
  M.quantScoreExp h
    ((M.heads h).score (fun t ↦ M.emb (seq t))
      ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i)

lemma unnormWeight_apply {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (h : Fin H) (i : Fin T) :
    M.unnormWeight seq h i = M.quantScoreExp h
      ((M.heads h).score (fun t ↦ M.emb (seq t))
        ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i) := by rfl

/-- Total accumulated attention partition sum $\sum_{i=0}^{T-1} w_i^{(h)}$ in `Z h`. -/
noncomputable def partSum {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)]
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (h : Fin H) : Z h :=
  ∑ i : Fin T, M.unnormWeight seq h i

lemma partSum_apply {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)]
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (h : Fin H) :
    M.partSum seq h = ∑ i : Fin T, M.unnormWeight seq h i := by rfl

/-- Quantized coordinate `a` of token `i`'s normalized multi-head value contribution in `V a`. -/
noncomputable def tokenValueQuant {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    (M : PBitsOneLayerTransformer S H d Z V)
    (seq : Fin T → Fin S) (Zacc : ∀ h, Z h) (i : Fin T) (a : Fin d) : V a :=
  M.quantValueCoord a
    (∑ h : Fin H,
      (M.decodeScore h (M.unnormWeight seq h i) / M.decodeScore h (Zacc h)) *
        ((M.attnLayer.wOBlock h).mulVec
          ((M.heads h).wV.mulVec
            (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a)

lemma tokenValueQuant_apply {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    (M : PBitsOneLayerTransformer S H d Z V)
    (seq : Fin T → Fin S) (Zacc : ∀ h, Z h) (i : Fin T) (a : Fin d) :
    M.tokenValueQuant seq Zacc i a = M.quantValueCoord a
      (∑ h : Fin H,
        (M.decodeScore h (M.unnormWeight seq h i) / M.decodeScore h (Zacc h)) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec
              (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a) := by rfl

/-- Accumulated attention output coordinate `a` summed across `Fin T` in `V a`. -/
noncomputable def attnAccum {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)] [∀ a, AddCommMonoid (V a)]
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (a : Fin d) : V a :=
  ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a

lemma attnAccum_apply {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)] [∀ a, AddCommMonoid (V a)]
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (a : Fin d) :
    M.attnAccum seq a = ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a := by rfl

/-- Dequantized attention sublayer output vector in $\mathbb{R}^d$ at the final position. -/
noncomputable def attnVec {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)] [∀ a, AddCommMonoid (V a)]
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (a : Fin d) : ℝ :=
  M.dequantAttn a (M.attnAccum seq a)

lemma attnVec_apply {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)] [∀ a, AddCommMonoid (V a)]
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (a : Fin d) :
    M.attnVec seq a = M.dequantAttn a (M.attnAccum seq a) := by rfl

/-- Final hidden representation in $\mathbb{R}^d$ at `0 < T`. -/
noncomputable def finalHidden {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)] [∀ a, AddCommMonoid (V a)]
    (hT : 0 < T) (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) :
    Fin d → ℝ :=
  let xTilde := M.emb (seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) + M.attnVec seq
  let y := M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
  NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde

lemma finalHidden_def {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)] [∀ a, AddCommMonoid (V a)]
    (hT : 0 < T) (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) :
    M.finalHidden hT seq =
      let xTilde := M.emb (seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) + M.attnVec seq
      let y := M.ffnW2.mulVec
        (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
      NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde := by rfl

/-- Next-symbol prediction at `0 < T` (returning `0` when `T = 0`). -/
noncomputable def predict {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)] [∀ a, AddCommMonoid (V a)]
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  if hT : 0 < T then
    M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x
  else 0

@[simp]
lemma predict_of_pos {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    [∀ h, AddCommMonoid (Z h)] [∀ a, AddCommMonoid (V a)] (hT : 0 < T)
    (M : PBitsOneLayerTransformer S H d Z V) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict seq x = M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x := by
  rw [show M.predict seq x =
    if h : 0 < T then M.outAct (M.outLinear.eval (M.finalHidden h seq)) x else 0 from rfl]
  simp [hT]

lemma unnormWeight_congr {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    (M : PBitsOneLayerTransformer S H d Z V) {seq₁ seq₂ : Fin T → Fin S} (h : Fin H) (i : Fin T)
    (hi : seq₁ i = seq₂ i)
    (hlast : seq₁ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ =
      seq₂ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩) :
    M.unnormWeight seq₁ h i = M.unnormWeight seq₂ h i := by
  rw [M.unnormWeight_apply, M.unnormWeight_apply, RelPosHead.score_apply,
    RelPosHead.score_apply, hi, hlast]

lemma tokenValueQuant_congr {S H d T : ℕ} {Z : Fin H → Type} {V : Fin d → Type}
    (M : PBitsOneLayerTransformer S H d Z V)
    {seq₁ seq₂ : Fin T → Fin S} (Zacc : ∀ h, Z h) (i : Fin T) (a : Fin d)
    (hi : seq₁ i = seq₂ i)
    (hlast : seq₁ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ =
      seq₂ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩) :
    M.tokenValueQuant seq₁ Zacc i a = M.tokenValueQuant seq₂ Zacc i a := by
  have hw : ∀ h : Fin H, M.unnormWeight seq₁ h i = M.unnormWeight seq₂ h i :=
    fun h ↦ M.unnormWeight_congr h i hi hlast
  simp only [tokenValueQuant, hw, hi]

end PBitsOneLayerTransformer

/-- Two's-complement signed integer decoding of `x : ZMod (2 ^ p)` into `[-2^(p-1), 2^(p-1)-1]`
(and `0` at `p = 0`). -/
def signedDecode (p : ℕ) (x : ZMod (2 ^ p)) : ℤ :=
  if 2 * x.val < 2 ^ p then (x.val : ℤ) else (x.val : ℤ) - (2 ^ p : ℤ)

lemma signedDecode_def (p : ℕ) (x : ZMod (2 ^ p)) :
    signedDecode p x =
      if 2 * x.val < 2 ^ p then (x.val : ℤ) else (x.val : ℤ) - (2 ^ p : ℤ) := by rfl

/-- Sequence-level signed two's-complement $p$-bit $1$-layer transformer with modular accumulation
in `ZMod (2 ^ p)` and affine dequantization (`signedDecode`). -/
@[ext]
structure SignedOneLayerTransformer (S H d p : ℕ) where
  /-- Input token embedding $\mathrm{Emb} : \mathrm{Fin}\,S \to \mathbb{R}^d$. -/
  emb : Fin S → Fin d → ℝ
  /-- Parallel causal relative-position attention heads. -/
  heads : Fin H → RelPosHead d
  /-- Output projection matrix $\bm{W}_O \in \mathbb{R}^{d \times (H d)}$. -/
  wO : Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Signed two's-complement $p$-bit quantizer for exponentiated scores per head. -/
  quantScoreExp : Fin H → ℝ → ZMod (2 ^ p)
  /-- Per-head score dequantization offset. -/
  scoreZeroPt : Fin H → ℝ
  /-- Score dequantization scale factor. -/
  scoreScale : ℝ
  /-- Signed two's-complement $p$-bit quantizer for projected value coordinates. -/
  quantValueCoord : Fin d → ℝ → ZMod (2 ^ p)
  /-- Per-coordinate value dequantization offset. -/
  valueZeroPt : Fin d → ℝ
  /-- Value dequantization scale factor. -/
  valueScale : ℝ
  /-- Coordinatewise layer normalization gain vector. -/
  lnGain : Fin d → ℝ
  /-- Coordinatewise layer normalization bias vector. -/
  lnBias : Fin d → ℝ
  /-- Layer normalization variance stabilizer. -/
  lnEps : ℝ
  /-- First ReLU feed-forward weight matrix. -/
  ffnW1 : Matrix (Fin d) (Fin d) ℝ
  /-- Second ReLU feed-forward weight matrix. -/
  ffnW2 : Matrix (Fin d) (Fin d) ℝ
  /-- Final affine readout layer. -/
  outLinear : NeuralNetwork.AffineLayer d S
  /-- Final output map. -/
  outAct : (Fin S → ℝ) → (Fin S → ℝ)

namespace SignedOneLayerTransformer

/-- View of a signed two's-complement $p$-bit transformer as a `PBitsOneLayerTransformer` over
`ZMod (2 ^ p)`. -/
def toPBits {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    PBitsOneLayerTransformer S H d (fun _ ↦ ZMod (2 ^ p)) (fun _ ↦ ZMod (2 ^ p)) where
  emb := M.emb
  heads := M.heads
  wO := M.wO
  quantScoreExp := M.quantScoreExp
  decodeScore := fun h z ↦ M.scoreZeroPt h + M.scoreScale * (signedDecode p z : ℝ)
  quantValueCoord := M.quantValueCoord
  dequantAttn := fun a v ↦ M.valueZeroPt a + M.valueScale * (signedDecode p v : ℝ)
  lnGain := M.lnGain
  lnBias := M.lnBias
  lnEps := M.lnEps
  ffnW1 := M.ffnW1
  ffnW2 := M.ffnW2
  outLinear := M.outLinear
  outAct := M.outAct

/-- Next-symbol prediction of `SignedOneLayerTransformer` via two's-complement `ZMod (2 ^ p)`
accumulation. -/
noncomputable def predict {S H d p T : ℕ} (M : SignedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  M.toPBits.predict seq x

lemma predict_eq_toPBits {S H d p T : ℕ} (M : SignedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (x : Fin S) :
    M.predict seq x = M.toPBits.predict seq x := by rfl

@[simp] lemma toPBits_emb {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.emb = M.emb := by rfl

@[simp] lemma toPBits_heads {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.heads = M.heads := by rfl

@[simp] lemma toPBits_wO {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.wO = M.wO := by rfl

@[simp] lemma toPBits_quantScoreExp {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.quantScoreExp = M.quantScoreExp := by rfl

@[simp] lemma toPBits_decodeScore {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p)
    (h : Fin H) (z : ZMod (2 ^ p)) :
    M.toPBits.decodeScore h z = M.scoreZeroPt h + M.scoreScale * (signedDecode p z : ℝ) := by rfl

@[simp] lemma toPBits_quantValueCoord {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.quantValueCoord = M.quantValueCoord := by rfl

@[simp] lemma toPBits_dequantAttn {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p)
    (a : Fin d) (v : ZMod (2 ^ p)) :
    M.toPBits.dequantAttn a v = M.valueZeroPt a + M.valueScale * (signedDecode p v : ℝ) := by rfl

@[simp] lemma toPBits_lnGain {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.lnGain = M.lnGain := by rfl

@[simp] lemma toPBits_lnBias {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.lnBias = M.lnBias := by rfl

@[simp] lemma toPBits_lnEps {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.lnEps = M.lnEps := by rfl

@[simp] lemma toPBits_ffnW1 {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.ffnW1 = M.ffnW1 := by rfl

@[simp] lemma toPBits_ffnW2 {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.ffnW2 = M.ffnW2 := by rfl

@[simp] lemma toPBits_outLinear {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.outLinear = M.outLinear := by rfl

@[simp] lemma toPBits_outAct {S H d p : ℕ} (M : SignedOneLayerTransformer S H d p) :
    M.toPBits.outAct = M.outAct := by rfl

end SignedOneLayerTransformer

/-! ### Part 3: Real-Valued $p$-Bit Codebooks and Binary Floating-Point Arithmetic -/

/-- Sequence-level $1$-layer transformer with arbitrary $2^p$-element real-valued codebooks
(`scoreCode`, `valueCode`), covering exact-in-precision fixed-point and
floating-point arithmetic. -/
@[ext]
structure CodebookOneLayerTransformer (S H d p : ℕ) where
  /-- Input token embedding $\mathrm{Emb} : \mathrm{Fin}\,S \to \mathbb{R}^d$. -/
  emb : Fin S → Fin d → ℝ
  /-- Parallel causal relative-position attention heads. -/
  heads : Fin H → RelPosHead d
  /-- Output projection matrix $\bm{W}_O \in \mathbb{R}^{d \times (H d)}$. -/
  wO : Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Codebook decoding $p$-bit head-`h` attention score words into $\mathbb{R}$. -/
  scoreCode : Fin H → Fin (2 ^ p) → ℝ
  /-- Quantizer from raw attention scores into $p$-bit codebook indices. -/
  quantScoreExp : Fin H → ℝ → Fin (2 ^ p)
  /-- Codebook decoding $p$-bit value-coordinate words into $\mathbb{R}$. -/
  valueCode : Fin d → Fin (2 ^ p) → ℝ
  /-- Quantizer from projected value coordinates into $p$-bit codebook indices. -/
  quantValueCoord : Fin d → ℝ → Fin (2 ^ p)
  /-- Per-coordinate dequantization offset in $\mathbb{R}^d$. -/
  valueZeroPt : Fin d → ℝ
  /-- Dequantization scale factor. -/
  valueScale : ℝ
  /-- Coordinatewise layer normalization gain vector. -/
  lnGain : Fin d → ℝ
  /-- Coordinatewise layer normalization bias vector. -/
  lnBias : Fin d → ℝ
  /-- Layer normalization variance stabilizer. -/
  lnEps : ℝ
  /-- First ReLU feed-forward weight matrix. -/
  ffnW1 : Matrix (Fin d) (Fin d) ℝ
  /-- Second ReLU feed-forward weight matrix. -/
  ffnW2 : Matrix (Fin d) (Fin d) ℝ
  /-- Final affine readout layer. -/
  outLinear : NeuralNetwork.AffineLayer d S
  /-- Final output map. -/
  outAct : (Fin S → ℝ) → (Fin S → ℝ)

namespace CodebookOneLayerTransformer

/-- Underlying multi-head attention sublayer bundling `M.heads` and `M.wO`. -/
def attnLayer {S H d p : ℕ} (M : CodebookOneLayerTransformer S H d p) : AttnOnlyLayer d H where
  heads := M.heads
  wO := M.wO

/-- Decoded $p$-bit unnormalized attention weight of head `h` at position `i` in `ℝ`. -/
noncomputable def unnormWeight {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (h : Fin H) (i : Fin T) : ℝ :=
  M.scoreCode h (M.quantScoreExp h
    ((M.heads h).score (fun t ↦ M.emb (seq t))
      ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i))

/-- Total attention partition sum $\sum_{i=0}^{T-1} w_i^{(h)}$ in `ℝ`. -/
noncomputable def partSum {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (h : Fin H) : ℝ :=
  ∑ i : Fin T, M.unnormWeight seq h i

lemma partSum_apply {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (h : Fin H) :
    M.partSum seq h = ∑ i : Fin T, M.unnormWeight seq h i := by rfl

/-- Decoded $p$-bit coordinate `a` of token `i`'s normalized multi-head value contribution. -/
noncomputable def tokenValueQuant {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (Z : Fin H → ℝ) (i : Fin T) (a : Fin d) : ℝ :=
  M.valueCode a (M.quantValueCoord a
    (∑ h : Fin H,
      (M.unnormWeight seq h i / Z h) *
        ((M.attnLayer.wOBlock h).mulVec
          ((M.heads h).wV.mulVec
            (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a))

/-- Accumulated attention output coordinate `a` summed across `Fin T` in `ℝ`. -/
noncomputable def attnAccum {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (a : Fin d) : ℝ :=
  ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a

lemma attnAccum_apply {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (a : Fin d) :
    M.attnAccum seq a = ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a := by rfl

/-- Dequantized attention sublayer output vector in $\mathbb{R}^d$. -/
noncomputable def attnVec {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (a : Fin d) : ℝ :=
  M.valueZeroPt a + M.valueScale * M.attnAccum seq a

lemma attnVec_apply {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (a : Fin d) :
    M.attnVec seq a = M.valueZeroPt a + M.valueScale * M.attnAccum seq a := by rfl

/-- Final hidden representation in $\mathbb{R}^d$ at `0 < T`. -/
noncomputable def finalHidden {S H d p T : ℕ} (hT : 0 < T)
    (M : CodebookOneLayerTransformer S H d p) (seq : Fin T → Fin S) : Fin d → ℝ :=
  let xTilde := M.emb (seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) + M.attnVec seq
  let y := M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
  NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde

lemma finalHidden_def {S H d p T : ℕ} (hT : 0 < T)
    (M : CodebookOneLayerTransformer S H d p) (seq : Fin T → Fin S) :
    M.finalHidden hT seq =
      let xTilde := M.emb (seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) + M.attnVec seq
      let y := M.ffnW2.mulVec
        (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
      NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde := by rfl

/-- Next-symbol prediction at `0 < T` (returning `0` when `T = 0`). -/
noncomputable def predict {S H d p T : ℕ}
    (M : CodebookOneLayerTransformer S H d p) (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  if hT : 0 < T then
    M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x
  else 0

@[simp]
lemma predict_of_pos {S H d p T : ℕ} (hT : 0 < T)
    (M : CodebookOneLayerTransformer S H d p) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict seq x = M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x := by
  rw [show M.predict seq x =
    if h : 0 < T then M.outAct (M.outLinear.eval (M.finalHidden h seq)) x else 0 from rfl]
  simp [hT]

/-- Exact-in-precision $p$-bit codebook closure on sequences of length `T`: every subset partial
sum of unnormalized attention weights and normalized value contributions remains representable in
the $2^p$-element codebooks `scoreCode h` and `valueCode a`. -/
def FitsInCodebook {S H d p : ℕ} (M : CodebookOneLayerTransformer S H d p) (T : ℕ) : Prop :=
  ∀ (seq : Fin T → Fin S) (s : Finset (Fin T)),
    (∀ h : Fin H, (∑ i ∈ s, M.unnormWeight seq h i) ∈ Set.range (M.scoreCode h)) ∧
      (∀ a : Fin d,
        (∑ i ∈ s, M.tokenValueQuant seq (M.partSum seq) i a) ∈ Set.range (M.valueCode a))

lemma fitsInCodebook_iff {S H d p T : ℕ} {M : CodebookOneLayerTransformer S H d p} :
    M.FitsInCodebook T ↔
      ∀ (seq : Fin T → Fin S) (s : Finset (Fin T)),
        (∀ h : Fin H, (∑ i ∈ s, M.unnormWeight seq h i) ∈ Set.range (M.scoreCode h)) ∧
          (∀ a : Fin d,
            (∑ i ∈ s, M.tokenValueQuant seq (M.partSum seq) i a) ∈
              Set.range (M.valueCode a)) := by rfl

lemma unnormWeight_congr {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    {seq₁ seq₂ : Fin T → Fin S} (h : Fin H) (i : Fin T)
    (hi : seq₁ i = seq₂ i)
    (hlast : seq₁ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ =
      seq₂ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩) :
    M.unnormWeight seq₁ h i = M.unnormWeight seq₂ h i := by
  rw [show M.unnormWeight seq₁ h i =
      M.scoreCode h (M.quantScoreExp h
        ((M.heads h).score (fun t ↦ M.emb (seq₁ t))
          ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i)) from rfl,
    show M.unnormWeight seq₂ h i =
      M.scoreCode h (M.quantScoreExp h
        ((M.heads h).score (fun t ↦ M.emb (seq₂ t))
          ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i)) from rfl,
    RelPosHead.score_apply, RelPosHead.score_apply, hi, hlast]

lemma tokenValueQuant_congr {S H d p T : ℕ} (M : CodebookOneLayerTransformer S H d p)
    {seq₁ seq₂ : Fin T → Fin S} (Z : Fin H → ℝ) (i : Fin T) (a : Fin d)
    (hi : seq₁ i = seq₂ i)
    (hlast : seq₁ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ =
      seq₂ ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩) :
    M.tokenValueQuant seq₁ Z i a = M.tokenValueQuant seq₂ Z i a := by
  have hw : ∀ h : Fin H, M.unnormWeight seq₁ h i = M.unnormWeight seq₂ h i :=
    fun h ↦ M.unnormWeight_congr h i hi hlast
  simp only [tokenValueQuant, hw, hi]

end CodebookOneLayerTransformer

namespace QuantizedOneLayerTransformer

/-- Embeds an unsigned $p$-bit `QuantizedOneLayerTransformer` into `CodebookOneLayerTransformer`. -/
def toCodebook {S H d p : ℕ} (M : QuantizedOneLayerTransformer S H d p) :
    CodebookOneLayerTransformer S H d p where
  emb := M.emb
  heads := M.heads
  wO := M.wO
  scoreCode := fun _ c ↦ (c.val : ℝ)
  quantScoreExp := M.quantScoreExp
  valueCode := fun _ c ↦ (c.val : ℝ)
  quantValueCoord := M.quantValueCoord
  valueZeroPt := M.valueZeroPt
  valueScale := M.valueScale
  lnGain := M.lnGain
  lnBias := M.lnBias
  lnEps := M.lnEps
  ffnW1 := M.ffnW1
  ffnW2 := M.ffnW2
  outLinear := M.outLinear
  outAct := M.outAct

lemma toCodebook_predict {S H d p T : ℕ} (M : QuantizedOneLayerTransformer S H d p)
    (seq : Fin T → Fin S) (x : Fin S) :
    M.toCodebook.predict seq x = M.predict seq x := by
  by_cases hT : 0 < T
  · have hu : ∀ h i, M.toCodebook.unnormWeight seq h i = (M.unnormWeight seq h i : ℝ) :=
      fun _ _ ↦ rfl
    have hp : ∀ h, M.toCodebook.partSum seq h = (M.partSum seq h : ℝ) := fun h ↦ by
      simp only [CodebookOneLayerTransformer.partSum, partSum_apply, hu, Nat.cast_sum]
    have htv : ∀ i a, M.toCodebook.tokenValueQuant seq (M.toCodebook.partSum seq) i a =
        (M.tokenValueQuant seq (M.partSum seq) i a : ℝ) := fun i a ↦ by
      dsimp only [CodebookOneLayerTransformer.tokenValueQuant, tokenValueQuant_apply]
      have hsum :
          (∑ h : Fin H,
            (M.toCodebook.unnormWeight seq h i / M.toCodebook.partSum seq h) *
              ((M.toCodebook.attnLayer.wOBlock h).mulVec
                ((M.toCodebook.heads h).wV.mulVec
                  (M.toCodebook.emb (seq i) +
                    (M.toCodebook.heads h).posV ((T - 1) - i.val)))) a) =
          ∑ h : Fin H, ((M.unnormWeight seq h i : ℝ) / (M.partSum seq h : ℝ)) *
            ((M.attnLayer.wOBlock h).mulVec
              ((M.heads h).wV.mulVec
                (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [hu h i, hp h]
        rfl
      rw [hsum]
      rfl
    have ha : ∀ a, M.toCodebook.attnAccum seq a = (M.attnAccum seq a : ℝ) := fun a ↦ by
      simp only [CodebookOneLayerTransformer.attnAccum, attnAccum_apply, htv, Nat.cast_sum]
    have hv : M.toCodebook.attnVec seq = M.attnVec seq := by
      ext a
      dsimp only [CodebookOneLayerTransformer.attnVec, attnVec_apply]
      rw [ha a]
      rfl
    rw [CodebookOneLayerTransformer.predict_of_pos hT, predict_of_pos hT]
    dsimp only [CodebookOneLayerTransformer.finalHidden, finalHidden_def]
    rw [hv]
    rfl
  · simp [CodebookOneLayerTransformer.predict, predict, hT]

lemma toCodebook_fitsInCodebook {S H d p T : ℕ} {M : QuantizedOneLayerTransformer S H d p}
    (hFit : M.FitsInPBits T) : M.toCodebook.FitsInCodebook T := by
  intro seq s
  have hseq := (fitsInPBits_iff.mp hFit) seq
  have hu : ∀ h i, M.toCodebook.unnormWeight seq h i = (M.unnormWeight seq h i : ℝ) :=
    fun _ _ ↦ rfl
  have hp : ∀ h, M.toCodebook.partSum seq h = (M.partSum seq h : ℝ) := fun h ↦ by
    simp only [CodebookOneLayerTransformer.partSum, partSum_apply, hu, Nat.cast_sum]
  have htv : ∀ i a, M.toCodebook.tokenValueQuant seq (M.toCodebook.partSum seq) i a =
      (M.tokenValueQuant seq (M.partSum seq) i a : ℝ) := fun i a ↦ by
    dsimp only [CodebookOneLayerTransformer.tokenValueQuant, tokenValueQuant_apply]
    have hsum :
        (∑ h : Fin H,
          (M.toCodebook.unnormWeight seq h i / M.toCodebook.partSum seq h) *
            ((M.toCodebook.attnLayer.wOBlock h).mulVec
              ((M.toCodebook.heads h).wV.mulVec
                (M.toCodebook.emb (seq i) +
                  (M.toCodebook.heads h).posV ((T - 1) - i.val)))) a) =
        ∑ h : Fin H, ((M.unnormWeight seq h i : ℝ) / (M.partSum seq h : ℝ)) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec
              (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hu h i, hp h]
      rfl
    rw [hsum]
    rfl
  refine ⟨fun h ↦ ?_, fun a ↦ ?_⟩
  · have hle : ∑ i ∈ s, M.unnormWeight seq h i ≤ M.partSum seq h := by
      simpa [partSum_apply] using
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ ↦ Nat.zero_le _)
    refine ⟨⟨∑ i ∈ s, M.unnormWeight seq h i, lt_of_le_of_lt hle (hseq.1 h).2⟩, ?_⟩
    dsimp only [toCodebook]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hu h i).symm
  · have hle : ∑ i ∈ s, M.tokenValueQuant seq (M.partSum seq) i a ≤ M.attnAccum seq a := by
      simpa [attnAccum_apply] using
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ ↦ Nat.zero_le _)
    refine ⟨⟨∑ i ∈ s, M.tokenValueQuant seq (M.partSum seq) i a,
      lt_of_le_of_lt hle (hseq.2 a)⟩, ?_⟩
    dsimp only [toCodebook]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (htv i a).symm

end QuantizedOneLayerTransformer

/-- IEEE-style binary floating-point format with `1` sign bit, `e` exponent bits, and `m`
significand bits (`1 + e + m` total bits). -/
@[ext]
structure BitFloat (e m : ℕ) where
  /-- Sign bit (`true` for negative, `false` for non-negative). -/
  sign : Bool
  /-- Biased `e`-bit exponent field (`0` for subnormals/zero, `> 0` for normalized values). -/
  exp : Fin (2 ^ e)
  /-- `m`-bit trailing significand field. -/
  mant : Fin (2 ^ m)

namespace BitFloat

/-- Equivalence between `BitFloat e m` and `Bool × Fin (2 ^ e) × Fin (2 ^ m)`. -/
def equivProd (e m : ℕ) : BitFloat e m ≃ Bool × Fin (2 ^ e) × Fin (2 ^ m) where
  toFun x := (x.sign, x.exp, x.mant)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by rcases x with ⟨_, _, _⟩; rfl

instance (e m : ℕ) : Fintype (BitFloat e m) :=
  Fintype.ofEquiv _ (equivProd e m).symm

lemma card (e m : ℕ) : Fintype.card (BitFloat e m) = 2 ^ (1 + e + m) := by
  rw [Fintype.card_congr (equivProd e m), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, pow_add, pow_add, pow_one, mul_assoc]

/-- Real value of `x : BitFloat e m` under IEEE-style normalized and subnormal decoding with
exponent bias `2 ^ (e - 1) - 1` (`0` when `e = 0`). -/
noncomputable def toReal {e m : ℕ} (x : BitFloat e m) : ℝ :=
  let sgn : ℝ := if x.sign then -1 else 1
  let bias : ℤ := if e = 0 then 0 else (2 ^ (e - 1) : ℤ) - 1
  if x.exp.val = 0 then
    sgn * ((x.mant.val : ℝ) / (2 ^ m : ℝ)) * (2 : ℝ) ^ ((1 : ℤ) - bias)
  else
    sgn * (1 + (x.mant.val : ℝ) / (2 ^ m : ℝ)) * (2 : ℝ) ^ ((x.exp.val : ℤ) - bias)

lemma toReal_def {e m : ℕ} (x : BitFloat e m) :
    x.toReal =
      let sgn : ℝ := if x.sign then -1 else 1
      let bias : ℤ := if e = 0 then 0 else (2 ^ (e - 1) : ℤ) - 1
      if x.exp.val = 0 then
        sgn * ((x.mant.val : ℝ) / (2 ^ m : ℝ)) * (2 : ℝ) ^ ((1 : ℤ) - bias)
      else
        sgn * (1 + (x.mant.val : ℝ) / (2 ^ m : ℝ)) * (2 : ℝ) ^ ((x.exp.val : ℤ) - bias) := by rfl

end BitFloat

/-- Sequence-level binary floating-point $1$-layer transformer with `1` sign bit, `e` exponent
bits, and `m` mantissa bits (`1 + e + m ≤ p`). -/
@[ext]
structure FloatOneLayerTransformer (S H d e m : ℕ) where
  /-- Input token embedding $\mathrm{Emb} : \mathrm{Fin}\,S \to \mathbb{R}^d$. -/
  emb : Fin S → Fin d → ℝ
  /-- Parallel causal relative-position attention heads. -/
  heads : Fin H → RelPosHead d
  /-- Output projection matrix $\bm{W}_O \in \mathbb{R}^{d \times (H d)}$. -/
  wO : Matrix (Fin d) (Fin (H * d)) ℝ
  /-- Binary floating-point quantizer for exponentiated scores per head. -/
  quantScoreExp : Fin H → ℝ → BitFloat e m
  /-- Binary floating-point quantizer for per-token projected value coordinates. -/
  quantValueCoord : Fin d → ℝ → BitFloat e m
  /-- Per-coordinate output offset in $\mathbb{R}^d$. -/
  valueZeroPt : Fin d → ℝ
  /-- Output scale factor. -/
  valueScale : ℝ
  /-- Coordinatewise layer normalization gain vector. -/
  lnGain : Fin d → ℝ
  /-- Coordinatewise layer normalization bias vector. -/
  lnBias : Fin d → ℝ
  /-- Layer normalization variance stabilizer. -/
  lnEps : ℝ
  /-- First ReLU feed-forward weight matrix. -/
  ffnW1 : Matrix (Fin d) (Fin d) ℝ
  /-- Second ReLU feed-forward weight matrix. -/
  ffnW2 : Matrix (Fin d) (Fin d) ℝ
  /-- Final affine readout layer. -/
  outLinear : NeuralNetwork.AffineLayer d S
  /-- Final output map. -/
  outAct : (Fin S → ℝ) → (Fin S → ℝ)

namespace FloatOneLayerTransformer

/-- Underlying multi-head attention sublayer bundling `M.heads` and `M.wO`. -/
def attnLayer {S H d e m : ℕ} (M : FloatOneLayerTransformer S H d e m) : AttnOnlyLayer d H where
  heads := M.heads
  wO := M.wO

lemma attnLayer_def {S H d e m : ℕ} (M : FloatOneLayerTransformer S H d e m) :
    M.attnLayer = ⟨M.heads, M.wO⟩ := by rfl

/-- Floating-point unnormalized attention weight of head `h` at position `i` in `ℝ`. -/
noncomputable def unnormWeight {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (h : Fin H) (i : Fin T) : ℝ :=
  (M.quantScoreExp h
    ((M.heads h).score (fun t ↦ M.emb (seq t))
      ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i)).toReal

lemma unnormWeight_apply {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (h : Fin H) (i : Fin T) :
    M.unnormWeight seq h i = (M.quantScoreExp h
      ((M.heads h).score (fun t ↦ M.emb (seq t))
        ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ i)).toReal := by rfl

/-- Total floating-point attention partition sum $\sum_{i=0}^{T-1} w_i^{(h)}$ in `ℝ`. -/
noncomputable def partSum {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (h : Fin H) : ℝ :=
  ∑ i : Fin T, M.unnormWeight seq h i

lemma partSum_apply {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (h : Fin H) :
    M.partSum seq h = ∑ i : Fin T, M.unnormWeight seq h i := by rfl

/-- Floating-point quantized coordinate `a` of token `i`'s normalized value contribution. -/
noncomputable def tokenValueQuant {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (Z : Fin H → ℝ) (i : Fin T) (a : Fin d) : ℝ :=
  (M.quantValueCoord a
    (∑ h : Fin H,
      (M.unnormWeight seq h i / Z h) *
        ((M.attnLayer.wOBlock h).mulVec
          ((M.heads h).wV.mulVec
            (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a)).toReal

lemma tokenValueQuant_apply {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (Z : Fin H → ℝ) (i : Fin T) (a : Fin d) :
    M.tokenValueQuant seq Z i a = (M.quantValueCoord a
      (∑ h : Fin H,
        (M.unnormWeight seq h i / Z h) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec
              (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a)).toReal := by rfl

/-- Accumulated attention output coordinate `a` summed across `Fin T` in `ℝ`. -/
noncomputable def attnAccum {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (a : Fin d) : ℝ :=
  ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a

lemma attnAccum_apply {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (a : Fin d) :
    M.attnAccum seq a = ∑ i : Fin T, M.tokenValueQuant seq (M.partSum seq) i a := by rfl

/-- Attention sublayer output vector in $\mathbb{R}^d$. -/
noncomputable def attnVec {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (a : Fin d) : ℝ :=
  M.valueZeroPt a + M.valueScale * M.attnAccum seq a

lemma attnVec_apply {S H d e m T : ℕ} (M : FloatOneLayerTransformer S H d e m)
    (seq : Fin T → Fin S) (a : Fin d) :
    M.attnVec seq a = M.valueZeroPt a + M.valueScale * M.attnAccum seq a := by rfl

/-- Final hidden representation in $\mathbb{R}^d$ at `0 < T`. -/
noncomputable def finalHidden {S H d e m T : ℕ} (hT : 0 < T)
    (M : FloatOneLayerTransformer S H d e m) (seq : Fin T → Fin S) : Fin d → ℝ :=
  let xTilde := M.emb (seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) + M.attnVec seq
  let y := M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
  NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde

lemma finalHidden_def {S H d e m T : ℕ} (hT : 0 < T)
    (M : FloatOneLayerTransformer S H d e m) (seq : Fin T → Fin S) :
    M.finalHidden hT seq =
      let xTilde := M.emb (seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) + M.attnVec seq
      let y := M.ffnW2.mulVec
        (NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec xTilde))
      NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y + xTilde := by rfl

/-- Next-symbol prediction at `0 < T` (returning `0` when `T = 0`). -/
noncomputable def predict {S H d e m T : ℕ}
    (M : FloatOneLayerTransformer S H d e m) (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
  if hT : 0 < T then
    M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x
  else 0

@[simp]
lemma predict_of_pos {S H d e m T : ℕ} (hT : 0 < T)
    (M : FloatOneLayerTransformer S H d e m) (seq : Fin T → Fin S) (x : Fin S) :
    M.predict seq x = M.outAct (M.outLinear.eval (M.finalHidden hT seq)) x := by
  rw [show M.predict seq x =
    if h : 0 < T then M.outAct (M.outLinear.eval (M.finalHidden h seq)) x else 0 from rfl]
  simp [hT]

/-- Exact-in-precision floating-point closure on sequences of length `T`: every subset partial
sum of attention scores and value contributions stays representable in `BitFloat e m`. -/
def FitsInFloat {S H d e m : ℕ} (M : FloatOneLayerTransformer S H d e m) (T : ℕ) : Prop :=
  ∀ (seq : Fin T → Fin S) (s : Finset (Fin T)),
    (∀ h : Fin H,
      (∑ i ∈ s, M.unnormWeight seq h i) ∈ Set.range (BitFloat.toReal (e := e) (m := m))) ∧
      (∀ a : Fin d,
        (∑ i ∈ s, M.tokenValueQuant seq (M.partSum seq) i a) ∈
          Set.range (BitFloat.toReal (e := e) (m := m)))

lemma fitsInFloat_iff {S H d e m T : ℕ} {M : FloatOneLayerTransformer S H d e m} :
    M.FitsInFloat T ↔
      ∀ (seq : Fin T → Fin S) (s : Finset (Fin T)),
        (∀ h : Fin H,
          (∑ i ∈ s, M.unnormWeight seq h i) ∈ Set.range (BitFloat.toReal (e := e) (m := m))) ∧
          (∀ a : Fin d,
            (∑ i ∈ s, M.tokenValueQuant seq (M.partSum seq) i a) ∈
              Set.range (BitFloat.toReal (e := e) (m := m))) := by rfl

private noncomputable def floatEnc {e m p : ℕ} (hp : 1 + e + m ≤ p) (x : BitFloat e m) :
    Fin (2 ^ p) :=
  Fin.castLE (by rw [BitFloat.card]; exact Nat.pow_le_pow_right (by decide) hp)
    (Fintype.equivFin (BitFloat e m) x)

private noncomputable def floatDec {e m : ℕ} (c : ℕ) : ℝ :=
  if hc : c < Fintype.card (BitFloat e m) then
    ((Fintype.equivFin (BitFloat e m)).symm ⟨c, hc⟩).toReal
  else 0

private lemma floatDec_floatEnc {e m p : ℕ} (hp : 1 + e + m ≤ p) (x : BitFloat e m) :
    floatDec (e := e) (m := m) (floatEnc hp x).val = x.toReal := by
  dsimp only [floatDec, floatEnc]
  simp only [Fin.val_castLE, (Fintype.equivFin (BitFloat e m) x).isLt, ↓reduceDIte,
    Fin.eta, Equiv.symm_apply_apply]

/-- Embeds a `FloatOneLayerTransformer` into `CodebookOneLayerTransformer S H d p` whenever
`1 + e + m ≤ p`. -/
noncomputable def toCodebook {S H d e m p : ℕ} (hp : 1 + e + m ≤ p)
    (M : FloatOneLayerTransformer S H d e m) : CodebookOneLayerTransformer S H d p where
  emb := M.emb
  heads := M.heads
  wO := M.wO
  scoreCode := fun _ c ↦ floatDec (e := e) (m := m) c.val
  quantScoreExp := fun h sc ↦ floatEnc hp (M.quantScoreExp h sc)
  valueCode := fun _ c ↦ floatDec (e := e) (m := m) c.val
  quantValueCoord := fun a v ↦ floatEnc hp (M.quantValueCoord a v)
  valueZeroPt := M.valueZeroPt
  valueScale := M.valueScale
  lnGain := M.lnGain
  lnBias := M.lnBias
  lnEps := M.lnEps
  ffnW1 := M.ffnW1
  ffnW2 := M.ffnW2
  outLinear := M.outLinear
  outAct := M.outAct

lemma toCodebook_predict {S H d e m p T : ℕ} (hp : 1 + e + m ≤ p)
    (M : FloatOneLayerTransformer S H d e m) (seq : Fin T → Fin S) (x : Fin S) :
    (M.toCodebook hp).predict seq x = M.predict seq x := by
  by_cases hT : 0 < T
  · have hu : ∀ h i, (M.toCodebook hp).unnormWeight seq h i = M.unnormWeight seq h i :=
      fun h i ↦ floatDec_floatEnc hp _
    have hps : ∀ h, (M.toCodebook hp).partSum seq h = M.partSum seq h := fun h ↦ by
      simp only [CodebookOneLayerTransformer.partSum, partSum, hu]
    have htv : ∀ i a, (M.toCodebook hp).tokenValueQuant seq ((M.toCodebook hp).partSum seq) i a =
        M.tokenValueQuant seq (M.partSum seq) i a := fun i a ↦ by
      dsimp only [CodebookOneLayerTransformer.tokenValueQuant, tokenValueQuant]
      have hsum :
          (∑ h : Fin H,
            ((M.toCodebook hp).unnormWeight seq h i / (M.toCodebook hp).partSum seq h) *
              (((M.toCodebook hp).attnLayer.wOBlock h).mulVec
                (((M.toCodebook hp).heads h).wV.mulVec
                  ((M.toCodebook hp).emb (seq i) +
                    ((M.toCodebook hp).heads h).posV ((T - 1) - i.val)))) a) =
          ∑ h : Fin H, (M.unnormWeight seq h i / M.partSum seq h) *
            ((M.attnLayer.wOBlock h).mulVec
              ((M.heads h).wV.mulVec
                (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [hu h i, hps h]
        rfl
      rw [hsum]
      exact floatDec_floatEnc hp _
    have ha : ∀ a, (M.toCodebook hp).attnAccum seq a = M.attnAccum seq a := fun a ↦ by
      simp only [CodebookOneLayerTransformer.attnAccum, attnAccum, htv]
    have hv : (M.toCodebook hp).attnVec seq = M.attnVec seq := by
      ext a
      dsimp only [CodebookOneLayerTransformer.attnVec, attnVec]
      rw [ha a]
      rfl
    rw [CodebookOneLayerTransformer.predict_of_pos hT, predict_of_pos hT]
    dsimp only [CodebookOneLayerTransformer.finalHidden, finalHidden]
    rw [hv]
    rfl
  · simp [CodebookOneLayerTransformer.predict, predict, hT]

lemma toCodebook_fitsInCodebook {S H d e m p T : ℕ} (hp : 1 + e + m ≤ p)
    {M : FloatOneLayerTransformer S H d e m} (hFit : M.FitsInFloat T) :
    (M.toCodebook hp).FitsInCodebook T := by
  intro seq s
  have hseq := hFit seq s
  have hu : ∀ h i, (M.toCodebook hp).unnormWeight seq h i = M.unnormWeight seq h i :=
    fun h i ↦ floatDec_floatEnc hp _
  have hps : ∀ h, (M.toCodebook hp).partSum seq h = M.partSum seq h := fun h ↦ by
    simp only [CodebookOneLayerTransformer.partSum, partSum, hu]
  have htv : ∀ i a, (M.toCodebook hp).tokenValueQuant seq ((M.toCodebook hp).partSum seq) i a =
      M.tokenValueQuant seq (M.partSum seq) i a := fun i a ↦ by
    dsimp only [CodebookOneLayerTransformer.tokenValueQuant, tokenValueQuant]
    have hsum :
        (∑ h : Fin H,
          ((M.toCodebook hp).unnormWeight seq h i / (M.toCodebook hp).partSum seq h) *
            (((M.toCodebook hp).attnLayer.wOBlock h).mulVec
              (((M.toCodebook hp).heads h).wV.mulVec
                ((M.toCodebook hp).emb (seq i) +
                  ((M.toCodebook hp).heads h).posV ((T - 1) - i.val)))) a) =
        ∑ h : Fin H, (M.unnormWeight seq h i / M.partSum seq h) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec
              (M.emb (seq i) + (M.heads h).posV ((T - 1) - i.val)))) a := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hu h i, hps h]
      rfl
    rw [hsum]
    exact floatDec_floatEnc hp _
  refine ⟨fun h ↦ ?_, fun a ↦ ?_⟩
  · rcases hseq.1 h with ⟨x, hx⟩
    refine ⟨floatEnc hp x, ?_⟩
    dsimp only [toCodebook]
    rw [floatDec_floatEnc hp x, hx]
    exact Finset.sum_congr rfl fun i _ ↦ (hu h i).symm
  · rcases hseq.2 a with ⟨x, hx⟩
    refine ⟨floatEnc hp x, ?_⟩
    dsimp only [toCodebook]
    rw [floatDec_floatEnc hp x, hx]
    exact Finset.sum_congr rfl fun i _ ↦ (htv i a).symm

end FloatOneLayerTransformer

end Papers.arxiv_2407_17686
