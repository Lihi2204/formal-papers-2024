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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_17686.Defs

import Papers.arxiv_2407_17686.SoftmaxApprox

/-!
# Logarithmic-Depth Representation of Conditional $k$-Gram Models

This module formalizes the logarithmic-depth attention-only construction for conditional $k$-gram
models from `arXiv:2407.17686v1` (`main.tex:672-677`, `appendix.tex:151-413`), establishing both
an impossibility counterexample to the literal $L = \lceil \log_2(k + 1) \rceil$ layer formula at
$k = 1$ and the sharp repaired $(\lceil \log_2(k + 1) \rceil + 1)$-layer representation theorem
verified under standard Lean axioms:

1. **Counterexample at $k = 1, L = 1$ (`not_attnOnlyRepresentsCondKGram_one_layer_one`)**: for
   every alphabet size $S \ge 2$ and every embedding dimension $d \in \mathbb{N}$, no $1$-layer,
   $1$-head attention-only transformer uniformly represents the conditional $1$-gram model, even
   though $\lceil \log_2(1 + 1) \rceil = 1$ (`clog_two_one_add_one`).
2. **Dimension and depth schedules (`logDepthLayers`, `logDepthDim`, `logDepthDim_le`)**: exact
   $(\lceil \log_2(k + 1) \rceil + 1)$-layer depth schedule and embedding dimension
   $(2^{\lceil \log_2(k + 1) \rceil} + 1) S + \lceil \log_2(k + 1) \rceil + 1 \le 2 k (S + 1) + S$
   for $k \ge 1$.
3. **Sharp repaired Theorem 4.4 (`attnOnlyRepresentsCondKGram_zero`, `theorem_logk`,
   `attnOnlyRepresentsCondKGram_logDepth`)**: $\lceil \log_2(k + 1) \rceil$ binary-doubling
   relative-position layers followed by one unscrambling induction-head layer uniformly represent
   the conditional $k$-gram model with $1$ head per layer.

## Main declarations

- `Papers.arxiv_2407_17686.logDepthLayers`, `Papers.arxiv_2407_17686.logDepthDim`,
  `Papers.arxiv_2407_17686.logDepthDim_le`.
- `Papers.arxiv_2407_17686.clog_two_one_add_one`,
  `Papers.arxiv_2407_17686.not_attnOnlyRepresentsCondKGram_one_layer_one`.
- `Papers.arxiv_2407_17686.attnOnlyRepresentsCondKGram_zero`,
  `Papers.arxiv_2407_17686.theorem_logk`,
  `Papers.arxiv_2407_17686.attnOnlyRepresentsCondKGram_logDepth`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `main.tex:672-677`: `logDepthLayers`, `logDepthDim`, `logDepthDim_le`,
  `theorem_logk`, `attnOnlyRepresentsCondKGram_logDepth`.
- `appendix.tex:151-413`: binary-doubling relative-position layers, recursive
  unscrambling linear map $\bm{L}^\star$, and final matching attention layer.

## Formalization Notes

In `main.tex:672-674`, the layer count is stated as
$L = \lceil \log_2(k + 1) \rceil$, whereas the proof in `appendix.tex:151-413` uses
$\ell^\star = \lceil \log_2(k + 1) \rceil$ doubling layers indexed $0, \dots, \ell^\star - 1$ plus
an additional final matching layer indexed $\ell = \ell^\star$ (`appendix.tex:273`), totaling
$\ell^\star + 1 = \lceil \log_2(k + 1) \rceil + 1$ layers. At $k = 1$,
$\lceil \log_2(1 + 1) \rceil = 1$, and `not_attnOnlyRepresentsCondKGram_one_layer_one` proves that
no $1$-layer, $1$-head attention-only transformer can represent the conditional $1$-gram model for
any $S \ge 2$ and any $d \in \mathbb{N}$; `theorem_logk` proves the sharp repaired bound
$L = \lceil \log_2(k + 1) \rceil + 1$.
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Depth and Embedding Dimension Schedules -/

/-- Repaired logarithmic layer schedule $\lceil \log_2(k + 1) \rceil + 1$ consisting of
$\ell^\star = \lceil \log_2(k + 1) \rceil$ binary-doubling layers and $1$ final matching layer
(`appendix.tex:153, 273`). -/
def logDepthLayers (k : ℕ) : ℕ :=
  Nat.clog 2 (k + 1) + 1

lemma logDepthLayers_def : logDepthLayers = fun k ↦ Nat.clog 2 (k + 1) + 1 := by rfl

@[simp, grind =]
lemma logDepthLayers_apply (k : ℕ) : logDepthLayers k = Nat.clog 2 (k + 1) + 1 := by rfl

/-- Embedding dimension $(k^\star + 1) S + \ell^\star + 1$ where
$\ell^\star = \lceil \log_2(k + 1) \rceil$ and $k^\star = 2^{\ell^\star}$ (`appendix.tex:157`). -/
def logDepthDim (k S : ℕ) : ℕ :=
  (2 ^ Nat.clog 2 (k + 1) + 1) * S + Nat.clog 2 (k + 1) + 1

lemma logDepthDim_def :
    logDepthDim = fun k S ↦ (2 ^ Nat.clog 2 (k + 1) + 1) * S + Nat.clog 2 (k + 1) + 1 := by rfl

@[simp, grind =]
lemma logDepthDim_apply (k S : ℕ) :
    logDepthDim k S = (2 ^ Nat.clog 2 (k + 1) + 1) * S + Nat.clog 2 (k + 1) + 1 := by rfl

private lemma le_pow_clog_two (n : ℕ) : n ≤ 2 ^ Nat.clog 2 n :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp le_rfl

private lemma pow_clog_two_le_two_mul {k : ℕ} (hk : 1 ≤ k) :
    2 ^ Nat.clog 2 (k + 1) ≤ 2 * k := by
  set ℓ := Nat.clog 2 (k + 1)
  have hpos : 0 < ℓ := Nat.clog_pos Nat.one_lt_two (by omega)
  have hnot : ¬ (ℓ ≤ ℓ - 1) := by omega
  have hlt : 2 ^ (ℓ - 1) < k + 1 := by
    by_contra hge
    exact hnot ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.not_lt.mp hge))
  have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ']
  omega

private lemma add_one_le_two_pow {m : ℕ} (hm : 2 ≤ m) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 1 with rfl | hr
    · norm_num
    · have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h2 : r + 1 ≤ 2 ^ r := ih (by omega)
      rw [Nat.pow_succ]; omega

/-- For every $k \ge 1$ and alphabet size $S$, the construction dimension
`logDepthDim k S = (2 ^ ⌈log₂(k + 1)⌉ + 1) * S + ⌈log₂(k + 1)⌉ + 1` satisfies the upper bound
`≤ 2 * k * (S + 1) + S` (`main.tex:673`). -/
theorem logDepthDim_le {k : ℕ} (hk : 1 ≤ k) (S : ℕ) :
    logDepthDim k S ≤ 2 * k * (S + 1) + S := by
  rw [logDepthDim_apply]
  set ℓ := Nat.clog 2 (k + 1)
  have hpow : 2 ^ ℓ ≤ 2 * k := pow_clog_two_le_two_mul hk
  have hpos : 0 < ℓ := Nat.clog_pos Nat.one_lt_two (by omega)
  have hℓ : ℓ + 1 ≤ 2 * k := by
    rcases eq_or_ne ℓ 1 with h1 | hne
    · omega
    · exact (add_one_le_two_pow (by omega)).trans hpow
  calc (2 ^ ℓ + 1) * S + ℓ + 1
      = 2 ^ ℓ * S + S + (ℓ + 1) := by ring
    _ ≤ (2 * k) * S + S + 2 * k := by gcongr
    _ = 2 * k * (S + 1) + S := by ring

/-! ### Impossibility Counterexample at $k = 1, L = 1$ -/

/-- At $k = 1$, the unshifted formula $\lceil \log_2(k + 1) \rceil$ evaluates to $1$. -/
theorem clog_two_one_add_one : Nat.clog 2 (1 + 1) = 1 :=
  Nat.clog_eq_one le_rfl le_rfl

private def bit0 (u : Fin 8) : Bool := decide (4 ≤ u.val)
private def bit1 (u : Fin 8) : Bool := decide ((u.val / 2) % 2 = 1)
private def bit2 (u : Fin 8) : Bool := decide (u.val % 2 = 1)

private def counterSym {S : ℕ} (hS : 2 ≤ S) (b : Bool) : Fin S :=
  if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma apply_counterSym {S : ℕ} (hS : 2 ≤ S) (f : Fin S → ℝ) (b : Bool) :
    f (counterSym hS b) =
      f ⟨0, by omega⟩ + (if b then (1 : ℝ) else 0) * (f ⟨1, by omega⟩ - f ⟨0, by omega⟩) := by
  cases b <;> simp [counterSym]

private def counterSeq {S : ℕ} (hS : 2 ≤ S) (u : Fin 8) (i : Fin 7) : Fin S :=
  match i.val with
  | 0 => counterSym hS (bit0 u)
  | 1 => counterSym hS (bit1 u)
  | 2 => counterSym hS (bit2 u)
  | 4 => ⟨1, by omega⟩
  | _ => ⟨0, by omega⟩

private noncomputable def targetKGram : Fin 8 → ℝ :=
  ![1 / 5, 1 / 2, 1 / 2, 2 / 3, 1 / 4, 2 / 3, 1 / 3, 1 / 2]

private def farkasDual : Fin 8 → ℝ :=
  ![-10, -16, 20, 6, 8, 18, -18, -8]

private lemma mem_matchIndices_one_fin7 {S : ℕ} (seq : Fin 7 → Fin S) (i : Fin 7) :
    i ∈ matchIndices 1 seq ⟨6, by omega⟩ ↔
      ∃ hi : 1 ≤ i.val, seq ⟨i.val - 1, by omega⟩ = seq ⟨6, by omega⟩ := by
  have hi7 : i.val < 7 := i.isLt
  rw [mem_matchIndices_iff, historyMatches_iff]
  refine ⟨fun ⟨_, hi, _, h⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, h⟩ ↦ ⟨by dsimp; omega, hi, by dsimp; omega, ?_⟩⟩
  · simpa using h ⟨0, Nat.one_pos⟩
  · intro j
    have hj : j.val = 0 := by omega
    simpa [hj] using h

private lemma matchIndices_counterSeq_nonempty {S : ℕ} (hS : 2 ≤ S) (u : Fin 8) :
    (matchIndices 1 (counterSeq hS u) ⟨6, by omega⟩).Nonempty :=
  ⟨⟨4, by omega⟩, (mem_matchIndices_one_fin7 _ _).mpr ⟨by dsimp; omega, rfl⟩⟩

private lemma condKGram_counterSeq {S : ℕ} (hS : 2 ≤ S) (u : Fin 8) :
    condKGram 1 (counterSeq hS u) ⟨1, by omega⟩ = targetKGram u := by
  rw [condKGram_eq_sum_oneHotVec 1 (by omega)]
  set M := matchIndices 1 (counterSeq hS u) ⟨6, by omega⟩
  have hfilt : (Finset.univ : Finset (Fin 7)).filter (· ∈ M) = M := by ext i; simp
  have hnum : (∑ i ∈ M, oneHotVec (counterSeq hS u i) ⟨1, by omega⟩) =
      ∑ i : Fin 7, if i ∈ M then oneHotVec (counterSeq hS u i) ⟨1, by omega⟩ else 0 := by
    rw [← Finset.sum_filter, hfilt]
  have hden : (M.card : ℝ) = ∑ i : Fin 7, if i ∈ M then (1 : ℝ) else 0 := by
    have h1 : (M.card : ℝ) = ∑ _i ∈ M, (1 : ℝ) := by simp
    rw [h1, ← Finset.sum_filter, hfilt]
  rw [hnum, hden]
  simp only [Fin.sum_univ_seven, M, mem_matchIndices_one_fin7]
  fin_cases u <;>
    simp [counterSeq, counterSym, oneHotVec_apply, bit0, bit1, bit2, targetKGram,
      Fin.ext_iff] <;>
    norm_num

private lemma sum_orthog_counterSeq {S : ℕ} (hS : 2 ≤ S) (F : Fin 7 → Fin S → ℝ)
    (w : Fin 8 → ℝ)
    (hw0 : ∑ u : Fin 8, w u = 0)
    (hwb0 : ∑ u : Fin 8, w u * (if bit0 u then (1 : ℝ) else 0) = 0)
    (hwb1 : ∑ u : Fin 8, w u * (if bit1 u then (1 : ℝ) else 0) = 0)
    (hwb2 : ∑ u : Fin 8, w u * (if bit2 u then (1 : ℝ) else 0) = 0) :
    ∑ u : Fin 8, w u * (∑ i : Fin 7, F i (counterSeq hS u i)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hbit : ∀ (c : Fin 7) (b : Fin 8 → Bool),
      (∑ u : Fin 8, w u * (if b u then (1 : ℝ) else 0) = 0) →
      ∑ u : Fin 8, w u * F c (counterSym hS (b u)) = 0 := by
    intro c b hwb
    simp_rw [apply_counterSym hS (F c)]
    have hexp : ∑ u : Fin 8, w u * (F c ⟨0, by omega⟩ +
          (if b u then (1 : ℝ) else 0) * (F c ⟨1, by omega⟩ - F c ⟨0, by omega⟩)) =
        F c ⟨0, by omega⟩ * (∑ u : Fin 8, w u) +
          (F c ⟨1, by omega⟩ - F c ⟨0, by omega⟩) *
            ∑ u : Fin 8, w u * (if b u then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hexp, hw0, hwb]; ring
  have hconst : ∀ (c : Fin 7) (s : Fin S), ∑ u : Fin 8, w u * F c s = 0 := fun c s ↦ by
    rw [← Finset.sum_mul, hw0, zero_mul]
  fin_cases i
  · exact hbit ⟨0, by omega⟩ bit0 hwb0
  · exact hbit ⟨1, by omega⟩ bit1 hwb1
  · exact hbit ⟨2, by omega⟩ bit2 hwb2
  · exact hconst ⟨3, by omega⟩ ⟨0, by omega⟩
  · exact hconst ⟨4, by omega⟩ ⟨1, by omega⟩
  · exact hconst ⟨5, by omega⟩ ⟨0, by omega⟩
  · exact hconst ⟨6, by omega⟩ ⟨0, by omega⟩

private lemma causalMask_seven_last :
    NeuralNetwork.causalMask 7 ⟨6, by omega⟩ = Finset.univ := by
  ext i
  simp only [NeuralNetwork.mem_causalMask_iff, Finset.mem_univ, iff_true]
  omega

/-- No $1$-layer, $1$-head attention-only transformer uniformly represents the conditional
$1$-gram model over an alphabet of size $S \ge 2$, refuting the unshifted layer formula
$L = \lceil \log_2(k + 1) \rceil$ of `main.tex:672-674` at $k = 1$. -/
theorem not_attnOnlyRepresentsCondKGram_one_layer_one {S : ℕ} (hS : 2 ≤ S) (d : ℕ) :
    ¬ AttnOnlyRepresentsCondKGram 1 S 1 d (fun _ ↦ 1) := by
  intro hRep
  rw [attnOnlyRepresentsCondKGram_iff] at hRep
  rcases hRep 7 (by omega) (1 / 20) (by norm_num) with ⟨M, hM⟩
  let s₀ : Fin S := ⟨0, by omega⟩
  let s₁ : Fin S := ⟨1, by omega⟩
  let last : Fin 7 := ⟨6, by omega⟩
  let L₀ : AttnOnlyLayer d 1 := M.layers ⟨0, Nat.one_pos⟩
  let hd : RelPosHead d := L₀.heads ⟨0, Nat.one_pos⟩
  let wO : Matrix (Fin d) (Fin d) ℝ := L₀.wOBlock ⟨0, Nat.one_pos⟩
  let A : Fin 7 → Fin S → ℝ := fun i s ↦
    Real.exp (dotProduct (hd.wK.mulVec (M.emb s + hd.posK (6 - i.val)))
      (hd.wQ.mulVec (M.emb s₀)))
  let B : Fin 7 → Fin S → ℝ := fun i s ↦
    A i s * M.outLinear.eval
      (M.emb s₀ + wO.mulVec (hd.wV.mulVec (M.emb s + hd.posV (6 - i.val)))) s₁
  let q : Fin 8 → ℝ := fun u ↦ ∑ i : Fin 7, A i (counterSeq hS u i)
  let p : Fin 8 → ℝ := fun u ↦ ∑ i : Fin 7, B i (counterSeq hS u i)
  have hq_pos : ∀ u : Fin 8, 0 < q u := fun u ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hqp_eq : ∀ u : Fin 8, q u * M.logits (counterSeq hS u) last s₁ = p u := by
    intro u
    have hseq6 : counterSeq hS u last = s₀ := rfl
    have hid0 : M.hiddenAt (counterSeq hS u) 0 (Nat.zero_le 1) =
        fun t ↦ M.emb (counterSeq hS u t) :=
      funext fun t ↦ M.hiddenAt_zero _ _ t
    have hsc : ∀ i : Fin 7,
        hd.score (fun t ↦ M.emb (counterSeq hS u t)) last i =
          dotProduct (hd.wK.mulVec (M.emb (counterSeq hS u i) + hd.posK (6 - i.val)))
            (hd.wQ.mulVec (M.emb s₀)) := fun _ ↦ by rw [RelPosHead.score_def]; rfl
    have hatt : ∀ i : Fin 7,
        hd.attnWeights (fun t ↦ M.emb (counterSeq hS u t)) last i =
          A i (counterSeq hS u i) / q u := by
      intro i
      have hmem : i ∈ NeuralNetwork.causalMask 7 last := by
        rw [causalMask_seven_last]; exact Finset.mem_univ i
      rw [hd.attnWeights_of_mem _ last hmem, causalMask_seven_last, Finset.softmax_apply]
      simp_rw [hsc]; rfl
    have hsum_att : ∑ i : Fin 7, A i (counterSeq hS u i) / q u = 1 := by
      rw [← Finset.sum_div]; exact div_self (hq_pos u).ne'
    have hfin : M.finalHidden (counterSeq hS u) last =
        M.emb s₀ + wO.mulVec (∑ i : Fin 7,
          (A i (counterSeq hS u i) / q u) •
            hd.wV.mulVec (M.emb (counterSeq hS u i) + hd.posV (6 - i.val))) := by
      rw [AttentionOnlyTransformer.finalHidden_def, M.hiddenAt_succ _ 0 le_rfl, hid0]
      change L₀.eval (fun t ↦ M.emb (counterSeq hS u t)) last = _
      rw [AttnOnlyLayer.eval_apply, hseq6, AttnOnlyLayer.attnOut_eq_sum_wOBlock,
        Fin.sum_univ_one]
      change M.emb s₀ + wO.mulVec (hd.eval (fun t ↦ M.emb (counterSeq hS u t)) last) = _
      congr 2
      rw [RelPosHead.eval_def, causalMask_seven_last]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hatt i]
    rw [AttentionOnlyTransformer.logits_apply, hfin, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_sum, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hlin : (M.outLinear.weight.mulVec (M.emb s₀) s₁ +
        ∑ x : Fin 7, A x (counterSeq hS u x) / q u *
          M.outLinear.weight.mulVec (wO.mulVec (hd.wV.mulVec
            (M.emb (counterSeq hS u x) + hd.posV (6 - x.val)))) s₁) + M.outLinear.bias s₁ =
        ∑ x : Fin 7, (A x (counterSeq hS u x) / q u) *
          M.outLinear.eval (M.emb s₀ + wO.mulVec (hd.wV.mulVec
            (M.emb (counterSeq hS u x) + hd.posV (6 - x.val)))) s₁ := by
      have h1 : M.outLinear.weight.mulVec (M.emb s₀) s₁ + M.outLinear.bias s₁ =
          (∑ x : Fin 7, A x (counterSeq hS u x) / q u) *
            (M.outLinear.weight.mulVec (M.emb s₀) s₁ + M.outLinear.bias s₁) := by
        rw [hsum_att, one_mul]
      calc (M.outLinear.weight.mulVec (M.emb s₀) s₁ +
            ∑ x : Fin 7, A x (counterSeq hS u x) / q u *
              M.outLinear.weight.mulVec (wO.mulVec (hd.wV.mulVec
                (M.emb (counterSeq hS u x) + hd.posV (6 - x.val)))) s₁) + M.outLinear.bias s₁
          = (M.outLinear.weight.mulVec (M.emb s₀) s₁ + M.outLinear.bias s₁) +
              ∑ x : Fin 7, A x (counterSeq hS u x) / q u *
                M.outLinear.weight.mulVec (wO.mulVec (hd.wV.mulVec
                  (M.emb (counterSeq hS u x) + hd.posV (6 - x.val)))) s₁ := by ring
        _ = ∑ x : Fin 7, (A x (counterSeq hS u x) / q u) *
              M.outLinear.eval (M.emb s₀ + wO.mulVec (hd.wV.mulVec
                (M.emb (counterSeq hS u x) + hd.posV (6 - x.val)))) s₁ := by
            rw [h1, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec_add, Pi.add_apply]
            ring
    rw [hlin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hq_ne : q u ≠ 0 := (hq_pos u).ne'
    dsimp only [B]; field_simp [hq_ne]
  have hp_orth : ∑ u : Fin 8, farkasDual u * p u = 0 := by
    refine sum_orthog_counterSeq hS B farkasDual ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_eight, farkasDual, bit0, bit1, bit2] <;> norm_num
  have hq_orth : ∑ u : Fin 8, (farkasDual u * targetKGram u - 1) * q u = 0 := by
    refine sum_orthog_counterSeq hS A (fun u ↦ farkasDual u * targetKGram u - 1)
      ?_ ?_ ?_ ?_ <;>
      simp [Fin.sum_univ_eight, farkasDual, targetKGram, bit0, bit1, bit2] <;> norm_num
  have hsum_eq : ∑ u : Fin 8, q u =
      ∑ u : Fin 8, farkasDual u * (targetKGram u * q u - p u) := by
    have hlin : (∑ u : Fin 8, (farkasDual u * targetKGram u - 1) * q u) -
        ∑ u : Fin 8, farkasDual u * p u =
        (∑ u : Fin 8, farkasDual u * (targetKGram u * q u - p u)) - ∑ u : Fin 8, q u := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hterm_lt : ∀ u : Fin 8, farkasDual u * (targetKGram u * q u - p u) < q u := by
    intro u
    have herr := hM (counterSeq hS u) (matchIndices_counterSeq_nonempty hS u) s₁
    rw [condKGram_counterSeq hS u, M.predict_of_pos (by omega)] at herr
    have hgt : (1 / 5 : ℝ) ≤ targetKGram u := by
      fin_cases u <;> simp [targetKGram] <;> norm_num
    have hrelu_pos : 0 < NeuralNetwork.relu (M.logits (counterSeq hS u) last s₁) := by
      linarith [(abs_lt.mp herr).1]
    have hlogit_pos : 0 < M.logits (counterSeq hS u) last s₁ := by
      by_contra hle
      rw [NeuralNetwork.relu_eq_zero_of_nonpos (not_lt.mp hle)] at hrelu_pos
      exact lt_irrefl 0 hrelu_pos
    rw [NeuralNetwork.relu_eq_self_of_nonneg hlogit_pos.le] at herr
    have hpu_err : |targetKGram u * q u - p u| < (1 / 20) * q u := by
      have heq : targetKGram u * q u - p u =
          (targetKGram u - M.logits (counterSeq hS u) last s₁) * q u := by linarith [hqp_eq u]
      rw [heq, abs_mul, abs_of_pos (hq_pos u), abs_sub_comm]
      exact mul_lt_mul_of_pos_right herr (hq_pos u)
    have hc_le : |farkasDual u| ≤ 20 := by
      fin_cases u <;> simp [farkasDual] <;> norm_num
    calc farkasDual u * (targetKGram u * q u - p u)
        ≤ |farkasDual u * (targetKGram u * q u - p u)| := le_abs_self _
      _ = |farkasDual u| * |targetKGram u * q u - p u| := abs_mul _ _
      _ ≤ 20 * |targetKGram u * q u - p u| :=
          mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
      _ < 20 * ((1 / 20) * q u) := mul_lt_mul_of_pos_left hpu_err (by norm_num)
      _ = q u := by ring
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hterm_lt u
  linarith

/-! ### Base Case $k = 0$: Uniform Empirical Distribution -/

private lemma attnOnlyRepresentsCondKGram_zero_aux (S : ℕ) :
    AttnOnlyRepresentsCondKGram 0 S 1 (logDepthDim 0 S) (fun _ ↦ 1) := by
  rw [attnOnlyRepresentsCondKGram_iff]
  intro T hT ε hε
  set d := logDepthDim 0 S
  have hd_eq : d = 2 * S + 1 := by simp [d, logDepthDim_apply]
  have hS_lt : ∀ s : Fin S, S + s.val < d := fun s ↦ by omega
  let hd0 : RelPosHead d :=
    { wQ := 0, wK := 0, posK := 0, posV := 0
      wV := Matrix.of fun a b ↦ if a.val ≥ S ∧ a.val < 2 * S ∧ b.val + S = a.val then 1 else 0 }
  let M : AttentionOnlyTransformer S 1 d (fun _ ↦ 1) :=
    { emb := fun x a ↦ if ha : a.val < S then oneHotVec x ⟨a.val, ha⟩ else 0
      layers := fun _ ↦ AttnOnlyLayer.singleHead hd0
      outLinear :=
        { weight := Matrix.of fun x a ↦ if a.val = S + x.val then 1 else 0, bias := 0 } }
  refine ⟨M, fun seq _ x ↦ ?_⟩
  let last : Fin T := ⟨T - 1, by omega⟩
  have hmatch_eq : matchIndices 0 seq last = NeuralNetwork.causalMask T last := by
    ext i; simp [mem_matchIndices_iff, NeuralNetwork.mem_causalMask_iff, historyMatches_iff]
  have hid0 : M.hiddenAt seq 0 (Nat.zero_le 1) = fun t ↦ M.emb (seq t) :=
    funext fun t ↦ M.hiddenAt_zero _ _ t
  have hlogit : M.logits seq last x = condKGram 0 seq x := by
    have hfin : M.finalHidden seq last =
        (AttnOnlyLayer.singleHead hd0).eval (fun t ↦ M.emb (seq t)) last := by
      rw [AttentionOnlyTransformer.finalHidden_def, M.hiddenAt_succ _ 0 le_rfl, hid0]
    rw [AttentionOnlyTransformer.logits_apply, hfin, AttnOnlyLayer.eval_singleHead,
      NeuralNetwork.AffineLayer.eval_apply]
    have hbias : M.outLinear.bias x = 0 := rfl
    rw [hbias, add_zero]
    have hout : ∀ z : Fin d → ℝ,
        (M.outLinear.weight.mulVec z) x = z ⟨S + x.val, hS_lt x⟩ := by
      intro z
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨S + x.val, hS_lt x⟩]
      · simp
      · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hout, Pi.add_apply]
    have hemb_out : M.emb (seq last) ⟨S + x.val, hS_lt x⟩ = 0 := by simp [M]
    rw [hemb_out, zero_add, RelPosHead.eval_apply]
    have hwV : ∀ i : Fin T,
        (hd0.wV.mulVec (M.emb (seq i) + hd0.posV (last.val - i.val))) ⟨S + x.val, hS_lt x⟩ =
          oneHotVec (seq i) x := by
      intro i
      have hpv : hd0.posV (last.val - i.val) = 0 := rfl
      rw [hpv, add_zero]
      simp only [hd0, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨x.val, by have := x.isLt; omega⟩]
      · have hx2 : S + x.val < 2 * S := by have := x.isLt; omega
        have hx1 : S + x.val ≥ S := by omega
        have hx3 : x.val + S = S + x.val := by omega
        simp [M, x.isLt, hx1, hx2, hx3]
      · intro b _ hb
        exact ite_eq_right_iff.mpr fun ⟨_, _, h3⟩ ↦
          absurd (Fin.ext (by dsimp; omega)) hb
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have hatt : ∀ i ∈ NeuralNetwork.causalMask T last,
        hd0.attnWeights (fun t ↦ M.emb (seq t)) last i =
          ((NeuralNetwork.causalMask T last).card : ℝ)⁻¹ := by
      intro i hi
      rw [hd0.attnWeights_of_mem _ last hi]
      have hsc : (fun j ↦ hd0.score (fun t ↦ M.emb (seq t)) last j) = fun _ ↦ 0 := by
        ext j; simp [hd0]
      rw [hsc, Finset.softmax_const (NeuralNetwork.causalMask_nonempty last)]
    calc ∑ i ∈ NeuralNetwork.causalMask T last,
          hd0.attnWeights (fun t ↦ M.emb (seq t)) last i *
            (hd0.wV.mulVec (M.emb (seq i) + hd0.posV (last.val - i.val))) ⟨S + x.val, hS_lt x⟩
        = ∑ i ∈ NeuralNetwork.causalMask T last,
            ((NeuralNetwork.causalMask T last).card : ℝ)⁻¹ * oneHotVec (seq i) x :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hatt i hi, hwV i]
      _ = (∑ i ∈ matchIndices 0 seq last, oneHotVec (seq i) x) /
            ((matchIndices 0 seq last).card : ℝ) := by
          rw [hmatch_eq, ← Finset.mul_sum, inv_mul_eq_div]
      _ = condKGram 0 seq x := (condKGram_eq_sum_oneHotVec 0 (by omega) seq x).symm
  rw [M.predict_of_pos (by omega), hlogit,
    NeuralNetwork.relu_eq_self_of_nonneg (condKGram_nonneg 0 seq x), sub_self, abs_zero]
  exact hε

/-- At $k = 0$, a $1$-layer, $1$-head attention-only transformer of dimension
`logDepthDim 0 S = 2 * S + 1` exactly computes the uniform empirical distribution
`condKGram 0`. -/
theorem attnOnlyRepresentsCondKGram_zero (S : ℕ) :
    AttnOnlyRepresentsCondKGram 0 S (logDepthLayers 0) (logDepthDim 0 S) (fun _ ↦ 1) :=
  attnOnlyRepresentsCondKGram_zero_aux S

/-! ### Recursive Unscrambling Operator and Boundary-Safe Doubling State -/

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

private def leftHalf {m : ℕ} (a : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨a.val, by have := a.isLt; have : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m; omega⟩

private def rightHalf {m : ℕ} (a : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨a.val + 2 ^ m, by have := a.isLt; have : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m; omega⟩

private def subHalf {m : ℕ} (r : Fin (2 ^ (m + 1))) : Fin (2 ^ m) :=
  ⟨r.val - 2 ^ m, by have := r.isLt; have : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m; omega⟩

private def unscrambleMat : ∀ m : ℕ, Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ
  | 0 => 1
  | m + 1 =>
    Matrix.of fun r c ↦
      if hr : r.val < 2 ^ m then
        if hc : c.val < 2 ^ m then unscrambleMat m ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else
        if hc : c.val < 2 ^ m then
          -unscrambleMat m (subHalf r) ⟨c.val, hc⟩
        else
          unscrambleMat m (subHalf r) (subHalf c)

private def penaltyVec : ∀ m : ℕ, Fin (2 ^ m) → ℝ
  | 0 => fun _ ↦ 1
  | m + 1 => fun b ↦
    if hb : b.val < 2 ^ m then penaltyVec m ⟨b.val, hb⟩ else 2 * penaltyVec m (subHalf b)

private lemma split_sum_two_pow_succ (m : ℕ) (f : Fin (2 ^ (m + 1)) → ℝ) :
    ∑ c : Fin (2 ^ (m + 1)), f c =
      (∑ a : Fin (2 ^ m), f (leftHalf a)) + ∑ a : Fin (2 ^ m), f (rightHalf a) := by
  let embL : Fin (2 ^ m) ↪ Fin (2 ^ (m + 1)) :=
    ⟨leftHalf, fun a₁ a₂ h ↦ Fin.ext (by simpa [leftHalf, Fin.ext_iff] using h)⟩
  let embR : Fin (2 ^ m) ↪ Fin (2 ^ (m + 1)) :=
    ⟨rightHalf, fun a₁ a₂ h ↦ Fin.ext (by
      have hv := congr_arg Fin.val h; dsimp [rightHalf] at hv; omega)⟩
  have hdisj : Disjoint (Finset.univ.map embL) (Finset.univ.map embR) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_map.mp hxL with ⟨a₁, _, rfl⟩
    rcases Finset.mem_map.mp hxR with ⟨a₂, _, hEq⟩
    change rightHalf a₂ = leftHalf a₁ at hEq
    have hv := congr_arg Fin.val hEq
    dsimp [leftHalf, rightHalf] at hv
    have := a₁.isLt; omega
  have huniv : (Finset.univ : Finset (Fin (2 ^ (m + 1)))) =
      Finset.univ.map embL ∪ Finset.univ.map embR := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    by_cases hx : x.val < 2 ^ m
    · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨subHalf x, ?_⟩
      change rightHalf (subHalf x) = x
      ext; dsimp [rightHalf, subHalf]; omega
  rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl

private lemma unscrambleMat_mulVec_succ_left (m : ℕ) (w : Fin (2 ^ (m + 1)) → ℝ)
    {r : Fin (2 ^ (m + 1))} (hr : r.val < 2 ^ m) :
    ((unscrambleMat (m + 1)).mulVec w) r =
      ((unscrambleMat m).mulVec (fun a ↦ w (leftHalf a))) ⟨r.val, hr⟩ := by
  simp only [Matrix.mulVec, dotProduct, unscrambleMat, Matrix.of_apply, hr, ↓reduceDIte]
  rw [split_sum_two_pow_succ]
  have hR : ∑ a : Fin (2 ^ m),
      (if hc : (rightHalf a).val < 2 ^ m then unscrambleMat m ⟨r.val, hr⟩ ⟨(rightHalf a).val, hc⟩
        else 0) * w (rightHalf a) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hnot : ¬ ((rightHalf a).val < 2 ^ m) := by dsimp [rightHalf]; omega
    simp [hnot]
  rw [hR, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp [leftHalf]; simp [a.isLt]

private lemma unscrambleMat_mulVec_succ_right (m : ℕ) (w : Fin (2 ^ (m + 1)) → ℝ)
    {r : Fin (2 ^ (m + 1))} (hr : ¬ (r.val < 2 ^ m)) :
    ((unscrambleMat (m + 1)).mulVec w) r =
      ((unscrambleMat m).mulVec (fun a ↦ w (rightHalf a) - w (leftHalf a))) (subHalf r) := by
  simp only [Matrix.mulVec, dotProduct, unscrambleMat, Matrix.of_apply, hr, ↓reduceDIte]
  rw [split_sum_two_pow_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hL : (leftHalf a).val < 2 ^ m := a.isLt
  have hR : ¬ ((rightHalf a).val < 2 ^ m) := by dsimp [rightHalf]; omega
  have hsub : subHalf (rightHalf a) = a := by ext; simp [subHalf, rightHalf]
  simp only [hL, ↓reduceDIte, hR, hsub]
  have hLa : (⟨(leftHalf a).val, hL⟩ : Fin (2 ^ m)) = a := rfl
  rw [hLa]; ring

private lemma unscrambleMat_mulVec_penaltyVec (m : ℕ) :
    (unscrambleMat m).mulVec (penaltyVec m) = fun _ ↦ 1 := by
  induction m with
  | zero => simp [unscrambleMat, penaltyVec, Matrix.one_mulVec]
  | succ m ih =>
    ext r
    by_cases hr : r.val < 2 ^ m
    · rw [unscrambleMat_mulVec_succ_left m _ hr]
      have hL : (fun a ↦ penaltyVec (m + 1) (leftHalf a)) = penaltyVec m := by
        ext a; dsimp [penaltyVec, leftHalf]; simp [a.isLt]
      rw [hL, ih]
    · rw [unscrambleMat_mulVec_succ_right m _ hr]
      have hdiff : (fun a ↦ penaltyVec (m + 1) (rightHalf a) - penaltyVec (m + 1) (leftHalf a)) =
          penaltyVec m := by
        ext a
        have hnot : ¬ ((rightHalf a).val < 2 ^ m) := by dsimp [rightHalf]; omega
        have hsub : subHalf (rightHalf a) = a := by ext; simp [subHalf, rightHalf]
        dsimp only [penaltyVec]; simp only [hnot, ↓reduceDIte, hsub]
        dsimp [leftHalf]; simp only [a.isLt, ↓reduceDIte]; ring
      rw [hdiff, ih]

private def idealBlock {T S : ℕ} (seq : Fin T → Fin S) :
    ∀ m : ℕ, Fin T → Fin S → Fin (2 ^ m) → ℝ
  | 0, n, s, _ => oneHotVec (seq n) s
  | m + 1, n, s, b =>
    if hb : b.val < 2 ^ m then
      idealBlock seq m n s ⟨b.val, hb⟩
    else if 2 ^ m ≤ n.val then
      idealBlock seq m n s (subHalf b) +
        idealBlock seq m ⟨n.val - 2 ^ m, (Nat.sub_le _ _).trans_lt n.isLt⟩ s (subHalf b)
    else
      2 * idealBlock seq m n s (subHalf b) - 2 * penaltyVec m (subHalf b)

private lemma unscrambleMat_mulVec_idealBlock_spec {T S : ℕ} (seq : Fin T → Fin S) (m : ℕ) :
    (∀ (n : Fin T) (s : Fin S) (b : Fin (2 ^ m)) (hb : b.val ≤ n.val),
      ((unscrambleMat m).mulVec (idealBlock seq m n s)) b =
        oneHotVec (seq ⟨n.val - b.val, by omega⟩) s) ∧
    (∀ (n : Fin T) (s : Fin S) (b : Fin (2 ^ m)), n.val < b.val →
      ((unscrambleMat m).mulVec (idealBlock seq m n s)) b ≤ -1) := by
  induction m with
  | zero =>
    refine ⟨fun n s b _ ↦ ?_, fun _ _ b _ ↦ by have := b.isLt; omega⟩
    have hnb : (⟨n.val - b.val, by omega⟩ : Fin T) = n :=
      Fin.ext (by dsimp; have := b.isLt; omega)
    rw [hnb]
    simp [unscrambleMat, idealBlock, Matrix.one_mulVec]
  | succ m ih =>
    rcases ih with ⟨ih_eq, ih_neg⟩
    have ih_le_one : ∀ (n : Fin T) (s : Fin S) (b : Fin (2 ^ m)),
        ((unscrambleMat m).mulVec (idealBlock seq m n s)) b ≤ 1 := by
      intro n s b
      by_cases hbn : b.val ≤ n.val
      · rw [ih_eq n s b hbn]
        by_cases h : s = seq ⟨n.val - b.val, by omega⟩ <;> simp [oneHotVec_apply, h]
      · linarith [ih_neg n s b (by omega)]
    have hL_eq : ∀ (n : Fin T) (s : Fin S),
        (fun a ↦ idealBlock seq (m + 1) n s (leftHalf a)) = idealBlock seq m n s := by
      intro n s; ext a; dsimp [idealBlock, leftHalf]; simp [a.isLt]
    have hR_ge : ∀ (n : Fin T) (s : Fin S), 2 ^ m ≤ n.val →
        (fun a ↦ idealBlock seq (m + 1) n s (rightHalf a) -
          idealBlock seq (m + 1) n s (leftHalf a)) =
          idealBlock seq m ⟨n.val - 2 ^ m, (Nat.sub_le _ _).trans_lt n.isLt⟩ s := by
      intro n s hn; ext a
      have hnot : ¬ ((rightHalf a).val < 2 ^ m) := by dsimp [rightHalf]; omega
      have hsub : subHalf (rightHalf a) = a := by ext; simp [subHalf, rightHalf]
      dsimp only [idealBlock]; simp only [hnot, ↓reduceDIte, hn, ↓reduceIte, hsub]
      dsimp [leftHalf]; simp only [a.isLt, ↓reduceDIte]; ring
    refine ⟨fun n s b hbn ↦ ?_, fun n s b hlt ↦ ?_⟩
    · by_cases hb : b.val < 2 ^ m
      · rw [unscrambleMat_mulVec_succ_left m _ hb, hL_eq]
        exact ih_eq n s ⟨b.val, hb⟩ hbn
      · rw [unscrambleMat_mulVec_succ_right m _ hb, hR_ge n s (by omega),
          ih_eq ⟨n.val - 2 ^ m, (Nat.sub_le _ _).trans_lt n.isLt⟩ s (subHalf b)
            (by dsimp [subHalf]; omega)]
        congr 2; ext; dsimp [subHalf]; omega
    · by_cases hb : b.val < 2 ^ m
      · rw [unscrambleMat_mulVec_succ_left m _ hb, hL_eq]
        exact ih_neg n s ⟨b.val, hb⟩ hlt
      · rw [unscrambleMat_mulVec_succ_right m _ hb]
        by_cases hn : 2 ^ m ≤ n.val
        · rw [hR_ge n s hn]
          exact ih_neg ⟨n.val - 2 ^ m, (Nat.sub_le _ _).trans_lt n.isLt⟩ s (subHalf b)
            (by dsimp [subHalf]; omega)
        · have hdiff : (fun a ↦ idealBlock seq (m + 1) n s (rightHalf a) -
              idealBlock seq (m + 1) n s (leftHalf a)) =
              idealBlock seq m n s - (2 : ℝ) • penaltyVec m := by
            ext a
            have hnot : ¬ ((rightHalf a).val < 2 ^ m) := by dsimp [rightHalf]; omega
            have hsub : subHalf (rightHalf a) = a := by ext; simp [subHalf, rightHalf]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, idealBlock, hnot,
              ↓reduceDIte, hn, hsub]
            dsimp [leftHalf]; simp only [a.isLt, ↓reduceDIte]; ring
          rw [hdiff, Matrix.mulVec_sub, Matrix.mulVec_smul, unscrambleMat_mulVec_penaltyVec]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
          linarith [ih_le_one n s (subHalf b)]

/-! ### Coordinate Layout and $(\lceil \log_2(k + 1) \rceil + 1)$-Layer Construction -/

private def zeroBlock (k : ℕ) : Fin (2 ^ Nat.clog 2 (k + 1)) :=
  ⟨0, Nat.two_pow_pos _⟩

@[simp]
private lemma val_zeroBlock (k : ℕ) : (zeroBlock k).val = 0 := rfl

private def lagCoord (k S : ℕ) (m : Fin (Nat.clog 2 (k + 1))) : Fin (logDepthDim k S) :=
  ⟨m.val, by rw [logDepthDim_apply]; have := m.isLt; omega⟩

private def constCoord (k S : ℕ) : Fin (logDepthDim k S) :=
  ⟨Nat.clog 2 (k + 1), by rw [logDepthDim_apply]; omega⟩

private def blockCoord (k S : ℕ) (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S) :
    Fin (logDepthDim k S) :=
  ⟨Nat.clog 2 (k + 1) + 1 + (finProdFinEquiv (b, s)).val, by
    rw [logDepthDim_apply]
    have hp := (finProdFinEquiv (b, s)).isLt
    have hmul : (2 ^ Nat.clog 2 (k + 1) + 1) * S = 2 ^ Nat.clog 2 (k + 1) * S + S := by ring
    omega⟩

private def outCoord (k S : ℕ) (s : Fin S) : Fin (logDepthDim k S) :=
  ⟨Nat.clog 2 (k + 1) + 1 + 2 ^ Nat.clog 2 (k + 1) * S + s.val, by
    rw [logDepthDim_apply]
    have hs := s.isLt
    have hmul : (2 ^ Nat.clog 2 (k + 1) + 1) * S = 2 ^ Nat.clog 2 (k + 1) * S + S := by ring
    omega⟩

private lemma sub_out_lt {k S : ℕ} (a : Fin (logDepthDim k S))
    (ha : Nat.clog 2 (k + 1) + 1 + 2 ^ Nat.clog 2 (k + 1) * S ≤ a.val) :
    a.val - (Nat.clog 2 (k + 1) + 1 + 2 ^ Nat.clog 2 (k + 1) * S) < S := by
  have hlt := a.isLt.trans_eq (logDepthDim_apply k S)
  have hmul : (2 ^ Nat.clog 2 (k + 1) + 1) * S = 2 ^ Nat.clog 2 (k + 1) * S + S := by ring
  omega

private def isBlockIndex (k S : ℕ) (a : Fin (logDepthDim k S)) : Prop :=
  Nat.clog 2 (k + 1) + 1 ≤ a.val ∧
    a.val < Nat.clog 2 (k + 1) + 1 + 2 ^ Nat.clog 2 (k + 1) * S

private instance instDecidableIsBlockIndex (k S : ℕ) (a : Fin (logDepthDim k S)) :
    Decidable (isBlockIndex k S a) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def unBlockCoord {k S : ℕ} (a : Fin (logDepthDim k S)) (ha : isBlockIndex k S a) :
    Fin (2 ^ Nat.clog 2 (k + 1)) × Fin S :=
  finProdFinEquiv.symm ⟨a.val - (Nat.clog 2 (k + 1) + 1), by rcases ha with ⟨_, h2⟩; omega⟩

private lemma isBlockIndex_blockCoord (k S : ℕ) (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S) :
    isBlockIndex k S (blockCoord k S b s) := by
  dsimp [isBlockIndex, blockCoord]
  have := (finProdFinEquiv (b, s)).isLt; omega

@[simp]
private lemma unBlockCoord_blockCoord (k S : ℕ) (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S)
    (ha : isBlockIndex k S (blockCoord k S b s)) :
    unBlockCoord (blockCoord k S b s) ha = (b, s) := by
  dsimp [unBlockCoord, blockCoord]
  have hsub : (⟨Nat.clog 2 (k + 1) + 1 + (finProdFinEquiv (b, s)).val -
      (Nat.clog 2 (k + 1) + 1), by omega⟩ : Fin (2 ^ Nat.clog 2 (k + 1) * S)) =
      finProdFinEquiv (b, s) := by ext; simp
  rw [hsub, Equiv.symm_apply_apply]

private lemma blockCoord_unBlockCoord {k S : ℕ} (a : Fin (logDepthDim k S))
    (ha : isBlockIndex k S a) :
    blockCoord k S (unBlockCoord a ha).1 (unBlockCoord a ha).2 = a := by
  ext; dsimp [blockCoord, unBlockCoord]
  rw [Prod.eta, Equiv.apply_symm_apply]; dsimp; rcases ha with ⟨h1, _⟩; omega

private lemma blockCoord_injective (k S : ℕ) :
    Function.Injective (fun p : Fin (2 ^ Nat.clog 2 (k + 1)) × Fin S ↦
      blockCoord k S p.1 p.2) := by
  intro p₁ p₂ h
  have hv := congr_arg Fin.val h
  dsimp [blockCoord] at hv
  rw [← Prod.eta p₁, ← Prod.eta p₂]
  exact finProdFinEquiv.injective (Fin.ext (by omega))

private lemma sum_fin_logDepthDim_of_support_block {k S : ℕ}
    (f : Fin (logDepthDim k S) → ℝ)
    (hf : ∀ a : Fin (logDepthDim k S), ¬ isBlockIndex k S a → f a = 0) :
    ∑ a : Fin (logDepthDim k S), f a =
      ∑ b : Fin (2 ^ Nat.clog 2 (k + 1)), ∑ s : Fin S, f (blockCoord k S b s) := by
  let emb : Fin (2 ^ Nat.clog 2 (k + 1)) × Fin S ↪ Fin (logDepthDim k S) :=
    ⟨fun p ↦ blockCoord k S p.1 p.2, blockCoord_injective k S⟩
  have hsub : ∑ a : Fin (logDepthDim k S), f a = ∑ a ∈ Finset.univ.map emb, f a := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ hnot ↦ hf a fun ha ↦ hnot ?_).symm
    rw [Finset.mem_map]
    exact ⟨unBlockCoord a ha, Finset.mem_univ _, blockCoord_unBlockCoord a ha⟩
  rw [hsub, Finset.sum_map, Fintype.sum_prod_type]; rfl

private def logDepthEmb (k S : ℕ) (x : Fin S) (a : Fin (logDepthDim k S)) : ℝ :=
  if a = constCoord k S then 1
  else if ha : isBlockIndex k S a then
    if (unBlockCoord a ha).1.val = 0 then oneHotVec x (unBlockCoord a ha).2 else 0
  else 0

private def doublingHead (k S : ℕ) (m : Fin (Nat.clog 2 (k + 1))) (κ : ℝ) :
    RelPosHead (logDepthDim k S) where
  wK := Matrix.of fun a col ↦
    if a = constCoord k S ∧ col = lagCoord k S m then 1 else 0
  wQ := Matrix.of fun a col ↦
    if a = constCoord k S ∧ col = constCoord k S then κ else 0
  wV := Matrix.of fun a col ↦
    if ha : isBlockIndex k S a then
      let bs := unBlockCoord a ha
      if hb : 2 ^ m.val ≤ bs.1.val ∧ bs.1.val < 2 ^ (m.val + 1) then
        if col = blockCoord k S
            ⟨bs.1.val - 2 ^ m.val, by
              have _hlt : 2 ^ (m.val + 1) ≤ 2 ^ Nat.clog 2 (k + 1) :=
                Nat.pow_le_pow_right (by omega) m.isLt
              omega⟩ bs.2 then 2 else 0
      else 0
    else 0
  posK := fun r a ↦
    if a.val < Nat.clog 2 (k + 1) ∧ (r = 0 ∨ r = 2 ^ a.val) then 1 else 0
  posV := fun r a ↦
    if ha : isBlockIndex k S a then
      let bs := unBlockCoord a ha
      if hb : bs.1.val < 2 ^ m.val then
        (if r = 0 then -1 else if r = 2 ^ m.val then 1 else 0) *
          penaltyVec m.val ⟨bs.1.val, hb⟩
      else 0
    else 0

private def fullUnscrambleMat (k S : ℕ) :
    Matrix (Fin (logDepthDim k S)) (Fin (logDepthDim k S)) ℝ :=
  Matrix.of fun a col ↦
    if ha : isBlockIndex k S a then
      if hc : isBlockIndex k S col then
        let bs := unBlockCoord a ha
        let cs := unBlockCoord col hc
        if cs.2 = bs.2 then unscrambleMat (Nat.clog 2 (k + 1)) bs.1 cs.1 else 0
      else 0
    else 0

private def matchingWKRaw (k S : ℕ) :
    Matrix (Fin (logDepthDim k S)) (Fin (logDepthDim k S)) ℝ :=
  Matrix.of fun a col ↦
    if ha : isBlockIndex k S a then
      let bs := unBlockCoord a ha
      if _hbk : bs.1.val < k then
        if col = blockCoord k S
            ⟨bs.1.val + 1, by have := le_pow_clog_two (k + 1); omega⟩ bs.2 then 1 else 0
      else 0
    else 0

private def matchingWQRaw (k S : ℕ) (κLast : ℝ) :
    Matrix (Fin (logDepthDim k S)) (Fin (logDepthDim k S)) ℝ :=
  Matrix.of fun a col ↦
    if ha : isBlockIndex k S a then
      if (unBlockCoord a ha).1.val < k then
        if col = a then κLast else 0
      else 0
    else 0

private def matchingHead (k S : ℕ) (κLast : ℝ) : RelPosHead (logDepthDim k S) where
  wK := matchingWKRaw k S * fullUnscrambleMat k S
  wQ := matchingWQRaw k S κLast * fullUnscrambleMat k S
  wV := Matrix.of fun a col ↦
    if ha : Nat.clog 2 (k + 1) + 1 + 2 ^ Nat.clog 2 (k + 1) * S ≤ a.val then
      let s : Fin S := ⟨a.val - (Nat.clog 2 (k + 1) + 1 + 2 ^ Nat.clog 2 (k + 1) * S),
        sub_out_lt a ha⟩
      if col = blockCoord k S (zeroBlock k) s then 1 else 0
    else 0
  posK := 0
  posV := 0

private noncomputable def logDepthTransformer (k S : ℕ) (κ κLast : ℝ) :
    AttentionOnlyTransformer S (Nat.clog 2 (k + 1) + 1) (logDepthDim k S) (fun _ ↦ 1) where
  emb := logDepthEmb k S
  layers := fun ℓ ↦
    if hℓ : ℓ.val < Nat.clog 2 (k + 1) then
      AttnOnlyLayer.singleHead (doublingHead k S ⟨ℓ.val, hℓ⟩ κ)
    else AttnOnlyLayer.singleHead (matchingHead k S κLast)
  outLinear :=
    { weight := Matrix.of fun x col ↦ if col = outCoord k S x then 1 else 0, bias := 0 }

private def idealHidden (k S : ℕ) {T : ℕ} (seq : Fin T → Fin S) (m : ℕ)
    (n : Fin T) (a : Fin (logDepthDim k S)) : ℝ :=
  if a = constCoord k S then 1
  else if ha : isBlockIndex k S a then
    let bs := unBlockCoord a ha
    if hb : bs.1.val < 2 ^ m then idealBlock seq m n bs.2 ⟨bs.1.val, hb⟩ else 0
  else 0

private lemma doublingHead_wV_nonblock {k S : ℕ} (m : Fin (Nat.clog 2 (k + 1))) (κ : ℝ)
    (z : Fin (logDepthDim k S) → ℝ) {a : Fin (logDepthDim k S)} (ha : ¬ isBlockIndex k S a) :
    ((doublingHead k S m κ).wV.mulVec z) a = 0 := by
  simp [doublingHead, Matrix.mulVec, dotProduct, ha]

private lemma doublingHead_wV_block_out {k S : ℕ} (m : Fin (Nat.clog 2 (k + 1))) (κ : ℝ)
    (z : Fin (logDepthDim k S) → ℝ) (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S)
    (hb : ¬ (2 ^ m.val ≤ b.val ∧ b.val < 2 ^ (m.val + 1))) :
    ((doublingHead k S m κ).wV.mulVec z) (blockCoord k S b s) = 0 := by
  have ha := isBlockIndex_blockCoord k S b s
  simp [doublingHead, Matrix.mulVec, dotProduct, ha, hb]

private lemma doublingHead_wV_block_in {k S : ℕ} (m : Fin (Nat.clog 2 (k + 1))) (κ : ℝ)
    (z : Fin (logDepthDim k S) → ℝ) (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S)
    (hb : 2 ^ m.val ≤ b.val ∧ b.val < 2 ^ (m.val + 1)) :
    ((doublingHead k S m κ).wV.mulVec z) (blockCoord k S b s) =
      2 * z (blockCoord k S ⟨b.val - 2 ^ m.val, by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) m.isLt; omega⟩ s) := by
  have ha := isBlockIndex_blockCoord k S b s
  let col₀ := blockCoord k S ⟨b.val - 2 ^ m.val, by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) m.isLt; omega⟩ s
  simp only [doublingHead, Matrix.mulVec, dotProduct, Matrix.of_apply, ha, ↓reduceDIte,
    unBlockCoord_blockCoord, hb]
  rw [Finset.sum_eq_single col₀]
  · simp [col₀]
  · intro c _ hc; simp [col₀, hc]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma doublingHead_score_eq {k S T : ℕ} (m : Fin (Nat.clog 2 (k + 1))) (κ : ℝ)
    {X : Fin T → Fin (logDepthDim k S) → ℝ} (n i : Fin T)
    (hLag : X i (lagCoord k S m) = 0) (hConst : X n (constCoord k S) = 1) :
    (doublingHead k S m κ).score X n i =
      if n.val - i.val = 0 ∨ n.val - i.val = 2 ^ m.val then κ else 0 := by
  rw [RelPosHead.score_def]; simp only [dotProduct]
  rw [Finset.sum_eq_single (constCoord k S)]
  · have hwK : ((doublingHead k S m κ).wK.mulVec
        (X i + (doublingHead k S m κ).posK (n.val - i.val))) (constCoord k S) =
        if n.val - i.val = 0 ∨ n.val - i.val = 2 ^ m.val then 1 else 0 := by
      simp only [doublingHead, Matrix.mulVec, dotProduct, Matrix.of_apply, true_and, ite_mul,
        one_mul, zero_mul]
      rw [Finset.sum_eq_single (lagCoord k S m)]
      · simp only [↓reduceIte, Pi.add_apply]; rw [hLag, zero_add]; simp [lagCoord, m.isLt]
      · intro c _ hc; simp [hc]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have hwQ : ((doublingHead k S m κ).wQ.mulVec (X n)) (constCoord k S) = κ := by
      simp only [doublingHead, Matrix.mulVec, dotProduct, Matrix.of_apply, true_and, ite_mul,
        zero_mul]
      rw [Finset.sum_eq_single (constCoord k S)]
      · simp [hConst]
      · intro c _ hc; simp [hc]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hwK, hwQ]; split_ifs <;> ring
  · intro a _ ha
    have hwQ0 : ((doublingHead k S m κ).wQ.mulVec (X n)) a = 0 := by
      simp [doublingHead, Matrix.mulVec, dotProduct, ha]
    rw [hwQ0, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma hiddenAt_invariants_and_tendsto {k S T : ℕ} (seq : Fin T → Fin S) (κLast : ℝ)
    (m : ℕ) (hm : m ≤ Nat.clog 2 (k + 1)) :
    (∀ (κ : ℝ) (n : Fin T),
      (∀ r : Fin (Nat.clog 2 (k + 1)),
        (logDepthTransformer k S κ κLast).hiddenAt seq m (hm.trans (Nat.le_succ _))
          n (lagCoord k S r) = 0) ∧
      (logDepthTransformer k S κ κLast).hiddenAt seq m (hm.trans (Nat.le_succ _))
        n (constCoord k S) = 1 ∧
      (∀ s : Fin S,
        (logDepthTransformer k S κ κLast).hiddenAt seq m (hm.trans (Nat.le_succ _))
          n (outCoord k S s) = 0) ∧
      (∀ s : Fin S,
        (logDepthTransformer k S κ κLast).hiddenAt seq m (hm.trans (Nat.le_succ _))
          n (blockCoord k S (zeroBlock k) s) = oneHotVec (seq n) s) ∧
      (∀ (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S), 2 ^ m ≤ b.val →
        (logDepthTransformer k S κ κLast).hiddenAt seq m (hm.trans (Nat.le_succ _))
          n (blockCoord k S b s) = 0)) ∧
    (∀ (n : Fin T) (a : Fin (logDepthDim k S)),
      Filter.Tendsto
        (fun κ ↦ (logDepthTransformer k S κ κLast).hiddenAt seq m (hm.trans (Nat.le_succ _)) n a)
        Filter.atTop (nhds (idealHidden k S seq m n a))) := by
  induction m with
  | zero =>
    refine ⟨fun κ n ↦ ?_, fun n a ↦ ?_⟩
    · simp only [AttentionOnlyTransformer.hiddenAt_zero, logDepthTransformer]
      refine ⟨fun r ↦ ?_, by simp [logDepthEmb], fun s ↦ ?_, fun s ↦ ?_, fun b s hb ↦ ?_⟩
      · have hne : lagCoord k S r ≠ constCoord k S := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [lagCoord, constCoord] at this; have := r.isLt; omega
        have hnb : ¬ isBlockIndex k S (lagCoord k S r) := by
          dsimp [isBlockIndex, lagCoord]; have := r.isLt; omega
        simp [logDepthEmb, hne, hnb]
      · have hne : outCoord k S s ≠ constCoord k S := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [outCoord, constCoord] at this; omega
        have hnb : ¬ isBlockIndex k S (outCoord k S s) := by dsimp [isBlockIndex, outCoord]; omega
        simp [logDepthEmb, hne, hnb]
      · have hne : blockCoord k S (zeroBlock k) s ≠ constCoord k S := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [blockCoord, constCoord] at this; omega
        simp [logDepthEmb, hne, isBlockIndex_blockCoord k S (zeroBlock k) s]
      · have hne : blockCoord k S b s ≠ constCoord k S := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [blockCoord, constCoord] at this; omega
        have hb0 : b.val ≠ 0 := by omega
        simp [logDepthEmb, hne, isBlockIndex_blockCoord k S b s, hb0]
    · simp only [AttentionOnlyTransformer.hiddenAt_zero, logDepthTransformer]
      have heq : logDepthEmb k S (seq n) a = idealHidden k S seq 0 n a := by
        dsimp [logDepthEmb, idealHidden]
        split_ifs with h1 h2 h3 h4 <;> first | rfl | omega
      rw [heq]; exact tendsto_const_nhds
  | succ m ih =>
    have hm_lt : m < Nat.clog 2 (k + 1) := by omega
    rcases ih hm_lt.le with ⟨hinv, htend⟩
    let mFin : Fin (Nat.clog 2 (k + 1)) := ⟨m, hm_lt⟩
    let Xm (κ : ℝ) := (logDepthTransformer k S κ κLast).hiddenAt seq m
      (hm_lt.le.trans (Nat.le_succ _))
    have hstep : ∀ (κ : ℝ) (n : Fin T),
        (logDepthTransformer k S κ κLast).hiddenAt seq (m + 1) (hm.trans (Nat.le_succ _)) n =
          Xm κ n + (doublingHead k S mFin κ).eval (Xm κ) n := fun κ n ↦ by
      rw [AttentionOnlyTransformer.hiddenAt_succ]
      have hlayer : (logDepthTransformer k S κ κLast).layers ⟨m, hm.trans (Nat.le_succ _)⟩ =
          AttnOnlyLayer.singleHead (doublingHead k S mFin κ) := by
        simp [logDepthTransformer, hm_lt, mFin]
      rw [hlayer, AttnOnlyLayer.eval_singleHead]
    have heval_nonblock : ∀ (κ : ℝ) (n : Fin T) {a : Fin (logDepthDim k S)},
        ¬ isBlockIndex k S a → (doublingHead k S mFin κ).eval (Xm κ) n a = 0 := fun κ n _ ha ↦ by
      rw [RelPosHead.eval_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [doublingHead_wV_nonblock mFin κ _ ha, mul_zero]
    have heval_block_out : ∀ (κ : ℝ) (n : Fin T) (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S),
        ¬ (2 ^ m ≤ b.val ∧ b.val < 2 ^ (m + 1)) →
        (doublingHead k S mFin κ).eval (Xm κ) n (blockCoord k S b s) = 0 := fun κ n b s hb ↦ by
      rw [RelPosHead.eval_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [doublingHead_wV_block_out mFin κ _ b s hb, mul_zero]
    refine ⟨fun κ n ↦ ?_, fun n a ↦ ?_⟩
    · rcases hinv κ n with ⟨hlag, hconst, hout, hb0, hhigh⟩
      refine ⟨fun r ↦ ?_, ?_, fun s ↦ ?_, fun s ↦ ?_, fun b s hb ↦ ?_⟩
      · have hnb : ¬ isBlockIndex k S (lagCoord k S r) := by
          dsimp [isBlockIndex, lagCoord]; have := r.isLt; omega
        rw [hstep, Pi.add_apply, heval_nonblock κ n hnb, add_zero]; exact hlag r
      · have hnb : ¬ isBlockIndex k S (constCoord k S) := by
          dsimp [isBlockIndex, constCoord]; omega
        rw [hstep, Pi.add_apply, heval_nonblock κ n hnb, add_zero]; exact hconst
      · have hnb : ¬ isBlockIndex k S (outCoord k S s) := by dsimp [isBlockIndex, outCoord]; omega
        rw [hstep, Pi.add_apply, heval_nonblock κ n hnb, add_zero]; exact hout s
      · have hnot : ¬ (2 ^ m ≤ (zeroBlock k).val ∧ (zeroBlock k).val < 2 ^ (m + 1)) := by
          simp only [val_zeroBlock]; have := @Nat.one_le_two_pow m; omega
        rw [hstep, Pi.add_apply, heval_block_out κ n _ s hnot, add_zero]; exact hb0 s
      · have hnot : ¬ (2 ^ m ≤ b.val ∧ b.val < 2 ^ (m + 1)) := by omega
        have hbm : 2 ^ m ≤ b.val := (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)).trans hb
        rw [hstep, Pi.add_apply, heval_block_out κ n b s hnot, add_zero]; exact hhigh b s hbm
    · simp_rw [fun κ ↦ congr_fun (hstep κ n) a, Pi.add_apply]
      by_cases ha : isBlockIndex k S a
      · set b := (unBlockCoord a ha).1
        set s := (unBlockCoord a ha).2
        have hab : blockCoord k S b s = a := blockCoord_unBlockCoord a ha
        rw [← hab]
        by_cases hmid : 2 ^ m ≤ b.val ∧ b.val < 2 ^ (m + 1)
        · have hprev0 : ∀ κ : ℝ, Xm κ n (blockCoord k S b s) = 0 :=
            fun κ ↦ (hinv κ n).2.2.2.2 b s hmid.1
          simp_rw [hprev0, zero_add, RelPosHead.eval_apply]
          have hpow_le : 2 ^ (m + 1) ≤ 2 ^ Nat.clog 2 (k + 1) :=
            Nat.pow_le_pow_right (by omega) hm
          let b₀ : Fin (2 ^ Nat.clog 2 (k + 1)) := ⟨b.val - 2 ^ m, by omega⟩
          have hb₀_lt : b₀.val < 2 ^ m := by
            dsimp [b₀]; have : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m; omega
          let Mset : Finset (Fin T) := (NeuralNetwork.causalMask T n).filter
            (fun i ↦ n.val - i.val = 0 ∨ n.val - i.val = 2 ^ m)
          have hMsub : Mset ⊆ NeuralNetwork.causalMask T n := Finset.filter_subset _ _
          have hMne : Mset.Nonempty := ⟨n, by simp [Mset]⟩
          have hatt_tend : ∀ i ∈ NeuralNetwork.causalMask T n,
              Filter.Tendsto (fun κ ↦ (doublingHead k S mFin κ).attnWeights (Xm κ) n i)
                Filter.atTop (nhds (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0)) := fun i hi ↦ by
            have hsc_all : ∀ (κ : ℝ) (j : Fin T),
                (doublingHead k S mFin κ).score (Xm κ) n j =
                  if n.val - j.val = 0 ∨ n.val - j.val = 2 ^ m then κ else 0 :=
              fun κ j ↦ doublingHead_score_eq mFin κ n j ((hinv κ j).1 mFin) (hinv κ n).2.1
            simp_rw [(doublingHead k S mFin _).attnWeights_of_mem _ n hi, hsc_all]
            refine tendsto_softmax_uniform_of_gap hMsub hMne (c := 1) (δ := 1) (B := 0)
              zero_lt_one (η := fun _ ↦ 0) tendsto_const_nhds ?_ ?_ i hi
            · exact Filter.Eventually.of_forall fun _ _ hj ↦ by simp [(Finset.mem_filter.mp hj).2]
            · refine Filter.Eventually.of_forall fun _ j hjs hjnot ↦ ?_
              have hnot : ¬ (n.val - j.val = 0 ∨ n.val - j.val = 2 ^ m) :=
                fun h ↦ hjnot (Finset.mem_filter.mpr ⟨hjs, h⟩)
              simp [hnot]
          let lagSign (i : Fin T) : ℝ :=
            if n.val - i.val = 0 then -1 else if n.val - i.val = 2 ^ m then 1 else 0
          have hval_eq : ∀ (κ : ℝ) (i : Fin T),
              ((doublingHead k S mFin κ).wV.mulVec
                (Xm κ i + (doublingHead k S mFin κ).posV (n.val - i.val))) (blockCoord k S b s) =
                2 * (Xm κ i (blockCoord k S b₀ s) +
                  lagSign i * penaltyVec m ⟨b₀.val, hb₀_lt⟩) := fun κ i ↦ by
            rw [doublingHead_wV_block_in mFin κ _ b s hmid]; congr 1
            simp [Pi.add_apply, doublingHead, isBlockIndex_blockCoord k S b₀ s, mFin, b₀, hb₀_lt,
              lagSign]
          simp_rw [hval_eq]
          have hval_tend : ∀ i ∈ NeuralNetwork.causalMask T n,
              Filter.Tendsto
                (fun κ ↦ 2 * (Xm κ i (blockCoord k S b₀ s) +
                  lagSign i * penaltyVec m ⟨b₀.val, hb₀_lt⟩)) Filter.atTop
                (nhds (2 * (idealBlock seq m i s ⟨b₀.val, hb₀_lt⟩ +
                  lagSign i * penaltyVec m ⟨b₀.val, hb₀_lt⟩))) := fun i _ ↦ by
            have hi0 : idealHidden k S seq m i (blockCoord k S b₀ s) =
                idealBlock seq m i s ⟨b₀.val, hb₀_lt⟩ := by
              have hne : blockCoord k S b₀ s ≠ constCoord k S := fun h ↦ by
                have := congr_arg Fin.val h; dsimp [blockCoord, constCoord] at this; omega
              simp [idealHidden, hne, isBlockIndex_blockCoord k S b₀ s, hb₀_lt]
            refine Filter.Tendsto.const_mul 2 ?_
            rw [← hi0]; exact (htend i (blockCoord k S b₀ s)).add tendsto_const_nhds
          have hsum_tend := tendsto_sum_finset (NeuralNetwork.causalMask T n)
            fun i hi ↦ (hatt_tend i hi).mul (hval_tend i hi)
          have hideal_target : idealHidden k S seq (m + 1) n (blockCoord k S b s) =
              ∑ i ∈ NeuralNetwork.causalMask T n,
                (if i ∈ Mset then (Mset.card : ℝ)⁻¹ else 0) *
                  (2 * (idealBlock seq m i s ⟨b₀.val, hb₀_lt⟩ +
                    lagSign i * penaltyVec m ⟨b₀.val, hb₀_lt⟩)) := by
            have hab_bi := isBlockIndex_blockCoord k S b s
            have hne : blockCoord k S b s ≠ constCoord k S := fun h ↦ by
              have := congr_arg Fin.val h; dsimp [blockCoord, constCoord] at this; omega
            have hnot_lt : ¬ (b.val < 2 ^ m) := by omega
            have hb_sub : (subHalf ⟨b.val, hmid.2⟩ : Fin (2 ^ m)) = ⟨b₀.val, hb₀_lt⟩ :=
              Fin.ext rfl
            have hlhs : idealHidden k S seq (m + 1) n (blockCoord k S b s) =
                if hn : 2 ^ m ≤ n.val then
                  idealBlock seq m n s ⟨b₀.val, hb₀_lt⟩ +
                    idealBlock seq m ⟨n.val - 2 ^ m, (Nat.sub_le _ _).trans_lt n.isLt⟩ s
                      ⟨b₀.val, hb₀_lt⟩
                else 2 * idealBlock seq m n s ⟨b₀.val, hb₀_lt⟩ -
                  2 * penaltyVec m ⟨b₀.val, hb₀_lt⟩ := by
              simp [idealHidden, hne, hab_bi, hmid.2, idealBlock, hnot_lt, hb_sub]
            rw [hlhs]
            simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
            rw [Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hMsub)]
            by_cases hn : 2 ^ m ≤ n.val
            · simp only [hn, ↓reduceDIte]
              let i' : Fin T := ⟨n.val - 2 ^ m, (Nat.sub_le _ _).trans_lt n.isLt⟩
              have hne_ni : n ≠ i' := fun h ↦ by
                have hv := congr_arg Fin.val h; dsimp [i'] at hv
                have := @Nat.one_le_two_pow m; omega
              have hM_pair : Mset = {n, i'} := by
                ext j; simp only [Mset, Finset.mem_filter, NeuralNetwork.mem_causalMask_iff,
                  Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i']; omega
              have h2ne : (2 ^ m : ℕ) ≠ 0 := (Nat.two_pow_pos m).ne'
              have hni' : n.val - i'.val = 2 ^ m := by dsimp [i']; omega
              rw [hM_pair, Finset.card_pair hne_ni, Finset.sum_pair hne_ni]
              simp only [lagSign, Nat.sub_self, ↓reduceIte, hni', h2ne, Nat.cast_ofNat]; ring
            · simp only [hn, ↓reduceDIte]
              have hM_sing : Mset = {n} := by
                ext j; simp only [Mset, Finset.mem_filter, NeuralNetwork.mem_causalMask_iff,
                  Finset.mem_singleton, Fin.ext_iff]; omega
              rw [hM_sing]
              simp only [lagSign, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
                Finset.sum_singleton, Nat.sub_self, ↓reduceIte]; ring
          rw [hideal_target]; exact hsum_tend
        · simp_rw [heval_block_out _ n b s hmid, add_zero]
          have hideal_same : idealHidden k S seq (m + 1) n (blockCoord k S b s) =
              idealHidden k S seq m n (blockCoord k S b s) := by
            have hab_bi := isBlockIndex_blockCoord k S b s
            have hne : blockCoord k S b s ≠ constCoord k S := fun h ↦ by
              have := congr_arg Fin.val h; dsimp [blockCoord, constCoord] at this; omega
            by_cases hlt_m : b.val < 2 ^ m
            · have hlt_m1 : b.val < 2 ^ (m + 1) :=
                hlt_m.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
              simp [idealHidden, hne, hab_bi, hlt_m, hlt_m1, idealBlock]
            · have hnot_m1 : ¬ (b.val < 2 ^ (m + 1)) := by omega
              simp [idealHidden, hne, hab_bi, hlt_m, hnot_m1]
          rw [hideal_same]; exact htend n (blockCoord k S b s)
      · simp_rw [heval_nonblock _ n ha, add_zero]
        have hideal_same : idealHidden k S seq (m + 1) n a = idealHidden k S seq m n a := by
          simp [idealHidden, ha]
        rw [hideal_same]; exact htend n a

/-! ### Final Matching Layer Score and Repaired Theorem 4.4 -/

private lemma fullUnscrambleMat_mulVec_blockCoord {k S : ℕ} (z : Fin (logDepthDim k S) → ℝ)
    (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S) :
    ((fullUnscrambleMat k S).mulVec z) (blockCoord k S b s) =
      ((unscrambleMat (Nat.clog 2 (k + 1))).mulVec
        (fun c : Fin (2 ^ Nat.clog 2 (k + 1)) ↦ z (blockCoord k S c s))) b := by
  have ha := isBlockIndex_blockCoord k S b s
  simp only [Matrix.mulVec, dotProduct, fullUnscrambleMat, Matrix.of_apply, ha, ↓reduceDIte,
    unBlockCoord_blockCoord]
  rw [sum_fin_logDepthDim_of_support_block]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single s]
    · simp [isBlockIndex_blockCoord k S c s]
    · intro s' _ hs'; simp [isBlockIndex_blockCoord k S c s', hs']
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro col hcol; simp [hcol]

private lemma matchingHead_score_eq {k S T : ℕ} (κLast : ℝ)
    (X : Fin T → Fin (logDepthDim k S) → ℝ) (n i : Fin T) :
    (matchingHead k S κLast).score X n i =
      κLast * ∑ j : Fin k, ∑ s : Fin S,
        ((fullUnscrambleMat k S).mulVec (X i))
          (blockCoord k S
            ⟨j.val + 1, by have := le_pow_clog_two (k + 1); have := j.isLt; omega⟩ s) *
        ((fullUnscrambleMat k S).mulVec (X n))
          (blockCoord k S
            ⟨j.val, by have := le_pow_clog_two (k + 1); have := j.isLt; omega⟩ s) := by
  rw [RelPosHead.score_def]
  have hp0 : (matchingHead k S κLast).posK (n.val - i.val) = 0 := rfl
  rw [hp0, add_zero]; dsimp only [matchingHead]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set zi := (fullUnscrambleMat k S).mulVec (X i)
  set zn := (fullUnscrambleMat k S).mulVec (X n)
  simp only [dotProduct]
  rw [sum_fin_logDepthDim_of_support_block]
  · have hrow : ∀ (b : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S),
        (matchingWKRaw k S).mulVec zi (blockCoord k S b s) *
          (matchingWQRaw k S κLast).mulVec zn (blockCoord k S b s) =
          if hb : b.val < k then
            κLast * (zi (blockCoord k S ⟨b.val + 1,
              by have := le_pow_clog_two (k + 1); omega⟩ s) * zn (blockCoord k S b s))
          else 0 := fun b s ↦ by
      have ha := isBlockIndex_blockCoord k S b s
      by_cases hb : b.val < k
      · have hwK : (matchingWKRaw k S).mulVec zi (blockCoord k S b s) =
            zi (blockCoord k S ⟨b.val + 1, by have := le_pow_clog_two (k + 1); omega⟩ s) := by
          simp only [matchingWKRaw, Matrix.mulVec, dotProduct, Matrix.of_apply, ha, ↓reduceDIte,
            unBlockCoord_blockCoord, hb]
          let col₀ := blockCoord k S ⟨b.val + 1, by have := le_pow_clog_two (k + 1); omega⟩ s
          rw [Finset.sum_eq_single col₀]
          · simp [col₀]
          · intro c _ hc; simp [col₀, hc]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        have hwQ : (matchingWQRaw k S κLast).mulVec zn (blockCoord k S b s) =
            κLast * zn (blockCoord k S b s) := by
          simp only [matchingWQRaw, Matrix.mulVec, dotProduct, Matrix.of_apply, ha, ↓reduceDIte,
            unBlockCoord_blockCoord, hb]
          rw [Finset.sum_eq_single (blockCoord k S b s)]
          · simp
          · intro c _ hc; simp [hc]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hwK, hwQ]; simp only [hb, ↓reduceDIte]; ring
      · have hwQ0 : (matchingWQRaw k S κLast).mulVec zn (blockCoord k S b s) = 0 := by
          simp [matchingWQRaw, Matrix.mulVec, dotProduct, ha, hb]
        rw [hwQ0, mul_zero]; simp [hb]
    simp_rw [hrow]; rw [Finset.mul_sum]
    let embK : Fin k ↪ Fin (2 ^ Nat.clog 2 (k + 1)) :=
      ⟨fun j ↦ ⟨j.val, by have := le_pow_clog_two (k + 1); have := j.isLt; omega⟩,
        fun j₁ j₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
    have hsub : ∑ b : Fin (2 ^ Nat.clog 2 (k + 1)),
        (∑ s : Fin S, if hb : b.val < k then
          κLast * (zi (blockCoord k S ⟨b.val + 1,
            by have := le_pow_clog_two (k + 1); omega⟩ s) * zn (blockCoord k S b s)) else 0) =
        ∑ b ∈ Finset.univ.map embK,
          (∑ s : Fin S, if hb : b.val < k then
            κLast * (zi (blockCoord k S ⟨b.val + 1,
              by have := le_pow_clog_two (k + 1); omega⟩ s) *
              zn (blockCoord k S b s)) else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hnot ↦ ?_).symm
      have hb : ¬ (b.val < k) := fun hlt ↦ hnot (Finset.mem_map.mpr ⟨⟨b.val, hlt⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hb]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (∑ s : Fin S, if hb : j.val < k then
        κLast * (zi (blockCoord k S ⟨j.val + 1,
          by have := le_pow_clog_two (k + 1); omega⟩ s) *
          zn (blockCoord k S
            ⟨j.val, by have := le_pow_clog_two (k + 1); have := j.isLt; omega⟩ s))
        else 0) = _
    simp only [j.isLt, ↓reduceDIte, Finset.mul_sum]
  · intro a ha
    have hwQ0 : (matchingWQRaw k S κLast).mulVec zn a = 0 := by
      simp [matchingWQRaw, Matrix.mulVec, dotProduct, ha]
    rw [hwQ0, mul_zero]

private lemma matchingHead_idealScore_spec {k S T : ℕ} (hk : 1 ≤ k) (hT : k + 1 ≤ T)
    {κLast : ℝ} (hκ : 0 < κLast) (seq : Fin T → Fin S) :
    let last : Fin T := ⟨T - 1, by omega⟩
    let XId := idealHidden k S seq (Nat.clog 2 (k + 1))
    (∀ i ∈ matchIndices k seq last,
      (matchingHead k S κLast).score XId last i = κLast * (k : ℝ)) ∧
    (∀ i ∈ NeuralNetwork.causalMask T last, i ∉ matchIndices k seq last →
      (matchingHead k S κLast).score XId last i ≤ κLast * ((k : ℝ) - 1)) := by
  intro last XId
  have hk_pow : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := le_pow_clog_two (k + 1)
  have hid_blk : ∀ (n : Fin T) (c : Fin (2 ^ Nat.clog 2 (k + 1))) (s : Fin S),
      XId n (blockCoord k S c s) = idealBlock seq (Nat.clog 2 (k + 1)) n s c := fun n c s ↦ by
    have hne : blockCoord k S c s ≠ constCoord k S := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [blockCoord, constCoord] at this; omega
    simp [XId, idealHidden, hne, isBlockIndex_blockCoord k S c s, c.isLt]
  rcases unscrambleMat_mulVec_idealBlock_spec seq (Nat.clog 2 (k + 1)) with ⟨hun_eq, hun_neg⟩
  have hun_le_one : ∀ (n : Fin T) (s : Fin S) (b : Fin (2 ^ Nat.clog 2 (k + 1))),
      ((unscrambleMat (Nat.clog 2 (k + 1))).mulVec
        (idealBlock seq (Nat.clog 2 (k + 1)) n s)) b ≤ 1 := fun n s b ↦ by
    by_cases hbn : b.val ≤ n.val
    · rw [hun_eq n s b hbn]
      by_cases h : s = seq ⟨n.val - b.val, by omega⟩ <;> simp [oneHotVec_apply, h]
    · linarith [hun_neg n s b (by omega)]
  let uTerm (i : Fin T) (j : Fin k) : ℝ :=
    ((unscrambleMat (Nat.clog 2 (k + 1))).mulVec
      (idealBlock seq (Nat.clog 2 (k + 1)) i
        (seq ⟨last.val - j.val, by have := j.isLt; dsimp [last]; omega⟩)))
      ⟨j.val + 1, by have := j.isLt; omega⟩
  have hscore_sum : ∀ i : Fin T,
      (matchingHead k S κLast).score XId last i = κLast * ∑ j : Fin k, uTerm i j := fun i ↦ by
    rw [matchingHead_score_eq]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlast_j : ∀ s : Fin S,
        ((fullUnscrambleMat k S).mulVec (XId last))
          (blockCoord k S ⟨j.val, by have := j.isLt; omega⟩ s) =
          oneHotVec (seq ⟨last.val - j.val, by have := j.isLt; dsimp [last]; omega⟩) s :=
      fun s ↦ by
        rw [fullUnscrambleMat_mulVec_blockCoord]; simp_rw [hid_blk]
        exact hun_eq last s _ (by have := j.isLt; dsimp [last]; omega)
    simp_rw [hlast_j, fullUnscrambleMat_mulVec_blockCoord, hid_blk]
    change dotProduct _ (oneHotVec _) = _; rw [dotProduct_oneHotVec_right]
  refine ⟨fun i hi ↦ ?_, fun i hic hinot ↦ ?_⟩
  · rw [hscore_sum i]
    rcases historyMatches_iff.mp (mem_matchIndices_iff.mp hi).2 with ⟨hik, _, hhist⟩
    have hterms : ∀ j : Fin k, uTerm i j = 1 := fun j ↦ by
      dsimp only [uTerm]
      rw [hun_eq i _ _ (by have := j.isLt; dsimp; omega), hhist j]; simp [oneHotVec_apply]
    simp [hterms]
  · rw [hscore_sum i]; refine mul_le_mul_of_nonneg_left ?_ hκ.le
    have herase_le : ∀ j₀ : Fin k, ∑ j ∈ Finset.univ.erase j₀, uTerm i j ≤ (k : ℝ) - 1 := fun j₀ ↦
      calc ∑ j ∈ Finset.univ.erase j₀, uTerm i j
          ≤ ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hun_le_one i _ _
        _ = ((Finset.univ.erase j₀).card : ℝ) := by simp
        _ = (k : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
              Nat.cast_sub hk, Nat.cast_one]
    by_cases hik : k ≤ i.val
    · have hnot_hist : ¬ HistoryMatches k seq i last :=
        fun hh ↦ hinot (mem_matchIndices_iff.mpr ⟨NeuralNetwork.mem_causalMask_iff.mp hic, hh⟩)
      rw [historyMatches_iff] at hnot_hist; push Not at hnot_hist
      rcases hnot_hist hik (by dsimp [last]; omega) with ⟨j₀, hj₀⟩
      have h0 : uTerm i j₀ = 0 := by
        dsimp only [uTerm]
        rw [hun_eq i _ _ (by have := j₀.isLt; dsimp; omega), oneHotVec_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), h0, zero_add]
      exact herase_le j₀
    · let jMax : Fin k := ⟨k - 1, by omega⟩
      have hneg : uTerm i jMax ≤ -1 := hun_neg i _ _ (by dsimp [jMax]; omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jMax)]
      linarith [herase_le jMax]

private lemma logDepthTransformer_logits_eq {k S T : ℕ} (hT : 0 < T) (κ κLast : ℝ)
    (seq : Fin T → Fin S) (x : Fin S) :
    let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
    (logDepthTransformer k S κ κLast).logits seq last x =
      ∑ i ∈ NeuralNetwork.causalMask T last,
        (matchingHead k S κLast).attnWeights
          ((logDepthTransformer k S κ κLast).hiddenAt seq (Nat.clog 2 (k + 1))
            (Nat.le_succ _)) last i *
          oneHotVec (seq i) x := by
  intro last
  let ℓ := Nat.clog 2 (k + 1)
  have hinv := (hiddenAt_invariants_and_tendsto (k := k) (S := S) seq κLast ℓ le_rfl).1 κ
  have hfin : (logDepthTransformer k S κ κLast).finalHidden seq last =
      (logDepthTransformer k S κ κLast).hiddenAt seq ℓ (Nat.le_succ ℓ) last +
        (matchingHead k S κLast).eval
          ((logDepthTransformer k S κ κLast).hiddenAt seq ℓ (Nat.le_succ ℓ)) last := by
    rw [AttentionOnlyTransformer.finalHidden_def, AttentionOnlyTransformer.hiddenAt_succ]
    have hlayer : (logDepthTransformer k S κ κLast).layers ⟨ℓ, Nat.lt_succ_self ℓ⟩ =
        AttnOnlyLayer.singleHead (matchingHead k S κLast) := by simp [logDepthTransformer, ℓ]
    rw [hlayer, AttnOnlyLayer.eval_singleHead]
  rw [AttentionOnlyTransformer.logits_apply, hfin, NeuralNetwork.AffineLayer.eval_apply]
  have hbias : (logDepthTransformer k S κ κLast).outLinear.bias x = 0 := rfl
  rw [hbias, add_zero]
  have hout : ∀ z : Fin (logDepthDim k S) → ℝ,
      ((logDepthTransformer k S κ κLast).outLinear.weight.mulVec z) x = z (outCoord k S x) :=
    fun z ↦ by
      simp only [logDepthTransformer, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
        one_mul, zero_mul]
      rw [Finset.sum_eq_single (outCoord k S x)]
      · simp
      · intro c _ hc; simp [hc]
      · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hout, Pi.add_apply, (hinv last).2.2.1 x, zero_add, RelPosHead.eval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hpv : (matchingHead k S κLast).posV (last.val - i.val) = 0 := rfl
  rw [hpv, add_zero]
  have hout_ge : Nat.clog 2 (k + 1) + 1 + 2 ^ Nat.clog 2 (k + 1) * S ≤
      (outCoord k S x).val := by dsimp [outCoord]; omega
  simp only [matchingHead, Matrix.mulVec, dotProduct, Matrix.of_apply, hout_ge, ↓reduceDIte]
  have hs_eq : (⟨(outCoord k S x).val - (Nat.clog 2 (k + 1) + 1 + 2 ^ Nat.clog 2 (k + 1) * S),
      sub_out_lt (outCoord k S x) hout_ge⟩ : Fin S) = x := by ext; dsimp [outCoord]; omega
  simp_rw [hs_eq]
  rw [Finset.sum_eq_single (blockCoord k S (zeroBlock k) x)]
  · simp only [↓reduceIte, one_mul]; exact (hinv i).2.2.2.1 x
  · intro c _ hc; simp [hc]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- **Sharp Repaired Theorem 4.4** (`\label{theorem:logk}`, `main.tex:672-674`,
`appendix.tex:151-413`): for every order $k \ge 1$ and alphabet size $S$, the conditional $k$-gram
model is uniformly represented by a $(\lceil \log_2(k + 1) \rceil + 1)$-layer, $1$-head
attention-only transformer with relative position encodings and embedding dimension
`logDepthDim k S ≤ 2 * k * (S + 1) + S`. -/
theorem theorem_logk {k : ℕ} (hk : 1 ≤ k) (S : ℕ) :
    logDepthDim k S ≤ 2 * k * (S + 1) + S ∧
      AttnOnlyRepresentsCondKGram k S (Nat.clog 2 (k + 1) + 1) (logDepthDim k S)
        (fun _ ↦ 1) := by
  refine ⟨logDepthDim_le hk S, ?_⟩
  rw [attnOnlyRepresentsCondKGram_iff]
  intro T hT ε hε
  have hT_pos : 0 < T := by omega
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos⟩
  let XId (seq : Fin T → Fin S) := idealHidden k S seq (Nat.clog 2 (k + 1))
  let idealLogit (κLast : ℝ) (seq : Fin T → Fin S) (x : Fin S) : ℝ :=
    ∑ i ∈ NeuralNetwork.causalMask T last,
      (matchingHead k S κLast).attnWeights (XId seq) last i * oneHotVec (seq i) x
  have hideal_conv : ∀ p : (Fin T → Fin S) × Fin S, (matchIndices k p.1 last).Nonempty →
      Filter.Tendsto (fun κLast ↦ NeuralNetwork.relu (idealLogit κLast p.1 p.2))
        Filter.atTop (nhds (condKGram k p.1 p.2)) := fun ⟨seq, x⟩ hne ↦ by
    refine tendsto_relu_of_nonneg (condKGram_nonneg k seq x) ?_
    have hMsub : matchIndices k seq last ⊆ NeuralNetwork.causalMask T last := by
      rw [matchIndices_def]; exact Finset.filter_subset _ _
    have hatt_tend : ∀ i ∈ NeuralNetwork.causalMask T last,
        Filter.Tendsto (fun κLast ↦ (matchingHead k S κLast).attnWeights (XId seq) last i)
          Filter.atTop (nhds (if i ∈ matchIndices k seq last then
            ((matchIndices k seq last).card : ℝ)⁻¹ else 0)) := fun i hi ↦ by
      simp_rw [(matchingHead k S _).attnWeights_of_mem _ last hi]
      refine tendsto_softmax_uniform_of_gap hMsub hne (c := (k : ℝ)) (δ := 1) (B := 0)
        zero_lt_one (η := fun _ ↦ 0) tendsto_const_nhds ?_ ?_ i hi
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κLast hκ j hj
        rw [(matchingHead_idealScore_spec hk hT hκ seq).1 j hj]; simp
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κLast hκ j hjs hjnot
        linarith [(matchingHead_idealScore_spec hk hT hκ seq).2 j hjs hjnot]
    have hsum := tendsto_sum_finset (NeuralNetwork.causalMask T last)
      fun i hi ↦ (hatt_tend i hi).mul_const (oneHotVec (seq i) x)
    have htarget : ∑ i ∈ NeuralNetwork.causalMask T last,
        (if i ∈ matchIndices k seq last then
          ((matchIndices k seq last).card : ℝ)⁻¹ else 0) * oneHotVec (seq i) x =
        condKGram k seq x := by
      rw [condKGram_eq_sum_oneHotVec k hT_pos seq x]
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hMsub), ← Finset.mul_sum,
        inv_mul_eq_div]
    rwa [htarget] at hsum
  rcases exists_uniform_approx_of_tendsto hideal_conv (half_pos hε) with ⟨κLast, hκLast⟩
  have hreal_conv : ∀ p : (Fin T → Fin S) × Fin S, True →
      Filter.Tendsto (fun κ ↦ (logDepthTransformer k S κ κLast).predict p.1 p.2)
        Filter.atTop (nhds (NeuralNetwork.relu (idealLogit κLast p.1 p.2))) := fun ⟨seq, x⟩ _ ↦ by
    simp_rw [(logDepthTransformer k S _ κLast).predict_of_pos hT_pos]
    refine (NeuralNetwork.continuous_relu.tendsto _).comp ?_
    simp_rw [logDepthTransformer_logits_eq hT_pos _ κLast seq x]
    let ℓ := Nat.clog 2 (k + 1)
    let XReal (κ : ℝ) := (logDepthTransformer k S κ κLast).hiddenAt seq ℓ (Nat.le_succ ℓ)
    have htendX := (hiddenAt_invariants_and_tendsto (k := k) (S := S) seq κLast ℓ le_rfl).2
    have hmv_tend : ∀ (M : Matrix (Fin (logDepthDim k S)) (Fin (logDepthDim k S)) ℝ)
        (n : Fin T) (a : Fin (logDepthDim k S)),
        Filter.Tendsto (fun κ ↦ (M.mulVec (XReal κ n)) a)
          Filter.atTop (nhds ((M.mulVec (XId seq n)) a)) := fun M n a ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_sum_finset Finset.univ fun c _ ↦ (htendX n c).const_mul (M a c)
    have hsc_tend : ∀ j : Fin T,
        Filter.Tendsto (fun κ ↦ (matchingHead k S κLast).score (XReal κ) last j)
          Filter.atTop (nhds ((matchingHead k S κLast).score (XId seq) last j)) := fun j ↦ by
      simp only [RelPosHead.score_def, dotProduct]
      have hp0 : (matchingHead k S κLast).posK (last.val - j.val) = 0 := rfl
      simp_rw [hp0, add_zero]
      exact tendsto_sum_finset Finset.univ fun a _ ↦ (hmv_tend _ j a).mul (hmv_tend _ last a)
    have hatt_tend : ∀ i ∈ NeuralNetwork.causalMask T last,
        Filter.Tendsto (fun κ ↦ (matchingHead k S κLast).attnWeights (XReal κ) last i)
          Filter.atTop (nhds ((matchingHead k S κLast).attnWeights (XId seq) last i)) :=
      fun i hi ↦ by
        simp_rw [(matchingHead k S κLast).attnWeights_of_mem _ last hi, Finset.softmax_apply]
        have hnum := (Real.continuous_exp.tendsto _).comp (hsc_tend i)
        have hden := tendsto_sum_finset (NeuralNetwork.causalMask T last)
          fun j _ ↦ (Real.continuous_exp.tendsto _).comp (hsc_tend j)
        exact hnum.div hden (Finset.sum_exp_pos (NeuralNetwork.causalMask_nonempty last) _).ne'
    exact tendsto_sum_finset (NeuralNetwork.causalMask T last)
      fun i hi ↦ (hatt_tend i hi).mul_const (oneHotVec (seq i) x)
  rcases exists_uniform_approx_of_tendsto hreal_conv (half_pos hε) with ⟨κ, hκ⟩
  refine ⟨logDepthTransformer k S κ κLast, fun seq hne x ↦ ?_⟩
  have h1 := hκ (seq, x) trivial
  have h2 := hκLast (seq, x) hne
  calc |(logDepthTransformer k S κ κLast).predict seq x - condKGram k seq x|
      = |((logDepthTransformer k S κ κLast).predict seq x -
            NeuralNetwork.relu (idealLogit κLast seq x)) +
          (NeuralNetwork.relu (idealLogit κLast seq x) - condKGram k seq x)| := by ring_nf
    _ ≤ |(logDepthTransformer k S κ κLast).predict seq x -
          NeuralNetwork.relu (idealLogit κLast seq x)| +
        |NeuralNetwork.relu (idealLogit κLast seq x) - condKGram k seq x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Unified $(\lceil \log_2(k + 1) \rceil + 1)$-layer conditional $k$-gram representation theorem
for all $k \in \mathbb{N}$ (combining `attnOnlyRepresentsCondKGram_zero` and `theorem_logk`). -/
theorem attnOnlyRepresentsCondKGram_logDepth (k S : ℕ) :
    AttnOnlyRepresentsCondKGram k S (logDepthLayers k) (logDepthDim k S) (fun _ ↦ 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact attnOnlyRepresentsCondKGram_zero S
  · rw [logDepthLayers_apply]; exact (theorem_logk (by omega) S).2

end Papers.arxiv_2407_17686
