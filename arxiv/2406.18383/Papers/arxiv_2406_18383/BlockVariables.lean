module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v1), https://arxiv.org/abs/2406.18383v1. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2406_18383.Defs

/-!
# Block Random Variables and Binary Real Addition

Sliding-window block random variables $X_0^{n,\ell}, \dots, X_\ell^{n,\ell}$, conditional block
entropies $\underline{hc}, \overline{hc}$, and binary real-number evaluations and modular addition
on $\mathbb{B}^\mathbb{N}$.

## Main declarations
- `blockSampleMeasure`, `blockSampleMeasure_eq_of_lt`, `blockSampleMeasure_eq_zero_of_not_lt`,
  `isProbabilityMeasure_blockSampleMeasure`, `blockSampleMeasure_real_set`:
  uniform non-aligned block sample space on starting positions `Fin (n - ℓ)`.
- `shannonEntropyBase2`, `condEntropyBase2`, `wordBlockRV`, `wordTupleRV`,
  `wordBlockJointEntropy`, `wordBlockCondEntropy`, `lowerCondBlockEntropyLen`,
  `upperCondBlockEntropyLen`, `lowerCondBlockEntropy`, `upperCondBlockEntropy`,
  `wordTupleRV_prob`, `wordBlockJointEntropy_eq_blockEntropyWord`, `blockEntropyWord_bounds`,
  `wordBlockCondEntropy_bounds`, `lowerBlockEntropyLen_bounds`, `lowerCondBlockEntropyLen_bounds`:
  sliding-window random variables $X_i^{n,\ell}$, marginal distributions, joint and conditional
  entropies, and unit-interval bounds.
- `boolToFin2`, `fin2ToBool`, `seqToReal`, `realToSeq`, `binaryAdd`, `binaryNeg`,
  `seqToReal_nonneg`, `seqToReal_le_one`, `isProperDigits_realToSeq`, `seqToReal_realToSeq`,
  `seqToReal_binaryAdd`, `realToSeq_seqToReal_of_isProper`, `seqToReal_binaryNeg_add_self`,
  `binaryAdd_binaryNeg_of_isProper`, `blockEntropyWord_binaryNeg`:
  binary real-number evaluation, canonical proper digits, modular addition, and complement
  invariance of block entropy.

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v1`), Section 1:
- Block random variables $X_0^{n,\ell}, \dots, X_\ell^{n,\ell}$ (Equation
  `\eqref{eqn:distribution}`), identities `\eqref{unh:H}`–`\eqref{onh:H}`, and conditional block
  entropies $\underline{hc}, \overline{hc}$: `blockSampleMeasure`, `wordBlockRV`, `wordTupleRV`,
  `wordBlockJointEntropy`, `wordBlockCondEntropy`, `lowerCondBlockEntropy`,
  `upperCondBlockEntropy`.
- Real addition $x + y$ on binary sequences: `seqToReal`, `binaryAdd`, `binaryNeg`.

## Formalization Notes
See `README.md#formalization-notes` for two statement discrepancies in `arXiv:2406.18383v1`
concerning the unnumbered marginal display on line 548 and the cylinder-measure product formula
on line 1062.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2406_18383

/-! ### 1. Sliding-Window Block Random Variables and Conditional Block Entropy -/

section BlockRandomVariables

private lemma getD_bool_eq_getElem {w : List Bool} {k : ℕ} (hk : k < w.length) :
    w.getD k false = w[k]'hk := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- Uniform probability measure on starting positions `Fin (n - ℓ)` of `(ℓ + 1)`-blocks inside a
word of length `n` (and `0` when `n ≤ ℓ`). -/
def blockSampleMeasure (n ℓ : ℕ) : Measure (Fin (n - ℓ)) :=
  if h : ℓ < n then
    let _ : Nonempty (Fin (n - ℓ)) := ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩
    (PMF.uniformFintype (Fin (n - ℓ))).toMeasure
  else 0

lemma blockSampleMeasure_def (n ℓ : ℕ) :
    blockSampleMeasure n ℓ =
      if h : ℓ < n then
        let _ : Nonempty (Fin (n - ℓ)) := ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩
        (PMF.uniformFintype (Fin (n - ℓ))).toMeasure
      else 0 := rfl

lemma blockSampleMeasure_eq_of_lt {n ℓ : ℕ} (h : ℓ < n) :
    blockSampleMeasure n ℓ =
      let _ : Nonempty (Fin (n - ℓ)) := ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩
      (PMF.uniformFintype (Fin (n - ℓ))).toMeasure :=
  dite_eq_left h

lemma blockSampleMeasure_eq_zero_of_not_lt {n ℓ : ℕ} (h : ¬ ℓ < n) :
    blockSampleMeasure n ℓ = 0 :=
  dite_eq_right h

/-- For `ℓ < n`, `blockSampleMeasure n ℓ` is a probability measure. -/
lemma isProbabilityMeasure_blockSampleMeasure {n ℓ : ℕ} (h : ℓ < n) :
    IsProbabilityMeasure (blockSampleMeasure n ℓ) := by
  rw [blockSampleMeasure_eq_of_lt h]
  infer_instance

/-- Real measure of any subset `S : Set (Fin (n - ℓ))` under `blockSampleMeasure n ℓ` (`ℓ < n`). -/
lemma blockSampleMeasure_real_set {n ℓ : ℕ} (h : ℓ < n) (S : Set (Fin (n - ℓ))) :
    (blockSampleMeasure n ℓ).real S = (S.ncard : ℝ) / ((n - ℓ : ℕ) : ℝ) := by
  classical
  have hne : Nonempty (Fin (n - ℓ)) := ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩
  rw [blockSampleMeasure_eq_of_lt h, Measure.real,
    (PMF.uniformFintype (Fin (n - ℓ))).toMeasure_apply (s := S) MeasurableSet.of_discrete]
  have hsum : (∑' k : Fin (n - ℓ), S.indicator (PMF.uniformFintype (Fin (n - ℓ))) k) =
      ∑ k : Fin (n - ℓ), S.indicator (PMF.uniformFintype (Fin (n - ℓ))) k :=
    tsum_fintype _
  rw [hsum]
  have hcard : S.ncard = (Finset.univ.filter (fun k : Fin (n - ℓ) ↦ k ∈ S)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext k
    simp
  have hfin : (∑ k : Fin (n - ℓ), S.indicator (PMF.uniformFintype (Fin (n - ℓ))) k) =
      (S.ncard : ℝ≥0∞) * ((n - ℓ : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hcard]
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    simp [PMF.uniformFintype_apply, Finset.sum_const, nsmul_eq_mul]
  rw [hfin, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Base-2 Shannon entropy of a finite-alphabet random variable. -/
def shannonEntropyBase2 {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) : ℝ :=
  InformationTheory.shannonEntropyRVReal U P / Real.log 2

lemma shannonEntropyBase2_def {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    (U : Ω → X) (P : Measure Ω) :
    shannonEntropyBase2 U P = InformationTheory.shannonEntropyRVReal U P / Real.log 2 := rfl

/-- Base-2 conditional Shannon entropy `H(U | V)` of finite-alphabet random variables. -/
def condEntropyBase2 {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal U V P / Real.log 2

lemma condEntropyBase2_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyBase2 U V P = InformationTheory.condEntropyRVReal U V P / Real.log 2 := rfl

/-- The `(i + 1)`-th bit `X_i^{n,ℓ}(k) = w[k + i]` of a randomly chosen `(ℓ + 1)`-block in `w`. -/
def wordBlockRV (w : List Bool) (ℓ i : ℕ) (k : Fin (w.length - ℓ)) : Bool :=
  w.getD (k.1 + i) false

lemma wordBlockRV_def (w : List Bool) (ℓ i : ℕ) (k : Fin (w.length - ℓ)) :
    wordBlockRV w ℓ i k = w.getD (k.1 + i) false := rfl

/-- The contiguous block `(X_s^{n,ℓ}, ..., X_{s+j}^{n,ℓ})` of length `j + 1` in `w`. -/
def wordTupleRV (w : List Bool) (ℓ s j : ℕ) (k : Fin (w.length - ℓ)) : Fin (j + 1) → Bool :=
  fun r ↦ wordBlockRV w ℓ (s + r.1) k

lemma wordTupleRV_def (w : List Bool) (ℓ s j : ℕ) (k : Fin (w.length - ℓ)) :
    wordTupleRV w ℓ s j k = fun r ↦ wordBlockRV w ℓ (s + r.1) k := rfl

/-- Joint base-2 Shannon entropy `H(X_0^{n,ℓ}, ..., X_m^{n,ℓ})`. -/
def wordBlockJointEntropy (w : List Bool) (ℓ m : ℕ) : ℝ :=
  shannonEntropyBase2 (wordTupleRV w ℓ 0 m) (blockSampleMeasure w.length ℓ)

lemma wordBlockJointEntropy_def (w : List Bool) (ℓ m : ℕ) :
    wordBlockJointEntropy w ℓ m =
      shannonEntropyBase2 (wordTupleRV w ℓ 0 m) (blockSampleMeasure w.length ℓ) := rfl

/-- Conditional base-2 Shannon entropy `H(X_i^{n,ℓ} | X_s^{n,ℓ}, ..., X_{i-1}^{n,ℓ})`. -/
def wordBlockCondEntropy (w : List Bool) (ℓ i s : ℕ) : ℝ :=
  condEntropyBase2 (wordBlockRV w ℓ i)
    (fun k (r : Fin (i - s)) ↦ wordBlockRV w ℓ (s + r.1) k)
    (blockSampleMeasure w.length ℓ)

lemma wordBlockCondEntropy_def (w : List Bool) (ℓ i s : ℕ) :
    wordBlockCondEntropy w ℓ i s =
      condEntropyBase2 (wordBlockRV w ℓ i)
        (fun k (r : Fin (i - s)) ↦ wordBlockRV w ℓ (s + r.1) k)
        (blockSampleMeasure w.length ℓ) := rfl

/-- Lower length-`ℓ` conditional block entropy
`liminf_{n → ∞} H(X_ℓ^{n,ℓ} | X_0^{n,ℓ}, ..., X_{ℓ-1}^{n,ℓ})`. -/
def lowerCondBlockEntropyLen (ℓ : ℕ) (x : ℕ → Bool) : ℝ :=
  liminf (fun n : ℕ ↦ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0) atTop

lemma lowerCondBlockEntropyLen_def (ℓ : ℕ) (x : ℕ → Bool) :
    lowerCondBlockEntropyLen ℓ x =
      liminf (fun n : ℕ ↦ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0) atTop := rfl

/-- Upper length-`ℓ` conditional block entropy
`limsup_{n → ∞} H(X_ℓ^{n,ℓ} | X_0^{n,ℓ}, ..., X_{ℓ-1}^{n,ℓ})`. -/
def upperCondBlockEntropyLen (ℓ : ℕ) (x : ℕ → Bool) : ℝ :=
  limsup (fun n : ℕ ↦ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0) atTop

lemma upperCondBlockEntropyLen_def (ℓ : ℕ) (x : ℕ → Bool) :
    upperCondBlockEntropyLen ℓ x =
      limsup (fun n : ℕ ↦ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0) atTop := rfl

/-- Lower conditional block entropy $\underline{hc}(x)$. -/
def lowerCondBlockEntropy (x : ℕ → Bool) : ℝ :=
  liminf (fun ℓ : ℕ ↦ lowerCondBlockEntropyLen ℓ x) atTop

lemma lowerCondBlockEntropy_def (x : ℕ → Bool) :
    lowerCondBlockEntropy x = liminf (fun ℓ : ℕ ↦ lowerCondBlockEntropyLen ℓ x) atTop := rfl

/-- Upper conditional block entropy $\overline{hc}(x)$. -/
def upperCondBlockEntropy (x : ℕ → Bool) : ℝ :=
  limsup (fun ℓ : ℕ ↦ upperCondBlockEntropyLen ℓ x) atTop

lemma upperCondBlockEntropy_def (x : ℕ → Bool) :
    upperCondBlockEntropy x = limsup (fun ℓ : ℕ ↦ upperCondBlockEntropyLen ℓ x) atTop := rfl

/-- Marginal probability of `(X_s^{n,ℓ}, ..., X_{s+j}^{n,ℓ}) = a` in terms of
`occ(w[s : n-ℓ+s+j), a)` (generalizing Equation `\eqref{eqn:distribution}` and Proposition 1). -/
lemma wordTupleRV_prob {w : List Bool} {ℓ s j : ℕ} (hℓ : ℓ < w.length) (hsj : s + j ≤ ℓ)
    (a : Fin (j + 1) → Bool) :
    ((blockSampleMeasure w.length ℓ).map (wordTupleRV w ℓ s j)).real {a} =
      (InfiniteWord.wordOccurrenceCount (blockToWord a)
        (wordSlice w s (w.length - ℓ + (s + j))) : ℝ) / ((w.length - ℓ : ℕ) : ℝ) := by
  classical
  have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
    isProbabilityMeasure_blockSampleMeasure hℓ
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    ← Measure.real, blockSampleMeasure_real_set hℓ]
  congr 2
  have hncard : (wordTupleRV w ℓ s j ⁻¹' {a}).ncard =
      (Finset.univ.filter (fun k : Fin (w.length - ℓ) ↦ wordTupleRV w ℓ s j k = a)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext k
    simp
  rw [hncard]
  have hsub_len : (wordSlice w s (w.length - ℓ + (s + j))).length = w.length - ℓ + j := by
    rw [wordSlice_length (by omega)]
    omega
  rw [occ_blockToWord_eq_card_filter (Nat.succ_pos j) a, hsub_len,
    show w.length - ℓ + j + 1 - (j + 1) = w.length - ℓ by omega]
  refine Finset.card_bij (fun (k : Fin (w.length - ℓ)) _ ↦ k.1) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
    refine ⟨k.2, ?_⟩
    funext r
    have h1 := congrFun hk r
    simp only [wordTupleRV, wordBlockRV, wordToBlock_def] at h1 ⊢
    have hidx : k.1 + r.1 < (wordSlice w s (w.length - ℓ + (s + j))).length := by
      rw [hsub_len]; omega
    have hget1 : (wordSlice w s (w.length - ℓ + (s + j))).getD (k.1 + r.1) false =
        (wordSlice w s (w.length - ℓ + (s + j)))[k.1 + r.1]'hidx :=
      getD_bool_eq_getElem hidx
    have hget2 : w.getD (k.1 + (s + r.1)) false =
        w[k.1 + (s + r.1)]'(by omega) :=
      getD_bool_eq_getElem (by omega)
    have hidx_eq : s + (k.1 + r.1) = k.1 + (s + r.1) := by omega
    rw [hget1, getElem_wordSlice hidx]
    simp only [hidx_eq]
    rw [← hget2, h1]
  · intro k₁ _ k₂ _ h; exact Fin.ext h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨⟨m, hm.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext r
    have h1 := congrFun hm.2 r
    simp only [wordTupleRV, wordBlockRV, wordToBlock_def] at h1 ⊢
    have hidx : m + r.1 < (wordSlice w s (w.length - ℓ + (s + j))).length := by
      rw [hsub_len]; omega
    have hget1 : (wordSlice w s (w.length - ℓ + (s + j))).getD (m + r.1) false =
        (wordSlice w s (w.length - ℓ + (s + j)))[m + r.1]'hidx :=
      getD_bool_eq_getElem hidx
    have hget2 : w.getD (m + (s + r.1)) false =
        w[m + (s + r.1)]'(by omega) :=
      getD_bool_eq_getElem (by omega)
    have hidx_eq : m + (s + r.1) = s + (m + r.1) := by omega
    rw [hget2, ← h1, hget1, getElem_wordSlice hidx]
    simp only [hidx_eq]

/-- Identity `H(X_0^{n,ℓ}, ..., X_ℓ^{n,ℓ}) = h_{ℓ+1}(w) * (ℓ + 1)` for `ℓ < |w|`
(Equations `\eqref{unh:H}` and `\eqref{onh:H}`). -/
lemma wordBlockJointEntropy_eq_blockEntropyWord {w : List Bool} {ℓ : ℕ} (hℓ : ℓ < w.length) :
    wordBlockJointEntropy w ℓ ℓ = blockEntropyWord w (ℓ + 1) * ((ℓ + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos ℓ)
  rw [wordBlockJointEntropy, shannonEntropyBase2, InformationTheory.shannonEntropyRVReal_def,
    InformationTheory.shannonEntropyReal_def, blockEntropyWord_def, one_div,
    inv_mul_eq_div, div_mul_cancel₀ _ hpos.ne', Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [negMulLog2_def]
  congr 2
  have hp := wordTupleRV_prob (w := w) hℓ (s := 0) (j := ℓ) (by omega) a
  have hslice : wordSlice w 0 (w.length - ℓ + (0 + ℓ)) = w := by
    have heq : w.length - ℓ + (0 + ℓ) = w.length := by omega
    rw [heq, wordSlice_zero_length]
  rw [hslice] at hp
  rw [hp, blockFreq_def, blockToWord_length, show w.length + 1 - (ℓ + 1) = w.length - ℓ by omega]

/-- Nonnegativity and unit upper bound for `blockEntropyWord w ℓ` for all `w` and `ℓ`. -/
lemma blockEntropyWord_bounds (w : List Bool) (ℓ : ℕ) :
    0 ≤ blockEntropyWord w ℓ ∧ blockEntropyWord w ℓ ≤ 1 := by
  cases ℓ with
  | zero =>
    simp [blockEntropyWord_def]
  | succ m =>
    by_cases hmw : m < w.length
    · have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
      have heq := wordBlockJointEntropy_eq_blockEntropyWord (w := w) hmw
      have hmul : blockEntropyWord w (m + 1) =
          wordBlockJointEntropy w m m / ((m + 1 : ℕ) : ℝ) := by
        rw [heq, mul_div_cancel_right₀ _ hpos.ne']
      rw [hmul]
      have _ : IsProbabilityMeasure (blockSampleMeasure w.length m) :=
        isProbabilityMeasure_blockSampleMeasure hmw
      have hnn : 0 ≤ wordBlockJointEntropy w m m :=
        div_nonneg (InformationTheory.shannonEntropyReal_nonneg _) log_two_pos.le
      have hle : wordBlockJointEntropy w m m ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [wordBlockJointEntropy, shannonEntropyBase2, div_le_iff₀ log_two_pos]
        have hcard := InformationTheory.shannonEntropyReal_le_log_card
          ((blockSampleMeasure w.length m).map (wordTupleRV w m 0 m))
        have hcard_eq : Fintype.card (Fin (m + 1) → Bool) = 2 ^ (m + 1) := by simp
        rw [hcard_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hcard
        exact hcard
      exact ⟨div_nonneg hnn hpos.le, (div_le_one hpos).2 hle⟩
    · have h0 : w.length + 1 - (m + 1) = 0 := by omega
      have hsum : ∑ a : Fin (m + 1) → Bool, negMulLog2 (blockFreq (blockToWord a) w) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [blockFreq_def, blockToWord_length, h0, negMulLog2_def]
      simp [blockEntropyWord_def, hsum]

/-- Nonnegativity and unit upper bound for `wordBlockCondEntropy w ℓ i s`. -/
lemma wordBlockCondEntropy_bounds (w : List Bool) (ℓ i s : ℕ) :
    0 ≤ wordBlockCondEntropy w ℓ i s ∧ wordBlockCondEntropy w ℓ i s ≤ 1 := by
  by_cases hℓ : ℓ < w.length
  · have _ : IsProbabilityMeasure (blockSampleMeasure w.length ℓ) :=
      isProbabilityMeasure_blockSampleMeasure hℓ
    rw [wordBlockCondEntropy, condEntropyBase2]
    refine ⟨div_nonneg (InformationTheory.condEntropyRVReal_nonneg _ _ _) log_two_pos.le,
      (div_le_one log_two_pos).2 ?_⟩
    have h1 := InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal
      (U := wordBlockRV w ℓ i)
      (V := fun k (r : Fin (i - s)) ↦ wordBlockRV w ℓ (s + r.1) k)
      (P := blockSampleMeasure w.length ℓ)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have h2 := InformationTheory.shannonEntropyReal_le_log_card
      ((blockSampleMeasure w.length ℓ).map (wordBlockRV w ℓ i))
    have hcard : Fintype.card Bool = 2 := by simp
    rw [hcard, Nat.cast_ofNat] at h2
    exact h1.trans h2
  · have hzero : blockSampleMeasure w.length ℓ = 0 :=
      blockSampleMeasure_eq_zero_of_not_lt hℓ
    simp [wordBlockCondEntropy, condEntropyBase2, hzero,
      InformationTheory.condEntropyRVReal_def]

/-- Bounds `0 ≤ lowerBlockEntropyLen ℓ x ≤ upperBlockEntropyLen ℓ x ≤ 1`. -/
lemma lowerBlockEntropyLen_bounds (ℓ : ℕ) (x : ℕ → Bool) :
    0 ≤ lowerBlockEntropyLen ℓ x ∧ lowerBlockEntropyLen ℓ x ≤ upperBlockEntropyLen ℓ x ∧
      upperBlockEntropyLen ℓ x ≤ 1 := by
  have h0 : ∀ n, 0 ≤ blockEntropyWord (List.infPrefix x n) ℓ :=
    fun n ↦ (blockEntropyWord_bounds _ ℓ).1
  have h1 : ∀ n, blockEntropyWord (List.infPrefix x n) ℓ ≤ 1 :=
    fun n ↦ (blockEntropyWord_bounds _ ℓ).2
  rw [lowerBlockEntropyLen_def, upperBlockEntropyLen_def]
  refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le h1) (Eventually.of_forall fun n ↦ h0 n),
    liminf_le_limsup (isBoundedUnder_le_of_le h1) (isBoundedUnder_ge_of_ge h0),
    limsup_le_of_le (isCoboundedUnder_le_of_ge h0) (Eventually.of_forall fun n ↦ h1 n)⟩

/-- Bounds `0 ≤ lowerCondBlockEntropyLen ℓ x ≤ upperCondBlockEntropyLen ℓ x ≤ 1`. -/
lemma lowerCondBlockEntropyLen_bounds (ℓ : ℕ) (x : ℕ → Bool) :
    0 ≤ lowerCondBlockEntropyLen ℓ x ∧
      lowerCondBlockEntropyLen ℓ x ≤ upperCondBlockEntropyLen ℓ x ∧
      upperCondBlockEntropyLen ℓ x ≤ 1 := by
  have h0 : ∀ n, 0 ≤ wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).1
  have h1 : ∀ n, wordBlockCondEntropy (List.infPrefix x n) ℓ ℓ 0 ≤ 1 :=
    fun n ↦ (wordBlockCondEntropy_bounds _ ℓ ℓ 0).2
  refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le h1) (Eventually.of_forall fun n ↦ h0 n),
    liminf_le_limsup (isBoundedUnder_le_of_le h1) (isBoundedUnder_ge_of_ge h0),
    limsup_le_of_le (isCoboundedUnder_le_of_ge h0) (Eventually.of_forall fun n ↦ h1 n)⟩

end BlockRandomVariables

/-! ### 2. Binary Expansions and Real Addition on Sequences -/

section BinaryRealAddition

/-- Convert a Boolean bit to `Fin 2`. -/
def boolToFin2 (b : Bool) : Fin 2 :=
  if b then 1 else 0

lemma boolToFin2_def (b : Bool) : boolToFin2 b = if b then 1 else 0 := rfl

/-- Convert a `Fin 2` digit to `Bool`. -/
def fin2ToBool (d : Fin 2) : Bool :=
  decide (d.1 = 1)

lemma fin2ToBool_def (d : Fin 2) : fin2ToBool d = decide (d.1 = 1) := rfl

@[simp]
lemma fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

@[simp]
lemma boolToFin2_fin2ToBool (d : Fin 2) : boolToFin2 (fin2ToBool d) = d := by
  fin_cases d <;> rfl

/-- Real number in `[0, 1]` represented by a binary sequence `x : ℕ → Bool`. -/
def seqToReal (x : ℕ → Bool) : ℝ :=
  Real.ofDigits (fun n ↦ boolToFin2 (x n))

lemma seqToReal_def (x : ℕ → Bool) :
    seqToReal x = Real.ofDigits (fun n ↦ boolToFin2 (x n)) := rfl

/-- Canonical proper binary expansion of `Int.fract r` for `r : ℝ`. -/
def realToSeq (r : ℝ) : ℕ → Bool :=
  fun n ↦ fin2ToBool (Real.digits (Int.fract r) 2 n)

lemma realToSeq_def (r : ℝ) :
    realToSeq r = fun n ↦ fin2ToBool (Real.digits (Int.fract r) 2 n) := rfl

/-- Modular binary addition `x + y` of real numbers represented by `x, y : ℕ → Bool`. -/
def binaryAdd (x y : ℕ → Bool) : ℕ → Bool :=
  realToSeq (seqToReal x + seqToReal y)

lemma binaryAdd_def (x y : ℕ → Bool) :
    binaryAdd x y = realToSeq (seqToReal x + seqToReal y) := rfl

/-- Bitwise complement `¬ y` representing `1 - seqToReal y`. -/
def binaryNeg (y : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ !(y n)

lemma binaryNeg_def (y : ℕ → Bool) :
    binaryNeg y = fun n ↦ !(y n) := rfl

lemma seqToReal_nonneg (x : ℕ → Bool) : 0 ≤ seqToReal x :=
  Real.ofDigits_nonneg _

lemma seqToReal_le_one (x : ℕ → Bool) : seqToReal x ≤ 1 :=
  Real.ofDigits_le_one _

/-- `realToSeq r` is always a proper base-2 digit sequence. -/
lemma isProperDigits_realToSeq (r : ℝ) :
    Real.IsProperDigits (fun n ↦ boolToFin2 (realToSeq r n)) := by
  have heq : (fun n ↦ boolToFin2 (realToSeq r n)) = Real.digits (Int.fract r) 2 := by
    funext n; simp [realToSeq]
  rw [heq]
  exact Real.isProperDigits_digits one_lt_two ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩

/-- `seqToReal (realToSeq r) = Int.fract r`. -/
lemma seqToReal_realToSeq (r : ℝ) : seqToReal (realToSeq r) = Int.fract r := by
  have heq : (fun n ↦ boolToFin2 (realToSeq r n)) = Real.digits (Int.fract r) 2 := by
    funext n; simp [realToSeq]
  rw [seqToReal, heq]
  exact Real.ofDigits_digits one_lt_two ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩

/-- `seqToReal (binaryAdd x y) = Int.fract (seqToReal x + seqToReal y)`. -/
lemma seqToReal_binaryAdd (x y : ℕ → Bool) :
    seqToReal (binaryAdd x y) = Int.fract (seqToReal x + seqToReal y) :=
  seqToReal_realToSeq (seqToReal x + seqToReal y)

/-- `realToSeq (seqToReal x) = x` whenever `x` is proper. -/
lemma realToSeq_seqToReal_of_isProper {x : ℕ → Bool}
    (hx : Real.IsProperDigits (fun n ↦ boolToFin2 (x n))) :
    realToSeq (seqToReal x) = x := by
  have hmem : seqToReal x ∈ Set.Ico (0 : ℝ) 1 := hx.ofDigits_mem_Ico one_lt_two
  funext n
  rw [realToSeq, Int.fract_eq_self.2 hmem, seqToReal,
    Real.digits_ofDigits_of_isProperDigits one_lt_two hx, fin2ToBool_boolToFin2]

/-- `seqToReal (binaryNeg y) + seqToReal y = 1`. -/
lemma seqToReal_binaryNeg_add_self (y : ℕ → Bool) :
    seqToReal (binaryNeg y) + seqToReal y = 1 := by
  have h1 : Real.ofDigits (fun _ : ℕ ↦ (1 : Fin 2)) = 1 :=
    (Real.ofDigits_eq_one_iff one_lt_two).2 fun _ ↦ rfl
  rw [seqToReal, seqToReal, Real.ofDigits, Real.ofDigits,
    ← Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm, ← h1, Real.ofDigits]
  refine tsum_congr fun n ↦ ?_
  simp only [Real.ofDigitsTerm, binaryNeg]
  cases y n <;> simp [boolToFin2]

/-- For proper `x`, `binaryAdd (binaryAdd x y) (binaryNeg y) = x`. -/
lemma binaryAdd_binaryNeg_of_isProper {x : ℕ → Bool}
    (hx : Real.IsProperDigits (fun n ↦ boolToFin2 (x n))) (y : ℕ → Bool) :
    binaryAdd (binaryAdd x y) (binaryNeg y) = x := by
  have hfract : Int.fract (seqToReal (binaryAdd x y) + seqToReal (binaryNeg y)) =
      Int.fract (seqToReal x) := by
    rw [seqToReal_binaryAdd]
    have hneg : seqToReal (binaryNeg y) = 1 - seqToReal y := by
      linarith [seqToReal_binaryNeg_add_self y]
    rw [hneg, Int.fract_eq_fract]
    refine ⟨1 - ⌊seqToReal x + seqToReal y⌋, ?_⟩
    have hf : Int.fract (seqToReal x + seqToReal y) =
        seqToReal x + seqToReal y - (⌊seqToReal x + seqToReal y⌋ : ℝ) := rfl
    rw [hf]
    push_cast
    ring
  rw [binaryAdd, realToSeq_def, hfract, ← realToSeq_def]
  exact realToSeq_seqToReal_of_isProper hx

/-- Non-aligned block entropy of finite prefixes is invariant under bitwise complement `binaryNeg`.
-/
lemma blockEntropyWord_binaryNeg (y : ℕ → Bool) (n ℓ : ℕ) :
    blockEntropyWord (List.infPrefix (binaryNeg y) n) ℓ =
      blockEntropyWord (List.infPrefix y n) ℓ := by
  rw [blockEntropyWord_def, blockEntropyWord_def]
  congr 1
  let e : (Fin ℓ → Bool) ≃ (Fin ℓ → Bool) :=
    { toFun := fun a k ↦ !(a k)
      invFun := fun a k ↦ !(a k)
      left_inv := fun a ↦ by funext k; simp
      right_inv := fun a ↦ by funext k; simp }
  conv_lhs =>
    rw [← e.sum_comp fun a ↦
      negMulLog2 (blockFreq (blockToWord a) (List.infPrefix (binaryNeg y) n))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hmap_u : blockToWord (e a) = (blockToWord a).map Bool.not := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [blockToWord_def, e]
  have hmap_w : List.infPrefix (binaryNeg y) n = (List.infPrefix y n).map Bool.not := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [binaryNeg]
  have hnot_inj : Function.Injective Bool.not := by
    intro a b h; cases a <;> cases b <;> simp at h ⊢
  rw [blockFreq_def, blockFreq_def, hmap_u, hmap_w, List.length_map, List.length_map,
    InfiniteWord.wordOccurrenceCount_map_of_injective hnot_inj]

end BinaryRealAddition

end Papers.arxiv_2406_18383
