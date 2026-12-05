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
public import Papers.arxiv_2407_17686.OneLayerProtocol

/-!
# Representation Lower Bounds for $p$-Bit $1$-Layer Transformers

This module establishes the unconditional size lower bounds against $p$-bit $1$-layer transformers
with layer normalization and ReLU feed-forward networks in `arXiv:2407.17686v1` under standard Lean
axioms, together with intended-domain non-vacuity witnesses:

1. **Unconditional size lower bounds (`theorem_lb_1layer_condKGram_nat`,
   `theorem_lb_1layer_condKGram`, `theorem_lb_1layer_nat`, `theorem_lb_1layer`)**: combining Yao's
   deterministic set-disjointness lower bound (`theorem_yao_lb_nonempty`) with the interactive
   protocol simulation (`exists_protocol_of_quantizedOneLayerTransformer`) forces
   $(T + 1) / (k + 1) \le 2 p H + d p + 2$ for every Markov order $k \ge 2$ on ternary sequences of
   length $T > 0$, specializing to $T / 3 \le 2 p H + d p + 2$ at $k = 2$ when $3 \mid T$.
2. **Intended-domain non-vacuity (`exists_quantizedOneLayerTransformer_fitsInPBits`,
   `exists_nonvacuous_theorem_lb_1layer`)**: explicit $4$-bit $1$-layer transformers over
   $\mathrm{Fin}\,3$ at $T = 6$ satisfying `FitsInPBits 6` and exact empirical $k$-gram prediction,
   including a full trigram (`condKGram 2`) construction with unregularized layer normalization
   (`lnEps = 0`, `lnGain = 1`, `lnBias = 0`), two-matrix ReLU feed-forward network, ReLU readout,
   and interior probability `condKGram 2 seq₀ 1 = 1 / 2`.

## Main declarations

- `Papers.arxiv_2407_17686.theorem_lb_1layer_condKGram_nat`,
  `Papers.arxiv_2407_17686.theorem_lb_1layer_condKGram`,
  `Papers.arxiv_2407_17686.theorem_lb_1layer_nat`,
  `Papers.arxiv_2407_17686.theorem_lb_1layer`.
- `Papers.arxiv_2407_17686.exists_quantizedOneLayerTransformer_fitsInPBits`,
  `Papers.arxiv_2407_17686.exists_nonvacuous_theorem_lb_1layer`.

## Source correspondence

From `arXiv:2407.17686v1`:

- `constant-depth.tex:193-199` and `appendix.tex:679-722`:
  `theorem_lb_1layer_condKGram_nat`, `theorem_lb_1layer_condKGram`, `theorem_lb_1layer_nat`,
  `theorem_lb_1layer`.

## Formalization Notes

None in this module (in `appendix.tex:685`, the paper writes the trigram formula conditioning on
the trailing $2$ symbols, corresponding to `condKGram 2` and yielding $T / 3 \le 2 p H + d p + 2$;
`theorem_lb_1layer_condKGram` proves the reduction uniformly for every $k \ge 2$, yielding both
$T / 3$ at $k = 2$ and $T / 4$ at $k = 3$).
-/

public section

namespace Papers.arxiv_2407_17686

/-! ### Part 1: Size Lower Bounds for $p$-Bit $1$-Layer Transformers -/

private lemma motif_count_le_of_quantizedOneLayerTransformer {k m H d p T : ℕ}
    (hk : 2 ≤ k) (hT : m * (k + 1) + k ≤ T)
    (M : QuantizedOneLayerTransformer 3 H d p)
    (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, by omega⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    m ≤ 2 * p * H + d * p + 1 := by
  rcases exists_protocol_of_quantizedOneLayerTransformer hk hT M hFit hApprox with ⟨P, hP⟩
  exact theorem_yao_lb_nonempty hP

/-- Divisibility-free natural-number size lower bound for $p$-bit $1$-layer transformers
representing `condKGram k` (`k ≥ 2`): on ternary sequences of length `T > 0`, approximating
`condKGram k` within additive error `1 / (3 * T)` forces
`(T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2`. -/
theorem theorem_lb_1layer_condKGram_nat {k H d p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (M : QuantizedOneLayerTransformer 3 H d p)
    (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / (k + 1) ≤ 2 * p * H + d * p + 2 := by
  by_cases hsmall : T < k
  · have hdiv_le : (T + 1) / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · push Not at hsmall
    let m := (T - k) / (k + 1)
    have hm_bound : m * (k + 1) + k ≤ T := by
      have hle : m * (k + 1) ≤ T - k := Nat.div_mul_le_self (T - k) (k + 1)
      omega
    have hm_le : m ≤ 2 * p * H + d * p + 1 :=
      motif_count_le_of_quantizedOneLayerTransformer hk hm_bound M hFit hApprox
    have hdiv_eq : (T + 1) / (k + 1) = m + 1 := by
      have hrew : T + 1 = (T - k) + (k + 1) := by omega
      rw [hrew, Nat.add_div_right _ (by omega : 0 < k + 1)]
    omega

/-- Real-valued size lower bound for $p$-bit $1$-layer transformers representing `condKGram k`
(`k ≥ 2`) when `(k + 1) ∣ T`: approximating `condKGram k` on ternary sequences of length `T > 0`
within additive error `1 / (3 * T)` forces `(T : ℝ) / (k + 1 : ℝ) ≤ 2 * p * H + d * p + 2`. -/
theorem theorem_lb_1layer_condKGram {k H d p T : ℕ} (hk : 2 ≤ k) (hT : 0 < T)
    (hdvd : (k + 1) ∣ T)
    (M : QuantizedOneLayerTransformer 3 H d p)
    (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices k seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram k seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / (k + 1 : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) := by
  have hnat := theorem_lb_1layer_condKGram_nat hk hT M hFit hApprox
  rcases hdvd with ⟨q, rfl⟩
  have hdiv : ((k + 1) * q + 1) / (k + 1) = q := by
    rw [Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt (by omega : 1 < k + 1), add_zero]
  rw [hdiv] at hnat
  have hq : (q : ℝ) ≤ (2 * p * H + d * p + 2 : ℝ) := by exact_mod_cast hnat
  have hT_div : (((k + 1) * q : ℕ) : ℝ) / (k + 1 : ℝ) = (q : ℝ) := by
    push_cast
    exact mul_div_cancel_left₀ (q : ℝ) (by positivity)
  linarith

/-- Divisibility-free natural-number size lower bound for $p$-bit $1$-layer transformers
representing conditional trigrams (`condKGram 2`) on ternary sequences of length `T > 0`:
`(T + 1) / 3 ≤ 2 * p * H + d * p + 2`. -/
theorem theorem_lb_1layer_nat {H d p T : ℕ} (hT : 0 < T)
    (M : QuantizedOneLayerTransformer 3 H d p)
    (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T + 1) / 3 ≤ 2 * p * H + d * p + 2 :=
  theorem_lb_1layer_condKGram_nat (by norm_num : 2 ≤ 2) hT M hFit hApprox

/-- Unconditional size lower bound against $p$-bit $1$-layer transformers with layer normalization
and ReLU feed-forward networks: if `3 ∣ T` (`T > 0`) and `M : QuantizedOneLayerTransformer 3 H d p`
satisfies `M.FitsInPBits T` while computing the conditional trigram distribution `condKGram 2` on
ternary sequences within additive error `1 / (3 * T)`, then
`(T : ℝ) / 3 ≤ 2 * p * H + d * p + 2`. -/
theorem theorem_lb_1layer {H d p T : ℕ} (hT : 0 < T) (hdvd : 3 ∣ T)
    (M : QuantizedOneLayerTransformer 3 H d p)
    (hFit : M.FitsInPBits T)
    (hApprox : ∀ seq : Fin T → Fin 3,
      (matchIndices 2 seq ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩).Nonempty →
      ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (T : ℝ))) :
    (T : ℝ) / 3 ≤ (2 * p * H + d * p + 2 : ℝ) := by
  have h := theorem_lb_1layer_condKGram (by norm_num : 2 ≤ 2) hT hdvd M hFit hApprox
  norm_num at h
  exact h

/-! ### Part 2: Intended-Domain Non-Vacuity Witnesses -/

/-- Intended-domain non-vacuity witness on ternary sequences of length `T = 6`: an explicit $4$-bit
$1$-layer transformer `M : QuantizedOneLayerTransformer 3 1 3 4` (`H = 1`, `d = 3`, `p = 4`)
satisfies `M.FitsInPBits 6` and computes the exact empirical unigram distribution `condKGram 0` on
every `seq : Fin 6 → Fin 3`. -/
theorem exists_quantizedOneLayerTransformer_fitsInPBits :
    ∃ M : QuantizedOneLayerTransformer 3 1 3 4,
      M.FitsInPBits 6 ∧
        ∀ (seq : Fin 6 → Fin 3) (x : Fin 3),
          |M.predict seq x - condKGram 0 seq x| = 0 := by
  classical
  let hd : RelPosHead 3 :=
    { wQ := 0
      wK := 0
      wV := Matrix.of fun _ b ↦ if b = 0 then 1 else 0
      posK := 0
      posV := 0 }
  let M : QuantizedOneLayerTransformer 3 1 3 4 :=
    { emb := fun s a ↦ if a = 0 then (s.val : ℝ) else 0
      heads := fun _ ↦ hd
      wO := (AttnOnlyLayer.singleHead hd).wO
      quantScoreExp := fun _ _ ↦ ⟨1, by decide⟩
      quantValueCoord := fun a v ↦
        if a = 1 then (if |v - 1 / 6| < 1 / 12 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        else if a = 2 then (if |v - 2 / 6| < 1 / 12 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
        else ⟨0, by decide⟩
      valueZeroPt := 0
      valueScale := 1 / 6
      lnGain := 0
      lnBias := 0
      lnEps := 1
      ffnW1 := 0
      ffnW2 := 0
      outLinear :=
        { weight := Matrix.of fun x b ↦
            if x = 0 then (if b = 1 ∨ b = 2 then -1 else 0)
            else if x = 1 then (if b = 1 then 1 else 0)
            else (if b = 2 then 1 else 0)
          bias := fun x ↦ if x = 0 then 1 else 0 }
      outAct := NeuralNetwork.multidimAct NeuralNetwork.relu }
  have hpart : ∀ seq : Fin 6 → Fin 3, M.partSum seq 0 = 6 := fun seq ↦ by
    simp [M, QuantizedOneLayerTransformer.partSum_apply]
  have hwO : M.attnLayer.wOBlock 0 = 1 := by
    have hL : M.attnLayer = AttnOnlyLayer.singleHead hd := by
      ext <;> simp [QuantizedOneLayerTransformer.attnLayer_def, M, AttnOnlyLayer.heads_singleHead]
    rw [hL, AttnOnlyLayer.wOBlock_singleHead]
  have hval_in : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6) (a : Fin 3),
      (∑ h : Fin 1,
        ((M.unnormWeight seq h i : ℝ) / (M.partSum seq h : ℝ)) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec
              (M.emb (seq i) + (M.heads h).posV ((6 - 1) - i.val)))) a) =
        ((seq i).val : ℝ) / 6 := by
    intro seq i a
    rw [Fin.sum_univ_one, hpart seq, hwO, Matrix.one_mulVec]
    simp [M, hd, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]
  have htok0 : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6),
      M.tokenValueQuant seq (M.partSum seq) i 0 = 0 := fun seq i ↦ by
    rw [QuantizedOneLayerTransformer.tokenValueQuant_apply, hval_in seq i 0]
    simp [M]
  have htok1 : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6),
      M.tokenValueQuant seq (M.partSum seq) i 1 = (if seq i = 1 then 1 else 0) := fun seq i ↦ by
    rw [QuantizedOneLayerTransformer.tokenValueQuant_apply, hval_in seq i 1]
    dsimp only [M]
    generalize seq i = s
    fin_cases s <;> norm_num
  have htok2 : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6),
      M.tokenValueQuant seq (M.partSum seq) i 2 = (if seq i = 2 then 1 else 0) := fun seq i ↦ by
    rw [QuantizedOneLayerTransformer.tokenValueQuant_apply, hval_in seq i 2]
    dsimp only [M]
    generalize seq i = s
    fin_cases s <;> norm_num
  refine ⟨M, ?_, ?_⟩
  · rw [QuantizedOneLayerTransformer.fitsInPBits_iff]
    intro seq
    refine ⟨fun h ↦ ?_, fun a ↦ ?_⟩
    · rw [Fin.eq_zero h, hpart seq]
      decide
    · rcases (by fin_cases a <;> decide : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
      · simp_rw [QuantizedOneLayerTransformer.attnAccum_apply, htok0 seq]
        decide
      · simp_rw [QuantizedOneLayerTransformer.attnAccum_apply, htok1 seq]
        have hle : (∑ i : Fin 6, if seq i = 1 then 1 else 0) ≤ 6 := by
          simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            show (if seq i = 1 then 1 else 0) ≤ 1 by split_ifs <;> omega)
        omega
      · simp_rw [QuantizedOneLayerTransformer.attnAccum_apply, htok2 seq]
        have hle : (∑ i : Fin 6, if seq i = 2 then 1 else 0) ≤ 6 := by
          simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            show (if seq i = 2 then 1 else 0) ≤ 1 by split_ifs <;> omega)
        omega
  · intro seq x
    have hmatch_all : matchIndices 0 seq ⟨5, by decide⟩ = Finset.univ := by
      ext i
      simp only [mem_matchIndices_iff, historyMatches_iff, Finset.mem_univ, iff_true]
      exact ⟨by omega, by omega, by omega, fun j ↦ Fin.elim0 j⟩
    have hkgram : ∀ s : Fin 3,
        condKGram 0 seq s = (∑ i : Fin 6, if seq i = s then (1 : ℝ) else 0) / 6 := by
      intro s
      rw [condKGram_eq_sum_oneHotVec 0 (by decide : 0 < 6) seq s]
      simp only [show (⟨6 - 1, _⟩ : Fin 6) = ⟨5, by decide⟩ from rfl, hmatch_all, Finset.card_univ,
        Fintype.card_fin, Nat.cast_ofNat, oneHotVec_apply, eq_comm]
    have hsum1 : condKGram 0 seq 0 + condKGram 0 seq 1 + condKGram 0 seq 2 = 1 := by
      have h := sum_condKGram_eq_one (k := 0) (by decide : 0 < 6) (seq := seq)
        (by
          rw [show (⟨6 - 1, _⟩ : Fin 6) = ⟨5, by decide⟩ from rfl, hmatch_all]
          exact Finset.univ_nonempty)
      rw [Fin.sum_univ_three] at h
      exact h
    have haccum1 : (M.attnAccum seq 1 : ℝ) / 6 = condKGram 0 seq 1 := by
      rw [hkgram 1, QuantizedOneLayerTransformer.attnAccum_apply]
      simp_rw [htok1 seq]
      push_cast
      rfl
    have haccum2 : (M.attnAccum seq 2 : ℝ) / 6 = condKGram 0 seq 2 := by
      rw [hkgram 2, QuantizedOneLayerTransformer.attnAccum_apply]
      simp_rw [htok2 seq]
      push_cast
      rfl
    have hln : ∀ y : Fin 3 → ℝ, NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y = 0 :=
      fun y ↦ by ext a; simp [M, NeuralNetwork.layerNorm_apply]
    have hxOut : M.finalHidden (by decide : 0 < 6) seq =
        fun a ↦
          if a = 0 then ((seq ⟨5, by decide⟩).val : ℝ)
          else if a = 1 then condKGram 0 seq 1
          else condKGram 0 seq 2 := by
      ext a
      rw [QuantizedOneLayerTransformer.finalHidden_def]
      dsimp only
      rw [hln, zero_add, Pi.add_apply, QuantizedOneLayerTransformer.attnVec_apply]
      rcases (by fin_cases a <;> decide : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
      · simp_rw [QuantizedOneLayerTransformer.attnAccum_apply, htok0 seq]
        simp [M]
      · rw [← haccum1]
        simp [M, div_eq_inv_mul]
      · rw [← haccum2]
        simp [M, div_eq_inv_mul]
    have hlogit : M.outLinear.eval (M.finalHidden (by decide : 0 < 6) seq) x =
        condKGram 0 seq x := by
      rw [hxOut, NeuralNetwork.AffineLayer.eval_apply]
      dsimp only [M, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three]
      rcases (by fin_cases x <;> decide : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
        · simp only [Matrix.of_apply, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
            show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 1 by decide, or_true, true_or, or_self, ↓reduceIte]
          linarith
    rw [QuantizedOneLayerTransformer.predict_of_pos (by decide : 0 < 6),
      show M.outAct = NeuralNetwork.multidimAct NeuralNetwork.relu from rfl,
      NeuralNetwork.multidimAct_apply, hlogit,
      NeuralNetwork.relu_eq_self_of_nonneg (condKGram_nonneg 0 seq x), sub_self, abs_zero]

/-- Joint satisfiability of all hypotheses of `theorem_lb_1layer` at `T = 6` (`3 ∣ 6`, `0 < 6`,
one full set-disjointness motif) with exact unregularized layer normalization (`lnEps = 0`,
`lnGain = 1`, `lnBias = 0`), two-matrix ReLU feed-forward network, and ReLU output readout: there
exist `d : ℕ`, `M : QuantizedOneLayerTransformer 3 6 d 4`, and a sequence `seq₀ : Fin 6 → Fin 3`
achieving interior trigram probability `condKGram 2 seq₀ 1 = 1 / 2` such that `M.FitsInPBits 6`
holds and `M.predict` matches `condKGram 2` with zero error on every sequence of length `6`. -/
theorem exists_nonvacuous_theorem_lb_1layer :
    ∃ (d : ℕ) (M : QuantizedOneLayerTransformer 3 6 d 4),
      M.lnEps = 0 ∧ M.lnGain = 1 ∧ M.lnBias = 0 ∧
        M.outAct = NeuralNetwork.multidimAct NeuralNetwork.relu ∧
        M.FitsInPBits 6 ∧
        (∃ seq₀ : Fin 6 → Fin 3,
          (matchIndices 2 seq₀ ⟨5, by decide⟩).Nonempty ∧
            condKGram 2 seq₀ 1 = 1 / 2) ∧
        ∀ seq : Fin 6 → Fin 3,
          (matchIndices 2 seq ⟨5, by decide⟩).Nonempty →
          ∀ x : Fin 3, |M.predict seq x - condKGram 2 seq x| ≤ 1 / (3 * (6 : ℝ)) := by
  classical
  let Npat : ℕ := Fintype.card (Fin 6 → Fin 3)
  let ePat : (Fin 6 → Fin 3) ≃ Fin Npat := Fintype.equivFin (Fin 6 → Fin 3)
  let d : ℕ := 31 + Npat
  have hd_pos : 0 < d := by omega
  let slotIdx (t : Fin 6) (s : Fin 3) : Fin d := ⟨5 + 3 * t.val + s.val, by omega⟩
  let patIdx (pat : Fin 6 → Fin 3) : Fin d := ⟨23 + (ePat pat).val, by omega⟩
  let outPosIdx (x : Fin 3) : Fin d := ⟨23 + Npat + x.val, by omega⟩
  let outNegIdx (x : Fin 3) : Fin d := ⟨26 + Npat + x.val, by omega⟩
  let padPosIdx : Fin d := ⟨29 + Npat, by omega⟩
  let padNegIdx : Fin d := ⟨30 + Npat, by omega⟩
  let padNorm (pat : Fin 6 → Fin 3) : ℝ :=
    Real.sqrt ((d : ℝ) / 2 - ∑ x : Fin 3, condKGram 2 pat x ^ 2)
  let hd (h : Fin 6) : RelPosHead d :=
    { wQ := Matrix.of fun a b ↦ if a.val = 0 ∧ b.val = 1 then 1 else 0
      wK := Matrix.of fun a b ↦ if a.val = 0 ∧ b.val = 0 then 1 else 0
      wV := Matrix.of fun a b ↦
        if ∃ s : Fin 3, a = slotIdx h s ∧ b.val = 2 + s.val then 1 else 0
      posK := fun r a ↦ if a.val = 0 ∧ r = 5 - h.val then 1 else 0
      posV := 0 }
  let L0 : AttnOnlyLayer d 6 := AttnOnlyLayer.ofBlocks hd (fun _ ↦ 1)
  let M : QuantizedOneLayerTransformer 3 6 d 4 :=
    { emb := fun s a ↦
        if a.val = 1 then 1
        else if a.val = 2 + s.val then 1
        else 0
      heads := hd
      wO := L0.wO
      quantScoreExp := fun _ sc ↦ if (1 / 2 : ℝ) < sc then ⟨1, by decide⟩ else ⟨0, by decide⟩
      quantValueCoord := fun _ v ↦ if (1 / 2 : ℝ) < v then ⟨1, by decide⟩ else ⟨0, by decide⟩
      valueZeroPt := 0
      valueScale := 1
      lnGain := 1
      lnBias := 0
      lnEps := 0
      ffnW1 := Matrix.of fun a b ↦
        if ha : 23 ≤ a.val ∧ a.val < 23 + Npat then
          let pat := ePat.symm ⟨a.val - 23, by omega⟩
          if b.val = 1 then (-5 : ℝ)
          else if ∃ t : Fin 6, b = slotIdx t (pat t) then 1
          else 0
        else 0
      ffnW2 := Matrix.of fun a b ↦
        if hb : 23 ≤ b.val ∧ b.val < 23 + Npat then
          let pat := ePat.symm ⟨b.val - 23, by omega⟩
          if a = outPosIdx 0 then condKGram 2 pat 0
          else if a = outPosIdx 1 then condKGram 2 pat 1
          else if a = outPosIdx 2 then condKGram 2 pat 2
          else if a = outNegIdx 0 then -condKGram 2 pat 0
          else if a = outNegIdx 1 then -condKGram 2 pat 1
          else if a = outNegIdx 2 then -condKGram 2 pat 2
          else if a = padPosIdx then padNorm pat
          else if a = padNegIdx then -padNorm pat
          else 0
        else 0
      outLinear :=
        { weight := Matrix.of fun x b ↦ if b = outPosIdx x then 1 else 0
          bias := 0 }
      outAct := NeuralNetwork.multidimAct NeuralNetwork.relu }
  have hwO : ∀ h : Fin 6, M.attnLayer.wOBlock h = 1 := fun h ↦ by
    have hL : M.attnLayer = L0 := by
      ext <;> simp [QuantizedOneLayerTransformer.attnLayer_def, M, L0]
    rw [hL, AttnOnlyLayer.wOBlock_ofBlocks]
  have hscore : ∀ (seq : Fin 6 → Fin 3) (h i : Fin 6),
      (hd h).score (fun t ↦ M.emb (seq t)) ⟨5, by decide⟩ i = if i = h then 1 else 0 := by
    intro seq h i
    rw [RelPosHead.score_apply]
    have hq : (hd h).wQ.mulVec (M.emb (seq ⟨5, by decide⟩)) =
        fun a ↦ if a.val = 0 then 1 else 0 := by
      ext a
      simp only [hd, M, Matrix.mulVec, dotProduct, Matrix.of_apply]
      by_cases ha : a.val = 0
      · simp only [ha, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp
        · intro b _ hb
          have hb1 : b.val ≠ 1 := fun h1 ↦ hb (Fin.ext h1)
          simp [hb1]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    have hk : (hd h).wK.mulVec (M.emb (seq i) + (hd h).posK (5 - i.val)) =
        fun a ↦ if a.val = 0 ∧ i = h then 1 else 0 := by
      ext a
      simp only [hd, M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
      by_cases ha : a.val = 0
      · simp only [ha, true_and]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have hi_iff : (5 - i.val = 5 - h.val) ↔ i = h :=
            ⟨fun heq ↦ Fin.ext (by omega), fun heq ↦ by rw [heq]⟩
          have h02 : (0 : ℕ) ≠ 2 + (seq i).val := by omega
          simp [hi_iff, h02]
        · intro b _ hb
          have hb0 : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
          simp [hb0]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [hk, hq, dotProduct]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · by_cases hih : i = h <;> simp [hih]
    · intro a _ ha
      have ha0 : a.val ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
      simp [ha0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hunnorm : ∀ (seq : Fin 6 → Fin 3) (h i : Fin 6),
      M.unnormWeight seq h i = if i = h then 1 else 0 := by
    intro seq h i
    rw [QuantizedOneLayerTransformer.unnormWeight_apply]
    change (M.quantScoreExp h ((hd h).score (fun t ↦ M.emb (seq t)) ⟨5, by decide⟩ i)).val = _
    rw [hscore seq h i]
    by_cases hih : i = h
    · subst hih; simp only [↓reduceIte]; norm_num [M]
    · simp only [hih, ↓reduceIte]; norm_num [M]
  have hpart : ∀ (seq : Fin 6 → Fin 3) (h : Fin 6), M.partSum seq h = 1 := by
    intro seq h
    rw [QuantizedOneLayerTransformer.partSum_apply]
    simp_rw [hunnorm seq h]
    simp
  have hwV : ∀ (seq : Fin 6 → Fin 3) (h i : Fin 6) (a : Fin d),
      ((hd h).wV.mulVec (M.emb (seq i) + (hd h).posV (5 - i.val))) a =
        if a = slotIdx h (seq i) then 1 else 0 := by
    intro seq h i a
    simp only [hd, M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero]
    by_cases ha : a = slotIdx h (seq i)
    · subst ha
      rw [Finset.sum_eq_single ⟨2 + (seq i).val, by omega⟩]
      · have hex : ∃ s : Fin 3, slotIdx h (seq i) = slotIdx h s ∧ 2 + (seq i).val = 2 + s.val :=
          ⟨seq i, rfl, rfl⟩
        have h21 : 2 + (seq i).val ≠ 1 := by omega
        simp only [hex, h21, ↓reduceIte, mul_one]
      · intro b _ hb
        by_cases hb1 : b.val = 1
        · have hno : ¬ ∃ s : Fin 3, slotIdx h (seq i) = slotIdx h s ∧ (1 : ℕ) = 2 + s.val := by
            rintro ⟨_, _, hs⟩; omega
          simp [hb1, hno]
        · have hb2 : b.val ≠ 2 + (seq i).val := fun h2 ↦ hb (Fin.ext h2)
          simp [hb1, hb2]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · have hzero : ∀ b : Fin d,
          (if ∃ s : Fin 3, a = slotIdx h s ∧ b.val = 2 + s.val then (1 : ℝ) else 0) *
            (if b.val = 1 then 1 else if b.val = 2 + (seq i).val then 1 else 0) = 0 := by
        intro b
        by_cases hex : ∃ s : Fin 3, a = slotIdx h s ∧ b.val = 2 + s.val
        · rcases hex with ⟨s, rfl, hb⟩
          have hs_ne : s ≠ seq i := fun hseq ↦ ha (by rw [hseq])
          have hb1 : b.val ≠ 1 := by omega
          have hb2 : b.val ≠ 2 + (seq i).val := fun h2 ↦ hs_ne (Fin.ext (by omega))
          simp [hb1, hb2]
        · simp [hex]
      simp [hzero, ha]
  have hslot_inj : ∀ {t₁ t₂ : Fin 6} {s₁ s₂ : Fin 3},
      slotIdx t₁ s₁ = slotIdx t₂ s₂ ↔ t₁ = t₂ ∧ s₁ = s₂ := by
    intro t₁ t₂ s₁ s₂
    refine ⟨fun h ↦ ?_, fun ⟨ht, hs⟩ ↦ by rw [ht, hs]⟩
    have hv : 5 + 3 * t₁.val + s₁.val = 5 + 3 * t₂.val + s₂.val := congrArg Fin.val h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have htok : ∀ (seq : Fin 6 → Fin 3) (i : Fin 6) (a : Fin d),
      M.tokenValueQuant seq (M.partSum seq) i a = if a = slotIdx i (seq i) then 1 else 0 := by
    intro seq i a
    rw [QuantizedOneLayerTransformer.tokenValueQuant_apply]
    have hsum : (∑ h : Fin 6,
        ((M.unnormWeight seq h i : ℝ) / (M.partSum seq h : ℝ)) *
          ((M.attnLayer.wOBlock h).mulVec
            ((M.heads h).wV.mulVec (M.emb (seq i) + (M.heads h).posV (5 - i.val)))) a) =
        if a = slotIdx i (seq i) then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [hunnorm seq i i, hpart seq i, hwO i, Matrix.one_mulVec]
        simpa using hwV seq i i a
      · intro h _ hhi; rw [hunnorm seq h i]; simp [hhi.symm]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hsum]
    by_cases ha : a = slotIdx i (seq i)
    · simp only [ha, ↓reduceIte]; norm_num [M]
    · simp only [ha, ↓reduceIte]; norm_num [M]
  have haccum : ∀ (seq : Fin 6 → Fin 3) (a : Fin d),
      M.attnAccum seq a = if ∃ i : Fin 6, a = slotIdx i (seq i) then 1 else 0 := by
    intro seq a
    rw [QuantizedOneLayerTransformer.attnAccum_apply]
    simp_rw [htok seq]
    by_cases hex : ∃ i : Fin 6, a = slotIdx i (seq i)
    · rcases hex with ⟨i₀, rfl⟩
      have hex' : ∃ i : Fin 6, slotIdx i₀ (seq i₀) = slotIdx i (seq i) := ⟨i₀, rfl⟩
      simp only [hex', ↓reduceIte]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hii
        have hne : slotIdx i₀ (seq i₀) ≠ slotIdx i (seq i) :=
          fun h ↦ hii (hslot_inj.mp h).1.symm
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · simp only [hex, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi_ne : a ≠ slotIdx i (seq i) := fun ha ↦ hex ⟨i, ha⟩
      simp only [hi_ne, ↓reduceIte]
  let xTilde (seq : Fin 6 → Fin 3) : Fin d → ℝ := M.emb (seq ⟨5, by decide⟩) + M.attnVec seq
  have hxTilde1 : ∀ seq : Fin 6 → Fin 3, xTilde seq ⟨1, by omega⟩ = 1 := by
    intro seq
    have hno : ¬ ∃ i : Fin 6, (⟨1, by omega⟩ : Fin d) = slotIdx i (seq i) := by
      rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; dsimp [slotIdx] at hv; omega
    dsimp only [xTilde, Pi.add_apply]
    rw [QuantizedOneLayerTransformer.attnVec_apply, haccum seq]
    simp only [hno, ↓reduceIte, Nat.cast_zero]
    simp [M]
  have hxTildeSlot : ∀ (seq : Fin 6 → Fin 3) (t : Fin 6) (s : Fin 3),
      xTilde seq (slotIdx t s) = if seq t = s then 1 else 0 := by
    intro seq t s
    have hv1 : (slotIdx t s).val ≠ 1 := by dsimp [slotIdx]; omega
    have hv2 : (slotIdx t s).val ≠ 2 + (seq ⟨5, by decide⟩).val := by dsimp [slotIdx]; omega
    have hex_iff : (∃ i : Fin 6, slotIdx t s = slotIdx i (seq i)) ↔ seq t = s := by
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hts ↦ ⟨t, by rw [hts]⟩⟩
      rcases hslot_inj.mp hi with ⟨rfl, hs⟩; exact hs.symm
    dsimp only [xTilde, Pi.add_apply, M]
    rw [QuantizedOneLayerTransformer.attnVec_apply, haccum seq]
    simp only [hv1, hv2, hex_iff, ↓reduceIte, zero_add]
    split_ifs <;> norm_num
  have hact1 : ∀ (seq : Fin 6 → Fin 3) (a : Fin d),
      NeuralNetwork.multidimAct NeuralNetwork.relu (M.ffnW1.mulVec (xTilde seq)) a =
        if a = patIdx seq then 1 else 0 := by
    intro seq a
    rw [NeuralNetwork.multidimAct_apply]
    by_cases ha : 23 ≤ a.val ∧ a.val < 23 + Npat
    · let pat : Fin 6 → Fin 3 := ePat.symm ⟨a.val - 23, by omega⟩
      have hpatIdx : a = patIdx seq ↔ pat = seq := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hv : a.val - 23 = (ePat seq).val := by
            have := congrArg Fin.val h; dsimp [patIdx] at this; omega
          have hfin : (⟨a.val - 23, by omega⟩ : Fin Npat) = ePat seq := Fin.ext hv
          simpa [pat] using congrArg ePat.symm hfin
        · subst h
          have he : (ePat pat).val = a.val - 23 := by simp [pat]
          ext; dsimp [patIdx]; omega
      have hmul : (M.ffnW1.mulVec (xTilde seq)) a =
          (-5 : ℝ) + ∑ t : Fin 6, if seq t = pat t then 1 else 0 := by
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, ha, and_self, ↓reduceDIte]
        let Sset : Finset (Fin d) :=
          insert ⟨1, by omega⟩ (Finset.univ.image fun t : Fin 6 ↦ slotIdx t (pat t))
        rw [← Finset.sum_subset (Finset.subset_univ Sset)]
        · have hnotMem : (⟨1, by omega⟩ : Fin d) ∉
              Finset.univ.image (fun t : Fin 6 ↦ slotIdx t (pat t)) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩
            have hv := congrArg Fin.val ht; dsimp [slotIdx] at hv; omega
          rw [Finset.sum_insert hnotMem, hxTilde1 seq]
          have hinj : Function.Injective (fun t : Fin 6 ↦ slotIdx t (pat t)) :=
            fun t₁ t₂ h ↦ (hslot_inj.mp h).1
          rw [Finset.sum_image fun t₁ _ t₂ _ h ↦ hinj h]
          simp only [mul_one]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hv1 : (slotIdx t (pat t)).val ≠ 1 := by dsimp [slotIdx]; omega
          have hex : ∃ u : Fin 6, slotIdx t (pat t) =
              slotIdx u (ePat.symm ⟨a.val - 23, by omega⟩ u) := ⟨t, rfl⟩
          simp only [hv1, hex, ↓reduceIte, one_mul]
          exact hxTildeSlot seq t (pat t)
        · intro b _ hb
          have hb1 : b.val ≠ 1 := fun h1 ↦ hb (Finset.mem_insert.mpr (Or.inl (Fin.ext h1)))
          have hb2 : ¬ ∃ t : Fin 6, b = slotIdx t (ePat.symm ⟨a.val - 23, by omega⟩ t) := by
            rintro ⟨t, rfl⟩
            exact hb (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
          simp only [hb1, hb2, ↓reduceIte, zero_mul]
      rw [hmul]
      simp only [hpatIdx]
      by_cases hp : pat = seq
      · subst hp; simp [NeuralNetwork.relu_def]; norm_num
      · simp only [hp, ↓reduceIte]
        have hne : ∃ t₀ : Fin 6, seq t₀ ≠ pat t₀ := by
          by_contra hall; push Not at hall; exact hp (funext fun t ↦ (hall t).symm)
        rcases hne with ⟨t₀, ht₀⟩
        have hsum_le : (∑ t : Fin 6, if seq t = pat t then (1 : ℝ) else 0) ≤ 5 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
          simp only [ht₀, ↓reduceIte, zero_add]
          calc (∑ t ∈ Finset.univ.erase t₀, if seq t = pat t then (1 : ℝ) else 0)
              ≤ ∑ _t ∈ Finset.univ.erase t₀, (1 : ℝ) :=
                Finset.sum_le_sum fun t _ ↦ by split_ifs <;> norm_num
            _ = 5 := by simp
        exact NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)
    · have hne : a ≠ patIdx seq := fun h ↦ ha (by subst h; dsimp [patIdx]; omega)
      have hmul0 : (M.ffnW1.mulVec (xTilde seq)) a = 0 := by
        simp [M, Matrix.mulVec, dotProduct, ha]
      rw [hmul0, NeuralNetwork.relu_zero]
      simp only [hne, ↓reduceIte]
  have hy_eq : ∀ (seq : Fin 6 → Fin 3) (a : Fin d),
      (M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
        (M.ffnW1.mulVec (xTilde seq)))) a =
        if a = outPosIdx 0 then condKGram 2 seq 0
        else if a = outPosIdx 1 then condKGram 2 seq 1
        else if a = outPosIdx 2 then condKGram 2 seq 2
        else if a = outNegIdx 0 then -condKGram 2 seq 0
        else if a = outNegIdx 1 then -condKGram 2 seq 1
        else if a = outNegIdx 2 then -condKGram 2 seq 2
        else if a = padPosIdx then padNorm seq
        else if a = padNegIdx then -padNorm seq
        else 0 := by
    intro seq a
    simp_rw [Matrix.mulVec, dotProduct, hact1 seq]
    rw [Finset.sum_eq_single (patIdx seq)]
    · have hb : 23 ≤ (patIdx seq).val ∧ (patIdx seq).val < 23 + Npat := by dsimp [patIdx]; omega
      have hsymm : ePat.symm ⟨(patIdx seq).val - 23, by omega⟩ = seq := by
        have hfin : (⟨(patIdx seq).val - 23, by omega⟩ : Fin Npat) = ePat seq := by
          ext; dsimp [patIdx]; omega
        rw [hfin, ePat.symm_apply_apply]
      simp [M, Matrix.of_apply, hb, hsymm]
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  let seq₀ : Fin 6 → Fin 3 := ![1, 1, 2, 1, 1, 1]
  have hseq₀ : (matchIndices 2 seq₀ ⟨5, by decide⟩).Nonempty ∧ condKGram 2 seq₀ 1 = 1 / 2 := by
    have hM_eq : matchIndices 2 seq₀ ⟨5, by decide⟩ = ({2, 5} : Finset (Fin 6)) := by
      ext i; fin_cases i <;>
        simp [seq₀, mem_matchIndices_iff, historyMatches_iff, Fin.forall_fin_two]
    refine ⟨⟨2, by rw [hM_eq]; simp⟩, ?_⟩
    rw [condKGram_of_pos 2 (by decide) seq₀ 1]
    change (((matchIndices 2 seq₀ ⟨5, by decide⟩).filter (fun i ↦ seq₀ i = 1)).card : ℝ) /
      ((matchIndices 2 seq₀ ⟨5, by decide⟩).card : ℝ) = 1 / 2
    rw [hM_eq]
    have hf : (({2, 5} : Finset (Fin 6)).filter (fun i ↦ seq₀ i = 1)) = ({5} : Finset (Fin 6)) := by
      ext i; fin_cases i <;> simp [seq₀]
    rw [hf]
    norm_num
  refine ⟨d, M, rfl, rfl, rfl, rfl, ?_, ⟨seq₀, hseq₀⟩, ?_⟩
  · rw [QuantizedOneLayerTransformer.fitsInPBits_iff]
    intro seq
    refine ⟨fun h ↦ by rw [hpart seq h]; decide, fun a ↦ ?_⟩
    rw [haccum seq a]; split_ifs <;> decide
  · intro seq _ x
    let y := M.ffnW2.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
      (M.ffnW1.mulVec (xTilde seq)))
    let idxFn : Fin 8 → Fin d :=
      ![outPosIdx 0, outPosIdx 1, outPosIdx 2,
        outNegIdx 0, outNegIdx 1, outNegIdx 2, padPosIdx, padNegIdx]
    have hidx_inj : Function.Injective idxFn := by
      intro k₁ k₂ h
      have hv := congrArg Fin.val h
      fin_cases k₁ <;> fin_cases k₂ <;>
        simp [idxFn, outPosIdx, outNegIdx, padPosIdx, padNegIdx] at hv ⊢ <;> omega
    have hi6 : idxFn 6 = padPosIdx := by simp [idxFn]
    have hi7 : idxFn 7 = padNegIdx := by simp [idxFn]
    have hy_off : ∀ a : Fin d, a ∉ Finset.univ.image idxFn → y a = 0 := by
      intro a ha
      have hne : ∀ k : Fin 8, a ≠ idxFn k := fun k hk ↦
        ha (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
      have hy_a : y a = _ := hy_eq seq a
      have h0 : a ≠ outPosIdx 0 := by simpa [idxFn] using hne 0
      have h1 : a ≠ outPosIdx 1 := by simpa [idxFn] using hne 1
      have h2 : a ≠ outPosIdx 2 := by simpa [idxFn] using hne 2
      have h3 : a ≠ outNegIdx 0 := by simpa [idxFn] using hne 3
      have h4 : a ≠ outNegIdx 1 := by simpa [idxFn] using hne 4
      have h5 : a ≠ outNegIdx 2 := by simpa [idxFn] using hne 5
      have h6 : a ≠ padPosIdx := by simpa [idxFn] using hne 6
      have h7 : a ≠ padNegIdx := by simpa [idxFn] using hne 7
      simp only [hy_a, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    have hy_idx : ∀ k : Fin 8,
        y (idxFn k) =
          if k = 0 then condKGram 2 seq 0
          else if k = 1 then condKGram 2 seq 1
          else if k = 2 then condKGram 2 seq 2
          else if k = 3 then -condKGram 2 seq 0
          else if k = 4 then -condKGram 2 seq 1
          else if k = 5 then -condKGram 2 seq 2
          else if k = 6 then padNorm seq
          else if k = 7 then -padNorm seq
          else 0 := fun k ↦ by
      have h : y (idxFn k) = _ := hy_eq seq (idxFn k)
      have hi0 : outPosIdx 0 = idxFn 0 := by simp [idxFn]
      have hi1 : outPosIdx 1 = idxFn 1 := by simp [idxFn]
      have hi2 : outPosIdx 2 = idxFn 2 := by simp [idxFn]
      have hi3 : outNegIdx 0 = idxFn 3 := by simp [idxFn]
      have hi4 : outNegIdx 1 = idxFn 4 := by simp [idxFn]
      have hi5 : outNegIdx 2 = idxFn 5 := by simp [idxFn]
      rw [hi0, hi1, hi2, hi3, hi4, hi5, ← hi6, ← hi7] at h
      simpa only [hidx_inj.eq_iff] using h
    have hmean : NeuralNetwork.coordMean y = 0 := by
      rw [NeuralNetwork.coordMean_def,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idxFn))
          (fun a _ ha ↦ hy_off a ha),
        Finset.sum_image (fun k₁ _ k₂ _ h ↦ hidx_inj h), Fin.sum_univ_eight]
      simp only [hy_idx, Fin.isValue, show (1 : Fin 8) ≠ 0 by decide,
        show (2 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 1 by decide,
        show (3 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 1 by decide,
        show (3 : Fin 8) ≠ 2 by decide, show (4 : Fin 8) ≠ 0 by decide,
        show (4 : Fin 8) ≠ 1 by decide, show (4 : Fin 8) ≠ 2 by decide,
        show (4 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 0 by decide,
        show (5 : Fin 8) ≠ 1 by decide, show (5 : Fin 8) ≠ 2 by decide,
        show (5 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 4 by decide,
        show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 1 by decide,
        show (6 : Fin 8) ≠ 2 by decide, show (6 : Fin 8) ≠ 3 by decide,
        show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
        show (7 : Fin 8) ≠ 0 by decide, show (7 : Fin 8) ≠ 1 by decide,
        show (7 : Fin 8) ≠ 2 by decide, show (7 : Fin 8) ≠ 3 by decide,
        show (7 : Fin 8) ≠ 4 by decide, show (7 : Fin 8) ≠ 5 by decide,
        show (7 : Fin 8) ≠ 6 by decide, ↓reduceIte]
      ring
    have hpad_nonneg : 0 ≤ (d : ℝ) / 2 - ∑ z : Fin 3, condKGram 2 seq z ^ 2 := by
      have hle3 : ∑ z : Fin 3, condKGram 2 seq z ^ 2 ≤ 3 := by
        calc ∑ z : Fin 3, condKGram 2 seq z ^ 2
            ≤ ∑ _z : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun z _ ↦ by
              have h0 := condKGram_nonneg 2 seq z
              have h1 := condKGram_le_one 2 seq z
              simpa [sq] using mul_le_mul h1 h1 h0 zero_le_one
          _ = 3 := by norm_num
      have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 6 ≤ d by omega)
      linarith
    have hvar : NeuralNetwork.coordVar y = 1 := by
      rw [NeuralNetwork.coordVar_def, hmean]
      simp_rw [sub_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idxFn))
        (fun a _ ha ↦ by rw [hy_off a ha]; norm_num),
        Finset.sum_image (fun k₁ _ k₂ _ h ↦ hidx_inj h), Fin.sum_univ_eight]
      simp only [hy_idx, Fin.isValue, show (1 : Fin 8) ≠ 0 by decide,
        show (2 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 1 by decide,
        show (3 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 1 by decide,
        show (3 : Fin 8) ≠ 2 by decide, show (4 : Fin 8) ≠ 0 by decide,
        show (4 : Fin 8) ≠ 1 by decide, show (4 : Fin 8) ≠ 2 by decide,
        show (4 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 0 by decide,
        show (5 : Fin 8) ≠ 1 by decide, show (5 : Fin 8) ≠ 2 by decide,
        show (5 : Fin 8) ≠ 3 by decide, show (5 : Fin 8) ≠ 4 by decide,
        show (6 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 1 by decide,
        show (6 : Fin 8) ≠ 2 by decide, show (6 : Fin 8) ≠ 3 by decide,
        show (6 : Fin 8) ≠ 4 by decide, show (6 : Fin 8) ≠ 5 by decide,
        show (7 : Fin 8) ≠ 0 by decide, show (7 : Fin 8) ≠ 1 by decide,
        show (7 : Fin 8) ≠ 2 by decide, show (7 : Fin 8) ≠ 3 by decide,
        show (7 : Fin 8) ≠ 4 by decide, show (7 : Fin 8) ≠ 5 by decide,
        show (7 : Fin 8) ≠ 6 by decide, ↓reduceIte]
      have hsq : padNorm seq ^ 2 = (d : ℝ) / 2 - ∑ z : Fin 3, condKGram 2 seq z ^ 2 :=
        Real.sq_sqrt hpad_nonneg
      rw [Fin.sum_univ_three] at hsq
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hsum_d : condKGram 2 seq 0 ^ 2 + condKGram 2 seq 1 ^ 2 + condKGram 2 seq 2 ^ 2 +
          (-condKGram 2 seq 0) ^ 2 + (-condKGram 2 seq 1) ^ 2 + (-condKGram 2 seq 2) ^ 2 +
          padNorm seq ^ 2 + (-padNorm seq) ^ 2 = (d : ℝ) := by linarith
      rw [hsum_d, div_self hd_ne]
    have hln_pos : NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y (outPosIdx x) =
        condKGram 2 seq x := by
      rw [NeuralNetwork.layerNorm_apply, hmean, hvar]
      have hy_out : y (outPosIdx x) = condKGram 2 seq x := by
        fin_cases x
        · simpa [idxFn] using hy_idx 0
        · simpa [idxFn] using hy_idx 1
        · simpa [idxFn] using hy_idx 2
      simp [M, hy_out]
    have hxTilde_out : xTilde seq (outPosIdx x) = 0 := by
      have hv1 : (outPosIdx x).val ≠ 1 := by dsimp [outPosIdx]; omega
      have hv2 : (outPosIdx x).val ≠ 2 + (seq ⟨5, by decide⟩).val := by dsimp [outPosIdx]; omega
      have hno : ¬ ∃ i : Fin 6, outPosIdx x = slotIdx i (seq i) := by
        rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; dsimp [outPosIdx, slotIdx] at hv; omega
      dsimp only [xTilde, Pi.add_apply, M]
      rw [QuantizedOneLayerTransformer.attnVec_apply, haccum seq]
      simp only [hv1, hv2, hno, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]
    have hfinal : M.finalHidden (by decide : 0 < 6) seq (outPosIdx x) = condKGram 2 seq x := by
      rw [QuantizedOneLayerTransformer.finalHidden_def]
      change NeuralNetwork.layerNorm M.lnEps M.lnGain M.lnBias y (outPosIdx x) +
        xTilde seq (outPosIdx x) = _
      rw [hln_pos, hxTilde_out, add_zero]
    have hlogit : M.outLinear.eval (M.finalHidden (by decide : 0 < 6) seq) x =
        condKGram 2 seq x := by
      change (Matrix.of fun x' b ↦ if b = outPosIdx x' then (1 : ℝ) else 0).mulVec
          (M.finalHidden (by decide : 0 < 6) seq) x + (0 : Fin 3 → ℝ) x = _
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero]
      rw [Finset.sum_eq_single (outPosIdx x)]
      · simp [hfinal]
      · intro b _ hb; simp [hb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    rw [QuantizedOneLayerTransformer.predict_of_pos (by decide : 0 < 6),
      show M.outAct = NeuralNetwork.multidimAct NeuralNetwork.relu from rfl,
      NeuralNetwork.multidimAct_apply, hlogit,
      NeuralNetwork.relu_eq_self_of_nonneg (condKGram_nonneg 2 seq x), sub_self, abs_zero]
    positivity

end Papers.arxiv_2407_17686
