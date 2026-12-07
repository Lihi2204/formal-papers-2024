module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Bell, Avinash Mudireddy, Ivan
   Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai, "Slaves to the Law of Large Numbers: An
   Asymptotic Equipartition Property for Perplexity in Generative Language Models",
   arXiv:2405.13798 (v4), https://arxiv.org/abs/2405.13798. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2405_13798.Defs
public import Papers.arxiv_2405_13798.ToyAndCrossAEP
public import Papers.arxiv_2405_13798.UnEquipartition

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Grammatical Typical Sets, High-Entropy Purging, and Smallness (`arXiv:2405.13798v4`)

Formalization of Sections 4.1–4.2 (`typical_sets.tex:3-92`) of `arXiv:2405.13798v4`, verified
under standard Lean axioms: `grammaticalRate`, `SequentialModel.augTypicalSet`,
`SequentialModel.grammaticalProb`, `SequentialModel.condGrammaticalPMF`,
`inv_mul_entropy_condGrammaticalPMF_eq`, `inv_mul_entropy_condGrammaticalPMF_le_grammaticalRate`,
`inv_mul_entropy_condGrammaticalPMF_eq_grammaticalRate_iff`, `SequentialModel.highPerplexitySet`,
`SequentialModel.purgedTypicalSet`, `prob_highPerplexitySet_le`, `prop_purge`,
`tendsto_condProb_purgedTypicalSet`, `SequentialModel.lowEntropyTypicalSet`, `HasEntropyGap`,
`prop_typical_bound`, `prop_typical_bound_logb`, `prop_typical_half`, `prop_typical`,
`SequentialModel.overTypicalSet`, `prop_overtypical_bound`, `prop_overtypical`, and
`undertypical_fraction_tendsto_one`.

## Formalization Notes
- `typical_sets.tex:72`: `- n * (Δg / 2 - log_2(ρ) / n)` has a sign error for `0 < ρ ≤ 1`; line 70
  gives `|𝒫| ≤ ρ⁻¹ * |𝒢| * 2^(-n * Δg / 2) = |𝒢| * 2^(-n * (Δg / 2 + log_2(ρ) / n))`
  (`prop_typical_bound_logb`, `prop_typical_half`), and line 67 uses `|l_M - h_M| < ε` on
  `𝒫_{M,G}^n(ε)` rather than `prop_newaep`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_13798

private lemma tendsto_two_rpow_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * c)) atTop (𝓝 0) := by
  have hlt : (2 : ℝ) ^ (-c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hc)
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hlt).congr
    fun n ↦ ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-c)) n, ← Real.rpow_mul (by norm_num)]; congr 1; ring

private lemma tendsto_ofReal_two_rpow_neg_mul_half {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * ε / 2))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) atTop (𝓝 0) :=
    (tendsto_two_rpow_neg_mul_atTop (half_pos hε)).congr fun n ↦ by congr 1; ring
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

private lemma tsum_indicator_finset {α : Type*} (p : PMF α) (S : Finset α) :
    (∑' y : α, (S : Set α).indicator p y) = ∑ y ∈ S, p y :=
  (tsum_eq_sum (s := S) fun _ hx ↦ Set.indicator_of_notMem hx _).trans
    (Finset.sum_congr rfl fun _ hx ↦ Set.indicator_of_mem hx _)

/-! ### 1. Grammatical Dictionary and Growth Rate -/

section GrammaticalDictionary
variable {𝒴 : Type*}

/-- Grammatical dictionary growth rate $g(n) = \frac{1}{n} \log_2 |\mathcal{G}(n)|$. -/
def grammaticalRate {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) : ℝ := (n : ℝ)⁻¹ * Real.logb 2 (𝒢.card : ℝ)
lemma grammaticalRate_def {n : ℕ} :
    (@grammaticalRate 𝒴 n) = fun 𝒢 ↦ (n : ℝ)⁻¹ * Real.logb 2 (𝒢.card : ℝ) := by rfl
@[simp] lemma grammaticalRate_apply {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    grammaticalRate 𝒢 = (n : ℝ)⁻¹ * Real.logb 2 (𝒢.card : ℝ) := by rfl

/-- Growth rate `grammaticalRate 𝒢` is nonnegative when `𝒢` is nonempty. -/
theorem grammaticalRate_nonneg_of_nonempty {n : ℕ} {𝒢 : Finset (Fin n → 𝒴)} (hne : 𝒢.Nonempty) :
    0 ≤ grammaticalRate 𝒢 :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Real.logb_nonneg (by norm_num) (Nat.one_le_cast.2 (Finset.card_pos.2 hne)))

/-- Uniform alphabet upper bound $g(n) \le \log_2 |\mathcal{Y}|$. -/
theorem grammaticalRate_le_logb_card [Fintype 𝒴] {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    grammaticalRate 𝒢 ≤ Real.logb 2 (Fintype.card 𝒴 : ℝ) := by
  have hlogY : 0 ≤ Real.logb 2 (Fintype.card 𝒴 : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card 𝒴) with h0 | hp
    · simp [h0]
    · exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.2 hp)
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simpa using hlogY
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne; · simpa using hlogY
  have hcard : 𝒢.card ≤ (Fintype.card 𝒴) ^ n := by
    simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ 𝒢
  have hlog : Real.logb 2 (𝒢.card : ℝ) ≤ (n : ℝ) * Real.logb 2 (Fintype.card 𝒴 : ℝ) :=
    (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 (Finset.card_pos.2 hne))
      (by exact_mod_cast hcard)).trans_eq (Real.logb_pow 2 _ n)
  exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 (Nat.cast_pos.2 hn).le)).trans_eq
    (inv_mul_cancel_left₀ (Nat.cast_pos.2 hn).ne' _)

/-- Exact cardinality recovery $2^{n g(n)} = |\mathcal{G}(n)|$ for `0 < n` and nonempty `𝒢`. -/
theorem two_rpow_mul_grammaticalRate {n : ℕ} (hn : 0 < n) {𝒢 : Finset (Fin n → 𝒴)}
    (hne : 𝒢.Nonempty) : (2 : ℝ) ^ ((n : ℝ) * grammaticalRate 𝒢) = (𝒢.card : ℝ) := by
  rw [grammaticalRate_apply, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.2 hn).ne', one_mul]
  exact Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.2 (Finset.card_pos.2 hne))

/-- Reciprocal cardinality identity $2^{-n g(n)} = |\mathcal{G}(n)|^{-1}$. -/
theorem two_rpow_neg_mul_grammaticalRate {n : ℕ} (hn : 0 < n) {𝒢 : Finset (Fin n → 𝒴)}
    (hne : 𝒢.Nonempty) : (2 : ℝ) ^ (-(n : ℝ) * grammaticalRate 𝒢) = (𝒢.card : ℝ)⁻¹ := by
  rw [neg_mul, Real.rpow_neg (by norm_num), two_rpow_mul_grammaticalRate hn hne]

/-- Positive growth rate `0 < grammaticalRate 𝒢` implies `𝒢` is nonempty. -/
theorem nonempty_of_pos_grammaticalRate {n : ℕ} {𝒢 : Finset (Fin n → 𝒴)}
    (hpos : 0 < grammaticalRate 𝒢) : 𝒢.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hpos

end GrammaticalDictionary

/-! ### 2. Augmented Typical Sets and Conditional Grammatical Law -/

section AugmentedTypicalAndConditional
variable {𝒴 : Type*}

/-- Augmented typical set $\mathcal{T}_{M,G}^n(\varepsilon) = \mathcal{G}(n) \cap
\mathcal{T}_M^n(\varepsilon)$. -/
def SequentialModel.augTypicalSet [Fintype 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) : Finset (Fin n → 𝒴) :=
  𝒢.filter fun y ↦ M.prefixPMF n y ≠ 0 ∧ |M.logPerplexity y - M.empiricalEntropy y| < ε
lemma SequentialModel.augTypicalSet_def [Fintype 𝒴] (M : SequentialModel 𝒴) (n : ℕ) :
    (M.augTypicalSet (n := n)) = fun 𝒢 ε ↦ 𝒢.filter fun y ↦
      M.prefixPMF n y ≠ 0 ∧ |M.logPerplexity y - M.empiricalEntropy y| < ε := by rfl
@[simp] lemma SequentialModel.mem_augTypicalSet_iff [Fintype 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) (y : Fin n → 𝒴) :
    y ∈ M.augTypicalSet 𝒢 ε ↔ y ∈ 𝒢 ∧ y ∈ M.typicalSet n ε := by
  simp [augTypicalSet_def, M.mem_typicalSet_iff]
/-- Every string in `M.augTypicalSet 𝒢 ε` lies in `𝒢`. -/
theorem SequentialModel.augTypicalSet_subset_grammatical [Fintype 𝒴] (M : SequentialModel 𝒴)
    {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) : M.augTypicalSet 𝒢 ε ⊆ 𝒢 :=
  fun _ hy ↦ ((M.mem_augTypicalSet_iff 𝒢 ε _).1 hy).1

/-- Grammatical generation probability $p_G(n) = \Pr(\mathbf{Y}_n \in \mathcal{G}(n))$. -/
def SequentialModel.grammaticalProb (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) : ℝ≥0∞ := ∑ y ∈ 𝒢, M.prefixPMF n y
lemma SequentialModel.grammaticalProb_def (M : SequentialModel 𝒴) (n : ℕ) :
    (M.grammaticalProb (n := n)) = fun 𝒢 ↦ ∑ y ∈ 𝒢, M.prefixPMF n y := by rfl
@[simp] lemma SequentialModel.grammaticalProb_apply (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) : M.grammaticalProb 𝒢 = ∑ y ∈ 𝒢, M.prefixPMF n y := by rfl
/-- Grammatical probability is at most `1`. -/
theorem SequentialModel.grammaticalProb_le_one (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) : M.grammaticalProb 𝒢 ≤ 1 :=
  (sum_le_tsum 𝒢).trans_eq (M.prefixPMF n).tsum_coe
/-- Grammatical probability is finite (`≠ ∞`). -/
theorem SequentialModel.grammaticalProb_ne_top (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) : M.grammaticalProb 𝒢 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (M.grammaticalProb_le_one 𝒢)
/-- Nonzero grammatical probability implies `𝒢` is nonempty. -/
theorem SequentialModel.nonempty_of_grammaticalProb_ne_zero (M : SequentialModel 𝒴) {n : ℕ}
    {𝒢 : Finset (Fin n → 𝒴)} (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) : 𝒢.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at h𝒢
/-- Real-valued grammatical probability is positive when `M.grammaticalProb 𝒢 ≠ 0`. -/
theorem SequentialModel.toReal_grammaticalProb_pos (M : SequentialModel 𝒴) {n : ℕ}
    {𝒢 : Finset (Fin n → 𝒴)} (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    0 < (M.grammaticalProb 𝒢).toReal := ENNReal.toReal_pos h𝒢 (M.grammaticalProb_ne_top 𝒢)
/-- `M.grammaticalProb 𝒢` equals `(M.prefixPMF n).toMeasure (𝒢 : Set (Fin n → 𝒴))`. -/
theorem SequentialModel.grammaticalProb_eq_toMeasure [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    M.grammaticalProb 𝒢 = (M.prefixPMF n).toMeasure (𝒢 : Set (Fin n → 𝒴)) := by
  rw [grammaticalProb_apply, PMF.toMeasure_apply_eq_tsum, tsum_indicator_finset]

private lemma grammatical_support_nonempty (M : SequentialModel 𝒴) {n : ℕ}
    {𝒢 : Finset (Fin n → 𝒴)} (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    ∃ y ∈ (𝒢 : Set (Fin n → 𝒴)), y ∈ (M.prefixPMF n).support := by
  by_contra hnone; push Not at hnone; apply h𝒢; rw [M.grammaticalProb_apply]
  exact Finset.sum_eq_zero fun y hy ↦ by simpa [PMF.mem_support_iff] using hnone y hy

/-- Conditional grammatical distribution $\Pr(\cdot \mid \mathbf{Y}_n \in \mathcal{G}(n))$. -/
def SequentialModel.condGrammaticalPMF (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) : PMF (Fin n → 𝒴) :=
  (M.prefixPMF n).filter (𝒢 : Set (Fin n → 𝒴)) (grammatical_support_nonempty M h𝒢)
lemma SequentialModel.condGrammaticalPMF_def (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    ((M.condGrammaticalPMF 𝒢 h𝒢 : PMF (Fin n → 𝒴)) : (Fin n → 𝒴) → ℝ≥0∞) =
      fun y ↦ (𝒢 : Set (Fin n → 𝒴)).indicator (M.prefixPMF n) y / M.grammaticalProb 𝒢 := by
  ext y; dsimp only [condGrammaticalPMF]
  rw [PMF.filter_apply, tsum_indicator_finset, grammaticalProb_apply, div_eq_mul_inv]
@[simp] lemma SequentialModel.condGrammaticalPMF_apply (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) (y : Fin n → 𝒴) :
    M.condGrammaticalPMF 𝒢 h𝒢 y =
      (𝒢 : Set (Fin n → 𝒴)).indicator (M.prefixPMF n) y / M.grammaticalProb 𝒢 :=
  congrFun (M.condGrammaticalPMF_def 𝒢 h𝒢) y
lemma SequentialModel.condGrammaticalPMF_apply_of_mem (M : SequentialModel 𝒴) {n : ℕ}
    {𝒢 : Finset (Fin n → 𝒴)} (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) {y : Fin n → 𝒴} (hy : y ∈ 𝒢) :
    M.condGrammaticalPMF 𝒢 h𝒢 y = M.prefixPMF n y / M.grammaticalProb 𝒢 := by
  simp [Set.indicator_of_mem (Finset.mem_coe.2 hy)]
lemma SequentialModel.condGrammaticalPMF_apply_of_notMem (M : SequentialModel 𝒴) {n : ℕ}
    {𝒢 : Finset (Fin n → 𝒴)} (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) {y : Fin n → 𝒴} (hy : y ∉ 𝒢) :
    M.condGrammaticalPMF 𝒢 h𝒢 y = 0 := by
  simp [Set.indicator_of_notMem (Finset.mem_coe.not.2 hy)]

/-- Log-perplexity form (Equation (20)):
$\Pr(\mathbf{y}_n \mid \mathbf{y}_n \in \mathcal{G}(n)) = 2^{-n l_M(\mathbf{y}_n)} / p_G(n)$. -/
theorem SequentialModel.condGrammaticalPMF_apply_eq_two_rpow (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) {y : Fin n → 𝒴} (hy : y ∈ 𝒢)
    (hpos : M.prefixPMF n y ≠ 0) :
    (M.condGrammaticalPMF 𝒢 h𝒢 y).toReal =
      (2 : ℝ) ^ (-(n : ℝ) * M.logPerplexity y) / (M.grammaticalProb 𝒢).toReal := by
  rw [M.condGrammaticalPMF_apply_of_mem h𝒢 hy, ENNReal.toReal_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hy0 : y = Fin.elim0 := Subsingleton.elim _ _; subst hy0; simp [M.prefixPMF_zero]
  · rw [M.toReal_prefixPMF_eq_two_rpow_neg_mul_logPerplexity hn y hpos]

/-- Conditional grammatical measure evaluation on any set `s`. -/
theorem SequentialModel.toMeasure_condGrammaticalPMF_apply [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) (s : Set (Fin n → 𝒴)) :
    (M.condGrammaticalPMF 𝒢 h𝒢).toMeasure s =
      (M.grammaticalProb 𝒢)⁻¹ * (M.prefixPMF n).toMeasure (s ∩ (𝒢 : Set (Fin n → 𝒴))) := by
  rw [PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  by_cases hys : y ∈ s <;> by_cases hyG : y ∈ 𝒢 <;> simp [hys, hyG, div_eq_mul_inv, mul_comm]

/-- Equation (21) identity: $\frac{1}{n} H_2(\Pr(\mathbf{Y}_n) \mid \mathbf{Y}_n \in
\mathcal{G}(n)) = \frac{\log_2 p_G(n)}{n} + \mathbb{E}[l_M(\mathbf{Y}_n) \mid \mathbf{Y}_n \in
\mathcal{G}(n)]$. -/
theorem inv_mul_entropy_condGrammaticalPMF_eq [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    (n : ℝ)⁻¹ * InformationTheory.pmfEntropyBase 2 (M.condGrammaticalPMF 𝒢 h𝒢) =
      (n : ℝ)⁻¹ * Real.logb 2 (M.grammaticalProb 𝒢).toReal +
        ∫ y, M.logPerplexity y ∂(M.condGrammaticalPMF 𝒢 h𝒢).toMeasure := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [M.logPerplexity_def]
  set q := M.condGrammaticalPMF 𝒢 h𝒢
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum_ent : InformationTheory.pmfEntropyBase 2 q =
      (n : ℝ) * (∑ y : Fin n → 𝒴, (q y).toReal * M.logPerplexity y) +
        Real.logb 2 (M.grammaticalProb 𝒢).toReal := by
    rw [← crossEntropyBase2_self q, crossEntropyBase2_def]
    have hterm (y : Fin n → 𝒴) : -(q y).toReal * Real.logb 2 (q y).toReal =
        (n : ℝ) * ((q y).toReal * M.logPerplexity y) +
          (q y).toReal * Real.logb 2 (M.grammaticalProb 𝒢).toReal := by
      by_cases hyG : y ∈ 𝒢
      · by_cases hy0 : M.prefixPMF n y = 0
        · simp [q, M.condGrammaticalPMF_apply_of_mem h𝒢 hyG, hy0]
        · dsimp only [q]
          rw [M.condGrammaticalPMF_apply_of_mem h𝒢 hyG, ENNReal.toReal_div,
            Real.logb_div (ENNReal.toReal_pos hy0 (PMF.apply_ne_top _ _)).ne'
              (M.toReal_grammaticalProb_pos h𝒢).ne',
            show (n : ℝ) * ((M.prefixPMF n y).toReal / (M.grammaticalProb 𝒢).toReal *
              M.logPerplexity y) = ((M.prefixPMF n y).toReal / (M.grammaticalProb 𝒢).toReal) *
                ((n : ℝ) * M.logPerplexity y) by ring,
            M.logPerplexity_eq_neg_inv_mul_logb_prefixPMF y hy0]
          field_simp [hn_pos.ne']; ring
      · simp [q, M.condGrammaticalPMF_apply_of_notMem h𝒢 hyG]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      q.sum_toReal_eq_one, one_mul]
  rw [hsum_ent, PMF.integral_eq_sum]; simp_rw [smul_eq_mul]; field_simp [hn_pos.ne']; ring

private def condGrammaticalPMFSubtype (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) : PMF 𝒢 :=
  PMF.ofFintype (fun y : 𝒢 ↦ M.condGrammaticalPMF 𝒢 h𝒢 y.1) <| by
    rw [Finset.univ_eq_attach, Finset.sum_attach 𝒢 (fun y ↦ M.condGrammaticalPMF 𝒢 h𝒢 y),
      Finset.sum_congr rfl fun y hy ↦ M.condGrammaticalPMF_apply_of_mem h𝒢 hy,
      ← ENNReal.sum_div, ← M.grammaticalProb_apply 𝒢]
    exact ENNReal.div_self h𝒢 (M.grammaticalProb_ne_top 𝒢)
private lemma condGrammaticalPMFSubtype_apply (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) (y : 𝒢) :
    condGrammaticalPMFSubtype M 𝒢 h𝒢 y = M.condGrammaticalPMF 𝒢 h𝒢 y.1 := by
  simp [condGrammaticalPMFSubtype]
private lemma pmfEntropyBase_condGrammaticalPMFSubtype [Fintype 𝒴] (M : SequentialModel 𝒴)
    {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    InformationTheory.pmfEntropyBase 2 (condGrammaticalPMFSubtype M 𝒢 h𝒢) =
      InformationTheory.pmfEntropyBase 2 (M.condGrammaticalPMF 𝒢 h𝒢) := by
  rw [InformationTheory.pmfEntropyBase_def, InformationTheory.pmfEntropyBase_def]; congr 1
  simp_rw [condGrammaticalPMFSubtype_apply]; rw [Finset.univ_eq_attach, Finset.sum_attach 𝒢
    (fun y ↦ Real.negMulLog (M.condGrammaticalPMF 𝒢 h𝒢 y).toReal)]
  exact Finset.sum_subset (Finset.subset_univ 𝒢) fun y _ hyG ↦ by
    simp [M.condGrammaticalPMF_apply_of_notMem h𝒢 hyG]

/-- Equation (21) inequality:
$\frac{1}{n} H_2(\Pr(\mathbf{Y}_n) \mid \mathbf{Y}_n \in \mathcal{G}(n)) \le g(n)$. -/
theorem inv_mul_entropy_condGrammaticalPMF_le_grammaticalRate [Fintype 𝒴] (M : SequentialModel 𝒴)
    {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    (n : ℝ)⁻¹ * InformationTheory.pmfEntropyBase 2 (M.condGrammaticalPMF 𝒢 h𝒢) ≤
      grammaticalRate 𝒢 := by
  rw [grammaticalRate_apply, ← pmfEntropyBase_condGrammaticalPMFSubtype M 𝒢 h𝒢]
  have hle := pmfEntropyBase_two_le_logb_card (condGrammaticalPMFSubtype M 𝒢 h𝒢)
  rw [Fintype.card_coe] at hle
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (Nat.cast_nonneg n))

/-- Equality in Equation (21) (`0 < n`) holds iff the conditional law is uniform on `𝒢`. -/
theorem inv_mul_entropy_condGrammaticalPMF_eq_grammaticalRate_iff [Fintype 𝒴]
    (M : SequentialModel 𝒴) {n : ℕ} (hn : 0 < n) (𝒢 : Finset (Fin n → 𝒴))
    (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    (n : ℝ)⁻¹ * InformationTheory.pmfEntropyBase 2 (M.condGrammaticalPMF 𝒢 h𝒢) =
        grammaticalRate 𝒢 ↔
      ∀ y ∈ 𝒢, M.condGrammaticalPMF 𝒢 h𝒢 y = (𝒢.card : ℝ≥0∞)⁻¹ := by
  have _ : Nonempty 𝒢 := (M.nonempty_of_grammaticalProb_ne_zero h𝒢).coe_sort
  rw [grammaticalRate_apply, mul_right_inj' (inv_ne_zero (Nat.cast_pos.2 hn).ne'),
    ← pmfEntropyBase_condGrammaticalPMFSubtype M 𝒢 h𝒢, ← Fintype.card_coe 𝒢,
    pmfEntropyBase_two_eq_logb_card_iff (condGrammaticalPMFSubtype M 𝒢 h𝒢), PMF.ext_iff]
  simp only [condGrammaticalPMFSubtype_apply, PMF.uniformFintype_apply]
  exact ⟨fun h y hy ↦ h ⟨y, hy⟩, fun h ⟨y, hy⟩ ↦ h y hy⟩

/-- Uniform grammatical probabilities (`typical_sets.tex:22`) attain Equation (21) equality
with `p_G(n) = 1`. -/
theorem inv_mul_entropy_condGrammaticalPMF_eq_grammaticalRate_of_uniform [Fintype 𝒴]
    (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) (hne : 𝒢.Nonempty)
    (hunif : ∀ y ∈ 𝒢, M.prefixPMF n y = (𝒢.card : ℝ≥0∞)⁻¹) :
    M.grammaticalProb 𝒢 = 1 ∧
      ∀ h𝒢 : M.grammaticalProb 𝒢 ≠ 0,
        (n : ℝ)⁻¹ * InformationTheory.pmfEntropyBase 2 (M.condGrammaticalPMF 𝒢 h𝒢) =
          grammaticalRate 𝒢 := by
  have hpG : M.grammaticalProb 𝒢 = 1 := by
    rw [M.grammaticalProb_apply, Finset.sum_congr rfl hunif, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne')
        (ENNReal.natCast_ne_top _)]
  refine ⟨hpG, fun h𝒢 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [grammaticalRate_apply]
  rw [inv_mul_entropy_condGrammaticalPMF_eq_grammaticalRate_iff M hn 𝒢 h𝒢]
  intro y hy; rw [M.condGrammaticalPMF_apply_of_mem h𝒢 hy, hunif y hy, hpG, div_one]

end AugmentedTypicalAndConditional

/-! ### 3. High-Entropy Purge and Purged Typical Set -/

section HighEntropyPurge
variable {𝒴 : Type*}

/-- High-perplexity outlier set
$\mathcal{E}_1(n) = \{\mathbf{y}_n \in \mathcal{G}(n) : l_M(\mathbf{y}_n) > g(n) +
\varepsilon / 2\}$. -/
def SequentialModel.highPerplexitySet (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) : Finset (Fin n → 𝒴) :=
  𝒢.filter fun y ↦ grammaticalRate 𝒢 + ε / 2 < M.logPerplexity y
lemma SequentialModel.highPerplexitySet_def (M : SequentialModel 𝒴) (n : ℕ) :
    (M.highPerplexitySet (n := n)) =
      fun 𝒢 ε ↦ 𝒢.filter fun y ↦ grammaticalRate 𝒢 + ε / 2 < M.logPerplexity y := by rfl
@[simp] lemma SequentialModel.mem_highPerplexitySet_iff (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) (y : Fin n → 𝒴) :
    y ∈ M.highPerplexitySet 𝒢 ε ↔ y ∈ 𝒢 ∧ grammaticalRate 𝒢 + ε / 2 < M.logPerplexity y := by
  simp [highPerplexitySet_def]
/-- Every string in `M.highPerplexitySet 𝒢 ε` lies in `𝒢`. -/
theorem SequentialModel.highPerplexitySet_subset (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) : M.highPerplexitySet 𝒢 ε ⊆ 𝒢 :=
  fun _ hy ↦ ((M.mem_highPerplexitySet_iff 𝒢 ε _).1 hy).1

/-- Purged typical set $\mathcal{P}_{M,G}^n(\varepsilon) = \mathcal{G}(n) \cap
\mathcal{T}_M^n(\varepsilon) \cap \mathcal{E}_1^c(n)$. -/
def SequentialModel.purgedTypicalSet [Fintype 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) : Finset (Fin n → 𝒴) :=
  𝒢.filter fun y ↦ M.prefixPMF n y ≠ 0 ∧ |M.logPerplexity y - M.empiricalEntropy y| < ε ∧
    M.logPerplexity y ≤ grammaticalRate 𝒢 + ε / 2
lemma SequentialModel.purgedTypicalSet_def [Fintype 𝒴] (M : SequentialModel 𝒴) (n : ℕ) :
    (M.purgedTypicalSet (n := n)) = fun 𝒢 ε ↦ 𝒢.filter fun y ↦ M.prefixPMF n y ≠ 0 ∧
      |M.logPerplexity y - M.empiricalEntropy y| < ε ∧
      M.logPerplexity y ≤ grammaticalRate 𝒢 + ε / 2 := by rfl
@[simp] lemma SequentialModel.mem_purgedTypicalSet_iff [Fintype 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) (y : Fin n → 𝒴) :
    y ∈ M.purgedTypicalSet 𝒢 ε ↔ y ∈ M.augTypicalSet 𝒢 ε ∧ y ∉ M.highPerplexitySet 𝒢 ε := by
  simp only [purgedTypicalSet_def, Finset.mem_filter, mem_augTypicalSet_iff, mem_typicalSet_iff,
    mem_highPerplexitySet_iff, not_and, not_lt]
  exact ⟨fun ⟨hyG, hpos, htyp, hle⟩ ↦ ⟨⟨hyG, hpos, htyp⟩, fun _ ↦ hle⟩,
    fun ⟨⟨hyG, hpos, htyp⟩, hnot⟩ ↦ ⟨hyG, hpos, htyp, hnot hyG⟩⟩
lemma SequentialModel.mem_purgedTypicalSet_iff' [Fintype 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) (y : Fin n → 𝒴) :
    y ∈ M.purgedTypicalSet 𝒢 ε ↔
      y ∈ 𝒢 ∧ M.prefixPMF n y ≠ 0 ∧ |M.logPerplexity y - M.empiricalEntropy y| < ε ∧
        M.logPerplexity y ≤ grammaticalRate 𝒢 + ε / 2 := by simp [purgedTypicalSet_def]
/-- Every string in `M.purgedTypicalSet 𝒢 ε` lies in `𝒢`. -/
theorem SequentialModel.purgedTypicalSet_subset [Fintype 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) : M.purgedTypicalSet 𝒢 ε ⊆ 𝒢 :=
  fun _ hy ↦ ((M.mem_purgedTypicalSet_iff' 𝒢 ε _).1 hy).1

/-- Exponential upper bound $\Pr(\mathcal{E}_1(n)) \le 2^{-n \varepsilon / 2}$. -/
theorem prob_highPerplexitySet_le [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) :
    (M.prefixPMF n).toMeasure (M.highPerplexitySet 𝒢 ε : Set (Fin n → 𝒴)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * ε / 2)) := by
  set E1 := M.highPerplexitySet 𝒢 ε
  rw [PMF.toMeasure_apply_eq_tsum, tsum_indicator_finset]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (sum_le_tsum E1).trans_eq (M.prefixPMF 0).tsum_coe
  rcases E1.eq_empty_or_nonempty with hemp | hne_E1; · rw [hemp, Finset.sum_empty]; exact zero_le
  have hne_G : 𝒢.Nonempty := ⟨_, M.highPerplexitySet_subset 𝒢 ε hne_E1.choose_spec⟩
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_lt_top.2 fun y _ ↦ (M.prefixPMF n).apply_lt_top y).ne,
    ENNReal.toReal_sum fun y _ ↦ (M.prefixPMF n).apply_ne_top y]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ y ∈ E1, (M.prefixPMF n y).toReal
      ≤ ∑ _y ∈ E1, (2 : ℝ) ^ (-(n : ℝ) * (grammaticalRate 𝒢 + ε / 2)) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hlt := ((M.mem_highPerplexitySet_iff 𝒢 ε y).1 hy).2
        by_cases hpos : M.prefixPMF n y = 0
        · rw [hpos, ENNReal.toReal_zero]; positivity
        · rw [M.toReal_prefixPMF_eq_two_rpow_neg_mul_logPerplexity hn y hpos]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    _ ≤ (𝒢.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (grammaticalRate 𝒢 + ε / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card
          (M.highPerplexitySet_subset 𝒢 ε))) (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
        rw [← two_rpow_mul_grammaticalRate hn hne_G, ← Real.rpow_add (by norm_num)]; congr 1; ring

private lemma tendsto_condProb_le_of_prefixPMF [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴)) {pG : ℝ≥0∞} (hpG : 0 < pG)
    (h𝒢 : ∀ n : ℕ, 1 ≤ n → pG ≤ M.grammaticalProb (𝒢 n)) (s : ∀ n : ℕ, Set (Fin n → 𝒴))
    (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, 1 ≤ n → (M.prefixPMF n).toMeasure (s n ∩ (𝒢 n : Set (Fin n → 𝒴))) ≤ u n) :
    Tendsto (fun n : ℕ ↦
      (M.condGrammaticalPMF (𝒢 (n + 1))
        (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne').toMeasure (s (n + 1)))
      atTop (𝓝 0) := by
  have hlim_ub := ENNReal.Tendsto.const_mul (hu.comp (tendsto_add_atTop_nat 1))
    (Or.inr (ENNReal.inv_ne_top.2 hpG.ne'))
  rw [mul_zero] at hlim_ub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
    (Filter.Eventually.of_forall fun _ ↦ zero_le) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [M.toMeasure_condGrammaticalPMF_apply (𝒢 (n + 1))
    (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne']
  exact mul_le_mul' (ENNReal.inv_le_inv.2 (h𝒢 (n + 1) (Nat.succ_pos n)))
    (hle (n + 1) (Nat.succ_pos n))

/-- **Proposition: Entropies cannot be too large.** Under $p_G(n) \ge p_G
> 0$ for $n \ge 1$, $\lim_{n \to \infty} \Pr(h_M(\mathbf{Y}_n) > g(n) + \varepsilon \mid
\mathbf{Y}_n \in \mathcal{G}(n)) = 0$ for every $\varepsilon > 0$. -/
theorem prop_purge [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴)) {pG : ℝ≥0∞} (hpG : 0 < pG)
    (h𝒢 : ∀ n : ℕ, 1 ≤ n → pG ≤ M.grammaticalProb (𝒢 n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (M.condGrammaticalPMF (𝒢 (n + 1))
        (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne').toMeasure
        {y : Fin (n + 1) → 𝒴 | grammaticalRate (𝒢 (n + 1)) + ε < M.empiricalEntropy y})
      atTop (𝓝 0) := by
  refine tendsto_condProb_le_of_prefixPMF M 𝒢 hpG h𝒢
    (fun n ↦ {y : Fin n → 𝒴 | grammaticalRate (𝒢 n) + ε < M.empiricalEntropy y})
    (fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * ε / 2)) +
      (M.prefixPMF n).toMeasure
        {y : Fin n → 𝒴 | ε / 3 < |M.logPerplexity y - M.empiricalEntropy y|})
    ((zero_add (0 : ℝ≥0∞)) ▸
      (tendsto_ofReal_two_rpow_neg_mul_half hε).add
        (prop_newaep_prefixPMF M (show 0 < ε / 3 by positivity))) fun n _ ↦ ?_
  have hsub : {y : Fin n → 𝒴 | grammaticalRate (𝒢 n) + ε < M.empiricalEntropy y} ∩
      (𝒢 n : Set (Fin n → 𝒴)) ⊆ (M.highPerplexitySet (𝒢 n) ε : Set (Fin n → 𝒴)) ∪
        {y : Fin n → 𝒴 | ε / 3 < |M.logPerplexity y - M.empiricalEntropy y|} := by
    intro y ⟨hy_emp, hyG⟩; simp only [Set.mem_ofPred_eq] at hy_emp
    by_cases hdev : ε / 3 < |M.logPerplexity y - M.empiricalEntropy y|; · exact Or.inr hdev
    have hlow : M.empiricalEntropy y - ε / 3 ≤ M.logPerplexity y :=
      sub_le_iff_le_add'.2 (by linarith [(abs_le.1 (not_lt.1 hdev)).1])
    exact Or.inl ((M.mem_highPerplexitySet_iff (𝒢 n) ε y).2 ⟨hyG, by linarith⟩)
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add (prob_highPerplexitySet_le M (𝒢 n) ε) le_rfl))

private lemma toMeasure_compl_sub {α : Type*} [MeasurableSpace α] (p : PMF α) (s : Set α)
    (hs : MeasurableSet s) : p.toMeasure sᶜ = 1 - p.toMeasure s := by
  simpa [measure_univ] using measure_compl hs (measure_ne_top p.toMeasure s)

/-- Equation (23): under $p_G(n) \ge p_G > 0$ for $n \ge 1$,
$\mathcal{P}_{M,G}^n(\varepsilon)$ captures conditional probability tending to $1$ for every
$\varepsilon > 0$. -/
theorem tendsto_condProb_purgedTypicalSet [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴))
    {pG : ℝ≥0∞} (hpG : 0 < pG) (h𝒢 : ∀ n : ℕ, 1 ≤ n → pG ≤ M.grammaticalProb (𝒢 n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (M.condGrammaticalPMF (𝒢 (n + 1))
        (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne').toMeasure
        (M.purgedTypicalSet (𝒢 (n + 1)) ε : Set (Fin (n + 1) → 𝒴))) atTop (𝓝 1) := by
  have htyp_compl : Tendsto (fun n : ℕ ↦
      (M.prefixPMF n).toMeasure (M.typicalSet n ε : Set (Fin n → 𝒴))ᶜ) atTop (𝓝 0) := by
    simp_rw [toMeasure_compl_sub _ _ MeasurableSet.of_discrete]
    simpa only [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds
      (tendsto_prefixPMF_typicalSet M hε) (Or.inl ENNReal.one_ne_top)
  have hcompl_zero : Tendsto (fun n : ℕ ↦
      (M.condGrammaticalPMF (𝒢 (n + 1))
        (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne').toMeasure
        ((M.purgedTypicalSet (𝒢 (n + 1)) ε : Set (Fin (n + 1) → 𝒴))ᶜ)) atTop (𝓝 0) := by
    refine tendsto_condProb_le_of_prefixPMF M 𝒢 hpG h𝒢
      (fun n ↦ (M.purgedTypicalSet (𝒢 n) ε : Set (Fin n → 𝒴))ᶜ)
      (fun n ↦ (M.prefixPMF n).toMeasure (M.typicalSet n ε : Set (Fin n → 𝒴))ᶜ +
        ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * ε / 2)))
      ((zero_add (0 : ℝ≥0∞)) ▸ htyp_compl.add (tendsto_ofReal_two_rpow_neg_mul_half hε))
      fun n _ ↦ ?_
    have hsub : (M.purgedTypicalSet (𝒢 n) ε : Set (Fin n → 𝒴))ᶜ ∩ (𝒢 n : Set (Fin n → 𝒴)) ⊆
        (M.typicalSet n ε : Set (Fin n → 𝒴))ᶜ ∪
          (M.highPerplexitySet (𝒢 n) ε : Set (Fin n → 𝒴)) := by
      intro y ⟨hyP, hyG⟩
      simp only [Set.mem_compl_iff, Finset.mem_coe, M.mem_purgedTypicalSet_iff,
        M.mem_augTypicalSet_iff, not_and, not_not] at hyP
      by_cases hyT : y ∈ M.typicalSet n ε <;> [exact Or.inr (hyP ⟨hyG, hyT⟩); exact Or.inl hyT]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (prob_highPerplexitySet_le M (𝒢 n) ε)))
  have hcomp_eq : (fun n : ℕ ↦
      (M.condGrammaticalPMF (𝒢 (n + 1))
        (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne').toMeasure
        (M.purgedTypicalSet (𝒢 (n + 1)) ε : Set (Fin (n + 1) → 𝒴))) =
      fun n : ℕ ↦ 1 - (M.condGrammaticalPMF (𝒢 (n + 1))
        (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne').toMeasure
        ((M.purgedTypicalSet (𝒢 (n + 1)) ε : Set (Fin (n + 1) → 𝒴))ᶜ) := funext fun n ↦ by
    have hc := toMeasure_compl_sub
      (M.condGrammaticalPMF (𝒢 (n + 1)) (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne')
      ((M.purgedTypicalSet (𝒢 (n + 1)) ε : Set (Fin (n + 1) → 𝒴))ᶜ) MeasurableSet.of_discrete
    rw [compl_compl] at hc; exact hc
  rw [hcomp_eq]
  simpa only [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds hcompl_zero
    (Or.inl ENNReal.one_ne_top)

end HighEntropyPurge

/-! ### 4. Entropy Gap and Repaired Typical-Set Smallness -/

section EntropyGapAndTypicalSmallness
variable {𝒴 : Type*} [Fintype 𝒴]

/-- Low-entropy typical subset $\mathcal{E}_2(n) = \{\mathbf{y}_n \in
\mathcal{P}_{M,G}^n(\varepsilon) : h_M(\mathbf{y}_n) \le g(n) - \Delta g\}$. -/
def SequentialModel.lowEntropyTypicalSet (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε Δg : ℝ) : Finset (Fin n → 𝒴) :=
  (M.purgedTypicalSet 𝒢 ε).filter fun y ↦ M.empiricalEntropy y ≤ grammaticalRate 𝒢 - Δg
lemma SequentialModel.lowEntropyTypicalSet_def (M : SequentialModel 𝒴) (n : ℕ) :
    (M.lowEntropyTypicalSet (n := n)) = fun 𝒢 ε Δg ↦ (M.purgedTypicalSet 𝒢 ε).filter
      fun y ↦ M.empiricalEntropy y ≤ grammaticalRate 𝒢 - Δg := by rfl
@[simp] lemma SequentialModel.mem_lowEntropyTypicalSet_iff (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε Δg : ℝ) (y : Fin n → 𝒴) :
    y ∈ M.lowEntropyTypicalSet 𝒢 ε Δg ↔
      y ∈ M.purgedTypicalSet 𝒢 ε ∧ M.empiricalEntropy y ≤ grammaticalRate 𝒢 - Δg := by
  simp [lowEntropyTypicalSet_def]
/-- Every string in `M.lowEntropyTypicalSet 𝒢 ε Δg` lies in `M.purgedTypicalSet 𝒢 ε`. -/
theorem SequentialModel.lowEntropyTypicalSet_subset (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε Δg : ℝ) :
    M.lowEntropyTypicalSet 𝒢 ε Δg ⊆ M.purgedTypicalSet 𝒢 ε :=
  fun _ hy ↦ ((M.mem_lowEntropyTypicalSet_iff 𝒢 ε Δg _).1 hy).1

/-- **Assumption: Entropy gap for non-uniform
models.** There exist `0 < Δg` and `0 < ρ ≤ 1` such that eventually $|\mathcal{E}_2(n)| \ge \rho
|\mathcal{P}_{M,G}^n(\varepsilon)|$. -/
def HasEntropyGap (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴))
    (ε Δg ρ : ℝ) : Prop :=
  0 < Δg ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
    ρ * ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) ≤ ((M.lowEntropyTypicalSet (𝒢 n) ε Δg).card : ℝ)
lemma hasEntropyGap_def :
    (@HasEntropyGap 𝒴 _) = fun M 𝒢 ε Δg ρ ↦ 0 < Δg ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ρ * ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) ≤
        ((M.lowEntropyTypicalSet (𝒢 n) ε Δg).card : ℝ) := by rfl
@[simp] lemma hasEntropyGap_iff (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴))
    (ε Δg ρ : ℝ) :
    HasEntropyGap M 𝒢 ε Δg ρ ↔ 0 < Δg ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ρ * ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) ≤
        ((M.lowEntropyTypicalSet (𝒢 n) ε Δg).card : ℝ) := by rfl

omit [Fintype 𝒴] in
private lemma card_le_card_mul_two_rpow (M : SequentialModel 𝒴) {n : ℕ} (hn : 0 < n)
    {S 𝒢 : Finset (Fin n → 𝒴)} (hS_sub : S ⊆ 𝒢) (c : ℝ)
    (hS_bd : ∀ y ∈ S, M.prefixPMF n y ≠ 0 ∧ M.logPerplexity y ≤ grammaticalRate 𝒢 - c) :
    (S.card : ℝ) ≤ (𝒢.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
  rcases S.eq_empty_or_nonempty with rfl | hne_S
  · simp only [Finset.card_empty, CharP.cast_eq_zero, neg_mul]
    positivity
  have hne_G : 𝒢.Nonempty := ⟨_, hS_sub hne_S.choose_spec⟩
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS_lb : (S.card : ℝ) * ((𝒢.card : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * c)) ≤ 1 := by
    calc (S.card : ℝ) * ((𝒢.card : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * c))
        = ∑ _y ∈ S, (2 : ℝ) ^ (-(n : ℝ) * (grammaticalRate 𝒢 - c)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← two_rpow_neg_mul_grammaticalRate hn hne_G,
            ← Real.rpow_add (by norm_num)]; congr 2; ring
      _ ≤ ∑ y ∈ S, (M.prefixPMF n y).toReal := Finset.sum_le_sum fun y hy ↦ by
          obtain ⟨hpos, hl⟩ := hS_bd y hy
          rw [M.toReal_prefixPMF_eq_two_rpow_neg_mul_logPerplexity hn y hpos]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ ≤ 1 := by
          rw [← ENNReal.toReal_sum fun y _ ↦ (M.prefixPMF n).apply_ne_top y]
          exact ENNReal.toReal_mono ENNReal.one_ne_top
            ((sum_le_tsum S).trans_eq (M.prefixPMF n).tsum_coe)
  rw [← div_eq_inv_mul, mul_div_assoc',
    div_le_one (Nat.cast_pos.2 (Finset.card_pos.2 hne_G))] at hS_lb
  calc (S.card : ℝ) = (S.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * c) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]; simp
    _ ≤ (𝒢.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) :=
        mul_le_mul_of_nonneg_right hS_lb (Real.rpow_nonneg (by norm_num) _)

private lemma inv_mul_card_mul_two_rpow_eq_logb {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ0 : 0 < ρ)
    (C a : ℝ) : ρ⁻¹ * C * (2 : ℝ) ^ (-(n : ℝ) * a) =
      C * (2 : ℝ) ^ (-(n : ℝ) * (a + Real.logb 2 ρ / (n : ℝ))) := by
  have hrho : ρ⁻¹ = (2 : ℝ) ^ (-Real.logb 2 ρ) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hρ0]
  rw [mul_comm ρ⁻¹ C, hrho, mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2; field_simp [(Nat.cast_pos.2 hn).ne']; ring

/-- Repaired non-asymptotic smallness bound for `prop_typical`: eventually
$|\mathcal{P}_{M,G}^n(\varepsilon)| \le \rho^{-1} |\mathcal{G}(n)|
2^{-n(\Delta g - \varepsilon)}$. -/
theorem prop_typical_bound (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴))
    {ε Δg ρ : ℝ} (hgap : HasEntropyGap M 𝒢 ε Δg ρ) :
    ∀ᶠ n : ℕ in atTop,
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) ≤
        ρ⁻¹ * ((𝒢 n).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (Δg - ε)) := by
  obtain ⟨_, hρ0, _, hev⟩ := hgap
  filter_upwards [eventually_gt_atTop 0, hev] with n hn hstep
  have hE2_le := card_le_card_mul_two_rpow M hn
    ((M.lowEntropyTypicalSet_subset (𝒢 n) ε Δg).trans (M.purgedTypicalSet_subset (𝒢 n) ε))
    (Δg - ε) fun y hy ↦ by
      obtain ⟨hyP, hy_ent⟩ := (M.mem_lowEntropyTypicalSet_iff (𝒢 n) ε Δg y).1 hy
      obtain ⟨_, hpos, htyp, _⟩ := (M.mem_purgedTypicalSet_iff' (𝒢 n) ε y).1 hyP
      exact ⟨hpos, by linarith [(abs_lt.1 htyp).2]⟩
  exact ((le_inv_mul_iff₀ hρ0).2 (hstep.trans hE2_le)).trans_eq (by ring)

/-- Repaired log-fraction smallness bound (`typical_sets.tex:72` sign repair): eventually
$|\mathcal{P}_{M,G}^n(\varepsilon)| \le |\mathcal{G}(n)| 2^{-n((\Delta g - \varepsilon) +
\log_2(\rho) / n)}$. -/
theorem prop_typical_bound_logb (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴))
    {ε Δg ρ : ℝ} (hgap : HasEntropyGap M 𝒢 ε Δg ρ) :
    ∀ᶠ n : ℕ in atTop,
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) ≤
        ((𝒢 n).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ((Δg - ε) + Real.logb 2 ρ / (n : ℝ))) := by
  filter_upwards [eventually_gt_atTop 0, prop_typical_bound M 𝒢 hgap] with n hn hbd
  exact hbd.trans_eq (inv_mul_card_mul_two_rpow_eq_logb hn hgap.2.1 _ _)

/-- Repaired half-gap smallness bound (`typical_sets.tex:72`): for `ε ≤ Δg / 2`, eventually
$|\mathcal{P}_{M,G}^n(\varepsilon)| \le |\mathcal{G}(n)| 2^{-n(\Delta g / 2 + \log_2(\rho) / n)}$.
-/
theorem prop_typical_half (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴))
    {ε Δg ρ : ℝ} (hgap : HasEntropyGap M 𝒢 ε Δg ρ) (hε_half : ε ≤ Δg / 2) :
    ∀ᶠ n : ℕ in atTop,
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) ≤
        ((𝒢 n).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (Δg / 2 + Real.logb 2 ρ / (n : ℝ))) := by
  filter_upwards [prop_typical_bound_logb M 𝒢 hgap] with n hbd
  refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.2 (Nat.cast_nonneg n)))

/-- **Proposition: Typical sets are small.** Under `HasEntropyGap` and
`ε < Δg`, $|\mathcal{P}_{M,G}^n(\varepsilon)| / |\mathcal{G}(n)|$ is eventually bounded by
$2^{-n(\Delta g - \varepsilon)/2}$ and converges to $0$ as $n \to \infty$. -/
theorem prop_typical (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴))
    {ε Δg ρ : ℝ} (hgap : HasEntropyGap M 𝒢 ε Δg ρ) (hε_lt : ε < Δg) :
    (∀ᶠ n : ℕ in atTop,
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) ≤
        (2 : ℝ) ^ (-(n : ℝ) * ((Δg - ε) / 2))) ∧
    Tendsto (fun n : ℕ ↦
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ)) atTop (𝓝 0) := by
  set γ : ℝ := (Δg - ε) / 2
  have hlim_γ := tendsto_two_rpow_neg_mul_atTop (half_pos (sub_pos.2 hε_lt))
  have hρ_ev : ∀ᶠ n : ℕ in atTop, ρ⁻¹ ≤ (2 : ℝ) ^ ((n : ℝ) * γ) := by
    filter_upwards [hlim_γ (Iio_mem_nhds hgap.2.1)] with n hn_lt
    simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] using
      inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hn_lt.le
  have hexp_decay : ∀ᶠ n : ℕ in atTop,
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * γ) := by
    filter_upwards [prop_typical_bound M 𝒢 hgap, hρ_ev] with n hbd hρn
    rcases (𝒢 n).eq_empty_or_nonempty with hemp | hne_G
    · simp only [hemp, Finset.card_empty, CharP.cast_eq_zero, div_zero, neg_mul]
      positivity
    have hdiv : ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) ≤
        ρ⁻¹ * (2 : ℝ) ^ (-(n : ℝ) * (Δg - ε)) :=
      (div_le_iff₀ (Nat.cast_pos.2 (Finset.card_pos.2 hne_G))).2 (hbd.trans_eq (by ring))
    refine hdiv.trans
      ((mul_le_mul_of_nonneg_right hρn (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_)
    rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [γ]; ring
  exact ⟨hexp_decay, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_γ
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hexp_decay⟩

end EntropyGapAndTypicalSmallness

/-! ### 5. Over-Typical Set and Under-Typicality -/

section OverTypicalAndUnderTypical
variable {𝒴 : Type*} [Fintype 𝒴]

/-- Over-typical grammatical set $\mathcal{V}_M^n(\varepsilon) = \{\mathbf{y}_n \in
\mathcal{G}(n) : \Pr(\mathbf{y}_n) \neq 0 \land l_M(\mathbf{y}_n) \le h_M(\mathbf{y}_n) -
\varepsilon < g(n) - \varepsilon\}$. -/
def SequentialModel.overTypicalSet (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) : Finset (Fin n → 𝒴) :=
  𝒢.filter fun y ↦ M.prefixPMF n y ≠ 0 ∧ M.logPerplexity y ≤ M.empiricalEntropy y - ε ∧
    M.empiricalEntropy y - ε < grammaticalRate 𝒢 - ε
lemma SequentialModel.overTypicalSet_def (M : SequentialModel 𝒴) (n : ℕ) :
    (M.overTypicalSet (n := n)) = fun 𝒢 ε ↦ 𝒢.filter fun y ↦ M.prefixPMF n y ≠ 0 ∧
      M.logPerplexity y ≤ M.empiricalEntropy y - ε ∧
      M.empiricalEntropy y - ε < grammaticalRate 𝒢 - ε := by rfl
@[simp] lemma SequentialModel.mem_overTypicalSet_iff (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) (y : Fin n → 𝒴) :
    y ∈ M.overTypicalSet 𝒢 ε ↔ y ∈ 𝒢 ∧ M.prefixPMF n y ≠ 0 ∧
      M.logPerplexity y ≤ M.empiricalEntropy y - ε ∧
      M.empiricalEntropy y - ε < grammaticalRate 𝒢 - ε := by
  simp [overTypicalSet_def]
/-- Every string in `M.overTypicalSet 𝒢 ε` lies in `𝒢`. -/
theorem SequentialModel.overTypicalSet_subset (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (ε : ℝ) : M.overTypicalSet 𝒢 ε ⊆ 𝒢 :=
  fun _ hy ↦ ((M.mem_overTypicalSet_iff 𝒢 ε _).1 hy).1

/-- Exponential cardinality bound $|\mathcal{V}_M^n(\varepsilon)| \le |\mathcal{G}(n)|
2^{-n \varepsilon}$. -/
theorem prop_overtypical_bound (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ε : ℝ) : ((M.overTypicalSet 𝒢 ε).card : ℝ) ≤ (𝒢.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Finset.card_le_card (M.overTypicalSet_subset 𝒢 ε)
  · refine card_le_card_mul_two_rpow M hn (M.overTypicalSet_subset 𝒢 ε) ε fun y hy ↦ ?_
    obtain ⟨_, hpos, hl_le, h_lt⟩ := (M.mem_overTypicalSet_iff 𝒢 ε y).1 hy
    exact ⟨hpos, hl_le.trans h_lt.le⟩

/-- **Proposition: Over-typical sets are smaller still.** For any
$\varepsilon > 0$, $|\mathcal{V}_M^n(\varepsilon)| / |\mathcal{G}(n)| \le 2^{-n\varepsilon}$ for
every $n$ and converges to $0$ as $n \to \infty$. -/
theorem prop_overtypical (M : SequentialModel 𝒴) (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ n : ℕ, ((M.overTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ) * ε)) ∧
    Tendsto (fun n : ℕ ↦ ((M.overTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ))
      atTop (𝓝 0) := by
  have hbd (n : ℕ) : ((M.overTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ) * ε) := by
    rcases (𝒢 n).eq_empty_or_nonempty with hemp | hne_G
    · simp only [hemp, Finset.card_empty, CharP.cast_eq_zero, div_zero, neg_mul]
      positivity
    exact (div_le_iff₀ (Nat.cast_pos.2 (Finset.card_pos.2 hne_G))).2
      ((prop_overtypical_bound M (𝒢 n) ε).trans_eq (by ring))
  exact ⟨hbd, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_two_rpow_neg_mul_atTop hε)
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Filter.Eventually.of_forall hbd)⟩

/-- Under `HasEntropyGap` (`0 < ε < Δg`) and eventually nonempty $\mathcal{G}(n)$, almost all
grammatical strings are under-typical (`typical_sets.tex:91`). -/
theorem undertypical_fraction_tendsto_one [DecidableEq 𝒴] (M : SequentialModel 𝒴)
    (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴)) {ε Δg ρ : ℝ} (hgap : HasEntropyGap M 𝒢 ε Δg ρ)
    (hε : 0 < ε) (hε_lt : ε < Δg) (hne : ∀ᶠ n : ℕ in atTop, (𝒢 n).Nonempty) :
    Tendsto (fun n : ℕ ↦
      ((𝒢 n \ (M.purgedTypicalSet (𝒢 n) ε ∪ M.overTypicalSet (𝒢 n) ε)).card : ℝ) /
        ((𝒢 n).card : ℝ)) atTop (𝓝 1) := by
  have hlb_lim : Tendsto (fun n : ℕ ↦
      1 - (((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) +
        ((M.overTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((prop_typical M 𝒢 hgap hε_lt).2.add (prop_overtypical M 𝒢 hε).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hne] with n hne_G
    have hG_pos : (0 : ℝ) < ((𝒢 n).card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hne_G)
    have hsub := Finset.union_subset (M.purgedTypicalSet_subset (𝒢 n) ε)
      (M.overTypicalSet_subset (𝒢 n) ε)
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), sub_div,
      div_self hG_pos.ne']
    have hunion : ((M.purgedTypicalSet (𝒢 n) ε ∪ M.overTypicalSet (𝒢 n) ε).card : ℝ) /
        ((𝒢 n).card : ℝ) ≤ ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) +
          ((M.overTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) hG_pos.le
    linarith
  · filter_upwards with n
    rcases (𝒢 n).eq_empty_or_nonempty with hemp | hne_G; · simp [hemp]
    exact (div_le_one (Nat.cast_pos.2 (Finset.card_pos.2 hne_G))).2
      (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset))

/-- Positive-rate version of `undertypical_fraction_tendsto_one` assuming `g(n) ≥ g_min > 0`. -/
theorem undertypical_fraction_tendsto_one_of_rate [DecidableEq 𝒴] (M : SequentialModel 𝒴)
    (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴)) {ε Δg ρ gmin : ℝ} (hgap : HasEntropyGap M 𝒢 ε Δg ρ)
    (hε : 0 < ε) (hε_lt : ε < Δg) (hgmin : 0 < gmin)
    (hrate : ∀ᶠ n : ℕ in atTop, gmin ≤ grammaticalRate (𝒢 n)) :
    Tendsto (fun n : ℕ ↦
      ((𝒢 n \ (M.purgedTypicalSet (𝒢 n) ε ∪ M.overTypicalSet (𝒢 n) ε)).card : ℝ) /
        ((𝒢 n).card : ℝ)) atTop (𝓝 1) :=
  undertypical_fraction_tendsto_one M 𝒢 hgap hε hε_lt
    (hrate.mono fun _ hn ↦ nonempty_of_pos_grammaticalRate (lt_of_lt_of_le hgmin hn))

end OverTypicalAndUnderTypical

end Papers.arxiv_2405_13798

end
