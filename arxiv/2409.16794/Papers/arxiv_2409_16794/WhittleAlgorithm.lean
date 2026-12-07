module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, Amira
   Alloum, Touraj Soleymani, "Optimal Denial-of-Service Attacks Against Partially-Observable
   Real-Time Monitoring Systems", arXiv:2409.16794 (v2), https://arxiv.org/abs/2409.16794.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16794.WhittleIndex

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Theorem 2 Causal Optimality Synthesis, Theorem 3 Whittle Index, and Algorithm 1

This module completes the single-source and Whittle-index analysis under standard Lean axioms
(`main.tex`, `arXiv:2409.16794v2`, Sections 2.4 and 3.3):

* **Theorem 2 causal synthesis** (`theo:expression_threshold_policy_in_function_lambda`,
  `theo:threshold_policy`): synthesizes the Bellman optimality equation (`BellmanThreshold`), the
  three-regime intersection characterization (`SingleSourceOptimal`), and the Bellman-intersection
  bridge (`WhittleIndex`) to prove optimality of `thresholdPolicy (optimalThreshold p q r lam)`
  over all causal jamming policies and explicit three-regime causal corollaries.
* **Theorem 3** (`theo:Whittle_index_expressions`): establishes that the
  Whittle index of state `k` equals `intersectionLambda p q r k` (and its closed form
  `intersectionLambdaClosedForm p q r k`) for both `passiveStates p q r` and
  `strictPassiveStates p q r`, together with strict monotonicity, positivity, convergence to
  `intersectionLambdaTop p q r`, and strict boundedness below `intersectionLambdaTop p q r`.
* **Algorithm 1 & Lemma 5**: formalizes the general
  iterative Whittle index algorithm (`whittleAlgStep`, `whittleAlgNext`, `whittleAlgThreshold`,
  `whittleAlgValue`, and half-open interval selector `repairedWhittleAlg`), proves general strict
  monotonicity and exact agreement with `whittleIndex (thresholdPassiveSet s d)`, specializes to
  `(avgEAoII p q r, avgActiveTime p q)` (`n_j = j`, `W_j = intersectionLambda p q r j`), and
  formalizes the literal source variants (`paperLiteralStep2IndexSet`,
  `paperClosedIntervalWhittleAlg`) documenting the two Algorithm 1 discrepancies.

## Main declarations

* `Papers.arxiv_2409_16794.thresholdPolicy_coe_passive_iff_eaoii_lt`,
  `Papers.arxiv_2409_16794.thresholdPolicy_coe_active_iff_eaoii_ge`,
  `Papers.arxiv_2409_16794.avgCausalReward_le_optimalThreshold`,
  `Papers.arxiv_2409_16794.optimalThreshold_regime_one`,
  `Papers.arxiv_2409_16794.optimalThreshold_regime_two`,
  `Papers.arxiv_2409_16794.optimalThreshold_regime_three`: Theorem 2 causal synthesis.
* `Papers.arxiv_2409_16794.whittleIndex_passiveStates_isLeast`,
  `Papers.arxiv_2409_16794.whittleIndex_eq_intersectionLambda`,
  `Papers.arxiv_2409_16794.whittleIndex_strictPassiveStates_eq`,
  `Papers.arxiv_2409_16794.whittleIndex_eq_closedForm`,
  `Papers.arxiv_2409_16794.whittleIndex_strictMono`,
  `Papers.arxiv_2409_16794.whittleIndex_pos`,
  `Papers.arxiv_2409_16794.tendsto_whittleIndex`,
  `Papers.arxiv_2409_16794.whittleIndex_lt_top`: Theorem 3 closed-form Whittle index.
* `Papers.arxiv_2409_16794.whittleAlgStep`, `Papers.arxiv_2409_16794.whittleAlgNext`,
  `Papers.arxiv_2409_16794.whittleAlgThreshold`,
  `Papers.arxiv_2409_16794.whittleAlgValue`, `Papers.arxiv_2409_16794.repairedWhittleAlg`,
  `Papers.arxiv_2409_16794.whittleAlgThreshold_strictMono`,
  `Papers.arxiv_2409_16794.whittleAlgValue_strictMono`,
  `Papers.arxiv_2409_16794.repairedWhittleAlg_eq_whittleIndex`: general Algorithm 1 & Lemma 5.
* `Papers.arxiv_2409_16794.whittleAlgThreshold_eaoii_eq`,
  `Papers.arxiv_2409_16794.whittleAlgValue_eaoii_eq`,
  `Papers.arxiv_2409_16794.repairedWhittleAlg_eaoii_eq`,
  `Papers.arxiv_2409_16794.repairedWhittleAlg_eaoii_eq_intersectionLambda`:
  EAoII specialization.
* `Papers.arxiv_2409_16794.paperLiteralStep2IndexSet`,
  `Papers.arxiv_2409_16794.paperStep2_zero_denom_eq_zero`,
  `Papers.arxiv_2409_16794.paperClosedIntervalWhittleAlg`,
  `Papers.arxiv_2409_16794.paperClosedIntervalWhittleAlg_eaoii_apply_zero`,
  `Papers.arxiv_2409_16794.paperClosedIntervalWhittleAlg_eaoii_apply_succ`,
  `Papers.arxiv_2409_16794.paperClosedIntervalWhittleAlg_eaoii_succ`: literal Algorithm 1
  variants and off-by-one discrepancy verification.

## Source correspondence

* `main.tex` (`arXiv:2409.16794v2`):
  * Section 2.4:
    `avgCausalReward_le_optimalThreshold`, `optimalThreshold_regime_one`,
    `optimalThreshold_regime_two`, `optimalThreshold_regime_three`.
  * Section 3.3:
    `whittleIndex_eq_intersectionLambda`, `whittleIndex_eq_closedForm`,
    `repairedWhittleAlg_eq_whittleIndex`, `repairedWhittleAlg_eaoii_eq`.

## Formalization Notes

* In Algorithm 1 (`\label{euclid}`, `main.tex:645`), Step 2 takes the infimum over `n ∈ ℕ` rather
  than `n ∈ ℕ \ {0}`, which includes `n = 0` where the denominator `d̄_0 - d̄_0 = 0` vanishes
  (`paperLiteralStep2IndexSet`, `paperStep2_zero_denom_eq_zero`).
* In Algorithm 1 (`main.tex:647,653`), Steps 4 and 10 assign `W_0` on `k ≤ n_1` and `W_j` on
  `n_j < k ≤ n_{j+1}` rather than the half-open intervals `n_j ≤ k < n_{j+1}`; on the EAoII
  system (`n_j = j`) this shifts every nonzero state by `-1`, outputting
  `intersectionLambda p q r k < whittleIndex (passiveStates p q r) (k + 1)` at `k + 1`
  (`paperClosedIntervalWhittleAlg_eaoii_succ`).
-/

public section

namespace Papers.arxiv_2409_16794

open ProbabilityTheory Filter
open scoped Topology

section Theorem2CausalSynthesis

/-- Below a finite threshold `n : ℕ`, `thresholdPolicy (n : ℕ∞) k = false` iff `s_k < s_n`. -/
theorem thresholdPolicy_coe_passive_iff_eaoii_lt {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2)
    (n k : ℕ) :
    thresholdPolicy (n : ℕ∞) k = false ↔ eaoii r k < eaoii r n := by
  rw [thresholdPolicy_coe, decide_eq_false_iff_not, not_le,
    (eaoii_strictMono hr₀ hr₁).lt_iff_lt]

/-- At or above a finite threshold `n : ℕ`, `thresholdPolicy (n : ℕ∞) k = true` iff
`s_n ≤ s_k`. -/
theorem thresholdPolicy_coe_active_iff_eaoii_ge {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2)
    (n k : ℕ) :
    thresholdPolicy (n : ℕ∞) k = true ↔ eaoii r n ≤ eaoii r k := by
  rw [thresholdPolicy_coe, decide_eq_true_eq, (eaoii_strictMono hr₀ hr₁).le_iff_le]

/-- Theorem 2 causal optimality synthesis: for any causal jamming policy `φ` and initial state
`k₀`, `thresholdPolicy (optimalThreshold p q r lam)` maximizes `avgCausalReward`. -/
theorem avgCausalReward_le_optimalThreshold {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ)
    (φ : CausalJammingPolicy) [∀ t, IsMarkovKernel (φ t)] (k₀ : ℕ) :
    avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam φ k₀ ≤
      avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
        (stationaryCausalPolicy (thresholdPolicy (optimalThreshold p q r lam))) k₀ := by
  rw [avgCausalReward_threshold_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam _ k₀,
    ← bellmanThreshold_eq_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam,
    ← bellmanGain_eq_thresholdSteady hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam]
  exact avgCausalReward_le_bellmanGain hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam φ k₀

/-- Theorem 2, regime (i): when `lam ≤ intersectionLambda p q r 0`, `optimalThreshold = 0` and the
always-jam policy `thresholdPolicy 0` is optimal over all causal jamming policies. -/
theorem optimalThreshold_regime_one {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : lam ≤ intersectionLambda p q r 0) :
    optimalThreshold p q r lam = 0 ∧
      ∀ (φ : CausalJammingPolicy) [∀ t, IsMarkovKernel (φ t)] (k₀ : ℕ),
        avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam φ k₀ ≤
          avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
            (stationaryCausalPolicy (thresholdPolicy 0)) k₀ := by
  have hopt : optimalThreshold p q r lam = 0 := optimalThreshold_of_le_zero hlam
  refine ⟨hopt, fun φ _ k₀ ↦ ?_⟩
  rw [← hopt]
  exact avgCausalReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam φ k₀

/-- Theorem 2, regime (ii): when `intersectionLambda p q r n < lam ≤ intersectionLambda ...`,
`optimalThreshold = n + 1` and `thresholdPolicy (n + 1)` is optimal over all causal policies. -/
theorem optimalThreshold_regime_two {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ} {n : ℕ}
    (hgt : intersectionLambda p q r n < lam)
    (hle : lam ≤ intersectionLambda p q r (n + 1)) :
    optimalThreshold p q r lam = ((n + 1 : ℕ) : ℕ∞) ∧
      ∀ (φ : CausalJammingPolicy) [∀ t, IsMarkovKernel (φ t)] (k₀ : ℕ),
        avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam φ k₀ ≤
          avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
            (stationaryCausalPolicy (thresholdPolicy ((n + 1 : ℕ) : ℕ∞))) k₀ := by
  have hopt : optimalThreshold p q r lam = ((n + 1 : ℕ) : ℕ∞) :=
    optimalThreshold_of_mem_Ioc hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hgt hle
  refine ⟨hopt, fun φ _ k₀ ↦ ?_⟩
  rw [← hopt]
  exact avgCausalReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam φ k₀

/-- Theorem 2, regime (iii): when `intersectionLambdaTop p q r ≤ lam`, `optimalThreshold = ⊤`
and the never-jam policy `thresholdPolicy ⊤` is optimal over all causal jamming policies. -/
theorem optimalThreshold_regime_three {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) {lam : ℝ}
    (hlam : intersectionLambdaTop p q r ≤ lam) :
    optimalThreshold p q r lam = ⊤ ∧
      ∀ (φ : CausalJammingPolicy) [∀ t, IsMarkovKernel (φ t)] (k₀ : ℕ),
        avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam φ k₀ ≤
          avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam
            (stationaryCausalPolicy (thresholdPolicy ⊤)) k₀ := by
  have hopt : optimalThreshold p q r lam = ⊤ :=
    optimalThreshold_of_ge_top hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hlam
  refine ⟨hopt, fun φ _ k₀ ↦ ?_⟩
  rw [← hopt]
  exact avgCausalReward_le_optimalThreshold hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ lam φ k₀

end Theorem2CausalSynthesis

section WhittleIndexExpressions

/-- The passive-threshold set `{W : ℝ | k ∈ passiveStates p q r W}` attains its minimum at
`intersectionLambda p q r k`. -/
theorem whittleIndex_passiveStates_isLeast {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    IsLeast {W : ℝ | k ∈ passiveStates p q r W} (intersectionLambda p q r k) := by
  refine ⟨(mem_passiveStates_iff hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ _ k).mpr le_rfl, fun W hW ↦ ?_⟩
  exact (mem_passiveStates_iff hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k).mp hW

/-- Theorem 3 (`theo:Whittle_index_expressions`): the Whittle index of `passiveStates p q r` at
state `k` equals `intersectionLambda p q r k`. -/
theorem whittleIndex_eq_intersectionLambda {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    whittleIndex (passiveStates p q r) k = intersectionLambda p q r k := by
  rw [whittleIndex_apply]
  exact (whittleIndex_passiveStates_isLeast hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k).csInf_eq

/-- Theorem 3 for `strictPassiveStates p q r`: the infimum of `{W | k ∈ strictPassiveStates ...}`
also equals `intersectionLambda p q r k`. -/
theorem whittleIndex_strictPassiveStates_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    whittleIndex (strictPassiveStates p q r) k = intersectionLambda p q r k := by
  have hset :
      {W : ℝ | k ∈ strictPassiveStates p q r W} = Set.Ioi (intersectionLambda p q r k) := by
    ext W
    exact mem_strictPassiveStates_iff hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ W k
  rw [whittleIndex_apply, hset, csInf_Ioi]

/-- Theorem 3: closed-form expression for `whittleIndex`. -/
theorem whittleIndex_eq_closedForm {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    whittleIndex (passiveStates p q r) k = intersectionLambdaClosedForm p q r k := by
  rw [whittleIndex_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k,
    intersectionLambda_eq_closedForm hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k]

/-- Strict monotonicity of the Whittle index `k ↦ whittleIndex (passiveStates p q r) k`. -/
theorem whittleIndex_strictMono {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    StrictMono (whittleIndex (passiveStates p q r)) := by
  intro i j hij
  rw [whittleIndex_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ i,
    whittleIndex_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ j]
  exact intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hij

/-- Strict positivity of `whittleIndex (passiveStates p q r) k` for every `k : ℕ`. -/
theorem whittleIndex_pos {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) : 0 < whittleIndex (passiveStates p q r) k := by
  rw [whittleIndex_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k]
  exact intersectionLambda_pos hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k

/-- Convergence of `whittleIndex (passiveStates p q r) k` to `intersectionLambdaTop p q r`. -/
theorem tendsto_whittleIndex {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    Tendsto (whittleIndex (passiveStates p q r)) atTop (𝓝 (intersectionLambdaTop p q r)) :=
  (tendsto_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁).congr fun k ↦
    (whittleIndex_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k).symm

/-- Every state Whittle index lies strictly below `intersectionLambdaTop p q r`. -/
theorem whittleIndex_lt_top {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    whittleIndex (passiveStates p q r) k < intersectionLambdaTop p q r := by
  rw [whittleIndex_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k]
  exact intersectionLambda_lt_top hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k

end WhittleIndexExpressions

section Algorithm1AndLemma5

/-- Step 2 / Step 8 infimum quotient in Algorithm 1 starting from threshold `k : ℕ`, restricted
strictly to `n > k` so the denominator `d n - d k` does not vanish. -/
noncomputable def whittleAlgStep (s d : ℕ∞ → ℝ) (k : ℕ) : ℝ :=
  sInf
    { qv : ℝ | ∃ n : ℕ, k < n ∧
      qv = (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) }

/-- Definitional formula for `whittleAlgStep`. -/
lemma whittleAlgStep_def (s d : ℕ∞ → ℝ) :
    whittleAlgStep s d = fun k ↦
      sInf
        { qv : ℝ | ∃ n : ℕ, k < n ∧
          qv = (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) } := by
  rfl

/-- Pointwise evaluation of `whittleAlgStep`. -/
@[simp, grind =]
lemma whittleAlgStep_apply (s d : ℕ∞ → ℝ) (k : ℕ) :
    whittleAlgStep s d k =
      sInf
        { qv : ℝ | ∃ n : ℕ, k < n ∧
          qv = (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) } := by
  rfl

/-- Step 3 / Step 9 largest minimizer `n_{j+1}` of the quotient in `whittleAlgStep s d k`. -/
noncomputable def whittleAlgNext (s d : ℕ∞ → ℝ) (k : ℕ) : ℕ :=
  sSup
    { n : ℕ | k < n ∧
      (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k }

/-- Definitional formula for `whittleAlgNext`. -/
lemma whittleAlgNext_def (s d : ℕ∞ → ℝ) :
    whittleAlgNext s d = fun k ↦
      sSup
        { n : ℕ | k < n ∧
          (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k } := by
  rfl

/-- Pointwise evaluation of `whittleAlgNext`. -/
@[simp, grind =]
lemma whittleAlgNext_apply (s d : ℕ∞ → ℝ) (k : ℕ) :
    whittleAlgNext s d k =
      sSup
        { n : ℕ | k < n ∧
          (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k } := by
  rfl

/-- Recursive threshold sequence `n_j` generated by Algorithm 1 starting at `n_0 = 0`. -/
noncomputable def whittleAlgThreshold (s d : ℕ∞ → ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => whittleAlgNext s d (whittleAlgThreshold s d j)

/-- Base value `n_0 = 0` of `whittleAlgThreshold`. -/
@[simp, grind =]
lemma whittleAlgThreshold_zero (s d : ℕ∞ → ℝ) : whittleAlgThreshold s d 0 = 0 := by
  rfl

/-- Recurrence relation `n_{j+1} = whittleAlgNext s d n_j` for `whittleAlgThreshold`. -/
@[simp, grind =]
lemma whittleAlgThreshold_succ (s d : ℕ∞ → ℝ) (j : ℕ) :
    whittleAlgThreshold s d (j + 1) = whittleAlgNext s d (whittleAlgThreshold s d j) := by
  rfl

/-- Iterative index values `W_j = whittleAlgStep s d n_j` produced by Algorithm 1. -/
noncomputable def whittleAlgValue (s d : ℕ∞ → ℝ) (j : ℕ) : ℝ :=
  whittleAlgStep s d (whittleAlgThreshold s d j)

/-- Definitional formula for `whittleAlgValue`. -/
lemma whittleAlgValue_def (s d : ℕ∞ → ℝ) :
    whittleAlgValue s d = fun j ↦ whittleAlgStep s d (whittleAlgThreshold s d j) := by
  rfl

/-- Pointwise evaluation of `whittleAlgValue`. -/
@[simp, grind =]
lemma whittleAlgValue_apply (s d : ℕ∞ → ℝ) (j : ℕ) :
    whittleAlgValue s d j = whittleAlgStep s d (whittleAlgThreshold s d j) := by
  rfl

/-- Repaired Algorithm 1 selector assigning `W_j` on the half-open interval
`n_j ≤ k < n_{j+1}`. -/
noncomputable def repairedWhittleAlg (s d : ℕ∞ → ℝ) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ j : ℕ, k < whittleAlgThreshold s d (j + 1) then
    whittleAlgValue s d (Nat.find h)
  else 0

/-- Evaluation of `repairedWhittleAlg` at the first index `j` satisfying `k < n_{j+1}`. -/
theorem repairedWhittleAlg_eq_of_first {s d : ℕ∞ → ℝ} {j k : ℕ}
    (hhi : k < whittleAlgThreshold s d (j + 1))
    (hmin : ∀ m : ℕ, m < j → whittleAlgThreshold s d (m + 1) ≤ k) :
    repairedWhittleAlg s d k = whittleAlgValue s d j := by
  classical
  have hex : ∃ m : ℕ, k < whittleAlgThreshold s d (m + 1) := ⟨j, hhi⟩
  dsimp only [repairedWhittleAlg]
  rw [dite_eq_left hex]
  congr 1
  refine le_antisymm (Nat.find_le hhi) ?_
  by_contra hlt
  exact not_lt_of_ge (hmin _ (lt_of_not_ge hlt)) (Nat.find_spec hex)

/-- Evaluation of `repairedWhittleAlg` on the half-open interval `[n_j, n_{j+1})` when
`whittleAlgThreshold s d` is strictly increasing. -/
theorem repairedWhittleAlg_eq_of_mem_Ico {s d : ℕ∞ → ℝ}
    (hmono : StrictMono (whittleAlgThreshold s d)) {j k : ℕ}
    (hlo : whittleAlgThreshold s d j ≤ k) (hhi : k < whittleAlgThreshold s d (j + 1)) :
    repairedWhittleAlg s d k = whittleAlgValue s d j :=
  repairedWhittleAlg_eq_of_first hhi fun _ hm ↦
    (hmono.monotone (Nat.succ_le_of_lt hm)).trans hlo

/-- Fallback value `0` of `repairedWhittleAlg` when no threshold exceeds `k`. -/
theorem repairedWhittleAlg_eq_zero_of_not_exists {s d : ℕ∞ → ℝ} {k : ℕ}
    (hnot : ¬ ∃ j : ℕ, k < whittleAlgThreshold s d (j + 1)) :
    repairedWhittleAlg s d k = 0 := by
  classical
  dsimp only [repairedWhittleAlg]
  exact dite_eq_right hnot

private lemma whittleAlgNext_spec {s d : ℕ∞ → ℝ} {k : ℕ}
    (hmin_k :
      (∃ n : ℕ, k < n ∧ ∀ m : ℕ, k < m →
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) ≤
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) ∧
      BddAbove { n : ℕ | k < n ∧
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k }) :
    k < whittleAlgNext s d k ∧
      (s ((whittleAlgNext s d k : ℕ) : ℕ∞) - s (k : ℕ∞)) /
          (d ((whittleAlgNext s d k : ℕ) : ℕ∞) - d (k : ℕ∞)) =
        whittleAlgStep s d k ∧
      (∀ m : ℕ, k < m →
        whittleAlgStep s d k ≤
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) ∧
      (∀ m : ℕ, whittleAlgNext s d k < m →
        whittleAlgStep s d k <
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) := by
  obtain ⟨⟨n₀, hkn₀, hn₀⟩, hbdd⟩ := hmin_k
  let S : Set ℝ :=
    { qv : ℝ | ∃ n : ℕ, k < n ∧
      qv = (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) }
  have hleast :
      IsLeast S ((s (n₀ : ℕ∞) - s (k : ℕ∞)) / (d (n₀ : ℕ∞) - d (k : ℕ∞))) := by
    refine ⟨⟨n₀, hkn₀, rfl⟩, ?_⟩
    rintro qv ⟨m, hkm, rfl⟩
    exact hn₀ m hkm
  have hstep :
      whittleAlgStep s d k =
        (s (n₀ : ℕ∞) - s (k : ℕ∞)) / (d (n₀ : ℕ∞) - d (k : ℕ∞)) := by
    rw [whittleAlgStep_apply]
    exact hleast.csInf_eq
  let M : Set ℕ :=
    { n : ℕ | k < n ∧
      (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k }
  have hne : M.Nonempty := ⟨n₀, hkn₀, hstep.symm⟩
  have hmem : whittleAlgNext s d k ∈ M := by
    rw [whittleAlgNext_apply]
    exact Nat.sSup_mem hne hbdd
  refine ⟨hmem.1, hmem.2, fun m hkm ↦ hstep ▸ hn₀ m hkm, fun m hnm ↦ ?_⟩
  have hkm : k < m := lt_trans hmem.1 hnm
  refine lt_of_le_of_ne (hstep ▸ hn₀ m hkm) (fun heq ↦ ?_)
  have hmM : m ∈ M := ⟨hkm, heq.symm⟩
  exact not_lt_of_ge (le_csSup hbdd hmM) hnm

/-- Strict monotonicity of the threshold sequence `whittleAlgThreshold s d`. -/
theorem whittleAlgThreshold_strictMono {s d : ℕ∞ → ℝ}
    (hmin : ∀ k : ℕ,
      (∃ n : ℕ, k < n ∧ ∀ m : ℕ, k < m →
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) ≤
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) ∧
      BddAbove { n : ℕ | k < n ∧
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k }) :
    StrictMono (whittleAlgThreshold s d) :=
  strictMono_nat_of_lt_succ fun j ↦
    (whittleAlgNext_spec (hmin (whittleAlgThreshold s d j))).1

private lemma whittleAlgStep_lt_next {s d : ℕ∞ → ℝ} (hd : StrictAnti d)
    (hmin : ∀ k : ℕ,
      (∃ n : ℕ, k < n ∧ ∀ m : ℕ, k < m →
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) ≤
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) ∧
      BddAbove { n : ℕ | k < n ∧
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k })
    (k : ℕ) :
    whittleAlgStep s d k < whittleAlgStep s d (whittleAlgNext s d k) := by
  let n' := whittleAlgNext s d k
  let m' := whittleAlgNext s d n'
  let W := whittleAlgStep s d k
  obtain ⟨hk_n', hq_kn', _, hgt_k⟩ := whittleAlgNext_spec (hmin k)
  obtain ⟨hn'_m', hq_n'm', _, _⟩ := whittleAlgNext_spec (hmin n')
  have hk_m' : k < m' := lt_trans hk_n' hn'_m'
  have hlt := hgt_k m' hn'_m'
  have hd_kn' : d (n' : ℕ∞) - d (k : ℕ∞) < 0 := sub_neg.mpr (hd (Nat.cast_lt.mpr hk_n'))
  have hd_n'm' : d (m' : ℕ∞) - d (n' : ℕ∞) < 0 := sub_neg.mpr (hd (Nat.cast_lt.mpr hn'_m'))
  have hd_km' : d (m' : ℕ∞) - d (k : ℕ∞) < 0 := sub_neg.mpr (hd (Nat.cast_lt.mpr hk_m'))
  have hsn : s (n' : ℕ∞) - s (k : ℕ∞) = W * (d (n' : ℕ∞) - d (k : ℕ∞)) :=
    ((eq_div_iff hd_kn'.ne).mp hq_kn'.symm).symm
  have hsm_mul :
      s (m' : ℕ∞) - s (k : ℕ∞) < W * (d (m' : ℕ∞) - d (k : ℕ∞)) := by
    have h := mul_lt_mul_of_neg_right hlt hd_km'
    rwa [div_mul_cancel₀ _ hd_km'.ne] at h
  have hdiff : s (m' : ℕ∞) - s (n' : ℕ∞) < W * (d (m' : ℕ∞) - d (n' : ℕ∞)) := by
    linarith
  have hdiv := mul_lt_mul_of_neg_right hdiff (inv_lt_zero.mpr hd_n'm')
  rw [mul_assoc, mul_inv_cancel₀ hd_n'm'.ne, mul_one, ← div_eq_mul_inv] at hdiv
  exact hdiv.trans_eq hq_n'm'

/-- Strict monotonicity of the index sequence `whittleAlgValue s d`. -/
theorem whittleAlgValue_strictMono {s d : ℕ∞ → ℝ} (hd : StrictAnti d)
    (hmin : ∀ k : ℕ,
      (∃ n : ℕ, k < n ∧ ∀ m : ℕ, k < m →
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) ≤
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) ∧
      BddAbove { n : ℕ | k < n ∧
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k }) :
    StrictMono (whittleAlgValue s d) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [whittleAlgValue_apply, whittleAlgValue_apply, whittleAlgThreshold_succ]
    exact whittleAlgStep_lt_next hd hmin (whittleAlgThreshold s d j)

private lemma whittleAlgThreshold_coe_max {s d : ℕ∞ → ℝ} (hd : StrictAnti d)
    (hmin : ∀ k : ℕ,
      (∃ n : ℕ, k < n ∧ ∀ m : ℕ, k < m →
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) ≤
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) ∧
      BddAbove { n : ℕ | k < n ∧
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k })
    (j m₀ : ℕ) :
    s (m₀ : ℕ∞) - whittleAlgValue s d j * d (m₀ : ℕ∞) ≤
      s (whittleAlgThreshold s d j : ℕ∞) -
        whittleAlgValue s d j * d (whittleAlgThreshold s d j : ℕ∞) := by
  induction j generalizing m₀ with
  | zero =>
    rw [whittleAlgThreshold_zero]
    rcases Nat.eq_zero_or_pos m₀ with rfl | hm₀
    · exact le_rfl
    · have hle := (whittleAlgNext_spec (hmin 0)).2.2.1 m₀ hm₀
      have hd_lt : d (m₀ : ℕ∞) - d ((0 : ℕ) : ℕ∞) < 0 := sub_neg.mpr (hd (Nat.cast_lt.mpr hm₀))
      have hmul := mul_le_mul_of_nonpos_right hle hd_lt.le
      rw [div_mul_cancel₀ _ hd_lt.ne, ← whittleAlgThreshold_zero s d,
        ← whittleAlgValue_apply s d 0, whittleAlgThreshold_zero] at hmul
      linarith
  | succ j ih =>
    let n := whittleAlgThreshold s d j
    let n' := whittleAlgThreshold s d (j + 1)
    let W := whittleAlgValue s d j
    let W' := whittleAlgValue s d (j + 1)
    rcases lt_trichotomy m₀ n' with hlt | rfl | hgt
    · have h_ih := ih m₀
      have h_eq_quot := (whittleAlgNext_spec (hmin n)).2.1
      have hn_lt : n < n' := (whittleAlgNext_spec (hmin n)).1
      have hd_nn' : d (n' : ℕ∞) - d (n : ℕ∞) < 0 := sub_neg.mpr (hd (Nat.cast_lt.mpr hn_lt))
      have h_eq : s (n : ℕ∞) - W * d (n : ℕ∞) = s (n' : ℕ∞) - W * d (n' : ℕ∞) := by
        have hmul := ((eq_div_iff hd_nn'.ne).mp h_eq_quot.symm).symm
        rw [← whittleAlgThreshold_succ s d j, ← whittleAlgValue_apply s d j] at hmul
        change s (n' : ℕ∞) - s (n : ℕ∞) = W * (d (n' : ℕ∞) - d (n : ℕ∞)) at hmul
        linarith
      have hW_lt : W < W' := whittleAlgValue_strictMono hd hmin (Nat.lt_succ_self j)
      have hd_mn' : d (n' : ℕ∞) < d (m₀ : ℕ∞) := hd (Nat.cast_lt.mpr hlt)
      have hprod : 0 ≤ (W' - W) * (d (m₀ : ℕ∞) - d (n' : ℕ∞)) :=
        mul_nonneg (sub_pos.mpr hW_lt).le (sub_pos.mpr hd_mn').le
      change s (m₀ : ℕ∞) - W' * d (m₀ : ℕ∞) ≤ s (n' : ℕ∞) - W' * d (n' : ℕ∞)
      linarith
    · exact le_rfl
    · have hle := (whittleAlgNext_spec (hmin n')).2.2.1 m₀ hgt
      have hd_lt : d (m₀ : ℕ∞) - d (n' : ℕ∞) < 0 := sub_neg.mpr (hd (Nat.cast_lt.mpr hgt))
      have hmul := mul_le_mul_of_nonpos_right hle hd_lt.le
      rw [div_mul_cancel₀ _ hd_lt.ne] at hmul
      have hW' : whittleAlgStep s d n' = W' := by
        dsimp only [W', n']
        rw [whittleAlgValue_apply]
      rw [hW'] at hmul
      change s (m₀ : ℕ∞) - W' * d (m₀ : ℕ∞) ≤ s (n' : ℕ∞) - W' * d (n' : ℕ∞)
      linarith

private lemma whittleAlgThreshold_max {s d : ℕ∞ → ℝ} (hd : StrictAnti d)
    (hs_lim : Tendsto (fun n : ℕ ↦ s (n : ℕ∞)) atTop (𝓝 (s ⊤)))
    (hd_lim : Tendsto (fun n : ℕ ↦ d (n : ℕ∞)) atTop (𝓝 (d ⊤)))
    (hmin : ∀ k : ℕ,
      (∃ n : ℕ, k < n ∧ ∀ m : ℕ, k < m →
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) ≤
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) ∧
      BddAbove { n : ℕ | k < n ∧
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k })
    (j : ℕ) (m : ℕ∞) :
    s m - whittleAlgValue s d j * d m ≤
      s (whittleAlgThreshold s d j : ℕ∞) -
        whittleAlgValue s d j * d (whittleAlgThreshold s d j : ℕ∞) := by
  cases m with
  | coe m₀ => exact whittleAlgThreshold_coe_max hd hmin j m₀
  | top =>
    have hlim :
        Tendsto (fun m₀ : ℕ ↦ s (m₀ : ℕ∞) - whittleAlgValue s d j * d (m₀ : ℕ∞)) atTop
          (𝓝 (s ⊤ - whittleAlgValue s d j * d ⊤)) :=
      hs_lim.sub (tendsto_const_nhds.mul hd_lim)
    exact le_of_tendsto' hlim fun m₀ ↦ whittleAlgThreshold_coe_max hd hmin j m₀

/-- Lemma 5 (`rem:WI_exp_alg`, general formulation): for any `s d : ℕ∞ → ℝ` with strictly
decreasing `d`, limits `s (n : ℕ∞) → s ⊤`, `d (n : ℕ∞) → d ⊤`, and well-posed bounded minimizers,
`repairedWhittleAlg s d k` equals `whittleIndex (thresholdPassiveSet s d) k` for every `k`. -/
theorem repairedWhittleAlg_eq_whittleIndex {s d : ℕ∞ → ℝ} (hd : StrictAnti d)
    (hs_lim : Tendsto (fun n : ℕ ↦ s (n : ℕ∞)) atTop (𝓝 (s ⊤)))
    (hd_lim : Tendsto (fun n : ℕ ↦ d (n : ℕ∞)) atTop (𝓝 (d ⊤)))
    (hmin : ∀ k : ℕ,
      (∃ n : ℕ, k < n ∧ ∀ m : ℕ, k < m →
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) ≤
          (s (m : ℕ∞) - s (k : ℕ∞)) / (d (m : ℕ∞) - d (k : ℕ∞))) ∧
      BddAbove { n : ℕ | k < n ∧
        (s (n : ℕ∞) - s (k : ℕ∞)) / (d (n : ℕ∞) - d (k : ℕ∞)) = whittleAlgStep s d k })
    (k : ℕ) :
    repairedWhittleAlg s d k = whittleIndex (thresholdPassiveSet s d) k := by
  classical
  have hmono := whittleAlgThreshold_strictMono hmin
  have hex : ∃ j : ℕ, k < whittleAlgThreshold s d (j + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hmono.id_le (k + 1))⟩
  let j := Nat.find hex
  have hhi : k < whittleAlgThreshold s d (j + 1) := Nat.find_spec hex
  have hlo : whittleAlgThreshold s d j ≤ k := by
    rcases eq_or_ne j 0 with hj0 | hjne
    · rw [hj0, whittleAlgThreshold_zero]; exact Nat.zero_le k
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjne
      rw [hm]
      exact not_lt.mp (Nat.find_min hex (show m < j by omega))
  have hrep : repairedWhittleAlg s d k = whittleAlgValue s d j :=
    repairedWhittleAlg_eq_of_mem_Ico hmono hlo hhi
  let n := whittleAlgThreshold s d j
  let n' := whittleAlgThreshold s d (j + 1)
  let Wj := whittleAlgValue s d j
  have hleast : IsLeast { W : ℝ | k ∈ thresholdPassiveSet s d W } Wj := by
    refine ⟨?_, ?_⟩
    · rw [Set.mem_ofPred_eq, mem_thresholdPassiveSet]
      refine ⟨(n' : ℕ∞), fun m ↦ ?_, Nat.cast_lt.mpr hhi⟩
      have hmax := whittleAlgThreshold_max hd hs_lim hd_lim hmin j m
      have h_eq_quot := (whittleAlgNext_spec (hmin n)).2.1
      have hn_lt : n < n' := (whittleAlgNext_spec (hmin n)).1
      have hd_nn' : d (n' : ℕ∞) - d (n : ℕ∞) < 0 := sub_neg.mpr (hd (Nat.cast_lt.mpr hn_lt))
      have h_eq : s (n : ℕ∞) - Wj * d (n : ℕ∞) = s (n' : ℕ∞) - Wj * d (n' : ℕ∞) := by
        have hmul := ((eq_div_iff hd_nn'.ne).mp h_eq_quot.symm).symm
        rw [← whittleAlgThreshold_succ s d j, ← whittleAlgValue_apply s d j] at hmul
        change s (n' : ℕ∞) - s (n : ℕ∞) = Wj * (d (n' : ℕ∞) - d (n : ℕ∞)) at hmul
        linarith
      linarith
    · intro W hW
      rw [Set.mem_ofPred_eq, mem_thresholdPassiveSet] at hW
      by_contra hlt
      have hW_lt : W < Wj := lt_of_not_ge hlt
      rcases hW with ⟨m, hm_max, hkm⟩
      have hnm : (n : ℕ∞) < m := lt_of_le_of_lt (Nat.cast_le.mpr hlo) hkm
      have hmax_Wj := whittleAlgThreshold_max hd hs_lim hd_lim hmin j m
      have hd_lt : d m < d (n : ℕ∞) := hd hnm
      have hprod : 0 < (Wj - W) * (d (n : ℕ∞) - d m) :=
        mul_pos (sub_pos.mpr hW_lt) (sub_pos.mpr hd_lt)
      have hge := hm_max (n : ℕ∞)
      linarith
  rw [hrep, whittleIndex_apply, hleast.csInf_eq]

section EAoIISpecialization

/-- For the single-source EAoII problem, `whittleAlgStep` at `k` equals
`intersectionLambda p q r k`. -/
theorem whittleAlgStep_eaoii_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    whittleAlgStep (avgEAoII p q r) (avgActiveTime p q) k = intersectionLambda p q r k := by
  have hleast :
      IsLeast
        { qv : ℝ | ∃ n : ℕ, k < n ∧
          qv = (avgEAoII p q r (n : ℕ∞) - avgEAoII p q r (k : ℕ∞)) /
            (avgActiveTime p q (n : ℕ∞) - avgActiveTime p q (k : ℕ∞)) }
        (intersectionLambda p q r k) := by
    refine ⟨⟨k + 1, Nat.lt_succ_self k, intersectionLambda_def p q r k⟩, ?_⟩
    rintro qv ⟨n, hkn, rfl⟩
    exact avgEAoII_quotient_ge_succ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hkn
  rw [whittleAlgStep_apply]
  exact hleast.csInf_eq

/-- For the single-source EAoII problem, `whittleAlgNext` returns `k + 1`. -/
theorem whittleAlgNext_eaoii_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    whittleAlgNext (avgEAoII p q r) (avgActiveTime p q) k = k + 1 := by
  have hgreatest :
      IsGreatest
        { n : ℕ | k < n ∧
          (avgEAoII p q r (n : ℕ∞) - avgEAoII p q r (k : ℕ∞)) /
            (avgActiveTime p q (n : ℕ∞) - avgActiveTime p q (k : ℕ∞)) =
            whittleAlgStep (avgEAoII p q r) (avgActiveTime p q) k }
        (k + 1) := by
    rw [whittleAlgStep_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k]
    refine ⟨⟨Nat.lt_succ_self k, (intersectionLambda_def p q r k).symm⟩, ?_⟩
    rintro n ⟨_, hqn⟩
    by_contra hlt
    have hgt := avgEAoII_quotient_gt_succ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (lt_of_not_ge hlt)
    exact hgt.ne hqn.symm
  rw [whittleAlgNext_apply]
  exact hgreatest.csSup_eq

/-- For the single-source EAoII problem, Algorithm 1 visits every index sequentially:
`whittleAlgThreshold ... j = j`. -/
theorem whittleAlgThreshold_eaoii_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (j : ℕ) :
    whittleAlgThreshold (avgEAoII p q r) (avgActiveTime p q) j = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [whittleAlgThreshold_succ, ih, whittleAlgNext_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ j]

/-- For the single-source EAoII problem, `whittleAlgValue ... j = intersectionLambda p q r j`. -/
theorem whittleAlgValue_eaoii_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (j : ℕ) :
    whittleAlgValue (avgEAoII p q r) (avgActiveTime p q) j = intersectionLambda p q r j := by
  rw [whittleAlgValue_apply, whittleAlgThreshold_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ j,
    whittleAlgStep_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ j]

/-- Exact agreement of `repairedWhittleAlg` with `whittleIndex (passiveStates p q r)` for the
single-source EAoII subsystem, obtained by verifying all hypotheses of Lemma 5
(`repairedWhittleAlg_eq_whittleIndex`). -/
theorem repairedWhittleAlg_eaoii_eq {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    repairedWhittleAlg (avgEAoII p q r) (avgActiveTime p q) k =
      whittleIndex (passiveStates p q r) k := by
  have hset : passiveStates p q r = thresholdPassiveSet (avgEAoII p q r) (avgActiveTime p q) := by
    ext W m
    rw [mem_passiveStates, mem_thresholdPassiveSet]
    simp only [thresholdSteadyReward_apply]
  rw [hset]
  refine repairedWhittleAlg_eq_whittleIndex
    (avgActiveTime_strictAnti hp₀ hp₁ hq₀ hq₁)
    (tendsto_avgEAoII_coe hp₀ hp₁ hq₀ hq₁ hr₀ hr₁)
    (avgActiveTime_top p q ▸ tendsto_avgActiveTime_coe hp₀ hp₁ hq₀ hq₁)
    (fun m ↦ ⟨⟨m + 1, Nat.lt_succ_self m, fun n hmn ↦ ?_⟩, ⟨m + 1, ?_⟩⟩) k
  · rw [← intersectionLambda_def]
    exact avgEAoII_quotient_ge_succ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ hmn
  · rintro n ⟨_, hqn⟩
    rw [whittleAlgStep_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ m] at hqn
    by_contra hlt
    exact (avgEAoII_quotient_gt_succ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (lt_of_not_ge hlt)).ne hqn.symm

/-- Direct evaluation of `repairedWhittleAlg` on the EAoII subsystem as
`intersectionLambda p q r k`. -/
theorem repairedWhittleAlg_eaoii_eq_intersectionLambda {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    repairedWhittleAlg (avgEAoII p q r) (avgActiveTime p q) k = intersectionLambda p q r k := by
  rw [repairedWhittleAlg_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k,
    whittleIndex_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k]

end EAoIISpecialization

section LiteralAlgorithm1Variants

/-- Literal index set `n ∈ ℕ` printed in Step 2 of Algorithm 1 (`main.tex:645`). -/
def paperLiteralStep2IndexSet : Set ℕ := Set.univ

/-- Definitional formula for `paperLiteralStep2IndexSet`. -/
lemma paperLiteralStep2IndexSet_def : paperLiteralStep2IndexSet = (Set.univ : Set ℕ) := by rfl

/-- `0` belongs to the literal Step 2 index set `paperLiteralStep2IndexSet`. -/
lemma zero_mem_paperLiteralStep2IndexSet : (0 : ℕ) ∈ paperLiteralStep2IndexSet := by trivial

/-- At `n = 0 ∈ paperLiteralStep2IndexSet`, the Step 2 quotient denominator `d̄_0 - d̄_0` vanishes
(`main.tex:645`). -/
theorem paperStep2_zero_denom_eq_zero (p q : ℝ) :
    avgActiveTime p q (0 : ℕ∞) - avgActiveTime p q (0 : ℕ∞) = 0 :=
  sub_self _

/-- For every `n > 0`, the Step 2 quotient denominator `d̄_n - d̄_0` is strictly negative (hence
nonzero). -/
theorem paperStep2_pos_denom_neg {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) {n : ℕ} (hn : 0 < n) :
    avgActiveTime p q (n : ℕ∞) - avgActiveTime p q (0 : ℕ∞) < 0 :=
  sub_neg.mpr (avgActiveTime_coe_strictAnti hp₀ hp₁ hq₀ hq₁ hn)

/-- Literal formalization of Steps 4 and 10 of Algorithm 1 (`main.tex:647,653`), assigning `W_0`
for `k ≤ n_1` and `W_j` for `n_j < k ≤ n_{j+1}` (with well-defined `whittleAlgStep` and
`whittleAlgNext`). -/
noncomputable def paperClosedIntervalWhittleAlg (s d : ℕ∞ → ℝ) (k : ℕ) : ℝ := by
  classical
  exact if h : ∃ j : ℕ, k ≤ whittleAlgThreshold s d (j + 1) then
    whittleAlgValue s d (Nat.find h)
  else 0

/-- On Step 4's interval `k ≤ n_1`, `paperClosedIntervalWhittleAlg` returns `W_0`. -/
theorem paperClosedIntervalWhittleAlg_eq_zero_of_le (s d : ℕ∞ → ℝ) {k : ℕ}
    (hk : k ≤ whittleAlgThreshold s d 1) :
    paperClosedIntervalWhittleAlg s d k = whittleAlgValue s d 0 := by
  classical
  have hex : ∃ j : ℕ, k ≤ whittleAlgThreshold s d (j + 1) := ⟨0, hk⟩
  dsimp only [paperClosedIntervalWhittleAlg]
  rw [dite_eq_left hex]
  congr 1
  exact Nat.eq_zero_of_le_zero (Nat.find_le hk)

/-- On Step 10's interval `n_j < k ≤ n_{j+1}`, `paperClosedIntervalWhittleAlg` returns `W_j`. -/
theorem paperClosedIntervalWhittleAlg_eq_of_mem_Ioc {s d : ℕ∞ → ℝ}
    (hmono : StrictMono (whittleAlgThreshold s d)) {j k : ℕ}
    (hlo : whittleAlgThreshold s d j < k) (hhi : k ≤ whittleAlgThreshold s d (j + 1)) :
    paperClosedIntervalWhittleAlg s d k = whittleAlgValue s d j := by
  classical
  have hex : ∃ m : ℕ, k ≤ whittleAlgThreshold s d (m + 1) := ⟨j, hhi⟩
  dsimp only [paperClosedIntervalWhittleAlg]
  rw [dite_eq_left hex]
  congr 1
  refine le_antisymm (Nat.find_le hhi) ?_
  by_contra hlt
  exact not_le_of_gt
    (lt_of_le_of_lt (hmono.monotone (Nat.succ_le_of_lt (lt_of_not_ge hlt))) hlo)
    (Nat.find_spec hex)

section EAoIILiteralEval

/-- At `k = 0`, `paperClosedIntervalWhittleAlg` agrees with `intersectionLambda p q r 0`. -/
theorem paperClosedIntervalWhittleAlg_eaoii_apply_zero {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    paperClosedIntervalWhittleAlg (avgEAoII p q r) (avgActiveTime p q) 0 =
      intersectionLambda p q r 0 := by
  rw [paperClosedIntervalWhittleAlg_eq_zero_of_le _ _ (Nat.zero_le _),
    whittleAlgValue_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ 0]

/-- At every nonzero state `k + 1`, `paperClosedIntervalWhittleAlg` evaluates to
`intersectionLambda p q r k` (shifted by `-1` relative to `whittleIndex`). -/
theorem paperClosedIntervalWhittleAlg_eaoii_apply_succ {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    paperClosedIntervalWhittleAlg (avgEAoII p q r) (avgActiveTime p q) (k + 1) =
      intersectionLambda p q r k := by
  have hmono : StrictMono (whittleAlgThreshold (avgEAoII p q r) (avgActiveTime p q)) := by
    intro a b hab
    rw [whittleAlgThreshold_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ a,
      whittleAlgThreshold_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ b]
    exact hab
  have hlo : whittleAlgThreshold (avgEAoII p q r) (avgActiveTime p q) k < k + 1 := by
    rw [whittleAlgThreshold_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k]
    exact Nat.lt_succ_self k
  have hhi : k + 1 ≤ whittleAlgThreshold (avgEAoII p q r) (avgActiveTime p q) (k + 1) := by
    rw [whittleAlgThreshold_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (k + 1)]
  rw [paperClosedIntervalWhittleAlg_eq_of_mem_Ioc hmono hlo hhi,
    whittleAlgValue_eaoii_eq hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k]

/-- Erratum verification for Algorithm 1 (`main.tex:647,653`) and Lemma 5 (`rem:WI_exp_alg`):
at every nonzero state `k + 1`, the literal closed-interval selector returns
`intersectionLambda p q r k`, which is strictly smaller than `whittleIndex (passiveStates p q r)
(k + 1)`. -/
theorem paperClosedIntervalWhittleAlg_eaoii_succ {p q r : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    paperClosedIntervalWhittleAlg (avgEAoII p q r) (avgActiveTime p q) (k + 1) =
        intersectionLambda p q r k ∧
      paperClosedIntervalWhittleAlg (avgEAoII p q r) (avgActiveTime p q) (k + 1) <
        whittleIndex (passiveStates p q r) (k + 1) := by
  have heq := paperClosedIntervalWhittleAlg_eaoii_apply_succ hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ k
  refine ⟨heq, ?_⟩
  rw [heq, whittleIndex_eq_intersectionLambda hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (k + 1)]
  exact intersectionLambda_strictMono hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ (Nat.lt_succ_self k)

end EAoIILiteralEval

end LiteralAlgorithm1Variants

end Algorithm1AndLemma5

end Papers.arxiv_2409_16794

end
