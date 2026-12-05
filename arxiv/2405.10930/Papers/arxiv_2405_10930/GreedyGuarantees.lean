module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Submodular Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2405.10930 (v1), https://arxiv.org/abs/2405.10930. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10930.BayesianConvergence
public import Papers.arxiv_2405_10930.WeakSubmodularity
public import PaperLib.Optimization.SubmodularityRatio.WeightedGreedy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Information Selection Algorithms and Performance Guarantees

Formalizes the submodularity-ratio bounds, the cost-sensitive greedy cover procedure for
Minimum-Cost Information Set Selection (MCIS), the budgeted density-greedy and uniform-cost greedy
procedures for Minimum-Penalty Information Set Selection (MPIS), their finite-sample and asymptotic
guarantees, and genuine-carrier counterexamples in Bhargav, Ghasemi, and Sundaram, *"Submodular
Information Selection for Hypothesis Testing with Misclassification Penalties"*
(`arXiv:2405.10930v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_10930.submodularityRatio_mem_Icc_of_monotone`,
  `Papers.arxiv_2405_10930.isSubmodular_iff_one_le_submodularityRatio_univ`: `[0, 1]` range and
  universal submodularity equivalence for monotone set functions.
* `Papers.arxiv_2405_10930.mcisGreedyStep`, `Papers.arxiv_2405_10930.mcisGreedySeq`,
  `Papers.arxiv_2405_10930.mcisGreedyTime`, `Papers.arxiv_2405_10930.mcisGreedySet`,
  `Papers.arxiv_2405_10930.mcisGreedySet_isMCISFeasible`,
  `Papers.arxiv_2405_10930.mcisGreedySet_cost_eq_zero_of_time_zero`,
  `Papers.arxiv_2405_10930.mcisGreedySet_cost_le_weighted`,
  `Papers.arxiv_2405_10930.mcisGreedySet_cost_le_uniform`,
  `Papers.arxiv_2405_10930.mcisGreedySet_highProb_guarantee`,
  `Papers.arxiv_2405_10930.mcisGreedySet_asymptotic_guarantee`: MCIS greedy cover trajectory and
  cost, finite-sample, and asymptotic guarantees.
* `Papers.arxiv_2405_10930.mpisGreedyStep`, `Papers.arxiv_2405_10930.mpisGreedySeq`,
  `Papers.arxiv_2405_10930.mpisGreedyTime`, `Papers.arxiv_2405_10930.mpisGreedySet`,
  `Papers.arxiv_2405_10930.mpisGreedySet_utility_approx`,
  `Papers.arxiv_2405_10930.mpisGreedySet_cost_le_add_max`,
  `Papers.arxiv_2405_10930.mpisUniformGreedySet`,
  `Papers.arxiv_2405_10930.mpisUniformGreedySet_feasible`,
  `Papers.arxiv_2405_10930.mpisUniformGreedySet_approx`,
  `Papers.arxiv_2405_10930.mpisGreedySet_highProb_guarantee`,
  `Papers.arxiv_2405_10930.mpisGreedySet_asymptotic_guarantee`: MPIS threshold-greedy and
  uniform-cost greedy selection, $(1 - e^{-\gamma})$ utility guarantees, and overshoot bound.
* `Papers.arxiv_2405_10930.exists_mcisGreedy_nonuniform_cost_counterexample`,
  `Papers.arxiv_2405_10930.exists_mpisGreedy_budget_overshoot_counterexample`: genuine-carrier
  counterexamples for non-uniform MCIS cost scaling and MPIS `while t ≤ K` budget overshoot.

## Source correspondence

* `main.tex` (`arXiv:2405.10930v1`): Remark 1
  (`\label{remark:submod_ratio}`, `main.tex:230-233`), Algorithm 1 (`\label{alg:greedy}`,
  `main.tex:301-314`), Theorem 2 (`\label{thm:greedy}`, `main.tex:316-327, 619-629`), Corollary 2
  (`\label{coro:mcis}`, `main.tex:329-332, 631-642`), Algorithm 2 (`\label{alg:greedy2}`,
  `main.tex:363-375`), Theorem 3 (`\label{thm:greedy2}`, `main.tex:378-383, 643-652`), Corollary 3
  (`\label{coro:mpis}`, `main.tex:385-388, 653-655`).

## Formalization Notes

1. In Theorem 2 (`\label{thm:greedy}`, `main.tex:325`), `(1 + (1 / γ) * log(...)) * c(I*)` holds
   for uniform `c_i = c_0 > 0` (`mcisGreedySet_cost_le_uniform`), whereas non-uniform `c_i > 0`
   give `(1 / γ) * (1 + log(...)) * c(I*)` (`mcisGreedySet_cost_le_weighted`), witnessed by
   `exists_mcisGreedy_nonuniform_cost_counterexample`; `0 < mcisGreedyTime` guards
   `z(D) - z(I_g^{T - 1}) > 0` (`mcisGreedySet_cost_eq_zero_of_time_zero` covers `T = 0`), and
   finite-sample concentration requires `δ > 0`.
2. In Algorithm 2 (`\label{alg:greedy2}`, `main.tex:369`) and Theorem 3 (`\label{thm:greedy2}`,
   `main.tex:380`), `while t ≤ K` halts after the first step exceeding `K` (when `c(D) > K`),
   giving `(1 - e^{-γ}) Λ(I*_K) + e^{-γ} Λ(∅)` (`mpisGreedySet_utility_approx`) with overshoot
   `c(I_K) ≤ K + max_i c_i` (`mpisGreedySet_cost_le_add_max`), witnessed by
   `exists_mpisGreedy_budget_overshoot_counterexample`; for `c_i = c_0 > 0` (`c_0 ≤ K`),
   `mpisUniformGreedySet` is feasible with `(1 - e^{-γ})` (`mpisUniformGreedySet_approx`).
-/

public section

namespace Papers.arxiv_2405_10930

open Filter MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal Topology

/-! ### Submodularity Ratio Bounds and Submodularity Equivalence -/

section SubmodularityRatioProps

/-- For any monotone set function `f` on a finite ground type and `1 ≤ k`,
`submodularityRatio f U k` lies in `[0, 1]`. -/
theorem submodularityRatio_mem_Icc_of_monotone {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : Monotone f) (U : Finset E) {k : ℕ} (hk : 1 ≤ k) :
    submodularityRatio f U k ∈ Set.Icc 0 1 :=
  ⟨hf.submodularityRatio_nonneg U k, submodularityRatio_le_one f U hk⟩

/-- On a finite ground type, a monotone set function `f` is submodular if and only if
`1 ≤ submodularityRatio f Finset.univ k` (for any `2 ≤ k`). -/
theorem isSubmodular_iff_one_le_submodularityRatio_univ {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : Monotone f) {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.IsSubmodular f ↔ 1 ≤ submodularityRatio f Finset.univ k := by
  refine ⟨fun hsub ↦ hsub.one_le_submodularityRatio_of_monotone hf Finset.univ k, fun h ↦ ?_⟩
  refine (isSubmodular_iff_one_le_submodularityRatio_two hf).mpr fun U ↦ ?_
  exact h.trans ((submodularityRatio_anti_card f Finset.univ (by norm_num) hk).trans
    (submodularityRatio_anti_set f (by norm_num) (Finset.subset_univ U)))

end SubmodularityRatioProps

/-! ### Asymptotic Maximum-A-Posteriori Helper -/

private lemma ae_eventually_isMax_mem_obsEquivSet {Θ D : Type*} [Fintype Θ] [Nontrivial Θ]
    [Fintype D] {O : D → Type*} [∀ i, MeasurableSpace (O i)] [∀ i, Finite (O i)]
    [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (θ_p : Θ) (I : Finset D) :
    ∀ᵐ ω ∂(obsMeasure ℓ θ_p), ∀ᶠ t : ℕ in atTop, ∀ θ_hat : Θ,
      (∀ θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I t ω θ' ≤
        bayesBelief (uniformPrior Θ) ℓ I t ω θ_hat) → θ_hat ∈ obsEquivSet ℓ θ_p I := by
  classical
  let S_bad : Finset Θ := Finset.univ.filter fun θ_q ↦ θ_q ∉ obsEquivSet ℓ θ_p I
  have hall : ∀ᵐ ω ∂(obsMeasure ℓ θ_p), ∀ θ_q ∈ S_bad,
      Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I t ω θ_q) atTop (𝓝 0) :=
    (ae_ball_iff S_bad.countable_toSet).mpr fun θ_q hq ↦
      tendsto_bayesBelief_of_not_mem_obsEquivSet hℓ (Finset.mem_filter.mp hq).2
  let μ_th : ℝ := (2 * (Fintype.card Θ : ℝ))⁻¹
  have hm_pos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : 0 < μ_th := by positivity
  have hμ_lt : μ_th < (Fintype.card Θ : ℝ)⁻¹ := inv_strictAnti₀ hm_pos (by linarith)
  filter_upwards [hall] with ω hω
  have hev : ∀ s : Finset Θ,
      (∀ θ_q ∈ s, Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I t ω θ_q) atTop (𝓝 0)) →
      ∀ᶠ t : ℕ in atTop, ∀ θ_q ∈ s, bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact fun _ ↦ Eventually.of_forall fun _ _ hm ↦ absurd hm (Finset.notMem_empty _)
    | @insert a s' _ ih =>
      intro hs
      filter_upwards [(hs a (Finset.mem_insert_self a s')).eventually (ge_mem_nhds hμ_pos),
        ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)] with t hta hts θ_q hmem
      exact (Finset.mem_insert.mp hmem).elim (fun h ↦ h ▸ hta) (hts θ_q)
  filter_upwards [hev S_bad hω] with t ht θ_hat hmax
  exact mem_obsEquivSet_of_isMax_bayesBelief hℓ hμ_lt
    (fun θ_q hnot ↦ ht θ_q (Finset.mem_filter.mpr ⟨Finset.mem_univ θ_q, hnot⟩)) hmax

/-! ### Minimum-Cost Greedy Cover Selection and Guarantees -/

section MCISGreedy
variable {Θ D : Type*} [Fintype Θ] [Fintype D] [DecidableEq D]
  {O : D → Type*} [∀ i, MeasurableSpace (O i)]

/-- Single greedy set-cover step for minimum-cost information selection. -/
noncomputable def mcisGreedyStep (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) (I : Finset D) : Finset D :=
  weightedGreedyCoverStep (mcisCoverObj ℓ Ξ R) c Finset.univ I

/-- Definitional formula for `mcisGreedyStep`. -/
theorem mcisGreedyStep_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) (I : Finset D) :
    mcisGreedyStep ℓ Ξ R c I =
      weightedGreedyCoverStep (mcisCoverObj ℓ Ξ R) c Finset.univ I := by rfl

/-- Iterated greedy cover sequence $\mathcal{I}_g^t$ starting from `∅`. -/
noncomputable def mcisGreedySeq (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) : ℕ → Finset D := weightedGreedyCoverSeq (mcisCoverObj ℓ Ξ R) c Finset.univ

/-- Definitional formula for `mcisGreedySeq`. -/
theorem mcisGreedySeq_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) :
    mcisGreedySeq ℓ Ξ R c = weightedGreedyCoverSeq (mcisCoverObj ℓ Ξ R) c Finset.univ := by rfl

/-- Stopping iteration $T$ of the minimum-cost greedy cover sequence. -/
noncomputable def mcisGreedyTime (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) : ℕ := weightedGreedyCoverTime (mcisCoverObj ℓ Ξ R) c Finset.univ

/-- Definitional formula for `mcisGreedyTime`. -/
theorem mcisGreedyTime_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) :
    mcisGreedyTime ℓ Ξ R c = weightedGreedyCoverTime (mcisCoverObj ℓ Ξ R) c Finset.univ := by rfl

/-- Output information set $\mathcal{I}_g = \mathcal{I}_g^T$ returned by the greedy cover rule. -/
noncomputable def mcisGreedySet (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) : Finset D := weightedGreedyCoverSet (mcisCoverObj ℓ Ξ R) c Finset.univ

/-- Definitional formula for `mcisGreedySet`. -/
theorem mcisGreedySet_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) :
    mcisGreedySet ℓ Ξ R c = weightedGreedyCoverSet (mcisCoverObj ℓ Ξ R) c Finset.univ := by rfl

/-- The greedy cover output equals `mcisGreedySeq` evaluated at `mcisGreedyTime`. -/
theorem mcisGreedySet_eq_seq (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (R : Θ → ℝ)
    (c : D → ℝ) : mcisGreedySet ℓ Ξ R c = mcisGreedySeq ℓ Ξ R c (mcisGreedyTime ℓ Ξ R c) := by rfl

/-- If `mcisGreedyTime ℓ Ξ R c = 0`, then `mcisGreedySet ℓ Ξ R c = ∅` and its cost is `0`. -/
theorem mcisGreedySet_cost_eq_zero_of_time_zero (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (R : Θ → ℝ) (c : D → ℝ) (hT : mcisGreedyTime ℓ Ξ R c = 0) :
    mcisGreedySet ℓ Ξ R c = ∅ ∧ sourceCost c (mcisGreedySet ℓ Ξ R c) = 0 := by
  rw [mcisGreedySet_def, sourceCost_def]; rw [mcisGreedyTime_def] at hT
  exact weightedGreedyCoverSet_cost_eq_zero_of_time_zero (mcisCoverObj ℓ Ξ R) c Finset.univ hT

variable [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]

/-- Under positive source likelihoods and full-set feasibility, `mcisGreedySet` is feasible. -/
theorem mcisGreedySet_isMCISFeasible {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ} {R : Θ → ℝ}
    (huniv : IsMCISFeasible ℓ Ξ R Finset.univ) (c : D → ℝ) :
    IsMCISFeasible ℓ Ξ R (mcisGreedySet ℓ Ξ R c) :=
  (isMCISFeasible_iff_mcisCoverObj_eq huniv _).mpr <|
    mcisGreedySet_def ℓ Ξ R c ▸ weightedGreedyCoverSet_spec (mcisCoverObj_mono hℓ Ξ R) c Finset.univ

variable [DecidableEq Θ] [Nontrivial Θ]

/-- General weighted cost approximation bound for `mcisGreedySet` under positive costs `c i > 0`
and `0 < mcisGreedyTime ℓ Ξ R c`. -/
theorem mcisGreedySet_cost_le_weighted {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ)
    {R : Θ → ℝ} (huniv : IsMCISFeasible ℓ Ξ R Finset.univ) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    (hT : 0 < mcisGreedyTime ℓ Ξ R c) {I_opt : Finset D} (hopt : IsMCISFeasible ℓ Ξ R I_opt) :
    sourceCost c (mcisGreedySet ℓ Ξ R c) ≤ (1 / penaltyRatio Ξ) *
      (1 + Real.log ((mcisCoverObj ℓ Ξ R Finset.univ - mcisCoverObj ℓ Ξ R ∅) /
        (mcisCoverObj ℓ Ξ R Finset.univ -
          mcisCoverObj ℓ Ξ R (mcisGreedySeq ℓ Ξ R c (mcisGreedyTime ℓ Ξ R c - 1))))) *
      sourceCost c I_opt := by
  rw [sourceCost_def, sourceCost_def, mcisGreedySet_def, mcisGreedySeq_def, mcisGreedyTime_def]
  rw [mcisGreedyTime_def] at hT
  exact weightedGreedyCoverSet_cost_le_weighted (mcisCoverObj_mono hℓ Ξ R) (penaltyRatio_pos hΞ)
    (hasSubmodularityRatio_iff.mp (hasSubmodularityRatio_mcisCoverObj hℓ hΞ R))
    (fun i _ ↦ hc i) hT (Finset.subset_univ I_opt)
    ((isMCISFeasible_iff_mcisCoverObj_eq huniv I_opt).mp hopt)

/-- Tightened uniform-cost bound for `mcisGreedySet` when every source has cost `c i = c₀ > 0`. -/
theorem mcisGreedySet_cost_le_uniform {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ)
    {R : Θ → ℝ} (huniv : IsMCISFeasible ℓ Ξ R Finset.univ) {c : D → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : ∀ i, c i = c₀) (hT : 0 < mcisGreedyTime ℓ Ξ R c)
    {I_opt : Finset D} (hopt : IsMCISFeasible ℓ Ξ R I_opt) :
    sourceCost c (mcisGreedySet ℓ Ξ R c) ≤ (1 + (1 / penaltyRatio Ξ) *
      Real.log ((mcisCoverObj ℓ Ξ R Finset.univ - mcisCoverObj ℓ Ξ R ∅) /
        (mcisCoverObj ℓ Ξ R Finset.univ -
          mcisCoverObj ℓ Ξ R (mcisGreedySeq ℓ Ξ R c (mcisGreedyTime ℓ Ξ R c - 1))))) *
      sourceCost c I_opt := by
  rw [sourceCost_def, sourceCost_def, mcisGreedySet_def, mcisGreedySeq_def, mcisGreedyTime_def]
  rw [mcisGreedyTime_def] at hT
  exact weightedGreedyCoverSet_cost_le_unit (mcisCoverObj_mono hℓ Ξ R) (penaltyRatio_pos hΞ)
    (hasSubmodularityRatio_iff.mp (hasSubmodularityRatio_mcisCoverObj hℓ hΞ R))
    hc₀ (fun i _ ↦ hc i) hT (Finset.subset_univ I_opt)
    ((isMCISFeasible_iff_mcisCoverObj_eq huniv I_opt).mp hopt)

/-- Joint finite-sample high-probability guarantee for `mcisGreedySet` after
`beliefSampleThreshold ℓ I_g L δ μ_th` observations. -/
theorem mcisGreedySet_highProb_guarantee {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) {R : Θ → ℝ}
    (huniv : IsMCISFeasible ℓ Ξ R Finset.univ) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    (hT : 0 < mcisGreedyTime ℓ Ξ R c) {I_opt : Finset D} (hopt : IsMCISOptimal ℓ Ξ R c I_opt)
    (θ_p : Θ) {δ μ_th : ℝ} (hδ : δ ∈ Set.Ioc 0 1) (hμ : μ_th ∈ Set.Ioo 0 1) :
    let I_g := mcisGreedySet ℓ Ξ R c; let N_tilde := beliefSampleThreshold ℓ I_g L δ μ_th
    IsMCISFeasible ℓ Ξ R I_g ∧
      sourceCost c I_g ≤ (1 / penaltyRatio Ξ) * (1 + Real.log ((mcisCoverObj ℓ Ξ R Finset.univ -
        mcisCoverObj ℓ Ξ R ∅) / (mcisCoverObj ℓ Ξ R Finset.univ -
          mcisCoverObj ℓ Ξ R (mcisGreedySeq ℓ Ξ R c (mcisGreedyTime ℓ Ξ R c - 1))))) *
        sourceCost c I_opt ∧
      1 - δ ≤ (obsMeasure ℓ θ_p).real {ω | ∀ t > N_tilde,
        (∀ θ_q ∉ obsEquivSet ℓ θ_p I_g, bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_q ≤ μ_th) ∧
        (∀ θ_hat : Θ, μ_th < bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_hat →
          Ξ θ_p θ_hat ≤ R θ_p)} := by
  intro I_g N_tilde
  have hfeas : IsMCISFeasible ℓ Ξ R I_g := mcisGreedySet_isMCISFeasible hℓ huniv c
  refine ⟨hfeas, mcisGreedySet_cost_le_weighted hℓ hΞ huniv hc hT (isMCISOptimal_iff.mp hopt).1,
    (bayesBelief_eventually_le_threshold hℓ hL θ_p I_g hδ.1 hμ).trans
      (measureReal_mono fun ω hω t ht ↦ ⟨hω t ht, fun θ_hat hgt ↦
        (le_maxMisclassPenalty_of_mem (mem_obsEquivSet_of_gt_threshold (hω t ht) hgt)).trans
          (isMCISFeasible_iff.mp hfeas θ_p)⟩)⟩

/-- Asymptotic almost-sure guarantee for `mcisGreedySet` including posterior limits and eventual
maximum-a-posteriori penalty bound `Ξ θ_p θ_hat ≤ R θ_p`. -/
theorem mcisGreedySet_asymptotic_guarantee {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ)
    {R : Θ → ℝ} (huniv : IsMCISFeasible ℓ Ξ R Finset.univ) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    {I_opt : Finset D} (hopt : IsMCISOptimal ℓ Ξ R c I_opt) (θ_p : Θ) :
    let I_g := mcisGreedySet ℓ Ξ R c
    IsMCISFeasible ℓ Ξ R I_g ∧
      (0 < mcisGreedyTime ℓ Ξ R c → sourceCost c I_g ≤ (1 / penaltyRatio Ξ) *
        (1 + Real.log ((mcisCoverObj ℓ Ξ R Finset.univ - mcisCoverObj ℓ Ξ R ∅) /
          (mcisCoverObj ℓ Ξ R Finset.univ -
            mcisCoverObj ℓ Ξ R (mcisGreedySeq ℓ Ξ R c (mcisGreedyTime ℓ Ξ R c - 1))))) *
        sourceCost c I_opt) ∧
      (∀ θ_q ∉ obsEquivSet ℓ θ_p I_g, ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_q) atTop (𝓝 0)) ∧
      (∀ θ_q ∈ obsEquivSet ℓ θ_p I_g, ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_q) atTop
          (𝓝 ((obsEquivSet ℓ θ_p I_g).card : ℝ)⁻¹)) ∧
      (∀ᵐ ω ∂(obsMeasure ℓ θ_p), ∀ᶠ t : ℕ in atTop, ∀ θ_hat : Θ,
        (∀ θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I_g t ω θ' ≤
          bayesBelief (uniformPrior Θ) ℓ I_g t ω θ_hat) → Ξ θ_p θ_hat ≤ R θ_p) := by
  intro I_g; have hfeas := mcisGreedySet_isMCISFeasible hℓ huniv c
  refine ⟨hfeas,
    fun hT ↦ mcisGreedySet_cost_le_weighted hℓ hΞ huniv hc hT (isMCISOptimal_iff.mp hopt).1,
    fun _ hnot ↦ tendsto_bayesBelief_of_not_mem_obsEquivSet hℓ hnot,
    fun _ hmem ↦ tendsto_bayesBelief_of_mem_obsEquivSet hℓ hmem, ?_⟩
  filter_upwards [ae_eventually_isMax_mem_obsEquivSet hℓ θ_p I_g] with ω hω
  filter_upwards [hω] with t ht θ_hat hmax
  exact (le_maxMisclassPenalty_of_mem (ht θ_hat hmax)).trans (isMCISFeasible_iff.mp hfeas θ_p)

end MCISGreedy

/-! ### Budgeted Minimum-Penalty Greedy Selection and Guarantees -/

section MPISGreedy
variable {Θ D : Type*} [Fintype Θ] [Fintype D] [DecidableEq D]
  {O : D → Type*} [∀ i, MeasurableSpace (O i)]

/-- Single threshold-greedy step for budgeted minimum-penalty selection under budget `K`. -/
noncomputable def mpisGreedyStep (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ)
    (K : ℝ) (I : Finset D) : Finset D := greedyThresholdStep (mpisUtility ℓ Ξ) c Finset.univ K I

/-- Definitional formula for `mpisGreedyStep`. -/
theorem mpisGreedyStep_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ) (K : ℝ)
    (I : Finset D) :
    mpisGreedyStep ℓ Ξ c K I = greedyThresholdStep (mpisUtility ℓ Ξ) c Finset.univ K I := by rfl

/-- Iterated threshold-greedy sequence starting from `∅` under budget `K`. -/
noncomputable def mpisGreedySeq (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ)
    (K : ℝ) : ℕ → Finset D := greedyThresholdSeq (mpisUtility ℓ Ξ) c Finset.univ K

/-- Definitional formula for `mpisGreedySeq`. -/
theorem mpisGreedySeq_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ) (K : ℝ) :
    mpisGreedySeq ℓ Ξ c K = greedyThresholdSeq (mpisUtility ℓ Ξ) c Finset.univ K := by rfl

/-- Stopping iteration of the budgeted threshold-greedy sequence. -/
noncomputable def mpisGreedyTime (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ)
    (K : ℝ) : ℕ := greedyThresholdTime (mpisUtility ℓ Ξ) c Finset.univ K

/-- Definitional formula for `mpisGreedyTime`. -/
theorem mpisGreedyTime_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ) (K : ℝ) :
    mpisGreedyTime ℓ Ξ c K = greedyThresholdTime (mpisUtility ℓ Ξ) c Finset.univ K := by rfl

/-- Output information set $\mathcal{I}_K$ returned by the threshold-greedy rule for budget `K`. -/
noncomputable def mpisGreedySet (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ)
    (K : ℝ) : Finset D := greedyThresholdSet (mpisUtility ℓ Ξ) c Finset.univ K

/-- Definitional formula for `mpisGreedySet`. -/
theorem mpisGreedySet_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ) (K : ℝ) :
    mpisGreedySet ℓ Ξ c K = greedyThresholdSet (mpisUtility ℓ Ξ) c Finset.univ K := by rfl

/-- The threshold-greedy output equals `mpisGreedySeq` evaluated at `mpisGreedyTime`. -/
theorem mpisGreedySet_eq_seq (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c : D → ℝ)
    (K : ℝ) : mpisGreedySet ℓ Ξ c K = mpisGreedySeq ℓ Ξ c K (mpisGreedyTime ℓ Ξ c K) := by rfl

/-- One-step budget-overshoot bound: on a nonempty source set with `0 ≤ K` and `0 ≤ c i`,
`mpisGreedySet ℓ Ξ c K` has total cost at most `K + max_i c_i`. -/
theorem mpisGreedySet_cost_le_add_max [Nonempty D] (ℓ : (i : D) → Θ → PMF (O i))
    (Ξ : Matrix Θ Θ ℝ) {c : D → ℝ} (hc : ∀ i, 0 ≤ c i) {K : ℝ} (hK : 0 ≤ K) :
    sourceCost c (mpisGreedySet ℓ Ξ c K) ≤
      K + (Finset.univ : Finset D).sup' Finset.univ_nonempty c := by
  let c_max := (Finset.univ : Finset D).sup' Finset.univ_nonempty c
  have hseq : ∀ t, sourceCost c (greedyThresholdSeq (mpisUtility ℓ Ξ) c Finset.univ K t) ≤
      K + c_max := fun t ↦ by
    induction t with
    | zero =>
      obtain ⟨i₀⟩ := ‹Nonempty D›
      rw [greedyThresholdSeq_zero, sourceCost_empty]
      linarith [(hc i₀).trans (Finset.le_sup' c (Finset.mem_univ i₀))]
    | succ k ih =>
      let S := greedyThresholdSeq (mpisUtility ℓ Ξ) c Finset.univ K k
      rw [greedyThresholdSeq_succ]
      by_cases hact : ∑ i ∈ S, c i ≤ K ∧ (Finset.univ \ S).Nonempty
      · obtain ⟨m, hm_mem, hm_eq, _⟩ :=
          exists_mem_greedyThresholdStep (f := mpisUtility ℓ Ξ) hact.1 hact.2
        have hS_cost : sourceCost c S ≤ K := by rw [sourceCost_def]; exact hact.1
        rw [hm_eq, sourceCost_insert c (Finset.mem_sdiff.mp hm_mem).2]
        linarith [Finset.le_sup' c (Finset.mem_univ m)]
      · rw [greedyThresholdStep_of_not (mpisUtility ℓ Ξ) c Finset.univ K hact]; exact ih
  rw [mpisGreedySet_eq_seq, mpisGreedySeq_def]; exact hseq _

/-- Uniform-cost budgeted greedy selection returning the `⌊K / c₀⌋`-step greedy subset. -/
noncomputable def mpisUniformGreedySet (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    (c₀ K : ℝ) : Finset D :=
  greedyPoolSet (fun x S ↦ mpisUtility ℓ Ξ (insert x S)) Finset.univ (Nat.floor (K / c₀))

/-- Definitional formula for `mpisUniformGreedySet`. -/
theorem mpisUniformGreedySet_def (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ) (c₀ K : ℝ) :
    mpisUniformGreedySet ℓ Ξ c₀ K = greedyPoolSet
      (fun x S ↦ mpisUtility ℓ Ξ (insert x S)) Finset.univ (Nat.floor (K / c₀)) := by rfl

/-- Under uniform positive costs `c i = c₀ > 0` and `0 ≤ K`, `mpisUniformGreedySet` is feasible. -/
theorem mpisUniformGreedySet_feasible (ℓ : (i : D) → Θ → PMF (O i)) (Ξ : Matrix Θ Θ ℝ)
    {c : D → ℝ} {c₀ K : ℝ} (hc₀ : 0 < c₀) (hc : ∀ i, c i = c₀) (hK : 0 ≤ K) :
    IsMPISFeasible c K (mpisUniformGreedySet ℓ Ξ c₀ K) := by
  rw [isMPISFeasible_iff, sourceCost_def, mpisUniformGreedySet_def,
    Finset.sum_congr rfl (fun i _ ↦ hc i), Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_greedyPoolSet_le _ Finset.univ _)).trans
    (Nat.floor_le (div_nonneg hK hc₀.le))) hc₀.le).trans_eq (div_mul_cancel₀ K hc₀.ne')

variable [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)] [DecidableEq Θ] [Nontrivial Θ]

/-- Utility approximation guarantee `(1 - exp(-penaltyRatio Ξ)) * Λ(I_opt) + exp(-penaltyRatio Ξ) *
Λ(∅) ≤ Λ(mpisGreedySet ℓ Ξ c K)` for any budget-feasible `I_opt`. -/
theorem mpisGreedySet_utility_approx {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ)
    {c : D → ℝ} (hc : ∀ i, 0 < c i) {K : ℝ} {I_opt : Finset D} (hopt : IsMPISFeasible c K I_opt) :
    (1 - Real.exp (-penaltyRatio Ξ)) * mpisUtility ℓ Ξ I_opt +
      Real.exp (-penaltyRatio Ξ) * mpisUtility ℓ Ξ ∅ ≤ mpisUtility ℓ Ξ (mpisGreedySet ℓ Ξ c K) := by
  rw [mpisGreedySet_def]; rw [isMPISFeasible_iff, sourceCost_def] at hopt
  exact greedyThresholdSet_approx (mpisUtility_mono hℓ Ξ) (penaltyRatio_pos hΞ).le
    (hasSubmodularityRatio_iff.mp (hasSubmodularityRatio_mpisUtility hℓ hΞ))
    (fun i _ ↦ hc i) (Finset.subset_univ I_opt) hopt

/-- Uniform-cost feasible `(1 - exp(-penaltyRatio Ξ))` approximation guarantee when `c₀ ≤ K`. -/
theorem mpisUniformGreedySet_approx {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ)
    {c : D → ℝ} {c₀ K : ℝ} (hc₀ : 0 < c₀) (hc : ∀ i, c i = c₀) (hcK : c₀ ≤ K)
    {I_opt : Finset D} (hopt : IsMPISFeasible c K I_opt) :
    (1 - Real.exp (-penaltyRatio Ξ)) * mpisUtility ℓ Ξ I_opt +
      Real.exp (-penaltyRatio Ξ) * mpisUtility ℓ Ξ ∅ ≤
        mpisUtility ℓ Ξ (mpisUniformGreedySet ℓ Ξ c₀ K) := by
  have hk : 1 ≤ Nat.floor (K / c₀) := Nat.le_floor (by exact_mod_cast (one_le_div hc₀).mpr hcK)
  have hopt_cost : (I_opt.card : ℝ) * c₀ ≤ K := by
    have h1 := isMPISFeasible_iff.mp hopt
    rwa [sourceCost_def, Finset.sum_congr rfl (fun i _ ↦ hc i), Finset.sum_const,
      nsmul_eq_mul] at h1
  rw [mpisUniformGreedySet_def]
  exact greedyPoolSet_approx_of_weakSubmodular (mpisUtility_mono hℓ Ξ)
    (hasSubmodularityRatio_iff.mp (hasSubmodularityRatio_mpisUtility hℓ hΞ))
    (penaltyRatio_pos hΞ).le (penaltyRatio_le_one hΞ) hk (Finset.subset_univ I_opt)
    (Nat.le_floor ((le_div_iff₀ hc₀).mpr hopt_cost))

/-- Joint finite-sample high-probability guarantee for `mpisGreedySet` after
`beliefSampleThreshold ℓ I_K L δ μ_th` observations. -/
theorem mpisGreedySet_highProb_guarantee {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ) {c : D → ℝ} (hc : ∀ i, 0 < c i)
    {K : ℝ} {I_opt : Finset D} (hopt : IsMPISOptimal ℓ Ξ c K I_opt) (θ_p : Θ)
    {δ μ_th : ℝ} (hδ : δ ∈ Set.Ioc 0 1) (hμ : μ_th ∈ Set.Ioo 0 1) :
    let I_K := mpisGreedySet ℓ Ξ c K; let N_tilde := beliefSampleThreshold ℓ I_K L δ μ_th
    (1 - Real.exp (-penaltyRatio Ξ)) * mpisUtility ℓ Ξ I_opt +
        Real.exp (-penaltyRatio Ξ) * mpisUtility ℓ Ξ ∅ ≤ mpisUtility ℓ Ξ I_K ∧
      1 - δ ≤ (obsMeasure ℓ θ_p).real {ω | ∀ t > N_tilde,
        (∀ θ_q ∉ obsEquivSet ℓ θ_p I_K, bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_q ≤ μ_th) ∧
        (∀ θ_hat : Θ, μ_th < bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_hat →
          Ξ θ_p θ_hat ≤ maxMisclassPenalty ℓ Ξ θ_p I_K)} := by
  intro I_K N_tilde
  refine ⟨mpisGreedySet_utility_approx hℓ hΞ hc (isMPISOptimal_iff.mp hopt).1,
    (bayesBelief_eventually_le_threshold hℓ hL θ_p I_K hδ.1 hμ).trans
      (measureReal_mono fun ω hω t ht ↦ ⟨hω t ht, fun θ_hat hgt ↦
        le_maxMisclassPenalty_of_mem (mem_obsEquivSet_of_gt_threshold (hω t ht) hgt)⟩)⟩

/-- Asymptotic almost-sure guarantee for `mpisGreedySet` including posterior limits and eventual
maximum-a-posteriori penalty bound `Ξ θ_p θ_hat ≤ maxMisclassPenalty ℓ Ξ θ_p I_K`. -/
theorem mpisGreedySet_asymptotic_guarantee {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {Ξ : Matrix Θ Θ ℝ} (hΞ : HasDistinctRowPenalties Ξ)
    {c : D → ℝ} (hc : ∀ i, 0 < c i) {K : ℝ} {I_opt : Finset D}
    (hopt : IsMPISOptimal ℓ Ξ c K I_opt) (θ_p : Θ) :
    let I_K := mpisGreedySet ℓ Ξ c K
    (1 - Real.exp (-penaltyRatio Ξ)) * mpisUtility ℓ Ξ I_opt +
        Real.exp (-penaltyRatio Ξ) * mpisUtility ℓ Ξ ∅ ≤ mpisUtility ℓ Ξ I_K ∧
      (∀ θ_q ∉ obsEquivSet ℓ θ_p I_K, ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_q) atTop (𝓝 0)) ∧
      (∀ θ_q ∈ obsEquivSet ℓ θ_p I_K, ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_q) atTop
          (𝓝 ((obsEquivSet ℓ θ_p I_K).card : ℝ)⁻¹)) ∧
      (∀ᵐ ω ∂(obsMeasure ℓ θ_p), ∀ᶠ t : ℕ in atTop, ∀ θ_hat : Θ,
        (∀ θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I_K t ω θ' ≤
          bayesBelief (uniformPrior Θ) ℓ I_K t ω θ_hat) →
        Ξ θ_p θ_hat ≤ maxMisclassPenalty ℓ Ξ θ_p I_K) := by
  intro I_K
  refine ⟨mpisGreedySet_utility_approx hℓ hΞ hc (isMPISOptimal_iff.mp hopt).1,
    fun _ hnot ↦ tendsto_bayesBelief_of_not_mem_obsEquivSet hℓ hnot,
    fun _ hmem ↦ tendsto_bayesBelief_of_mem_obsEquivSet hℓ hmem, ?_⟩
  filter_upwards [ae_eventually_isMax_mem_obsEquivSet hℓ θ_p I_K] with ω hω
  filter_upwards [hω] with t ht θ_hat hmax
  exact le_maxMisclassPenalty_of_mem (ht θ_hat hmax)

end MPISGreedy

/-! ### Non-Uniform Cost Scaling and Budget-Overshoot Counterexamples -/

section ErrataCounterexamples

private noncomputable def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  ⟨fun x ↦ ENNReal.ofReal (if x = 0 then p else 1 - p), by
    have hsum : ∑ x : Fin 2, ENNReal.ofReal (if x = 0 then p else 1 - p) = 1 := by
      rw [Fin.sum_univ_two]; dsimp
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    simpa [hsum] using hasSum_fintype (fun x : Fin 2 ↦ ENNReal.ofReal (if x = 0 then p else 1 - p))⟩

private lemma bernPMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin 2) :
    (bernPMF p hp0 hp1 x).toReal = if x = 0 then p else 1 - p := by
  change (ENNReal.ofReal (if x = 0 then p else 1 - p)).toReal = _
  split_ifs <;> exact ENNReal.toReal_ofReal (by linarith)

private noncomputable def ceSource (k θ : Fin 3) : PMF (Fin 2) :=
  if k = 0 then bernPMF (if θ = 2 then 1 / 3 else 2 / 3) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)
  else if k = 1 then bernPMF (if θ = 1 then 1 / 3 else 2 / 3) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)
  else bernPMF (if θ = 0 then 1 / 4 else if θ = 1 then 1 / 2 else 3 / 4)
    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

private lemma ceSource_pos (k θ : Fin 3) (x : Fin 2) : 0 < (ceSource k θ x).toReal := by
  fin_cases k <;> fin_cases θ <;> fin_cases x <;> simp [ceSource, bernPMF_toReal] <;> norm_num

private lemma mem_obsEquivSet_singleton_iff {Θ D : Type*} [Fintype Θ] {O : D → Type*}
    [∀ i, MeasurableSpace (O i)] [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (ℓ : (i : D) → Θ → PMF (O i)) (θ θ' : Θ) (i : D) :
    θ' ∈ obsEquivSet ℓ θ {i} ↔ ∀ x : O i, (ℓ i θ' x).toReal = (ℓ i θ x).toReal := by
  rw [mem_obsEquivSet_iff_forall_likelihood_eq]
  let i₀ : ({i} : Finset D) := ⟨i, Finset.mem_singleton_self i⟩
  have huniv : (Finset.univ : Finset ({i} : Finset D)) = {i₀} := by
    ext j; simp [i₀, Subtype.ext_iff, Finset.mem_singleton.mp j.2]
  refine ⟨fun h x ↦ ?_, fun h o ↦ Finset.prod_congr rfl fun j _ ↦ ?_⟩
  · have ho := h fun j ↦ (Finset.mem_singleton.mp j.2).symm ▸ x
    rw [jointLikelihood_def, jointLikelihood_def, huniv, Finset.prod_singleton,
      Finset.prod_singleton] at ho
    simpa [i₀] using ho
  · rcases j with ⟨j_val, hj⟩; rcases Finset.mem_singleton.mp hj with rfl; exact h (o ⟨j_val, hj⟩)

private lemma obsEquivSet_ceSource_comp {D : Type*} (σ : D → Fin 3) (p : Fin 3) (i : D) :
    obsEquivSet (fun j ↦ ceSource (σ j)) p {i} = obsEquivSet ceSource p {σ i} := by
  ext θ'; rw [mem_obsEquivSet_singleton_iff, mem_obsEquivSet_singleton_iff]

private lemma ceSource_obsEquiv_zero :
    obsEquivSet ceSource 0 ({0} : Finset (Fin 3)) = {0, 1} ∧
      obsEquivSet ceSource 1 ({0} : Finset (Fin 3)) = {0, 1} ∧
      obsEquivSet ceSource 2 ({0} : Finset (Fin 3)) = {2} ∧
      obsEquivSet ceSource 0 ({1} : Finset (Fin 3)) = {0, 2} ∧
      ∀ p : Fin 3, obsEquivSet ceSource p ({2} : Finset (Fin 3)) = {p} := by
  refine ⟨?_, ?_, ?_, ?_, fun p ↦ ?_⟩ <;>
    (ext θ'; rw [mem_obsEquivSet_singleton_iff, Fin.forall_fin_two])
  · fin_cases θ' <;> simp [ceSource, bernPMF_toReal]; norm_num
  · fin_cases θ' <;> simp [ceSource, bernPMF_toReal]; norm_num
  · fin_cases θ' <;> simp [ceSource, bernPMF_toReal] <;> norm_num
  · fin_cases θ' <;> simp [ceSource, bernPMF_toReal]; norm_num
  · fin_cases p <;> fin_cases θ' <;> simp [ceSource, bernPMF_toReal] <;> norm_num

private noncomputable def cePenaltyMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) then 2 / 5 else 3 / 5

private lemma isPenaltyMatrix_cePenaltyMatrix : IsPenaltyMatrix cePenaltyMatrix := by
  refine isPenaltyMatrix_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ by simp [cePenaltyMatrix]⟩
  · fin_cases i <;> fin_cases j <;> simp [cePenaltyMatrix] <;> norm_num
  · fin_cases i <;> simp [cePenaltyMatrix, Fin.sum_univ_three] <;> norm_num

private lemma hasDistinctRowPenalties_cePenaltyMatrix :
    HasDistinctRowPenalties cePenaltyMatrix := by
  rw [hasDistinctRowPenalties_iff]; intro p i j hij
  fin_cases p <;> fin_cases i <;> fin_cases j <;> simp_all [cePenaltyMatrix] <;> norm_num

private lemma maxPenaltyUtility_ce_eq {D : Type*} {ℓ : D → Fin 3 → PMF (Fin 2)} (p : Fin 3)
    (I : Finset D) {S : Finset (Fin 3)} (hS : obsEquivSet ℓ p I = S) (hne : S.Nonempty) :
    maxPenaltyUtility ℓ cePenaltyMatrix p I =
      1 - S.sup' hne (fun θ_i ↦ cePenaltyMatrix p θ_i) := by
  rw [maxPenaltyUtility_def, maxMisclassPenalty_def]
  exact congrArg (1 - ·) (Finset.sup'_congr (obsEquivSet_nonempty ℓ p I) hS fun _ _ ↦ rfl)

private lemma maxPenaltyUtility_ce_empty {D : Type*} (ℓ : D → Fin 3 → PMF (Fin 2)) (p : Fin 3) :
    maxPenaltyUtility ℓ cePenaltyMatrix p ∅ = 2 / 5 := by
  have huniv3 : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
  rw [maxPenaltyUtility_ce_eq p ∅ ((obsEquivSet_empty ℓ p).trans huniv3) (by decide)]
  fin_cases p <;> simp [Finset.sup'_insert, Finset.sup'_singleton, cePenaltyMatrix] <;> norm_num

private lemma mpisUtility_ceSource_comp {D : Type*} (σ : D → Fin 3) (i : D) :
    mpisUtility (fun j ↦ ceSource (σ j)) cePenaltyMatrix {i} =
      mpisUtility ceSource cePenaltyMatrix {σ i} := by
  simp only [mpisUtility_def, maxPenaltyUtility_def, maxMisclassPenalty_def]
  exact Finset.sum_congr rfl fun p _ ↦ congrArg (1 - ·)
    (Finset.sup'_congr (obsEquivSet_nonempty _ p {i}) (obsEquivSet_ceSource_comp σ p i)
      fun _ _ ↦ rfl)

/-- Genuine-carrier counterexample showing that for non-uniform positive source costs `c i > 0`,
`mcisGreedySet` can strictly exceed `(1 + (1 / penaltyRatio Ξ) * log(...)) * c(I_opt)`. -/
theorem exists_mcisGreedy_nonuniform_cost_counterexample :
    ∃ (ℓ : (i : Fin 3) → Fin 3 → PMF (Fin 2)) (Ξ : Matrix (Fin 3) (Fin 3) ℝ)
      (R : Fin 3 → ℝ) (c : Fin 3 → ℝ) (I_opt : Finset (Fin 3)),
      (∀ i θ x, 0 < (ℓ i θ x).toReal) ∧ IsPenaltyMatrix Ξ ∧ HasDistinctRowPenalties Ξ ∧
      (∀ θ, 0 ≤ R θ ∧ R θ ≤ 1) ∧ IsMCISFeasible ℓ Ξ R Finset.univ ∧ (∀ i, 0 < c i) ∧
      0 < mcisGreedyTime ℓ Ξ R c ∧ IsMCISOptimal ℓ Ξ R c I_opt ∧
      (1 + (1 / penaltyRatio Ξ) *
        Real.log ((mcisCoverObj ℓ Ξ R Finset.univ - mcisCoverObj ℓ Ξ R ∅) /
          (mcisCoverObj ℓ Ξ R Finset.univ -
            mcisCoverObj ℓ Ξ R (mcisGreedySeq ℓ Ξ R c (mcisGreedyTime ℓ Ξ R c - 1))))) *
        sourceCost c I_opt < sourceCost c (mcisGreedySet ℓ Ξ R c) := by
  let ℓ : (i : Fin 3) → Fin 3 → PMF (Fin 2) := ceSource; let Ξ := cePenaltyMatrix
  let R : Fin 3 → ℝ := fun θ ↦ if θ = 0 then 0 else 1
  let c : Fin 3 → ℝ := fun i ↦ if i = 2 then 5 / 2 else 1; let I_opt : Finset (Fin 3) := {0, 1}
  have hΞ := isPenaltyMatrix_cePenaltyMatrix; have hdist := hasDistinctRowPenalties_cePenaltyMatrix
  have hℓ : ∀ (i θ : Fin 3) (x : Fin 2), 0 < (ℓ i θ x).toReal := ceSource_pos
  have hR : ∀ θ : Fin 3, 0 ≤ R θ ∧ R θ ≤ 1 := fun θ ↦ by fin_cases θ <;> simp [R]
  have hc : ∀ i : Fin 3, 0 < c i := fun i ↦ by fin_cases i <;> simp [c]
  rcases ceSource_obsEquiv_zero with ⟨hF0, _, _, hF1, hF2_all⟩
  have hz_eq : ∀ I : Finset (Fin 3), mcisCoverObj ℓ Ξ R I = maxPenaltyUtility ℓ Ξ 0 I := fun I ↦ by
    rw [mcisCoverObj_def, Fin.sum_univ_three, mcisTruncatedUtility_def, mcisTruncatedUtility_def,
      mcisTruncatedUtility_def]
    change min (maxPenaltyUtility ℓ Ξ 0 I) (1 - 0) + min (maxPenaltyUtility ℓ Ξ 1 I) (1 - 1) +
      min (maxPenaltyUtility ℓ Ξ 2 I) (1 - 1) = maxPenaltyUtility ℓ Ξ 0 I
    rw [sub_zero, sub_self, min_eq_left (maxPenaltyUtility_le_one ℓ hΞ 0 I),
      min_eq_right (maxPenaltyUtility_nonneg ℓ hΞ 1 I),
      min_eq_right (maxPenaltyUtility_nonneg ℓ hΞ 2 I)]; ring
  have hz_empty : mcisCoverObj ℓ Ξ R ∅ = 2 / 5 := (hz_eq ∅).trans (maxPenaltyUtility_ce_empty ℓ 0)
  have hz0 : mcisCoverObj ℓ Ξ R {0} = 3 / 5 := by
    rw [hz_eq, maxPenaltyUtility_ce_eq 0 {0} hF0 (by decide)]
    simp [Finset.sup'_insert, Finset.sup'_singleton, cePenaltyMatrix]; norm_num
  have hz1 : mcisCoverObj ℓ Ξ R {1} = 2 / 5 := by
    rw [hz_eq, maxPenaltyUtility_ce_eq 0 {1} hF1 (by decide)]
    simp [Finset.sup'_insert, Finset.sup'_singleton, cePenaltyMatrix]; norm_num
  have hz2 : mcisCoverObj ℓ Ξ R {2} = 1 := by
    rw [hz_eq, maxPenaltyUtility_ce_eq 0 {2} (hF2_all 0) (by decide)]
    simp [Finset.sup'_singleton, cePenaltyMatrix]
  have hz_univ : mcisCoverObj ℓ Ξ R Finset.univ = 1 :=
    le_antisymm ((hz_eq Finset.univ).trans_le (maxPenaltyUtility_le_one ℓ hΞ 0 Finset.univ))
      (hz2 ▸ mcisCoverObj_mono hℓ Ξ R (Finset.subset_univ {2}))
  have huniv : IsMCISFeasible ℓ Ξ R Finset.univ := by
    rw [isMCISFeasible_iff]; intro θ_p; fin_cases θ_p
    · have h0 : maxPenaltyUtility ℓ Ξ 0 Finset.univ = 1 := by rw [← hz_eq, hz_univ]
      rw [maxPenaltyUtility_def] at h0; simp [R]; linarith
    · simpa [R] using maxMisclassPenalty_le_one ℓ hΞ 1 Finset.univ
    · simpa [R] using maxMisclassPenalty_le_one ℓ hΞ 2 Finset.univ
  have hz_opt : mcisCoverObj ℓ Ξ R I_opt = 1 := by
    have hF_opt : obsEquivSet ℓ 0 I_opt = {0} := by
      change obsEquivSet ℓ 0 (insert 0 {1}) = {0}; rw [obsEquivSet_insert hℓ, hF0, hF1]; decide
    rw [hz_eq, maxPenaltyUtility_ce_eq 0 I_opt hF_opt (by decide)]
    simp [Finset.sup'_singleton, cePenaltyMatrix]
  have hcost_opt : sourceCost c I_opt = 2 := by
    change sourceCost c (insert 0 {1}) = 2
    rw [sourceCost_insert c (by decide), sourceCost_def, Finset.sum_singleton]; simp [c]; norm_num
  have hopt : IsMCISOptimal ℓ Ξ R c I_opt := by
    refine isMCISOptimal_iff.mpr
      ⟨(isMCISFeasible_iff_mcisCoverObj_eq huniv I_opt).mpr (hz_opt.trans hz_univ.symm),
        fun J hJ ↦ ?_⟩
    have hzJ := ((isMCISFeasible_iff_mcisCoverObj_eq huniv J).mp hJ).trans hz_univ
    by_cases h2J : (2 : Fin 3) ∈ J
    · have hle : c 2 ≤ sourceCost c J :=
        sourceCost_def c J ▸ Finset.single_le_sum (fun i _ ↦ (hc i).le) h2J
      rw [hcost_opt]; simp [c] at hle; linarith
    · have h0J : (0 : Fin 3) ∈ J := by
        by_contra h0J
        linarith [mcisCoverObj_mono hℓ Ξ R (fun x hx ↦ by fin_cases x <;> simp_all : J ⊆ {1}), hz1]
      have h1J : (1 : Fin 3) ∈ J := by
        by_contra h1J
        linarith [mcisCoverObj_mono hℓ Ξ R (fun x hx ↦ by fin_cases x <;> simp_all : J ⊆ {0}), hz0]
      exact sourceCost_mono_of_nonneg (fun i ↦ (hc i).le) fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ h0J) (fun h ↦ (Finset.mem_singleton.mp h) ▸ h1J)
  have hseq1 : weightedGreedyCoverSeq (mcisCoverObj ℓ Ξ R) c Finset.univ 1 = {2} := by
    rw [weightedGreedyCoverSeq_succ, weightedGreedyCoverSeq_zero]
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_weightedGreedyCoverStep (c := c)
      (by rw [hz_empty, hz_univ]; norm_num : mcisCoverObj ℓ Ξ R ∅ < mcisCoverObj ℓ Ξ R Finset.univ)
      (⟨2, by simp⟩ : (Finset.univ \ ∅).Nonempty)
    have hm2 := hm_max 2 (by simp); simp only [Finset.insert_empty] at hm2 hm_eq
    suffices m = 2 by rw [hm_eq, this]
    fin_cases m
    · dsimp at hm2; change (mcisCoverObj ℓ Ξ R {2} - mcisCoverObj ℓ Ξ R ∅) / c 2 ≤
        (mcisCoverObj ℓ Ξ R {0} - mcisCoverObj ℓ Ξ R ∅) / c 0 at hm2
      rw [hz0, hz2, hz_empty] at hm2; simp [c] at hm2; norm_num at hm2
    · dsimp at hm2; change (mcisCoverObj ℓ Ξ R {2} - mcisCoverObj ℓ Ξ R ∅) / c 2 ≤
        (mcisCoverObj ℓ Ξ R {1} - mcisCoverObj ℓ Ξ R ∅) / c 1 at hm2
      rw [hz1, hz2, hz_empty] at hm2; simp [c] at hm2; norm_num at hm2
    · rfl
  have hseq_ge : ∀ t : ℕ, 1 ≤ t →
      weightedGreedyCoverSeq (mcisCoverObj ℓ Ξ R) c Finset.univ t = {2} := by
    intro t ht; induction t with
    | zero => omega
    | succ k ih =>
      exact (eq_or_lt_of_le ht).elim (· ▸ hseq1) fun hk ↦ by
        rw [weightedGreedyCoverSeq_succ, ih (Nat.lt_succ_iff.mp hk),
          weightedGreedyCoverStep_of_not c (by rw [hz2, hz_univ]; simp)]
  have hT_pos : 0 < mcisGreedyTime ℓ Ξ R c := Nat.pos_iff_ne_zero.mpr fun hT0 ↦ by
    have hcov := (isMCISFeasible_iff_mcisCoverObj_eq huniv _).mp
      (mcisGreedySet_isMCISFeasible hℓ huniv c)
    rw [(mcisGreedySet_cost_eq_zero_of_time_zero ℓ Ξ R c hT0).1, hz_empty, hz_univ] at hcov
    norm_num at hcov
  have hcost_set : sourceCost c (mcisGreedySet ℓ Ξ R c) = 5 / 2 := by
    rw [mcisGreedySet_eq_seq, mcisGreedySeq_def, hseq_ge _ hT_pos, sourceCost_def,
      Finset.sum_singleton]; simp [c]
  have hlog_zero : Real.log ((mcisCoverObj ℓ Ξ R Finset.univ - mcisCoverObj ℓ Ξ R ∅) /
      (mcisCoverObj ℓ Ξ R Finset.univ -
        mcisCoverObj ℓ Ξ R (mcisGreedySeq ℓ Ξ R c (mcisGreedyTime ℓ Ξ R c - 1)))) = 0 := by
    rw [mcisGreedySeq_def]
    rcases lt_or_ge (mcisGreedyTime ℓ Ξ R c) 2 with hT1 | hT2
    · rw [show mcisGreedyTime ℓ Ξ R c - 1 = 0 by omega,
        weightedGreedyCoverSeq_zero, hz_univ, hz_empty]
      norm_num
    · rw [hseq_ge _ (by omega), hz_univ, hz2, sub_self, div_zero, Real.log_zero]
  refine ⟨ℓ, Ξ, R, c, I_opt, hℓ, hΞ, hdist, hR, huniv, hc, hT_pos, hopt, ?_⟩
  rw [hlog_zero, mul_zero, add_zero, one_mul, hcost_opt, hcost_set]; norm_num

/-- Genuine-carrier counterexample showing that the threshold-greedy loop `while t ≤ K`
(`mpisGreedySet`) can exceed the budget `K` by one step when total source cost exceeds `K`. -/
theorem exists_mpisGreedy_budget_overshoot_counterexample :
    ∃ (ℓ : (i : Fin 2) → Fin 3 → PMF (Fin 2)) (Ξ : Matrix (Fin 3) (Fin 3) ℝ)
      (c : Fin 2 → ℝ) (K : ℝ) (I_opt : Finset (Fin 2)),
      (∀ i θ x, 0 < (ℓ i θ x).toReal) ∧ IsPenaltyMatrix Ξ ∧ HasDistinctRowPenalties Ξ ∧
      (∀ i, 0 < c i) ∧ 0 < K ∧ IsMPISOptimal ℓ Ξ c K I_opt ∧
      K < sourceCost c (mpisGreedySet ℓ Ξ c K) ∧
      ¬ IsMPISFeasible c K (mpisGreedySet ℓ Ξ c K) := by
  let σ : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
  let ℓ : (i : Fin 2) → Fin 3 → PMF (Fin 2) := fun i ↦ ceSource (σ i); let Ξ := cePenaltyMatrix
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3 / 2; let K : ℝ := 1
  let I_opt : Finset (Fin 2) := {0}
  have hΞ := isPenaltyMatrix_cePenaltyMatrix; have hdist := hasDistinctRowPenalties_cePenaltyMatrix
  have hℓ : ∀ (i : Fin 2) (θ : Fin 3) (x : Fin 2), 0 < (ℓ i θ x).toReal := fun _ ↦ ceSource_pos _
  have hc : ∀ i : Fin 2, 0 < c i := fun i ↦ by fin_cases i <;> simp [c]
  rcases ceSource_obsEquiv_zero with ⟨hF0_0, hF0_1, hF0_2, _, hF2_all⟩
  have hΛ_empty : mpisUtility ℓ Ξ ∅ = 6 / 5 := by
    rw [mpisUtility_def, Fin.sum_univ_three, maxPenaltyUtility_ce_empty, maxPenaltyUtility_ce_empty,
      maxPenaltyUtility_ce_empty]; norm_num
  have hΛ0 : mpisUtility ℓ Ξ {0} = 11 / 5 := by
    rw [mpisUtility_ceSource_comp σ 0]; change mpisUtility ceSource cePenaltyMatrix {0} = 11 / 5
    rw [mpisUtility_def, Fin.sum_univ_three, maxPenaltyUtility_ce_eq 0 {0} hF0_0 (by decide),
      maxPenaltyUtility_ce_eq 1 {0} hF0_1 (by decide),
      maxPenaltyUtility_ce_eq 2 {0} hF0_2 (by decide)]
    simp [Finset.sup'_insert, Finset.sup'_singleton, cePenaltyMatrix]; norm_num
  have hΛ1 : mpisUtility ℓ Ξ {1} = 3 := by
    rw [mpisUtility_ceSource_comp σ 1]; change mpisUtility ceSource cePenaltyMatrix {2} = 3
    rw [mpisUtility_def, Fin.sum_univ_three, maxPenaltyUtility_ce_eq 0 {2} (hF2_all 0) (by decide),
      maxPenaltyUtility_ce_eq 1 {2} (hF2_all 1) (by decide),
      maxPenaltyUtility_ce_eq 2 {2} (hF2_all 2) (by decide)]
    simp [Finset.sup'_singleton, cePenaltyMatrix]; norm_num
  have hopt_feas : IsMPISFeasible c K I_opt := by
    rw [isMPISFeasible_iff, sourceCost_def, Finset.sum_singleton]; simp [c, K]
  have hopt : IsMPISOptimal ℓ Ξ c K I_opt := (isMPISOptimal_iff_max_mpisUtility ℓ Ξ c K I_opt).mpr
    ⟨hopt_feas, fun J hJ ↦ mpisUtility_mono hℓ Ξ fun x hx ↦ by
      fin_cases x
      · exact Finset.mem_singleton_self 0
      · exfalso; have hJK := isMPISFeasible_iff.mp hJ
        have hle : c 1 ≤ sourceCost c J :=
          sourceCost_def c J ▸ Finset.single_le_sum (fun i _ ↦ (hc i).le) hx
        simp [c, K] at hle hJK; linarith⟩
  have hseq1 : greedyThresholdSeq (mpisUtility ℓ Ξ) c Finset.univ K 1 = {1} := by
    rw [greedyThresholdSeq_succ, greedyThresholdSeq_zero]
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyThresholdStep (f := mpisUtility ℓ Ξ)
      (by simp [K] : ∑ i ∈ (∅ : Finset (Fin 2)), c i ≤ K)
      (⟨1, by simp⟩ : ((Finset.univ : Finset (Fin 2)) \ ∅).Nonempty)
    have hm1 := hm_max 1 (by simp); simp only [Finset.insert_empty] at hm1 hm_eq
    suffices m = 1 by rw [hm_eq, this]
    fin_cases m
    · dsimp at hm1; change (mpisUtility ℓ Ξ {1} - mpisUtility ℓ Ξ ∅) / c 1 ≤
        (mpisUtility ℓ Ξ {0} - mpisUtility ℓ Ξ ∅) / c 0 at hm1
      rw [hΛ0, hΛ1, hΛ_empty] at hm1; simp [c] at hm1; norm_num at hm1
    · rfl
  have hT_pos : 1 ≤ mpisGreedyTime ℓ Ξ c K := by
    by_contra h0
    have happr := mpisGreedySet_utility_approx hℓ hdist hc hopt_feas
    rw [mpisGreedySet_eq_seq, mpisGreedySeq_def, show mpisGreedyTime ℓ Ξ c K = 0 by omega,
      greedyThresholdSeq_zero, hΛ_empty, show mpisUtility ℓ Ξ I_opt = 11 / 5 from hΛ0] at happr
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (penaltyRatio_pos hdist))]
  have hcost_ge : 3 / 2 ≤ sourceCost c (mpisGreedySet ℓ Ξ c K) := by
    have hsub1 : ({1} : Finset (Fin 2)) ⊆ mpisGreedySet ℓ Ξ c K := by
      rw [← hseq1, mpisGreedySet_eq_seq, mpisGreedySeq_def]
      exact greedyThresholdSeq_mono (mpisUtility ℓ Ξ) c Finset.univ K hT_pos
    exact (show (3 / 2 : ℝ) = sourceCost c {1} by
      rw [sourceCost_def, Finset.sum_singleton]; simp [c]).le.trans
      (sourceCost_mono_of_nonneg (fun i ↦ (hc i).le) hsub1)
  exact ⟨ℓ, Ξ, c, K, I_opt, hℓ, hΞ, hdist, hc, by simp [K], hopt, by simp only [K]; linarith,
    by rw [isMPISFeasible_iff]; simp only [K]; linarith⟩

end ErrataCounterexamples

end Papers.arxiv_2405_10930
