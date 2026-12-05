module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Load
   Balancing in Federated Learning", arXiv:2408.00217 (v1), https://arxiv.org/abs/2408.00217v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00217.VarianceOptimization

/-!
# Concrete Parameter Regimes and Simulation Benchmarks

This module instantiates the optimal age-based Markov chain policies and variance bounds on the
concrete parameter configurations studied in Section IV and across all
regimes of Theorems 1 and 2 of Javani and Wang, *Load Balancing in Federated Learning*
(`arXiv:2408.00217v1`):

1. **Simulation configuration (`n = 100`, `k = 15`, `m = 10`, Section IV)**:
   in the saturated regime `m = 10 ≥ ⌊100 / 15⌋ = 6`, the optimal transition probabilities are
   `p_0^* = ... = p_4^* = 0`, `p_5^* = 1 / 3`, and `p_6^* = ... = p_{10}^* = 1`, achieving
   minimum return-time variance `2 / 9` (compared to `340 / 9` under random selection), unichain
   ergodicity (`Matrix.IsUnichain`), and path-space return-time variance `2 / 9`.
2. **Non-saturated regime (`n = 100`, `k = 15`, `m = 4 ≤ ⌊100 / 15⌋ - 1 = 5`)**:
   the optimal transition probabilities `[0, 0, 0, 0, 3 / 8]` achieve variance `40 / 9`, strictly
   between `2 / 9` (`m = 10`) and `340 / 9` (random selection).
3. **Both `m = 1` regimes (Theorem 1)**:
   concrete witnesses `(n = 10, k = 3, m = 1)` (`k ≤ n / 2`, variance `28 / 9 < 70 / 9`) and
   `(n = 10, k = 7, m = 1)` (`k ≥ n / 2`, variance `12 / 49 < 30 / 49`).

## Main declarations

* `Papers.arxiv_2408_00217.simBenchmark_feasible`,
  `Papers.arxiv_2408_00217.simBenchmark_isUnichain`,
  `Papers.arxiv_2408_00217.simBenchmark_optimal_probs`,
  `Papers.arxiv_2408_00217.simBenchmark_optimal_variance`,
  `Papers.arxiv_2408_00217.simBenchmark_pathSpace_variance`,
  `Papers.arxiv_2408_00217.simBenchmark_randomSelection_variance`.
* `Papers.arxiv_2408_00217.nonsaturatedBenchmark_feasible`,
  `Papers.arxiv_2408_00217.nonsaturatedBenchmark_optimal_variance`.
* `Papers.arxiv_2408_00217.m1LowRateBenchmark_feasible`,
  `Papers.arxiv_2408_00217.m1LowRateBenchmark_variance`,
  `Papers.arxiv_2408_00217.m1HighRateBenchmark_feasible`,
  `Papers.arxiv_2408_00217.m1HighRateBenchmark_variance`.

## Source correspondence

* `globecom2024.tex` (`arXiv:2408.00217v1`), Section III
  (Theorems 1–2) and Section IV (`\label{sec:simulation}`, `n = 100, k = 15, m = 10`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2408_00217

/-! ### 1. Section IV Simulation Configuration (`n = 100, k = 15, m = 10`) -/

section SimulationBenchmark

private lemma floor_100_div_15 : ⌊((100 : ℕ) : ℝ) / ((15 : ℕ) : ℝ)⌋₊ = 6 := by
  rw [Nat.floor_eq_iff (by norm_num)]
  constructor <;> norm_num

/-- Joint feasibility of the optimal policy for the Section IV simulation configuration
`(n = 100, k = 15, m = 10)`. -/
theorem simBenchmark_feasible :
    IsFeasibleAgePolicy 100 15 10 (optimalPolicyGeneral 100 15 10) :=
  isFeasibleAgePolicy_optimalPolicyGeneral (by omega) (by omega) (by omega)

/-- Unichain property of the optimal Markov chain transition matrix for `(n = 100, k = 15, m = 10)`.
-/
theorem simBenchmark_isUnichain :
    (ageTransitionMatrix 10 (optimalPolicyGeneral 100 15 10)).IsUnichain :=
  isUnichain_ageTransitionMatrix simBenchmark_feasible.1 simBenchmark_feasible.2.1
    simBenchmark_feasible.2.2.1

/-- Explicit optimal transition probabilities for `(n = 100, k = 15, m = 10)`:
`p_j^* = 0` for `j < 5`, `p_5^* = 1 / 3`, and `p_j^* = 1` for `6 ≤ j ≤ 10`. -/
theorem simBenchmark_optimal_probs :
    (∀ j : Fin 11, j.val < 5 → optimalPolicyGeneral 100 15 10 j = 0) ∧
      optimalPolicyGeneral 100 15 10 ⟨5, by omega⟩ = 1 / 3 ∧
      (∀ j : Fin 11, 6 ≤ j.val → optimalPolicyGeneral 100 15 10 j = 1) := by
  have hfl := floor_100_div_15
  obtain ⟨h0, h5, h6, _, _⟩ := optimal_general_case_ge (n := 100) (k := 15) (m := 10)
    (by omega) (by omega) (by omega) (by rw [hfl]; omega)
  refine ⟨fun j hj ↦ h0 j (by rw [hfl]; omega), ?_, fun j hj ↦ h6 j (by rw [hfl]; omega)⟩
  simp only [hfl] at h5
  exact h5.trans (by norm_num)

/-- Minimum return-time variance for `(n = 100, k = 15, m = 10)` equals `2 / 9`. -/
theorem simBenchmark_optimal_variance :
    returnTimeVariance 10 (optimalPolicyGeneral 100 15 10) = 2 / 9 := by
  have hfl := floor_100_div_15
  obtain ⟨_, _, _, hvar, _⟩ := optimal_general_case_ge (n := 100) (k := 15) (m := 10)
    (by omega) (by omega) (by omega) (by rw [hfl]; omega)
  rw [hvar, hfl]
  norm_num

/-- Path-space return-time variance `ProbabilityTheory.variance (ageReturnTimeReal 10)` under the
optimal Markov chain for `(n = 100, k = 15, m = 10)` equals `2 / 9`. -/
theorem simBenchmark_pathSpace_variance :
    variance (ageReturnTimeReal 10)
        (markovChainLaw (Measure.dirac 0)
          (ageTransitionKernel simBenchmark_feasible.1 simBenchmark_feasible.2.1)) = 2 / 9 := by
  rw [variance_returnTime_eq_returnTimeVariance (by omega) simBenchmark_feasible.1
    simBenchmark_feasible.2.1 simBenchmark_feasible.2.2.1, simBenchmark_optimal_variance]

/-- Random selection variance for `(n = 100, k = 15)` equals `340 / 9`, which is `170` times
larger than the optimal Markov chain variance `2 / 9`. -/
theorem simBenchmark_randomSelection_variance :
    variance (Nat.cast : ℕ → ℝ) (randomSelectionShiftedLaw 100 15 (by omega) (by omega)) =
      340 / 9 := by
  rw [randomSelection_variance]
  norm_num

end SimulationBenchmark

/-! ### 2. Non-Saturated Regime (`n = 100, k = 15, m = 4`) and `m = 1` Regimes -/

section RegimeBenchmarks

/-- Joint feasibility in the non-saturated regime `(n = 100, k = 15, m = 4 ≤ ⌊100 / 15⌋ - 1)`. -/
theorem nonsaturatedBenchmark_feasible :
    IsFeasibleAgePolicy 100 15 4 (optimalPolicyGeneral 100 15 4) :=
  isFeasibleAgePolicy_optimalPolicyGeneral (by omega) (by omega) (by omega)

/-- In the non-saturated regime `(n = 100, k = 15, m = 4)`, `p_4^* = 3 / 8` and the minimum
variance equals `40 / 9`. -/
theorem nonsaturatedBenchmark_optimal_variance :
    optimalPolicyGeneral 100 15 4 (Fin.last 4) = 3 / 8 ∧
      returnTimeVariance 4 (optimalPolicyGeneral 100 15 4) = 40 / 9 := by
  have hfl := floor_100_div_15
  obtain ⟨_, hlast, hvar, _⟩ := optimal_general_case_le (n := 100) (k := 15) (m := 4)
    (by omega) (by omega) (by omega) (by rw [hfl]; omega)
  rw [hlast, hvar]
  constructor <;> norm_num

/-- Joint feasibility in Theorem 1 Case 1 (`k ≤ n / 2`): `(n = 10, k = 3, m = 1)`. -/
theorem m1LowRateBenchmark_feasible :
    IsFeasibleAgePolicy 10 3 1 (optimalPolicyM1 10 3) :=
  isFeasibleAgePolicy_optimalPolicyM1 (by omega) (by omega)

/-- Theorem 1 Case 1 variance check for `(n = 10, k = 3, m = 1)`: `p^* = [0, 3 / 7]` and
`Var[X] = 28 / 9 < 70 / 9` (random selection). -/
theorem m1LowRateBenchmark_variance :
    optimalPolicyM1 10 3 0 = 0 ∧
      optimalPolicyM1 10 3 1 = 3 / 7 ∧
      returnTimeVariance 1 (optimalPolicyM1 10 3) = 28 / 9 ∧
      variance (Nat.cast : ℕ → ℝ) (randomSelectionShiftedLaw 10 3 (by omega) (by omega)) =
        70 / 9 := by
  obtain ⟨h0, h1, hvar, _⟩ := optimal_m1_case_le_half (n := 10) (k := 3) (by omega) (by omega)
  rw [h0, h1, hvar, randomSelection_variance]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Joint feasibility in Theorem 1 Case 2 (`k ≥ n / 2`): `(n = 10, k = 7, m = 1)`. -/
theorem m1HighRateBenchmark_feasible :
    IsFeasibleAgePolicy 10 7 1 (optimalPolicyM1 10 7) :=
  isFeasibleAgePolicy_optimalPolicyM1 (by omega) (by omega)

/-- Theorem 1 Case 2 variance check for `(n = 10, k = 7, m = 1)`: `p^* = [4 / 7, 1]` and
`Var[X] = 12 / 49 < 30 / 49` (random selection). -/
theorem m1HighRateBenchmark_variance :
    optimalPolicyM1 10 7 0 = 4 / 7 ∧
      optimalPolicyM1 10 7 1 = 1 ∧
      returnTimeVariance 1 (optimalPolicyM1 10 7) = 12 / 49 ∧
      variance (Nat.cast : ℕ → ℝ) (randomSelectionShiftedLaw 10 7 (by omega) (by omega)) =
        30 / 49 := by
  obtain ⟨h0, h1, hvar, _⟩ := optimal_m1_case_ge_half (n := 10) (k := 7)
    (by omega) (by omega) (by omega)
  rw [h0, h1, hvar, randomSelection_variance]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end RegimeBenchmarks

end Papers.arxiv_2408_00217
