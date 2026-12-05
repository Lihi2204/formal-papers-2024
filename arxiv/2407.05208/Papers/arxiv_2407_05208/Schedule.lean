module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Bhayat, Martin Suda, "A Higher-Order
   Vampire (Short Paper)", arXiv:2407.05208, https://arxiv.org/abs/2407.05208. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greedy Strategy Schedule Building and Probabilistic Expected Coverage

This module formalizes the mathematical schedule-building formulations of Section 5
(*Strategies and the Schedule*, `main.tex:448-465`) and Appendix A
(*Note on Probabilistic Schedule Building*, `main.tex:663-723`) of Ahmed Bhayat and Martin Suda,
*A Higher-Order Vampire (Short Paper)* (`arXiv:2407.05208`).

## Main definitions

* `gainPerUnitTime`, `deterministicGreedySchedule`: the deterministic weighted set-cover greedy
  schedule formulation (`main.tex:452-458`), directly reusing
  `Cslib.Algorithms.Lean.SetCover.greedy`.
* `RunStatus`, `successCount`, `timeoutCount`, `nonTimeoutCount`, `runtimeProbEstimate`:
  right-censored empirical solving-probability estimator distinguishing permanent `gaveUp`
  failures from right-censored `timeout` runs (`main.tex:684-710`, Table 3).
* `problemFailureProb`, `problemCoverage`, `expectedCoverage`: independent-strategy probabilistic
  problem coverage and total expected coverage over a problem benchmark (`main.tex:676-679,
  717-722`).

## Main results

* `gainPerUnitTime_le_iff_costPerUncovered_le`: maximizing newly covered problems per unit time is
  equivalent to minimizing Chvátal's `costPerUncovered`.
* `deterministicGreedySchedule_covers`, `deterministicGreedySchedule_time_le_harmonic`,
  `deterministicGreedySchedule_time_le_one_add_log`: coverage and harmonic/`(1 + log d)`
  approximation guarantees via `Cslib.Algorithms.Lean.SetCover`.
* `deterministicGreedySchedule_not_always_optimal`: explicit counterexample verifying that the
  greedy schedule is not guaranteed to be optimal (`main.tex:455-456`).
* `runtimeProbEstimate_nonneg`, `runtimeProbEstimate_le_one`, `runtimeProbEstimate_set_gaveUp`,
  `runtimeProbEstimate_set_success`, `runtimeProbEstimate_set_timeout`, `table3_estimates`:
  bounds, status-transition monotonicity, and exact verification of all five intervals in Table 3
  (`main.tex:690-710`).
* `problemCoverage_insert`, `expectedCoverage_marginalGain`, `monotone_expectedCoverage`,
  `isSubmodular_expectedCoverage`, `expectedCoverage_greedy_approx`: exact marginal-gain formula,
  monotonicity, submodularity (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`), and the
  `(1 - e⁻¹)` greedy approximation bound via
  `Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy`.
* `appendixA_coverage_example`, `appendixA_coverage_example_witness`: exact formalization of the
  numerical example `0.6 + (1 - 0.6) * 0.8 = 0.92` (`main.tex:717-722`).
-/

public section

namespace Papers.arxiv_2407_05208

open Cslib.Algorithms.Lean.SetCover
open Cslib.Algorithms.Lean.Submodular

/-! ### Section 5: Deterministic Weighted Set-Cover Greedy Schedule -/

section DeterministicSchedule

variable {Slice Problem 𝕜 : Type*} [DecidableEq Problem]

/-- Number of newly covered problems per unit time for strategy slice `s` against remaining
uncovered problems `R` (`main.tex:453-455`). -/
@[expose] public def gainPerUnitTime [Field 𝕜]
    (solved : Slice → Finset Problem) (time : Slice → 𝕜) (R : Finset Problem) (s : Slice) : 𝕜 :=
  ((solved s ∩ R).card : 𝕜) / time s

/-- Maximizing newly covered problems per unit time is equivalent to minimizing Chvátal's
`costPerUncovered` among positive-time slices covering at least one remaining problem. -/
theorem gainPerUnitTime_le_iff_costPerUncovered_le [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {solved : Slice → Finset Problem} {time : Slice → 𝕜} {R : Finset Problem}
    {s₁ s₂ : Slice}
    (ht₁ : 0 < time s₁) (ht₂ : 0 < time s₂)
    (h₁ : (solved s₁ ∩ R).Nonempty) (h₂ : (solved s₂ ∩ R).Nonempty) :
    gainPerUnitTime solved time R s₂ ≤ gainPerUnitTime solved time R s₁ ↔
      costPerUncovered solved time R s₁ ≤ costPerUncovered solved time R s₂ := by
  have hc₁ : (0 : 𝕜) < ((solved s₁ ∩ R).card : 𝕜) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr h₁)
  have hc₂ : (0 : 𝕜) < ((solved s₂ ∩ R).card : 𝕜) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr h₂)
  unfold gainPerUnitTime costPerUncovered
  rw [div_le_div_iff₀ ht₂ ht₁, div_le_div_iff₀ hc₁ hc₂]
  constructor <;> intro h <;> linarith

/-- Deterministic greedy weighted set-cover schedule (`main.tex:452-458`), directly defined via
`Cslib.Algorithms.Lean.SetCover.greedy`. -/
public abbrev deterministicGreedySchedule [Field 𝕜] [LinearOrder 𝕜]
    (solved : Slice → Finset Problem) (time : Slice → 𝕜)
    (slices : List Slice) (problems : Finset Problem) : List Slice :=
  Cslib.Algorithms.Lean.SetCover.greedy solved time slices problems

/-- Every problem solvable by some available strategy slice is covered by
`deterministicGreedySchedule`. -/
theorem deterministicGreedySchedule_covers [Field 𝕜] [LinearOrder 𝕜]
    {solved : Slice → Finset Problem} {time : Slice → 𝕜}
    {slices : List Slice} {problems : Finset Problem}
    (hcov : ∀ p ∈ problems, ∃ s ∈ slices, p ∈ solved s) :
    ∀ p ∈ problems, ∃ s ∈ deterministicGreedySchedule solved time slices problems, p ∈ solved s :=
  Cslib.Algorithms.Lean.SetCover.greedy_covers hcov

/-- Every slice selected by `deterministicGreedySchedule` comes from the candidate list `slices`. -/
theorem deterministicGreedySchedule_subset [Field 𝕜] [LinearOrder 𝕜]
    {solved : Slice → Finset Problem} {time : Slice → 𝕜}
    {slices : List Slice} {problems : Finset Problem} :
    deterministicGreedySchedule solved time slices problems ⊆ slices :=
  Cslib.Algorithms.Lean.SetCover.greedy_subset

/-- `deterministicGreedySchedule` selects no duplicate strategy slices. -/
theorem deterministicGreedySchedule_nodup [Field 𝕜] [LinearOrder 𝕜]
    {solved : Slice → Finset Problem} {time : Slice → 𝕜}
    {slices : List Slice} {problems : Finset Problem} :
    (deterministicGreedySchedule solved time slices problems).Nodup :=
  Cslib.Algorithms.Lean.SetCover.nodup_greedy

/-- Chvátal's harmonic approximation bound (`main.tex:452`): total schedule time is at most
`H_d` times the time of any feasible covering schedule `C`, where `d` bounds the number of
problems solved by each slice in `C`. -/
theorem deterministicGreedySchedule_time_le_harmonic [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜]
    {solved : Slice → Finset Problem} {time : Slice → 𝕜}
    {slices : List Slice} {problems : Finset Problem} {C : Finset Slice} {d : ℕ}
    (ht : ∀ s ∈ slices, 0 ≤ time s) (hC : ∀ s ∈ C, s ∈ slices)
    (hcov : ∀ p ∈ problems, ∃ s ∈ C, p ∈ solved s)
    (hd : ∀ s ∈ C, (solved s ∩ problems).card ≤ d) :
    ((deterministicGreedySchedule solved time slices problems).map time).sum ≤
      (harmonic d : 𝕜) * ∑ s ∈ C, time s :=
  Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul ht hC hcov hd

/-- Logarithmic approximation bound over `ℝ`: total schedule time is at most `(1 + log d)` times
the time of any feasible covering schedule `C` (for `d ≥ 1`). -/
theorem deterministicGreedySchedule_time_le_one_add_log
    {solved : Slice → Finset Problem} {time : Slice → ℝ}
    {slices : List Slice} {problems : Finset Problem} {C : Finset Slice} {d : ℕ}
    (ht : ∀ s ∈ slices, 0 ≤ time s) (hC : ∀ s ∈ C, s ∈ slices)
    (hcov : ∀ p ∈ problems, ∃ s ∈ C, p ∈ solved s)
    (hd : ∀ s ∈ C, (solved s ∩ problems).card ≤ d) :
    ((deterministicGreedySchedule solved time slices problems).map time).sum ≤
      (1 + Real.log d) * ∑ s ∈ C, time s :=
  Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul ht hC hcov hd

/-- Verification of `main.tex:455-456` ("This greedy approach does not guarantee an optimal
result"): there exists a finite 3-problem, 3-slice instance with strictly positive times where
`deterministicGreedySchedule` covers all problems at strictly greater total time than the optimal
covering schedule. -/
theorem deterministicGreedySchedule_not_always_optimal :
    ∃ (solved : Fin 3 → Finset (Fin 3)) (time : Fin 3 → ℚ) (slices : List (Fin 3))
      (problems : Finset (Fin 3)) (opt : Finset (Fin 3)),
      (∀ s ∈ slices, 0 < time s) ∧
      (∀ s ∈ opt, s ∈ slices) ∧
      (∀ p ∈ problems, ∃ s ∈ opt, p ∈ solved s) ∧
      (∑ s ∈ opt, time s) <
        ((deterministicGreedySchedule solved time slices problems).map time).sum := by
  let solved : Fin 3 → Finset (Fin 3)
    | 0 => {0, 1}
    | 1 => {2}
    | 2 => {0, 1, 2}
  let time : Fin 3 → ℚ
    | 0 => 4 / 3
    | 1 => 1
    | 2 => 13 / 6
  let slices : List (Fin 3) := [0, 1, 2]
  let problems : Finset (Fin 3) := {0, 1, 2}
  let opt : Finset (Fin 3) := {2}
  refine ⟨solved, time, slices, problems, opt, ?_, ?_, ?_, ?_⟩
  · intro s hs
    fin_cases s <;> norm_num [time]
  · intro s hs
    simp only [opt, Finset.mem_singleton] at hs
    subst hs
    simp [slices]
  · intro p hp
    refine ⟨2, by simp [opt], ?_⟩
    fin_cases p <;> simp [solved]
  · have hb1 : bestSet solved time slices problems = some 0 := by
      cases h : bestSet solved time slices problems with
      | none =>
        have hnone := (bestSet_eq_none_iff.mp h) 0 (by simp [slices])
        have h0 : (0 : Fin 3) ∈ solved 0 ∩ problems := by simp [solved, problems]
        rw [hnone] at h0
        exact absurd h0 (Finset.notMem_empty 0)
      | some i =>
        have ⟨hiJ, _, hmin⟩ := bestSet_spec h
        have h0ne : (solved 0 ∩ problems).Nonempty := ⟨0, by simp [solved, problems]⟩
        have hle := hmin 0 (by simp [slices]) h0ne
        fin_cases i
        · rfl
        · dsimp only at hle
          have hc1 : costPerUncovered solved time problems 1 = 1 := by
            have hcard : (solved 1 ∩ problems).card = 1 := by decide
            simp [costPerUncovered, hcard, time]
          have hc0 : costPerUncovered solved time problems 0 = 2 / 3 := by
            have hcard : (solved 0 ∩ problems).card = 2 := by decide
            simp [costPerUncovered, hcard, time]
            norm_num
          change costPerUncovered solved time problems 1 ≤ costPerUncovered solved time problems 0
            at hle
          linarith
        · dsimp only at hle
          have hc2 : costPerUncovered solved time problems 2 = 13 / 18 := by
            have hcard : (solved 2 ∩ problems).card = 3 := by decide
            simp [costPerUncovered, hcard, time]
            norm_num
          have hc0 : costPerUncovered solved time problems 0 = 2 / 3 := by
            have hcard : (solved 0 ∩ problems).card = 2 := by decide
            simp [costPerUncovered, hcard, time]
            norm_num
          change costPerUncovered solved time problems 2 ≤ costPerUncovered solved time problems 0
            at hle
          linarith
    have hR1 : problems \ solved 0 = ({2} : Finset (Fin 3)) := by decide
    have hb2 : bestSet solved time slices ({2} : Finset (Fin 3)) = some 1 := by
      cases h : bestSet solved time slices ({2} : Finset (Fin 3)) with
      | none =>
        have hnone := (bestSet_eq_none_iff.mp h) 1 (by simp [slices])
        have h2 : (2 : Fin 3) ∈ solved 1 ∩ ({2} : Finset (Fin 3)) := by simp [solved]
        rw [hnone] at h2
        exact absurd h2 (Finset.notMem_empty 2)
      | some i =>
        have ⟨_, hine, hmin⟩ := bestSet_spec h
        have h1ne : (solved 1 ∩ ({2} : Finset (Fin 3))).Nonempty := ⟨2, by simp [solved]⟩
        have hle := hmin 1 (by simp [slices]) h1ne
        fin_cases i
        · have hempty : solved 0 ∩ ({2} : Finset (Fin 3)) = ∅ := by decide
          rw [hempty] at hine
          exact absurd hine Finset.not_nonempty_empty
        · rfl
        · dsimp only at hle
          have hc2 : costPerUncovered solved time ({2} : Finset (Fin 3)) 2 = 13 / 6 := by
            have hcard : (solved 2 ∩ ({2} : Finset (Fin 3))).card = 1 := by decide
            simp [costPerUncovered, hcard, time]
          have hc1 : costPerUncovered solved time ({2} : Finset (Fin 3)) 1 = 1 := by
            have hcard : (solved 1 ∩ ({2} : Finset (Fin 3))).card = 1 := by decide
            simp [costPerUncovered, hcard, time]
          change costPerUncovered solved time ({2} : Finset (Fin 3)) 2 ≤
            costPerUncovered solved time ({2} : Finset (Fin 3)) 1 at hle
          linarith
    have hR2 : ({2} : Finset (Fin 3)) \ solved 1 = ∅ := by decide
    have hb3 : bestSet solved time slices (∅ : Finset (Fin 3)) = none :=
      bestSet_eq_none_iff.mpr fun j _ ↦ by simp
    have hcardP : problems.card = 3 := by decide
    have hgreedy :
        deterministicGreedySchedule solved time slices problems = [0, 1] := by
      unfold deterministicGreedySchedule greedy
      rw [hcardP]
      simp [greedyLoop, hb1, hR1, hb2, hR2, hb3]
    rw [hgreedy]
    norm_num [opt, time]

end DeterministicSchedule

/-! ### Appendix A: Right-Censored Runtime Probability Estimator and Table 3 -/

/-- Outcome status of a single randomized strategy run at a given time snapshot
(`main.tex:685-709`, Table 3). -/
public inductive RunStatus where
  /-- Still running at the current time snapshot (`r`). -/
  | running
  /-- Solved the problem (`success`). -/
  | success
  /-- Terminated prematurely without solving (`gave up`; permanent failure). -/
  | gaveUp
  /-- Interrupted by timeout (`timeout`; right-censored). -/
  | timeout
  deriving DecidableEq

/-- Number of runs that succeeded. -/
@[expose] public def successCount (runs : List RunStatus) : ℕ :=
  runs.count .success

/-- Number of runs interrupted by timeout (right-censored). -/
@[expose] public def timeoutCount (runs : List RunStatus) : ℕ :=
  runs.count .timeout

/-- Number of non-timed-out runs (the denominator of the Appendix A probability estimator). -/
@[expose] public def nonTimeoutCount (runs : List RunStatus) : ℕ :=
  runs.length - timeoutCount runs

/-- Empirical solving-probability estimate from a list of independent randomized runs
(`main.tex:684-710`, Table 3): successes divided by non-timed-out runs.

Right-censored timeouts are excluded from the denominator because a timed-out run could have
succeeded with a larger time limit, whereas `gaveUp` remains in the denominator as a permanent
failure. -/
@[expose] public def runtimeProbEstimate (runs : List RunStatus) : ℚ :=
  (successCount runs : ℚ) / (nonTimeoutCount runs : ℚ)

private theorem count_success_add_timeout_le (runs : List RunStatus) :
    successCount runs + timeoutCount runs ≤ runs.length := by
  induction runs with
  | nil => simp [successCount, timeoutCount]
  | cons r rs ih =>
    cases r <;> simp only [successCount, timeoutCount, List.count_cons, List.length_cons,
      beq_iff_eq, reduceCtorEq, ↓reduceIte] at ih ⊢ <;> omega

/-- The number of succeeding runs never exceeds the number of non-timed-out runs. -/
theorem successCount_le_nonTimeoutCount (runs : List RunStatus) :
    successCount runs ≤ nonTimeoutCount runs := by
  have h := count_success_add_timeout_le runs
  unfold nonTimeoutCount
  omega

/-- The right-censored runtime probability estimate is always nonnegative. -/
theorem runtimeProbEstimate_nonneg (runs : List RunStatus) :
    0 ≤ runtimeProbEstimate runs := by
  unfold runtimeProbEstimate
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The right-censored runtime probability estimate never exceeds `1`. -/
theorem runtimeProbEstimate_le_one (runs : List RunStatus) :
    runtimeProbEstimate runs ≤ 1 := by
  unfold runtimeProbEstimate
  by_cases h0 : nonTimeoutCount runs = 0
  · simp [h0]
  · have hpos : (0 : ℚ) < (nonTimeoutCount runs : ℚ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (successCount_le_nonTimeoutCount runs)

private theorem count_set_of_running (runs : List RunStatus) (i : ℕ) (hi : i < runs.length)
    (hrun : runs[i] = .running) (s : RunStatus) (target : RunStatus) :
    (runs.set i s).count target =
      runs.count target + (if s = target then 1 else 0) - (if .running = target then 1 else 0) := by
  induction runs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hrun
      subst hrun
      simp only [List.set_cons_zero, List.count_cons, beq_iff_eq]
      by_cases hs : s = target <;> by_cases hr : RunStatus.running = target <;> simp [hs, hr]
    | succ k =>
      simp only [List.getElem_cons_succ] at hrun
      have hk : k < rs.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih k hk hrun
      simp only [List.set_cons_succ, List.count_cons, beq_iff_eq]
      have hpos : (if RunStatus.running = target then 1 else 0) ≤ rs.count target := by
        split_ifs with hrt
        · subst hrt
          have hmem : RunStatus.running ∈ rs := hrun ▸ List.getElem_mem hk
          exact List.count_pos_iff.mpr hmem
        · exact Nat.zero_le _
      omega

/-- Transitioning a `running` run to `gaveUp` leaves the probability estimate unchanged
(as at `t₂` in Table 3, `main.tex:702-704`). -/
theorem runtimeProbEstimate_set_gaveUp (runs : List RunStatus) (i : ℕ) (hi : i < runs.length)
    (hrun : runs[i] = .running) :
    runtimeProbEstimate (runs.set i .gaveUp) = runtimeProbEstimate runs := by
  have hs := count_set_of_running runs i hi hrun .gaveUp .success
  have ht := count_set_of_running runs i hi hrun .gaveUp .timeout
  simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero, Nat.sub_zero] at hs ht
  unfold runtimeProbEstimate successCount nonTimeoutCount timeoutCount
  rw [hs, ht, List.length_set]

/-- Transitioning a `running` run to `success` strictly increases the probability estimate
(by `1 / nonTimeoutCount runs`, as at `t₁` and `t₄` in Table 3, `main.tex:700-708`). -/
theorem runtimeProbEstimate_set_success (runs : List RunStatus) (i : ℕ) (hi : i < runs.length)
    (hrun : runs[i] = .running) :
    runtimeProbEstimate runs < runtimeProbEstimate (runs.set i .success) := by
  have hs := count_set_of_running runs i hi hrun .success .success
  have ht := count_set_of_running runs i hi hrun .success .timeout
  simp only [↓reduceIte, reduceCtorEq, Nat.add_zero, Nat.sub_zero] at hs ht
  have hrun_pos : 0 < runs.count .running :=
    List.count_pos_iff.mpr (hrun ▸ List.getElem_mem hi)
  have hnt_pos : 0 < nonTimeoutCount runs := by
    have hdisj : runs.count .running + runs.count .timeout ≤ runs.length := by
      clear hi hrun hs ht hrun_pos
      induction runs with
      | nil => simp
      | cons r rs ih =>
        cases r <;> simp only [List.count_cons, List.length_cons, beq_iff_eq, reduceCtorEq,
          ↓reduceIte] at ih ⊢ <;> omega
    unfold nonTimeoutCount timeoutCount
    omega
  unfold nonTimeoutCount timeoutCount at hnt_pos
  unfold runtimeProbEstimate successCount nonTimeoutCount timeoutCount
  rw [hs, ht, List.length_set]
  have hden : (0 : ℚ) < ((runs.length - runs.count .timeout : ℕ) : ℚ) :=
    Nat.cast_pos.mpr hnt_pos
  rw [div_lt_div_iff_of_pos_right hden]
  push_cast
  linarith

/-- Transitioning a `running` run to `timeout` (with at least one other non-timed-out run
remaining) never decreases the probability estimate, and strictly increases it whenever at least
one run has already succeeded (as at `t₃` in Table 3, `main.tex:704-706`). -/
theorem runtimeProbEstimate_set_timeout (runs : List RunStatus) (i : ℕ) (hi : i < runs.length)
    (hrun : runs[i] = .running) (hrem : 1 < nonTimeoutCount runs) :
    runtimeProbEstimate runs ≤ runtimeProbEstimate (runs.set i .timeout) ∧
      (0 < successCount runs →
        runtimeProbEstimate runs < runtimeProbEstimate (runs.set i .timeout)) := by
  have hs := count_set_of_running runs i hi hrun .timeout .success
  have ht := count_set_of_running runs i hi hrun .timeout .timeout
  simp only [↓reduceIte, reduceCtorEq, Nat.add_zero, Nat.sub_zero] at hs ht
  have hnt_new : nonTimeoutCount (runs.set i .timeout) = nonTimeoutCount runs - 1 := by
    unfold nonTimeoutCount timeoutCount
    rw [ht, List.length_set]
    omega
  have hden₁ : (0 : ℚ) < (nonTimeoutCount runs : ℚ) :=
    Nat.cast_pos.mpr (by omega)
  have hden₂ : (0 : ℚ) < (nonTimeoutCount (runs.set i .timeout) : ℚ) := by
    rw [hnt_new]
    exact Nat.cast_pos.mpr (by omega)
  have hden_lt : (nonTimeoutCount (runs.set i .timeout) : ℚ) < (nonTimeoutCount runs : ℚ) := by
    rw [hnt_new]
    exact Nat.cast_lt.mpr (by omega)
  have hs_eq : successCount (runs.set i .timeout) = successCount runs := hs
  constructor
  · unfold runtimeProbEstimate
    rw [hs_eq, div_le_div_iff₀ hden₁ hden₂]
    have hs_nonneg : (0 : ℚ) ≤ (successCount runs : ℚ) := Nat.cast_nonneg _
    nlinarith
  · intro hspos
    unfold runtimeProbEstimate
    rw [hs_eq, div_lt_div_iff₀ hden₁ hden₂]
    have hs_pos' : (0 : ℚ) < (successCount runs : ℚ) := Nat.cast_pos.mpr hspos
    nlinarith

/-- Exact formalization of Table 3 (`main.tex:690-710`): across the five intervals
`I₁, I₂, I₃, I₄, I₅` separated by events `t₁` (`run₁ ↦ success`), `t₂` (`run₂ ↦ gaveUp`),
`t₃` (`run₃ ↦ timeout`), and `t₄` (`run₄ ↦ success`), the right-censored probability estimates are
`0/4`, `1/4`, `1/4`, `1/3`, and `2/3` respectively. -/
theorem table3_estimates :
    let I₁ : List RunStatus := [.running, .running, .running, .running]
    let I₂ : List RunStatus := I₁.set 0 .success
    let I₃ : List RunStatus := I₂.set 1 .gaveUp
    let I₄ : List RunStatus := I₃.set 2 .timeout
    let I₅ : List RunStatus := I₄.set 3 .success
    runtimeProbEstimate I₁ = 0 / 4 ∧
      runtimeProbEstimate I₂ = 1 / 4 ∧
      runtimeProbEstimate I₃ = 1 / 4 ∧
      runtimeProbEstimate I₄ = 1 / 3 ∧
      runtimeProbEstimate I₅ = 2 / 3 := by
  norm_num [runtimeProbEstimate, successCount, nonTimeoutCount, timeoutCount]

/-! ### Appendix A: Independent-Strategy Expected Coverage and Submodularity -/

section ProbabilisticCoverage

variable {Strategy Problem : Type*}

/-- Probability that every strategy in schedule `S` fails on problem `P` under strategy
independence (`main.tex:717-720`). -/
@[expose] public def problemFailureProb
    (p : Strategy → Problem → ℝ) (S : Finset Strategy) (P : Problem) : ℝ :=
  ∏ s ∈ S, (1 - p s P)

/-- Probability that at least one strategy in schedule `S` solves problem `P` under strategy
independence (`main.tex:717-720`). -/
@[expose] public def problemCoverage
    (p : Strategy → Problem → ℝ) (S : Finset Strategy) (P : Problem) : ℝ :=
  1 - problemFailureProb p S P

/-- Total expected number of solved problems over benchmark `Ps` for schedule `S`
(`main.tex:676-679, 717-722`). -/
@[expose] public def expectedCoverage
    (p : Strategy → Problem → ℝ) (Ps : Finset Problem) (S : Finset Strategy) : ℝ :=
  ∑ P ∈ Ps, problemCoverage p S P

@[simp]
theorem problemFailureProb_empty (p : Strategy → Problem → ℝ) (P : Problem) :
    problemFailureProb p ∅ P = 1 := by
  simp [problemFailureProb]

@[simp]
theorem problemCoverage_empty (p : Strategy → Problem → ℝ) (P : Problem) :
    problemCoverage p ∅ P = 0 := by
  simp [problemCoverage]

@[simp]
theorem expectedCoverage_empty (p : Strategy → Problem → ℝ) (Ps : Finset Problem) :
    expectedCoverage p Ps ∅ = 0 := by
  simp [expectedCoverage]

theorem problemFailureProb_nonneg {p : Strategy → Problem → ℝ}
    (hp1 : ∀ s P, p s P ≤ 1) (S : Finset Strategy) (P : Problem) :
    0 ≤ problemFailureProb p S P :=
  Finset.prod_nonneg (fun s _ ↦ sub_nonneg.mpr (hp1 s P))

theorem problemFailureProb_le_one {p : Strategy → Problem → ℝ}
    (hp0 : ∀ s P, 0 ≤ p s P) (hp1 : ∀ s P, p s P ≤ 1)
    (S : Finset Strategy) (P : Problem) :
    problemFailureProb p S P ≤ 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp [problemFailureProb]
  | @insert s S hs ih =>
    unfold problemFailureProb
    rw [Finset.prod_insert hs]
    have hS_nonneg : 0 ≤ ∏ x ∈ S, (1 - p x P) := problemFailureProb_nonneg hp1 S P
    calc
      (1 - p s P) * ∏ x ∈ S, (1 - p x P)
          ≤ 1 * ∏ x ∈ S, (1 - p x P) :=
            mul_le_mul_of_nonneg_right (sub_le_self 1 (hp0 s P)) hS_nonneg
      _ ≤ 1 := by simpa [problemFailureProb] using ih

theorem problemCoverage_nonneg {p : Strategy → Problem → ℝ}
    (hp0 : ∀ s P, 0 ≤ p s P) (hp1 : ∀ s P, p s P ≤ 1)
    (S : Finset Strategy) (P : Problem) :
    0 ≤ problemCoverage p S P :=
  sub_nonneg.mpr (problemFailureProb_le_one hp0 hp1 S P)

theorem problemCoverage_le_one {p : Strategy → Problem → ℝ}
    (hp1 : ∀ s P, p s P ≤ 1) (S : Finset Strategy) (P : Problem) :
    problemCoverage p S P ≤ 1 :=
  sub_le_self 1 (problemFailureProb_nonneg hp1 S P)

/-- Independent-strategy update rule (`main.tex:718-720`): adding a fresh strategy `s ∉ S`
improves the coverage of problem `P` by `(1 - problemCoverage p S P) * p s P`. -/
theorem problemCoverage_insert [DecidableEq Strategy] (p : Strategy → Problem → ℝ)
    {S : Finset Strategy} {s : Strategy} (hs : s ∉ S) (P : Problem) :
    problemCoverage p (insert s S) P =
      problemCoverage p S P + (1 - problemCoverage p S P) * p s P := by
  unfold problemCoverage problemFailureProb
  rw [Finset.prod_insert hs]
  ring

/-- Exact marginal gain of adding a fresh strategy `s ∉ S` on a single problem `P`
(`main.tex:720-722`): `r = (1 - c_P) * p(s, P)`. -/
theorem problemCoverage_marginalGain [DecidableEq Strategy] (p : Strategy → Problem → ℝ)
    {S : Finset Strategy} {s : Strategy} (hs : s ∉ S) (P : Problem) :
    marginalGain (fun T ↦ problemCoverage p T P) S s =
      (1 - problemCoverage p S P) * p s P := by
  unfold marginalGain
  dsimp only
  rw [problemCoverage_insert p hs P]
  ring

/-- Exact total greedy weight accrued by adding a fresh strategy `s ∉ S` across problem set `Ps`
(`main.tex:720-722`). -/
theorem expectedCoverage_marginalGain [DecidableEq Strategy] (p : Strategy → Problem → ℝ)
    (Ps : Finset Problem) {S : Finset Strategy} {s : Strategy} (hs : s ∉ S) :
    marginalGain (expectedCoverage p Ps) S s =
      ∑ P ∈ Ps, (1 - problemCoverage p S P) * p s P := by
  unfold marginalGain expectedCoverage
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [problemCoverage_insert p hs P]
  ring

/-- Single-problem failure probability is antitone in the strategy set `S`. -/
theorem problemFailureProb_anti {p : Strategy → Problem → ℝ}
    (hp0 : ∀ s P, 0 ≤ p s P) (hp1 : ∀ s P, p s P ≤ 1) (P : Problem)
    {A B : Finset Strategy} (hAB : A ⊆ B) :
    problemFailureProb p B P ≤ problemFailureProb p A P := by
  classical
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hunion, problemFailureProb, Finset.prod_union Finset.disjoint_sdiff]
  have hA : 0 ≤ ∏ s ∈ A, (1 - p s P) := problemFailureProb_nonneg hp1 A P
  have hBA : ∏ s ∈ B \ A, (1 - p s P) ≤ 1 := problemFailureProb_le_one hp0 hp1 (B \ A) P
  calc
    (∏ s ∈ A, (1 - p s P)) * (∏ s ∈ B \ A, (1 - p s P))
        ≤ (∏ s ∈ A, (1 - p s P)) * 1 := mul_le_mul_of_nonneg_left hBA hA
    _ = problemFailureProb p A P := mul_one _

/-- Single-problem expected coverage is monotone in the strategy set `S`. -/
theorem monotone_problemCoverage {p : Strategy → Problem → ℝ}
    (hp0 : ∀ s P, 0 ≤ p s P) (hp1 : ∀ s P, p s P ≤ 1) (P : Problem) :
    Monotone (fun S ↦ problemCoverage p S P) := by
  intro A B hAB
  unfold problemCoverage
  linarith [problemFailureProb_anti hp0 hp1 P hAB]

/-- Total expected coverage is monotone in the strategy set `S`. -/
theorem monotone_expectedCoverage {p : Strategy → Problem → ℝ}
    (hp0 : ∀ s P, 0 ≤ p s P) (hp1 : ∀ s P, p s P ≤ 1) (Ps : Finset Problem) :
    Monotone (expectedCoverage p Ps) := by
  intro A B hAB
  exact Finset.sum_le_sum fun P _ ↦ monotone_problemCoverage hp0 hp1 P hAB

/-- Single-problem expected coverage is submodular
(`Cslib.Algorithms.Lean.Submodular.IsSubmodular`): already partially covered problems award
smaller marginal gains (`main.tex:676-679`). -/
theorem isSubmodular_problemCoverage [DecidableEq Strategy] {p : Strategy → Problem → ℝ}
    (hp0 : ∀ s P, 0 ≤ p s P) (hp1 : ∀ s P, p s P ≤ 1) (P : Problem) :
    IsSubmodular (fun S ↦ problemCoverage p S P) := by
  rw [isSubmodular_iff_marginalGain_le]
  intro A B s hAB hsB
  have hsA : s ∉ A := fun h ↦ hsB (hAB h)
  rw [problemCoverage_marginalGain p hsB P, problemCoverage_marginalGain p hsA P]
  have hcov : problemCoverage p A P ≤ problemCoverage p B P :=
    monotone_problemCoverage hp0 hp1 P hAB
  exact mul_le_mul_of_nonneg_right (by linarith) (hp0 s P)

/-- Total expected coverage over any finite benchmark `Ps` is submodular
(`Cslib.Algorithms.Lean.Submodular.IsSubmodular`). -/
theorem isSubmodular_expectedCoverage [DecidableEq Strategy] {p : Strategy → Problem → ℝ}
    (hp0 : ∀ s P, 0 ≤ p s P) (hp1 : ∀ s P, p s P ≤ 1) (Ps : Finset Problem) :
    IsSubmodular (expectedCoverage p Ps) :=
  isSubmodular_sum Ps fun P _ ↦ isSubmodular_problemCoverage hp0 hp1 P

/-- `(1 - e⁻¹)` approximation guarantee for unit-cost greedy expected-coverage maximization,
derived from `Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy`. -/
theorem expectedCoverage_greedy_approx [DecidableEq Strategy] {p : Strategy → Problem → ℝ}
    (hp0 : ∀ s P, 0 ≤ p s P) (hp1 : ∀ s P, p s P ≤ 1)
    (Ps : Finset Problem) (xs : List Strategy) (k : ℕ) {OPT : Finset Strategy}
    (hOPT_sub : OPT ⊆ xs.toFinset) (hOPT_card : OPT.card ≤ k) :
    (1 - Real.exp (-1)) * expectedCoverage p Ps OPT ≤
      expectedCoverage p Ps (submodularGreedy (expectedCoverage p Ps) xs k) :=
  one_sub_exp_neg_one_mul_le_submodularGreedy
    (isSubmodular_expectedCoverage hp0 hp1 Ps)
    (monotone_expectedCoverage hp0 hp1 Ps)
    (by simp)
    xs k hOPT_sub hOPT_card

/-- Exact numerical example from Appendix A (`main.tex:717-722`): when the current schedule covers
problem `P` with probability `0.6` and a new strategy `s ∉ S` solves `P` with probability `0.8`,
adding `s` accrues `r = (1 - 0.6) * 0.8 = 0.32` points and raises coverage to `0.92`. -/
theorem appendixA_coverage_example [DecidableEq Strategy] {p : Strategy → Problem → ℝ}
    {S : Finset Strategy} {s : Strategy} (hs : s ∉ S) {P : Problem}
    (hS : problemCoverage p S P = 6 / 10) (hp : p s P = 8 / 10) :
    marginalGain (fun T ↦ problemCoverage p T P) S s = 32 / 100 ∧
      problemCoverage p (insert s S) P = 92 / 100 := by
  constructor
  · rw [problemCoverage_marginalGain p hs P, hS, hp]
    norm_num
  · rw [problemCoverage_insert p hs P, hS, hp]
    norm_num

/-- Unconditional concrete non-degenerate witness instantiating `appendixA_coverage_example` and
`expectedCoverage_greedy_approx` with valid probabilities in `[0, 1]`. -/
theorem appendixA_coverage_example_witness :
    ∃ (p : Fin 2 → Unit → ℝ),
      (∀ s P, 0 ≤ p s P) ∧ (∀ s P, p s P ≤ 1) ∧
      problemCoverage p {0} () = 6 / 10 ∧
      p 1 () = 8 / 10 ∧
      marginalGain (fun T ↦ problemCoverage p T ()) {0} 1 = 32 / 100 ∧
      problemCoverage p (insert 1 {0}) () = 92 / 100 := by
  let p : Fin 2 → Unit → ℝ
    | 0, _ => 6 / 10
    | 1, _ => 8 / 10
  have hp0 : ∀ s P, 0 ≤ p s P := by intro s P; fin_cases s <;> norm_num [p]
  have hp1 : ∀ s P, p s P ≤ 1 := by intro s P; fin_cases s <;> norm_num [p]
  have hS : problemCoverage p {0} () = 6 / 10 := by
    simp [problemCoverage, problemFailureProb, p]
  have hp : p 1 () = 8 / 10 := rfl
  have hne : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  obtain ⟨hmg, hins⟩ := appendixA_coverage_example hne hS hp
  exact ⟨p, hp0, hp1, hS, hp, hmg, hins⟩

end ProbabilisticCoverage

end Papers.arxiv_2407_05208
