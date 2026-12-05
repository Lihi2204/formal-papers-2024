module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, "Hardness and
   Approximability of Dimension Reduction on the Probability Simplex", arXiv:2407.16352 (v1),
   https://arxiv.org/abs/2407.16352v1, DOI: https://doi.org/10.3390/a17070296. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16352.Approximation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Probability Simplex Dimension Reduction: Statement Discrepancy Counterexamples

Formalizes explicit counterexamples on canonical sorted positive probability simplices
`sortedPosSimplexSet n` illustrating the statement discrepancies in Roberto Bruno, *"Hardness and
Approximability of Dimension Reduction on the Probability Simplex"* (`arXiv:2407.16352v1`),
Section 4, under standard Lean axioms.

## Main declarations

- **Counterexample 1 (positivity failure, `n = 3, m = 2`)**: `counterexample1Dist`,
  `counterexample1Dist_def`, `counterexample1Dist_apply`, `counterexample1Dist_mem`,
  `greedyApprox_counterexample1`, `counterexample1_not_mem_aggregationSet`.
- **Counterexample 2 (monotonicity failure with strict positivity, `n = 8, m = 4`)**:
  `counterexample2Dist`, `counterexample2Dist_def`, `counterexample2Dist_apply`,
  `counterexample2Dist_mem`, `greedyApprox_counterexample2`, `counterexample2_greedyApprox_pos`,
  `counterexample2_not_mem_aggregationSet`.
- **Universal statement refutations**: `not_forall_greedyApprox_mem_aggregationSet`,
  `not_forall_greedyApprox_mem_aggregationSet_of_pos`.

## Source correspondence

In `arXiv:2407.16352v1`:
- Section 4, Algorithm 1 (`GreedyApprox`): evaluated via `greedyApprox`.
- Section 4, Lemma 2 and Theorem 2: literal
  membership claim $\overline{q} \in \mathcal{A}_m(p) \subseteq \mathcal{P}_m$ tested against
  `counterexample1Dist` and `counterexample2Dist`.

## Formalization Notes

In `arXiv:2407.16352v1`, Lemma 2 and Theorem 2 state that for every $p \in \mathcal{P}_n$ and $m
< n$, unmodified
`GreedyApprox` returns an element of the ordered strictly positive aggregation set
$\mathcal{A}_m(p) \subseteq \mathcal{P}_m$. Because `GreedyApprox` initializes all bin loads to
`0` and does not sort the final loads, two independent boundary behaviors occur on genuine inputs
$p \in \mathcal{P}_n$:

1. On `counterexample1Dist = ![9 / 10, 1 / 20, 1 / 20] ∈ sortedPosSimplexSet 3` with `m = 2`,
   `greedyApprox` places all three items into bin `0` and outputs `![1, 0]`, whose second
   coordinate vanishes (`0 ∉ (0, ∞)`).
2. On `counterexample2Dist ∈ sortedPosSimplexSet 8` (`14 / 100` four times followed by `11 / 100`
   four times) with `m = 4`, `greedyApprox` outputs `![28 / 100, 28 / 100, 33 / 100, 11 / 100]`,
   which is strictly positive in every coordinate yet violates non-increasing order at indices
   `1 < 2` (`28 / 100 < 33 / 100`).
-/

public section

namespace Papers.arxiv_2407_16352

open ProbabilityTheory

/-! ### Step Helper for `firstFitLoadsFrom` -/

private lemma firstFitLoadsFrom_step_eq {n m : ℕ} (hm₀ : 0 < m) (cap b₀ : Fin m → ℝ)
    (p : Fin n → ℝ) {k : ℕ} (hk : k < n) {prev next : Fin m → ℝ} (j : Fin m)
    (hprev : firstFitLoadsFrom hm₀ cap b₀ p 0 k = prev)
    (hj : prev j + p ⟨k, hk⟩ < cap j)
    (hmin : ∀ r : Fin m, r < j → ¬ (prev r + p ⟨k, hk⟩ < cap r))
    (hnext : ∀ r : Fin m, (if r = j then prev r + p ⟨k, hk⟩ else prev r) = next r) :
    firstFitLoadsFrom hm₀ cap b₀ p 0 (k + 1) = next := by
  rw [firstFitLoadsFrom_succ, dite_eq_left ⟨Nat.zero_le k, hk⟩, hprev]
  have hbin : firstFitBin hm₀ prev cap (p ⟨k, hk⟩) = j :=
    firstFitBin_eq_of_minimal hm₀ hj hmin
  ext r
  rw [greedyApproxStep_snd, hbin, hnext r]

/-! ### Counterexample 1 (`n = 3, m = 2`): Zero-Load Bin -/

/-- Distribution $p = (9/10, 1/20, 1/20)$ on `Fin 3`, used to witness that unmodified
`greedyApprox` with target dimension `m = 2` can leave a trailing bin empty. -/
noncomputable def counterexample1Dist : Fin 3 → ℝ := ![9 / 10, 1 / 20, 1 / 20]

/-- Definitional unfolding of `counterexample1Dist`. -/
lemma counterexample1Dist_def :
    counterexample1Dist = ![9 / 10, 1 / 20, 1 / 20] := by
  unfold counterexample1Dist; rfl

/-- Pointwise evaluation of `counterexample1Dist`. -/
@[simp, grind =]
lemma counterexample1Dist_apply (i : Fin 3) :
    counterexample1Dist i = ![9 / 10, 1 / 20, 1 / 20] i := by
  unfold counterexample1Dist; rfl

/-- `counterexample1Dist` belongs to the sorted strictly positive probability simplex
`sortedPosSimplexSet 3`. -/
theorem counterexample1Dist_mem : counterexample1Dist ∈ sortedPosSimplexSet 3 := by
  rw [mem_sortedPosSimplexSet_iff, isSortedPosSimplex_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [counterexample1Dist_apply]
  · simp [Fin.sum_univ_three]; norm_num
  · fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  · fin_cases i <;> norm_num [counterexample1Dist_apply]

private lemma counterexample1_greedyCap :
    greedyCap counterexample1Dist 2 (by decide) = ![351 / 190, 39 / 380] := by
  have hS : ∑ r : Fin 2, counterexample1Dist (Fin.castLE (by decide) r) = 19 / 20 := by
    simp [Fin.sum_univ_two]; norm_num
  ext j
  rw [greedyCap_apply, lowerBoundDist_apply, hS]
  fin_cases j <;> simp <;> norm_num

/-- Running `greedyApprox` on `counterexample1Dist` with `m = 2` packs all three probabilities
into bin `0` and produces `![1, 0]`. -/
theorem greedyApprox_counterexample1 :
    greedyApprox counterexample1Dist 2 (by decide) = ![1, 0] := by
  have hm₀ : (0 : ℕ) < 2 := by decide
  have hcap := counterexample1_greedyCap
  set cap := greedyCap counterexample1Dist 2 (by decide)
  have h0 : firstFitLoadsFrom hm₀ cap 0 counterexample1Dist 0 0 = ![0, 0] := by
    ext j; fin_cases j <;> simp
  have h1 : firstFitLoadsFrom hm₀ cap 0 counterexample1Dist 0 1 = ![9 / 10, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample1Dist (by decide) 0 h0
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ absurd hr (Fin.not_lt_zero r))
      (fun r ↦ by fin_cases r <;> simp)
  have h2 : firstFitLoadsFrom hm₀ cap 0 counterexample1Dist 0 2 = ![19 / 20, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample1Dist (by decide) 0 h1
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ absurd hr (Fin.not_lt_zero r))
      (fun r ↦ by fin_cases r <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  have h3 : firstFitLoadsFrom hm₀ cap 0 counterexample1Dist 0 3 = ![1, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample1Dist (by decide) 0 h2
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ absurd hr (Fin.not_lt_zero r))
      (fun r ↦ by fin_cases r <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  rw [greedyApprox_def counterexample1Dist hm₀ (by decide), h3]

/-- `greedyApprox counterexample1Dist 2 (by decide)` does not belong to
`aggregationSet counterexample1Dist 2`, since coordinate `1` equals `0` and violates strict
positivity in `sortedPosSimplexSet 2`. -/
theorem counterexample1_not_mem_aggregationSet :
    greedyApprox counterexample1Dist 2 (by decide) ∉ aggregationSet counterexample1Dist 2 := by
  intro hmem
  rw [mem_aggregationSet_iff, isSortedPosSimplex_iff] at hmem
  have hpos := hmem.1.2.2 1
  rw [greedyApprox_counterexample1] at hpos
  norm_num at hpos

/-! ### Counterexample 2 (`n = 8, m = 4`): Strictly Positive Unsorted Output -/

/-- Distribution on `Fin 8` assigning weight `14 / 100` to indices `0..3` and `11 / 100` to
indices `4..7`, witnessing that `greedyApprox` can output a strictly positive vector that is not
non-increasing. -/
noncomputable def counterexample2Dist : Fin 8 → ℝ :=
  fun i ↦ if i.1 < 4 then 14 / 100 else 11 / 100

/-- Definitional unfolding of `counterexample2Dist`. -/
lemma counterexample2Dist_def :
    counterexample2Dist = fun i : Fin 8 ↦ if i.1 < 4 then 14 / 100 else 11 / 100 := by
  unfold counterexample2Dist; rfl

/-- Pointwise evaluation of `counterexample2Dist`. -/
@[simp, grind =]
lemma counterexample2Dist_apply (i : Fin 8) :
    counterexample2Dist i = if i.1 < 4 then 14 / 100 else 11 / 100 := by
  unfold counterexample2Dist; rfl

/-- `counterexample2Dist` belongs to the sorted strictly positive probability simplex
`sortedPosSimplexSet 8`. -/
theorem counterexample2Dist_mem : counterexample2Dist ∈ sortedPosSimplexSet 8 := by
  rw [mem_sortedPosSimplexSet_iff, isSortedPosSimplex_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [counterexample2Dist_apply]
    split_ifs <;> norm_num
  · simp [Fin.sum_univ_eight]; norm_num
  · simp only [counterexample2Dist_apply]
    split_ifs with hj hi
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt (Fin.val_le_of_le hij) hj) hi
    · norm_num
    · exact le_rfl
  · simp only [counterexample2Dist_apply]
    split_ifs <;> norm_num

private lemma counterexample2_greedyCap :
    greedyCap counterexample2Dist 4 (by decide) = ![39 / 100, 39 / 100, 39 / 100, 39 / 100] := by
  have hS : ∑ r : Fin 4, counterexample2Dist (Fin.castLE (by decide) r) = 56 / 100 := by
    simp; norm_num
  ext j
  rw [greedyCap_apply, lowerBoundDist_apply, hS]
  fin_cases j <;> simp <;> norm_num

/-- Running `greedyApprox` on `counterexample2Dist` with `m = 4` produces
`![28 / 100, 28 / 100, 33 / 100, 11 / 100]`. -/
theorem greedyApprox_counterexample2 :
    greedyApprox counterexample2Dist 4 (by decide) =
      ![28 / 100, 28 / 100, 33 / 100, 11 / 100] := by
  have hm₀ : (0 : ℕ) < 4 := by decide
  have hcap := counterexample2_greedyCap
  set cap := greedyCap counterexample2Dist 4 (by decide)
  have h0 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 0 = ![0, 0, 0, 0] := by
    ext j; fin_cases j <;> simp
  have h1 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 1 = ![14 / 100, 0, 0, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample2Dist (by decide) 0 h0
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ absurd hr (Fin.not_lt_zero r))
      (fun r ↦ by fin_cases r <;> simp)
  have h2 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 2 = ![28 / 100, 0, 0, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample2Dist (by decide) 0 h1
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ absurd hr (Fin.not_lt_zero r))
      (fun r ↦ by fin_cases r <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  have h3 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 3 = ![28 / 100, 14 / 100, 0, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample2Dist (by decide) 1 h2
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ by fin_cases r <;> simp_all; norm_num)
      (fun r ↦ by fin_cases r <;> simp)
  have h4 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 4 = ![28 / 100, 28 / 100, 0, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample2Dist (by decide) 1 h3
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ by fin_cases r <;> simp_all; norm_num)
      (fun r ↦ by fin_cases r <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  have h5 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 5 =
      ![28 / 100, 28 / 100, 11 / 100, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample2Dist (by decide) 2 h4
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ by fin_cases r <;> simp_all <;> norm_num)
      (fun r ↦ by fin_cases r <;> simp)
  have h6 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 6 =
      ![28 / 100, 28 / 100, 22 / 100, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample2Dist (by decide) 2 h5
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ by fin_cases r <;> simp_all <;> norm_num)
      (fun r ↦ by fin_cases r <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  have h7 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 7 =
      ![28 / 100, 28 / 100, 33 / 100, 0] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample2Dist (by decide) 2 h6
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ by fin_cases r <;> simp_all <;> norm_num)
      (fun r ↦ by fin_cases r <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  have h8 : firstFitLoadsFrom hm₀ cap 0 counterexample2Dist 0 8 =
      ![28 / 100, 28 / 100, 33 / 100, 11 / 100] :=
    firstFitLoadsFrom_step_eq hm₀ cap 0 counterexample2Dist (by decide) 3 h7
      (by rw [hcap]; simp; norm_num)
      (fun r hr ↦ by fin_cases r <;> simp_all <;> norm_num)
      (fun r ↦ by fin_cases r <;> simp)
  rw [greedyApprox_def counterexample2Dist hm₀ (by decide), h8]

/-- Every coordinate of `greedyApprox counterexample2Dist 4 (by decide)` is strictly positive,
confirming that the monotonicity failure is independent of empty bins. -/
theorem counterexample2_greedyApprox_pos :
    ∀ i : Fin 4, 0 < greedyApprox counterexample2Dist 4 (by decide) i := by
  intro i
  rw [greedyApprox_counterexample2]
  fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- `greedyApprox counterexample2Dist 4 (by decide)` does not belong to
`aggregationSet counterexample2Dist 4`, since `q 1 = 28 / 100 < 33 / 100 = q 2` violates
`Antitone` in `sortedPosSimplexSet 4`. -/
theorem counterexample2_not_mem_aggregationSet :
    greedyApprox counterexample2Dist 4 (by decide) ∉ aggregationSet counterexample2Dist 4 := by
  intro hmem
  rw [mem_aggregationSet_iff, isSortedPosSimplex_iff] at hmem
  have hanti := hmem.1.2.1 (show (1 : Fin 4) ≤ 2 by decide)
  rw [greedyApprox_counterexample2] at hanti
  norm_num [Matrix.cons_val_one] at hanti

/-! ### Universal Refutations -/

/-- Unmodified `greedyApprox` does not always map `p ∈ sortedPosSimplexSet n` (`0 < m < n`) into
`aggregationSet p m`. -/
theorem not_forall_greedyApprox_mem_aggregationSet :
    ¬ ∀ (m n : ℕ) (hm : m < n) (p : Fin n → ℝ),
      0 < m → p ∈ sortedPosSimplexSet n → greedyApprox p m hm.le ∈ aggregationSet p m := by
  intro h
  exact counterexample1_not_mem_aggregationSet
    (h 2 3 (by decide) counterexample1Dist (by decide) counterexample1Dist_mem)

/-- Even when every output coordinate of `greedyApprox` is strictly positive, `greedyApprox` need
not map `p ∈ sortedPosSimplexSet n` (`0 < m < n`) into `aggregationSet p m`. -/
theorem not_forall_greedyApprox_mem_aggregationSet_of_pos :
    ¬ ∀ (m n : ℕ) (hm : m < n) (p : Fin n → ℝ),
      0 < m → p ∈ sortedPosSimplexSet n → (∀ i : Fin m, 0 < greedyApprox p m hm.le i) →
      greedyApprox p m hm.le ∈ aggregationSet p m := by
  intro h
  exact counterexample2_not_mem_aggregationSet
    (h 4 8 (by decide) counterexample2Dist (by decide) counterexample2Dist_mem
      counterexample2_greedyApprox_pos)

end Papers.arxiv_2407_16352
