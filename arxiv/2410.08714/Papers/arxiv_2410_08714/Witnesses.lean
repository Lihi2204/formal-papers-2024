module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08714.EJPStationary
public import Papers.arxiv_2410_08714.EJPLimits
public import Papers.arxiv_2410_08714.MainTheorems
public import Papers.arxiv_2410_08714.RankErrorConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:2410.08714`)

This module supplies unconditional, non-degenerate (`n ≥ 2`) concrete witnesses demonstrating joint
satisfiability of the hypotheses of all main theorems across the discrete `σ`-MultiQueue,
`c`-MultiQueue, and Exponential-Jump Process `(EJP)` sections.

## Main results

* `witness_three_queue_two_multiqueue`: `n = 3`, `c = 2` satisfies `(☆)` with exact CDF values
  `σ_{≤ 1} = 5/9 > 1/3` and `σ_{≤ 2} = 8/9 > 2/3`, jointly inhabiting `thm_main`,
  `cor_expected_rank_error`, `thm_stationary`, `lem_intensity`, and `thm_ejp_stationary`.
* `witness_three_queue_fractional_c`: `n = 3`, `c = 3/2` satisfies `(☆)`, witnessing the
  fractional `c ∈ (1, 2)` regime of `lem_best_of_c_satisfies_star` and `thm_expected_rank_error`.
* `witness_uniform_two_violates_star`: for `n = 2`, the uniform distribution `uniformQueuePMF 2`
  achieves exact equality `σ_{≤ 1} = 1/2`, witnessing the zero-drift boundary case of
  `lem_non_convergence`.
* `witness_worst_two_violates_star`: for `n = 2`, `PMF.pure ⟨1, _⟩` strictly violates `(☆)` with
  `σ_{≤ 1} = 0 < 1/2`, witnessing the strict-drift case of `lem_non_convergence`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Papers.arxiv_2410_08714

/-- Non-degenerate `n = 3`, `c = 2` witness: `bestOfCPMF 3 2` satisfies `(☆)` with explicit CDF
values `5/9` and `8/9`, and simultaneously inhabits the discrete MultiQueue and EJP main
theorems. -/
theorem witness_three_queue_two_multiqueue :
    let σ := bestOfCPMF 3 2 (by norm_num)
    ∃ hσ : SatisfiesStar σ,
      cdf σ ⟨0, by omega⟩ = 5 / 9 ∧
      cdf σ ⟨1, by omega⟩ = 8 / 9 ∧
      multiQueueKernel σ ∘ₘ stationaryMeasure σ hσ = stationaryMeasure σ hσ ∧
      ejpStepMeasure σ (ejpStationaryMeasure σ) = ejpStationaryMeasure σ := by
  let σ := bestOfCPMF 3 2 (by norm_num)
  have hres := lem_best_of_c_satisfies_star 3 2 (by norm_num)
  refine ⟨hres.2, ?_, ?_, thm_stationary σ hres.2, thm_ejp_stationary σ hres.2⟩
  · have h0 := hres.1 ⟨0, by omega⟩
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl] at h0
    rw [h0]
    norm_num
  · have h1 := hres.1 ⟨1, by omega⟩
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl] at h1
    rw [h1]
    norm_num

/-- Non-degenerate `n = 3`, fractional `c = 3 / 2` witness for `lem_best_of_c_satisfies_star` and
`thm_expected_rank_error`. -/
theorem witness_three_queue_fractional_c :
    SatisfiesStar (bestOfCPMF 3 (3 / 2) (by norm_num)) :=
  (lem_best_of_c_satisfies_star 3 (3 / 2) (by norm_num)).2

/-- Non-degenerate `n = 2` boundary witness for `lem_non_convergence`: the uniform distribution
`uniformQueuePMF 2` violates `(☆)` with exact equality `σ_{≤ 1} = 1/2`, and its EJP spread
diverges to `+∞` from `t₀ = fun j => (j.1 : ℝ)`. -/
theorem witness_uniform_two_violates_star :
    ¬ SatisfiesStar (uniformQueuePMF 2) ∧
      Tendsto
        (fun s : ℕ =>
          ∫ ω, (ejpPosSeq (fun j : Fin 2 => (j.1 : ℝ)) ω s ⟨1, by omega⟩ -
              ejpPosSeq (fun j : Fin 2 => (j.1 : ℝ)) ω s ⟨0, by omega⟩)
            ∂(ejpTrajMeasure (uniformQueuePMF 2)))
        atTop atTop := by
  have hviol : ¬ SatisfiesStar (uniformQueuePMF 2) := by
    rw [satisfiesStar_iff]
    intro h
    have h0 := h ⟨0, by omega⟩
    have hcdf : cdf (uniformQueuePMF 2) ⟨0, by omega⟩ = 1 / 2 := by
      rw [cdf_eq_sum]
      have hfilt : (Finset.univ.filter fun j : Fin 2 => j.1 ≤ 0) = {⟨0, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton, uniformQueuePMF_apply]
      norm_num
    rw [hcdf] at h0
    norm_num at h0
  have hmono : Monotone (fun j : Fin 2 => (j.1 : ℝ)) := fun a b hab => Nat.cast_le.mpr hab
  exact ⟨hviol, lem_non_convergence (uniformQueuePMF 2) hviol _ hmono⟩

/-- Non-degenerate `n = 2` strict-violation witness for `lem_non_convergence`: `PMF.pure ⟨1, _⟩`
has `σ_{≤ 1} = 0 < 1/2`, strictly violating `(☆)`. -/
theorem witness_worst_two_violates_star :
    ¬ SatisfiesStar (PMF.pure (⟨1, by omega⟩ : Fin 2)) := by
  rw [satisfiesStar_iff]
  intro h
  have h0 := h ⟨0, by omega⟩
  have hcdf : cdf (PMF.pure (⟨1, by omega⟩ : Fin 2)) ⟨0, by omega⟩ = 0 := by
    rw [cdf_eq_sum]
    have hfilt : (Finset.univ.filter fun j : Fin 2 => j.1 ≤ 0) = {⟨0, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, PMF.pure_apply]
    simp
  rw [hcdf] at h0
  norm_num at h0

end Papers.arxiv_2410_08714
