module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.PrefixCoverage
public import Papers.arxiv_2411_11277.Oracle
public import Papers.arxiv_2411_11277.MWU
public import Papers.arxiv_2411_11277.MWUMPC
public import Papers.arxiv_2411_11277.MWUCounterexample
public import Papers.arxiv_2411_11277.MWUSolver
public import Papers.arxiv_2411_11277.Rounding
public import Papers.arxiv_2411_11277.RoundingMPC
public import Papers.arxiv_2411_11277.MainTheorem
public import Papers.arxiv_2411_11277.BoundedFrequency
public import Papers.arxiv_2411_11277.DetValueApprox
import Papers.arxiv_2411_11277.MainPipeline
import Cslib.Probability.PMF
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses for `arXiv:2411.11277`

This module provides unconditional, non-degenerate, overlapping concrete witnesses (`m = 4`,
`n = 6`, `k = 2`, non-trivial pairwise overlaps, genuinely fractional LP vectors) inhabiting the
joint hypotheses of every headline theorem and counterexample in the formalization.

## Main definitions

* `witnessFamily`: concrete overlapping set family `Fin 4 → Finset (Fin 6)` with `AllCovered`,
  maximum frequency `2`, and `optCoverage witnessFamily 2 = 6`.

## Main results

* `witness_thm_main`, `witness_thm_main_space_tradeoff`, `witness_thm_bounded_frequency`,
  `witness_thm_deterministic_value_approx`: joint-hypothesis non-vacuity witnesses for Theorem 1
  and the three introduction extensions (`main.tex:123-131`).
* `witness_thm_solving_mkc_lp`, `witness_thm_solving_mkc_lp_wide_memory`,
  `witness_lem_rounding_hp`, `witness_lem_mwu_and_oracle`, `witness_lem_prefix_and_prune`:
  joint-hypothesis non-vacuity witnesses for Theorem 2 and Lemmas 1–6.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators

/-- Concrete overlapping Maximum Coverage instance on `n = 6` elements and `m = 4` sets:
`S 0 = {0, 1, 2}`, `S 1 = {1, 2, 3}`, `S 2 = {3, 4}`, `S 3 = {0, 4, 5}`. -/
@[expose] def witnessFamily : Fin 4 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {1, 2, 3}
  | ⟨2, _⟩ => {3, 4}
  | ⟨3, _⟩ => {0, 4, 5}

/-- Every element of `Fin 6` is covered by `witnessFamily`. -/
theorem witnessFamily_allCovered : AllCovered witnessFamily := by
  intro i
  fin_cases i <;> decide

/-- Every element of `Fin 6` has frequency at most `2` in `witnessFamily`. -/
theorem witnessFamily_freq_le : ∀ i : Fin 6, freq witnessFamily i ≤ 2 := by
  intro i
  fin_cases i <;> decide

/-- Optimal 2-set coverage of `witnessFamily` is `6` (attained by `{1, 3}`). -/
theorem witnessFamily_optCoverage_two : optCoverage witnessFamily 2 = 6 := by
  apply le_antisymm
  · exact optCoverage_le_n witnessFamily 2
  · have hcov : coverage witnessFamily ({1, 3} : Finset (Fin 4)) = 6 := by decide
    have hcard : ({1, 3} : Finset (Fin 4)).card ≤ 2 := by decide
    exact le_trans (le_of_eq hcov.symm) (coverage_le_optCoverage witnessFamily hcard)

/-- Joint non-vacuity witness for Theorem 1 (`thm_main`, `main.tex:123-125`). -/
theorem witness_thm_main :
    let proto := mainProtocol 6 4 2 2 (1 / 2) (1 / 4)
    proto.rounds ≤ mainRounds 4 2 (1 / 2) (1 / 4) ∧
    proto.WithinStrictBandwidth (mainBandwidth 6 4 2 (1 / 2) (1 / 4)) witnessFamily ∧
    (∀ out ∈ (proto.run witnessFamily).support, (out ⟨0, by decide⟩).card ≤ 2) ∧
    1 - ((4 : ℝ) ^ 2)⁻¹ ≤
      ((proto.run witnessFamily).toOuterMeasure
        {out | (1 - Real.exp (-1) - 1 / 4) * (optCoverage witnessFamily 2 : ℝ) ≤
          (coverage witnessFamily (out ⟨0, by decide⟩) : ℝ)}).toReal :=
  thm_main (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) witnessFamily

/-- Joint non-vacuity witness for the space-round tradeoff (`thm_main_space_tradeoff`,
`main.tex:129`). -/
theorem witness_thm_main_space_tradeoff :
    let proto := mainWideProtocol 6 4 2 2 (1 / 2) (1 / 4)
    proto.rounds ≤ mainWideRounds 4 2 (1 / 2) (1 / 4) ∧
    proto.WithinStrictBandwidth (mainWideBandwidth 6 4 2 (1 / 2) (1 / 4)) witnessFamily ∧
    (∀ out ∈ (proto.run witnessFamily).support, (out ⟨0, by decide⟩).card ≤ 2) ∧
    1 - ((4 : ℝ) ^ 2)⁻¹ ≤
      ((proto.run witnessFamily).toOuterMeasure
        {out | (1 - Real.exp (-1) - 1 / 4) * (optCoverage witnessFamily 2 : ℝ) ≤
          (coverage witnessFamily (out ⟨0, by decide⟩) : ℝ)}).toReal :=
  thm_main_space_tradeoff (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) witnessFamily

/-- Joint non-vacuity witness for the bounded-frequency theorem (`thm_bounded_frequency`,
`main.tex:127, 298-301`). -/
theorem witness_thm_bounded_frequency :
    let r := boundedFreqKeepCount 4 2 2 ((1 / 4 : ℝ) / 3)
    let proto := boundedFreqProtocol 6 4 2 2 2 (1 / 4)
    proto.rounds ≤ boundedFreqRounds 4 2 2 2 (1 / 4) ∧
    proto.WithinStrictBandwidth (boundedFreqBandwidth 6 4 2 2 2 (1 / 4)) witnessFamily ∧
    (∀ out ∈ (proto.run witnessFamily).support, (out ⟨0, by decide⟩).card ≤ 2) ∧
    1 - ((r : ℝ) ^ 2)⁻¹ ≤
      ((proto.run witnessFamily).toOuterMeasure
        {out | (1 - Real.exp (-1) - 1 / 4) * (optCoverage witnessFamily 2 : ℝ) ≤
          (coverage witnessFamily (out ⟨0, by decide⟩) : ℝ)}).toReal :=
  thm_bounded_frequency (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num) witnessFamily witnessFamily_freq_le

/-- Joint non-vacuity witness for deterministic value approximation
(`thm_deterministic_value_approx`, `main.tex:131`). -/
theorem witness_thm_deterministic_value_approx :
    let proto := detValueApproxProtocol 6 4 2 (1 / 2) (1 / 4)
    (∀ r ∈ proto.steps, ∀ u, Subsingleton (r.Coin u)) ∧
    proto.rounds = detValueApproxRounds 6 4 (1 / 2) (1 / 4) ∧
    proto.WithinStrictBandwidth (detValueApproxBandwidth 6 4 (1 / 2) (1 / 4)) witnessFamily ∧
    ∃ val : ℝ,
      proto.run witnessFamily = PMF.pure (fun _ ↦ val) ∧
      (1 - 1 / 4) * (optCoverage witnessFamily 2 : ℝ) ≤ val ∧
      val ≤ (optCoverage witnessFamily 2 : ℝ) / (1 - Real.exp (-1) - 1 / 4) :=
  thm_deterministic_value_approx (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) witnessFamily

/-- Joint non-vacuity witness for Theorem 2 (`thm_solving_mkc_lp`, `main.tex:186-198, 325-327`). -/
theorem witness_thm_solving_mkc_lp :
    let T := mwuT 50 (1 / 4)
    let G := lpBatchSize 6
    let B_cnt := lpNumBatches 6 (1 / 4)
    let proto := lpSolverProtocol 6 4 2 50 (1 / 4)
    let inp : Fin 4 → MWUInput 6 := fun j ↦ ⟨witnessFamily j, freq witnessFamily⟩
    proto.rounds = B_cnt * (T * (3 * Nat.clog 2 4 + 4) + 2) ∧
    proto.WithinStrictBandwidth (lpBatchBandwidth 6 4 50 T G) inp ∧
    proto.run inp = PMF.pure (fun _ ↦ lpSolverEval witnessFamily 2 50 (1 / 4)) ∧
    (let (x, z) := lpSolverEval witnessFamily 2 50 (1 / 4);
      InUnitBox x z ∧
      (1 - 1 / 4) * (optCoverage witnessFamily 2 : ℝ) ≤ ∑ i : Fin 6, x i ∧
      ∑ j : Fin 4, z j = (4 : ℝ) - (2 : ℝ) ∧
      ApproxPi1 witnessFamily 2 (1 / 4) x z) :=
  thm_solving_mkc_lp (by decide) witnessFamily witnessFamily_allCovered (by decide) (by decide)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

/-- Joint non-vacuity witness for the wide-memory LP solver (`thm_solving_mkc_lp_wide_memory`,
`main.tex:129`). -/
theorem witness_thm_solving_mkc_lp_wide_memory :
    let T := mwuT 50 (1 / 4)
    let Q := lpNumGuesses 6 (1 / 4)
    let proto := lpSolverWideProtocol 6 4 2 50 (1 / 4)
    let inp : Fin 4 → MWUInput 6 := fun j ↦ ⟨witnessFamily j, freq witnessFamily⟩
    proto.rounds = T * (3 * Nat.clog 2 4 + 4) + 2 ∧
    proto.WithinStrictBandwidth (lpBatchBandwidth 6 4 50 T Q) inp ∧
    proto.run inp = PMF.pure (fun _ ↦ lpSolverEval witnessFamily 2 50 (1 / 4)) :=
  thm_solving_mkc_lp_wide_memory (N := 50) (k := 2) (ε := 1 / 4) (by decide) witnessFamily
    witnessFamily_allCovered (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)

/-- Joint non-vacuity witness for Lemma 1 Part 2 (`lem_rounding_hp`) on a genuinely fractional
overlapping LP solution (`y = (1/2, 1/2, 1/2, 1/2)`, `x = (1, 1, 1, 1, 1, 1/2)`, `L = 5`). -/
theorem witness_lem_rounding_hp :
    let y : Fin 4 → ℝ := fun _ ↦ 1 / 2
    let G := roundingBatchSize 4
    let B_cnt := roundingNumBatches 2 (1 / 4) 2
    let proto := roundingHPProtocol 6 4 2 y 5 2 (1 / 4) 2
    proto.rounds = B_cnt * (2 * Nat.clog 2 4 + 3) ∧
    proto.WithinStrictBandwidth (roundingBatchBandwidth (roundCarrierLen 6 4) 6 4 G)
      witnessFamily ∧
    (∀ out ∈ (proto.run witnessFamily).support, (out ⟨0, by decide⟩).card ≤ 2) ∧
    1 - ((4 : ℝ) ^ 2)⁻¹ ≤
      ((proto.run witnessFamily).toOuterMeasure
        {out | (1 - Real.exp (-1) - 1 / 4) * 5 ≤
          (coverage witnessFamily (out ⟨0, by decide⟩) : ℝ)}).toReal := by
  let x : Fin 6 → ℝ := fun i ↦ if i.val = 5 then 1 / 2 else 1
  let y : Fin 4 → ℝ := fun _ ↦ 1 / 2
  have hxL : (5 : ℝ) ≤ ∑ i : Fin 6, x i := by
    simp [x, Fin.sum_univ_six]
    norm_num
  have hcov : ∀ i : Fin 6, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ witnessFamily j), y j := by
    intro i
    have hcard : ∀ i : Fin 6, (Finset.univ.filter (fun j ↦ i ∈ witnessFamily j)).card =
        if i.val = 5 then 1 else 2 := by
      intro i'; fin_cases i' <;> decide
    rw [Finset.sum_const, nsmul_eq_mul, hcard i]
    fin_cases i <;> simp [x]
  have hySum : ∑ j : Fin 4, y j ≤ ((2 : ℕ) : ℝ) := by
    simp [y]
    norm_num
  have hbox : InUnitBox x y := by
    refine ⟨fun i ↦ ?_, fun _ ↦ by norm_num [y]⟩
    dsimp only [x]
    split_ifs <;> norm_num
  have hopt : (optCoverage witnessFamily 2 : ℝ) ≤ 2 * 5 := by
    rw [witnessFamily_optCoverage_two]
    norm_num
  exact lem_rounding_hp (by decide) witnessFamily 2 (by decide) hxL hcov hySum hbox
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hopt

/-- Joint non-vacuity witness for Lemmas 4, 5, and 6 (`lem_oracle`, `lem_mwu_mpc`,
`lem_mwu_correctness`) on `witnessFamily` with `N = 50, k = 2, L = 5, ε = 1 / 4`. -/
theorem witness_lem_mwu_and_oracle :
    let T := mwuT 50 (1 / 4)
    let proto := mwuProtocol 6 4 2 5 50 T (1 / 4)
    let inp : Fin 4 → MWUInput 6 := fun j ↦ ⟨witnessFamily j, freq witnessFamily⟩
    proto.rounds = T * (3 * Nat.clog 2 4 + 4) ∧
    proto.WithinStrictBandwidth (mwuBandwidth 6 4 50 T) inp ∧
    proto.run inp = PMF.pure (fun _ ↦ mwuOutput witnessFamily 2 5 50 (1 / 4) T) ∧
    (mwuOutput witnessFamily 2 5 50 (1 / 4) T).isSome = true ∧
    (oracleEval witnessFamily 2 5 50 (fun _ ↦ 1) = none →
      ∀ x z, ConvexRegionP 6 4 2 5 x z →
        ∑ _i : Fin 6, (1 : ℝ) < oracleLHS witnessFamily (fun _ ↦ 1) x z) := by
  have hmpc := lem_mwu_mpc (N := 50) (k := 2) (L := 5) (ε := 1 / 4) (by decide) witnessFamily
    witnessFamily_allCovered (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have hmwu := lem_mwu_correctness (N := 50) (k := 2) (L := 5) (ε := 1 / 4) witnessFamily
    witnessFamily_allCovered (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  have hfeas : ∃ x₀ z₀, Pi1Feasible witnessFamily 2 x₀ z₀ ∧ ∑ i : Fin 6, x₀ i = 5 := by
    obtain ⟨x₀, z₀, hP, hF⟩ := exists_pi1Feasible_of_le_opt (L := 5) witnessFamily
      witnessFamily_allCovered (by decide : 2 ≤ 4) (by rw [witnessFamily_optCoverage_two]; decide)
    exact ⟨x₀, z₀, hF, by simpa using hP.2.1⟩
  have hor := lem_oracle (N := 50) (k := 2) (L := 5) (C := 1) (by decide) witnessFamily
    witnessFamily_allCovered (by decide) (by decide) (by decide) (by decide) (by decide)
    (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  exact ⟨hmpc.1, hmpc.2.1, hmpc.2.2, hmwu.1 hfeas, hor.2.2.2.1⟩

/-- Joint non-vacuity witness for Lemmas 2 and 3 (`lem_prefix_coverage` and
`lemma_fraction_of_a_collection_mpc`) on `witnessFamily`. -/
theorem witness_lem_prefix_and_prune :
    let B := max (max 6 4) (4 * (Nat.clog 2 7 + 1))
    (prefixCoverageProtocol 6 4).run witnessFamily = PMF.pure (marginalCover witnessFamily) ∧
    (pruneCollectionProtocol 6 4 3).rounds ≤ 2 * Nat.log 2 4 + 2 ∧
    (pruneCollectionProtocol 6 4 3).WithinStrictBandwidth B witnessFamily ∧
    ∃ A : Finset (Fin 4),
      ((pruneCollectionProtocol 6 4 3).run witnessFamily).map (fun o ↦ o ⟨0, by decide⟩) =
        PMF.pure A ∧
      A.card = 3 ∧
      (1 - (1 / 3 : ℝ)) * (coverage witnessFamily Finset.univ : ℝ) ≤
        (coverage witnessFamily A : ℝ) := by
  have hpref := lem_prefix_coverage witnessFamily
  have hprune := lemma_fraction_of_a_collection_mpc (k := 3) (by decide) witnessFamily
    (γ := 1 / 3) (by norm_num) (by decide) (by norm_num)
  exact ⟨hpref.2.1, hprune.1, hprune.2.1, hprune.2.2⟩

/-- Joint witness for both counterexamples (`mwu_infeasible_not_always_detected` for
`main.tex:455`, and `rounding_unbounded_opt_counterexample` for `main.tex:224-225, 534-538`). -/
theorem witness_case1_counterexamples :
    (AllCovered mwuCounterexampleFamily ∧
      (¬ ∃ x z, Pi1Feasible mwuCounterexampleFamily 1 x z ∧ ∑ i : Fin 199, x i = 100) ∧
      (mwuOutput mwuCounterexampleFamily 1 100 199 (1 / 4) (mwuT 199 (1 / 4))).isSome = true) ∧
    (let S : Fin 2 → Finset (Fin 10) := fun j ↦ if j.val = 0 then Finset.univ else ∅
     let y : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 / (10 : ℝ) else 1 - 1 / (10 : ℝ)
     ∃ (hy0 : ∀ j, 0 ≤ y j) (hySum : ∑ j, y j ≤ ((1 : ℕ) : ℝ)),
       ((roundingTrialPMF y 1 hy0 hySum Nat.one_pos).toOuterMeasure
         {ω | coverage S (selectedSets ω) = 0}).toReal = 1 - 1 / (10 : ℝ)) := by
  have hmwu := mwu_infeasible_not_always_detected
  obtain ⟨_, _, _, _, hy0, hySum, hfail⟩ := rounding_unbounded_opt_counterexample 10 1 (by decide)
  refine ⟨⟨hmwu.1, hmwu.2.2.2.2.1, hmwu.2.2.2.2.2⟩, ⟨hy0, hySum, ?_⟩⟩
  let S10 : Fin 2 → Finset (Fin 10) := fun j ↦ if j.val = 0 then Finset.univ else ∅
  let y10 : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 / ((10 : ℕ) : ℝ) else 1 - 1 / ((10 : ℕ) : ℝ)
  let μ := roundingTrialPMF y10 1 hy0 hySum Nat.one_pos
  have heq :
      (μ.toOuterMeasure {ω | coverage S10 (selectedSets ω) = 0}).toReal =
      ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ μ)).toOuterMeasure
        {Ω | ∀ g : Fin 1, coverage S10 (selectedSets (Ω g)) = 0}).toReal := by
    have hmap : (Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ μ)).map (fun Ω ↦ Ω 0) = μ :=
      Cslib.Probability.PMF.pi_map_eval (fun _ : Fin 1 ↦ μ) 0
    conv_lhs => rw [← hmap, pmf_toOuterMeasure_map]
    refine congrArg ENNReal.toReal (congrArg _ ?_)
    ext Ω
    exact (Fin.forall_fin_one (p := fun g ↦ coverage S10 (selectedSets (Ω g)) = 0)).symm
  change (μ.toOuterMeasure {ω | coverage S10 (selectedSets ω) = 0}).toReal = _
  rw [heq]
  have h1 : ((Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ μ)).toOuterMeasure
      {Ω | ∀ g : Fin 1, coverage S10 (selectedSets (Ω g)) = 0}).toReal =
      (1 - 1 / ((10 : ℕ) : ℝ)) ^ 1 := hfail
  rw [h1, pow_one]
  norm_num

end Papers.arxiv_2411_11277

end
