module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sijin Chen, Omar Hagrass, Jason M.
   Klusowski, "Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies",
   arXiv:2410.03968 (v3), https://arxiv.org/abs/2410.03968. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2410_03968.ConsequencesAndExamples
public import Papers.arxiv_2410_03968.LogDecodingGame
public import Papers.arxiv_2410_03968.MultiStepReduction

/-!
# Intended-Domain Non-Vacuity Benchmarks (`arXiv:2410.03968v3`)

This module verifies that the standing hypotheses of all main theorems in the formalization of
*Decoding Game: On Minimax Optimality of Heuristic Text Generation Strategies* by Sijin Chen, Omar
Hagrass, and Jason M. Klusowski (`arXiv:2410.03968v3`) hold jointly on concrete, non-degenerate
probability simplices and multi-step autoregressive models (`d = 3`, `T = 2`), across both budget
regimes `(i)` and `(ii)` and Algorithm 1.

## Main declarations

- `Papers.arxiv_2410_03968.case2Simplex`,
  `Papers.arxiv_2410_03968.isSortedPosSimplex_case2Simplex`,
  `Papers.arxiv_2410_03968.satisfiesGenObjectiveAss_log_case2Simplex`: concrete `Fin 3` simplex
  jointly satisfying sorted positivity and regime `(ii)` of `SatisfiesGenObjectiveAss`.
- `Papers.arxiv_2410_03968.joint_nonvacuity_log_case1`: joint instantiation of `thm_opt_p_log`,
  `thm_opt_q_log`, `coro_opt_q_log`, surprisal-entropy equivalence, and prefix-mass bounds on
  `errataSimplex` at `ε = 1 / 10`.
- `Papers.arxiv_2410_03968.joint_nonvacuity_general_case2`: joint instantiation of
  `thm_general_form_of_strictMonoOn` and `coro_opt_q_gen_of_strictMonoOn` in regime `(ii)`.
- `Papers.arxiv_2410_03968.joint_nonvacuity_tempObjective_case1`: joint instantiation of
  `thm_general_form_of_strictMonoOn` and `coro_opt_q_gen_of_strictMonoOn` for
  `tempObjective (1 / 2)` in regime `(i)`.
- `Papers.arxiv_2410_03968.demoMultiStepModel`,
  `Papers.arxiv_2410_03968.joint_nonvacuity_multiStep_prop_greedy`: non-degenerate `2`-step
  `3`-token model satisfying `SatisfiesMultiStepBudget` and instantiating `prop_greedy` with
  strictly finite minimax payoff.
- `Papers.arxiv_2410_03968.joint_nonvacuity_gameSampling`: instantiation of `gameSamplingDist`
  at `ε = 95 / 100`, `τ = 2`.

## Source correspondence

- `formulation.tex:90–99`: non-vacuity of the
  multi-step budget and Proposition 3.3.
- `theory.tex:5–92`: non-vacuity across regimes `(i)` and
  `(ii)`.
- `experiments.tex:3–19, 43`: empirical hyperparameter witness.
-/

public section

namespace Papers.arxiv_2410_03968

open Convexity Finset Filter Set

section ConcreteSimplices

/-- Concrete sorted positive probability vector `(5/8, 1/4, 1/8) ∈ StdSimplex ℝ (Fin 3)`
for interior-budget regime `(ii)` checks. -/
noncomputable def case2Simplex : StdSimplex ℝ (Fin 3) :=
  mkStdSimplex ![5 / 8, 1 / 4, 1 / 8]
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

lemma case2Simplex_def :
    case2Simplex =
      mkStdSimplex ![5 / 8, 1 / 4, 1 / 8]
        (fun i ↦ by fin_cases i <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num) := by
  rfl

@[simp]
lemma case2Simplex_weights_zero : case2Simplex.weights 0 = 5 / 8 := by
  simp [case2Simplex]

@[simp]
lemma case2Simplex_weights_one : case2Simplex.weights 1 = 1 / 4 := by
  simp [case2Simplex]

@[simp]
lemma case2Simplex_weights_two : case2Simplex.weights 2 = 1 / 8 := by
  simp [case2Simplex]

/-- `case2Simplex` has strictly positive, non-increasing weights. -/
theorem isSortedPosSimplex_case2Simplex : IsSortedPosSimplex case2Simplex := by
  rw [isSortedPosSimplex_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

/-- `Real.log` and `case2Simplex` at `ε = 1 / 16` satisfy `SatisfiesGenObjectiveAss` in
interior-budget regime `(ii)`. -/
theorem satisfiesGenObjectiveAss_log_case2Simplex :
    SatisfiesGenObjectiveAss Real.log case2Simplex (1 / 16) := by
  rw [satisfiesGenObjectiveAss_def]
  refine ⟨Real.strictMonoOn_log.monotoneOn, strictConcaveOn_log_Ioi.concaveOn, Or.inr ?_⟩
  have hrev : Fin.rev (0 : Fin 3) = 2 := by decide
  have hfilt : (Finset.univ.filter (· < Fin.rev (0 : Fin 3))) = {0, 1} := by
    rw [hrev]
    ext i
    fin_cases i <;> simp
  refine ⟨by norm_num, by rw [hrev, case2Simplex_weights_two]; norm_num, ?_⟩
  rw [hfilt, Finset.sum_pair (by decide), hrev, case2Simplex_weights_zero,
    case2Simplex_weights_one, case2Simplex_weights_two]
  have hden0 : 0 < Real.log (5 / 8) - Real.log (5 / 8 - 1 / 16) :=
    sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hnum0 : Real.log (5 / 8) - Real.log (5 / 8 - 1 / 16) ≤
      Real.log (5 / 8) - Real.log (1 / 8 + 1 / 16) := by
    have hlog : Real.log (1 / 8 + 1 / 16) ≤ Real.log (5 / 8 - 1 / 16) :=
      Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hterm0 : 1 ≤ (Real.log (5 / 8) - Real.log (1 / 8 + 1 / 16)) /
      (Real.log (5 / 8) - Real.log (5 / 8 - 1 / 16)) :=
    (one_le_div hden0).mpr hnum0
  have hden1 : Real.log (1 / 4) - Real.log (1 / 4 - 1 / 16) ≠ 0 :=
    (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))).ne'
  have hnum1 : Real.log (1 / 4) - Real.log (1 / 8 + 1 / 16) =
      Real.log (1 / 4) - Real.log (1 / 4 - 1 / 16) := by
    norm_num
  have hterm1 : (Real.log (1 / 4) - Real.log (1 / 8 + 1 / 16)) /
      (Real.log (1 / 4) - Real.log (1 / 4 - 1 / 16)) = 1 := by
    rw [hnum1, div_self hden1]
  linarith

end ConcreteSimplices

section OneStepBenchmarks

/-- Joint intended-domain benchmark for the log-likelihood one-step theory on `errataSimplex` at
`ε = 1 / 10`: verifies `activeThreshold = 1`, both payoff branches of `thm_opt_p_log`, minimax
optimality in `thm_opt_q_log` and `coro_opt_q_log`, surprisal-entropy equivalence, and Footnote 2
prefix-mass bounds. -/
theorem joint_nonvacuity_log_case1 :
    activeThreshold errataSimplex (1 / 10) = 1 ∧
      (∃ pOpt : StdSimplex ℝ (Fin 3),
        IsOptOneStepLogP (StdSimplex.single (R := ℝ) 0) errataSimplex (1 / 10) pOpt) ∧
      oneStepWorstCase (StdSimplex.single (R := ℝ) 0) errataSimplex (1 / 10) ≠ ⊥ ∧
      oneStepWorstCase (StdSimplex.single (R := ℝ) 2) errataSimplex (1 / 10) = ⊥ ∧
      (∃ hPos : ∀ i ≤ logSupportThreshold errataSimplex (1 / 10),
          0 < logRegWeight errataSimplex (1 / 10) i,
        IsOptOneStepLogQ errataSimplex (1 / 10)
          (prefixNormalizedSimplex (logRegWeight errataSimplex (1 / 10))
            (logSupportThreshold errataSimplex (1 / 10)) hPos)) ∧
      (∃ hPos : ∀ i ≤ logFirstOrderSupportThreshold errataSimplex (1 / 10),
          0 < errataSimplex.weights i,
        (prefixNormalizedSimplex errataSimplex.weights
          (logFirstOrderSupportThreshold errataSimplex (1 / 10)) hPos).weights 2 = 0) ∧
      ((1 : ℝ) / min 3 (1 / 10 : ℝ)⁻¹ ≤ prefixMass errataSimplex 1 ∧
        prefixMass errataSimplex 1 ≤ 1) := by
  have hOrd := isSortedPosSimplex_errataSimplex
  have hbud := satisfiesLogBudget_errataSimplex
  have hε0 : (1 / 10 : ℝ) < errataSimplex.weights 0 := by simp; norm_num
  have hε1 : (1 / 10 : ℝ) < errataSimplex.weights 1 := by simp; norm_num
  have hSpec := activeThreshold_spec hε0
  have hAct : activeThreshold errataSimplex (1 / 10) = 1 := by
    apply le_antisymm
    · by_contra hgt
      have h2 : activeThreshold errataSimplex (1 / 10) = 2 := by
        have := not_le.mp hgt
        omega
      have hbad := hSpec.1
      rw [h2, errataSimplex_weights_two] at hbad
      norm_num at hbad
    · exact hSpec.2 1 hε1
  obtain ⟨⟨pOpt, hpOpt⟩, hFin, _⟩ :=
    thm_opt_p_log (q := StdSimplex.single (R := ℝ) 0) hOrd hbud
  have hTail0 : ∀ i : Fin 3, activeThreshold errataSimplex (1 / 10) < i →
      (StdSimplex.single (R := ℝ) (0 : Fin 3)).weights i = 0 := fun i hi ↦ by
    rw [hAct] at hi
    have hi0 : i ≠ 0 := by omega
    simp [StdSimplex.weights_single, hi0.symm]
  have hNotBot :
      oneStepWorstCase (StdSimplex.single (R := ℝ) 0) errataSimplex (1 / 10) ≠ ⊥ := by
    rw [hFin hTail0]
    exact EReal.coe_ne_bot _
  obtain ⟨_, _, hBot⟩ := thm_opt_p_log (q := StdSimplex.single (R := ℝ) 2) hOrd hbud
  have hTail2 : ∃ i : Fin 3, activeThreshold errataSimplex (1 / 10) < i ∧
      (StdSimplex.single (R := ℝ) (2 : Fin 3)).weights i ≠ 0 := by
    refine ⟨2, ?_, ?_⟩
    · rw [hAct]
      decide
    · simp [StdSimplex.weights_single]
  obtain ⟨hPosLog, hOptLog, _⟩ := thm_opt_q_log hOrd hbud
  obtain ⟨hPosFO, hZeroFO, _⟩ := coro_opt_q_log hOrd (by norm_num) hε0
  have hBounds : (1 : ℝ) / min 3 (1 / 10 : ℝ)⁻¹ ≤ prefixMass errataSimplex 1 ∧
      prefixMass errataSimplex 1 ≤ 1 := by
    simpa using prefixMass_bounds_of_lt hOrd (by norm_num : (0 : ℝ) < 1 / 10) hε1
  exact ⟨hAct, ⟨pOpt, hpOpt⟩, hNotBot, hBot hTail2, ⟨hPosLog, hOptLog⟩,
    ⟨hPosFO, hZeroFO 2 (by simp)⟩, hBounds⟩

/-- Joint intended-domain benchmark for `thm_general_form_of_strictMonoOn` and
`coro_opt_q_gen_of_strictMonoOn` in interior-budget regime `(ii)` on `case2Simplex` at
`ε = 1 / 16`. -/
theorem joint_nonvacuity_general_case2 :
    ∃ (hPos : ∀ i ≤ genSupportThreshold Real.log case2Simplex (1 / 16),
        0 < genRegWeight Real.log case2Simplex (1 / 16) i)
      (hPosFO : ∀ i ≤ genFirstOrderSupportThreshold Real.log case2Simplex (1 / 16),
        0 < (deriv Real.log (case2Simplex.weights i))⁻¹),
      IsOptOneStepObjQ Real.log case2Simplex (1 / 16)
        (prefixNormalizedSimplex (genRegWeight Real.log case2Simplex (1 / 16))
          (genSupportThreshold Real.log case2Simplex (1 / 16)) hPos) ∧
      (∀ q : StdSimplex ℝ (Fin 3),
        (∀ j : Fin 3, case2Simplex.weights j ≤ 1 / 16 → q.weights j = 0) →
        (∑ i : Fin 3, q.weights i * Real.log (case2Simplex.weights i)) -
            (1 / 16 : ℝ) *
              (Finset.univ.filter fun i : Fin 3 ↦ (1 / 16 : ℝ) < case2Simplex.weights i).sup'
                (activeSet_nonempty_of_lt_zero (by simp; norm_num))
                (fun i ↦ q.weights i * deriv Real.log (case2Simplex.weights i)) ≤
          (∑ i : Fin 3,
            (prefixNormalizedSimplex (fun k ↦ (deriv Real.log (case2Simplex.weights k))⁻¹)
              (genFirstOrderSupportThreshold Real.log case2Simplex (1 / 16)) hPosFO).weights i *
              Real.log (case2Simplex.weights i)) -
            (1 / 16 : ℝ) *
              (Finset.univ.filter fun i : Fin 3 ↦ (1 / 16 : ℝ) < case2Simplex.weights i).sup'
                (activeSet_nonempty_of_lt_zero (by simp; norm_num))
                (fun i ↦
                  (prefixNormalizedSimplex (fun k ↦ (deriv Real.log (case2Simplex.weights k))⁻¹)
                    (genFirstOrderSupportThreshold Real.log case2Simplex (1 / 16)) hPosFO).weights i
                    * deriv Real.log (case2Simplex.weights i))) := by
  have hOrd := isSortedPosSimplex_case2Simplex
  have hAss := satisfiesGenObjectiveAss_log_case2Simplex
  obtain ⟨hPos, hOpt, _⟩ := thm_general_form_of_strictMonoOn hOrd hAss Real.strictMonoOn_log
  obtain ⟨hPosFO, _, hOptFO⟩ := coro_opt_q_gen_of_strictMonoOn (ε := 1 / 16)
    hOrd Real.strictMonoOn_log strictConcaveOn_log_Ioi.concaveOn
    (Real.differentiableOn_log.mono fun _ hx ↦ hx.ne') (by norm_num) (by simp; norm_num)
  refine ⟨hPos, hPosFO, hOpt, hOptFO _ (prefixNormalizedSimplex_isPrefixProportional _ _ hPosFO)⟩

/-- Joint intended-domain benchmark for the temperature-scaling objective `tempObjective (1 / 2)` on
`errataSimplex` at `ε = 1 / 10` in regime `(i)`. -/
theorem joint_nonvacuity_tempObjective_case1 :
    ∃ hPos : ∀ i ≤ genSupportThreshold (tempObjective (1 / 2)) errataSimplex (1 / 10),
        0 < genRegWeight (tempObjective (1 / 2)) errataSimplex (1 / 10) i,
      IsOptOneStepObjQ (tempObjective (1 / 2)) errataSimplex (1 / 10)
        (prefixNormalizedSimplex (genRegWeight (tempObjective (1 / 2)) errataSimplex (1 / 10))
          (genSupportThreshold (tempObjective (1 / 2)) errataSimplex (1 / 10)) hPos) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ),
        (deriv (tempObjective (1 / 2)) x)⁻¹ = x ^ (2 : ℝ)) := by
  have hOrd := isSortedPosSimplex_errataSimplex
  have hAss := satisfiesGenObjectiveAss_tempObjective_of_lt_one (τ := 1 / 2)
    (by norm_num) (by norm_num) satisfiesLogBudget_errataSimplex
  obtain ⟨hPos, hOpt, _⟩ := thm_general_form_of_strictMonoOn hOrd hAss
    (strictMonoOn_tempObjective (by norm_num) (by norm_num))
  refine ⟨hPos, hOpt, fun x hx ↦ ?_⟩
  simpa using inv_deriv_tempObjective (τ := 1 / 2) (by norm_num) (by norm_num) hx

end OneStepBenchmarks

section MultiStepAndAlgorithmBenchmarks

/-- Concrete `2`-step `3`-token autoregressive language model pairing `errataSimplex` at step `0`
and `case2Simplex` at step `1`. -/
noncomputable def demoMultiStepModel : MultiStepModel 2 3 :=
  fun t _ ↦ if t = 0 then errataSimplex else case2Simplex

lemma demoMultiStepModel_def (t : Fin 2) (x : Fin t → Fin 3) :
    demoMultiStepModel t x = if t = 0 then errataSimplex else case2Simplex := by
  rfl

/-- `demoMultiStepModel` satisfies `SatisfiesMultiStepBudget` at `ε = 1 / 10`. -/
theorem satisfiesMultiStepBudget_demoMultiStepModel :
    SatisfiesMultiStepBudget demoMultiStepModel (1 / 10) := by
  rw [satisfiesMultiStepBudget_iff]
  intro t x
  rw [lt_norm_weights_iff_exists_lt]
  refine ⟨0, ?_⟩
  fin_cases t
  · simp [demoMultiStepModel]
    norm_num
  · simp [demoMultiStepModel]
    norm_num

private lemma add_ne_bot_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  cases a with
  | bot => exact (ha rfl).elim
  | top =>
    cases b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe _ => simp
  | coe _ =>
    cases b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe _ =>
      rw [← EReal.coe_add]
      exact EReal.coe_ne_bot _

private lemma sum_ne_bot_of_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_ne_bot_of_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Joint intended-domain benchmark for the multi-step reduction (`prop_greedy`): constructs an
optimal Nature response `pStar`, a no-foresight locally optimal strategy `qTilde`, verifies
finiteness of `multiStepCriterion (qTilde demoMultiStepModel) (pStar ...)`, and compares against a
greedy no-foresight baseline. -/
theorem joint_nonvacuity_multiStep_prop_greedy :
    ∃ (pStar : MultiStepModel 2 3 → MultiStepModel 2 3 → MultiStepModel 2 3)
      (qTilde : MultiStepModel 2 3 → MultiStepModel 2 3),
      IsOptimalNatureResponse pStar (1 / 10) ∧
      IsLocallyOptimalStrategy qTilde (1 / 10) ∧
      HasNoForesight qTilde ∧
      SatisfiesMultiStepBudget demoMultiStepModel (1 / 10) ∧
      ⊥ < multiStepCriterion (qTilde demoMultiStepModel)
        (pStar demoMultiStepModel (qTilde demoMultiStepModel)) ∧
      (⨅ (pHat : MultiStepModel 2 3) (_ : SatisfiesMultiStepBudget pHat (1 / 10)),
          multiStepCriterion (fun _ _ ↦ StdSimplex.single (R := ℝ) (0 : Fin 3))
            (pStar pHat (fun _ _ ↦ StdSimplex.single (R := ℝ) (0 : Fin 3)))) ≤
        ⨅ (pHat : MultiStepModel 2 3) (_ : SatisfiesMultiStepBudget pHat (1 / 10)),
          multiStepCriterion (qTilde pHat) (pStar pHat (qTilde pHat)) := by
  have hε : (0 : ℝ) ≤ 1 / 10 := by norm_num
  obtain ⟨pStar, hpStar⟩ := exists_isOptimalNatureResponse (T := 2) (d := 3) hε
  obtain ⟨qTilde, hqTilde, hNF⟩ := exists_locallyOptimalStrategy (T := 2) (d := 3) hε
  have hGreedyNF : HasNoForesight (fun (_ : MultiStepModel 2 3) (_ : Fin 2)
      (_ : Fin _ → Fin 3) ↦ StdSimplex.single (R := ℝ) (0 : Fin 3)) := by
    rw [hasNoForesight_iff]
    intro _ _ _ _ _
    rfl
  have hProp := prop_greedy hε hGreedyNF hpStar hqTilde
  have hBud := satisfiesMultiStepBudget_demoMultiStepModel
  have hcrit_eq := multiStepCriterion_locallyOptimal_eq hε hpStar hqTilde demoMultiStepModel
  have hstep_ne_bot : ∀ (t : Fin 2) (x : Fin t → Fin 3),
      (if (prefixDist (qTilde demoMultiStepModel) t).weights x = 0 then (0 : EReal)
        else ((prefixDist (qTilde demoMultiStepModel) t).weights x : EReal) *
          oneStepGameValue (demoMultiStepModel t x) (1 / 10)) ≠ ⊥ := by
    intro t x
    by_cases hwx : (prefixDist (qTilde demoMultiStepModel) t).weights x = 0
    · simp [hwx]
    · simp only [hwx, ↓reduceIte]
      have hpos : 0 < (prefixDist (qTilde demoMultiStepModel) t).weights x :=
        lt_of_le_of_ne ((prefixDist (qTilde demoMultiStepModel) t).weights_nonneg x) (Ne.symm hwx)
      have hval := oneStepGameValue_bounds (demoMultiStepModel t x) hε
        ((satisfiesMultiStepBudget_iff demoMultiStepModel (1 / 10)).mp hBud t x)
      intro hbot
      cases hv : oneStepGameValue (demoMultiStepModel t x) (1 / 10) with
      | bot => exact (hval.1.ne' hv).elim
      | top => exact ((lt_of_le_of_lt hval.2 EReal.zero_lt_top).ne hv).elim
      | coe r =>
        rw [hv, ← EReal.coe_mul] at hbot
        exact EReal.coe_ne_bot _ hbot
  have hcrit_ne_bot : multiStepCriterion (qTilde demoMultiStepModel)
      (pStar demoMultiStepModel (qTilde demoMultiStepModel)) ≠ ⊥ := by
    rw [hcrit_eq]
    refine sum_ne_bot_of_ne_bot Finset.univ fun t _ ↦ ?_
    exact sum_ne_bot_of_ne_bot Finset.univ fun x _ ↦ hstep_ne_bot t x
  exact ⟨pStar, qTilde, hpStar, hqTilde, hNF, hBud, bot_lt_iff_ne_bot.mpr hcrit_ne_bot, hProp⟩

/-- Joint intended-domain benchmark for Algorithm 1 (`gameSamplingDist`) with relaxed budget
`ε = 95 / 100` and temperature `τ = 2` on `errataSimplex`, verifying nonnegativity of the
threshold sums and exact proportionality of the normalized weights. -/
theorem joint_nonvacuity_gameSampling :
    (∀ I : Fin 3, 0 ≤ gameSamplingThresholdSum errataSimplex 2 I) ∧
      ∃ hp : ∀ i : Fin 3, 0 < errataSimplex.weights i,
        IsPrefixProportional (gameSamplingDist errataSimplex (95 / 100) 2 hp)
          (fun i ↦ if (2 : ℝ) = 1 then errataSimplex.weights i
            else (errataSimplex.weights i) ^ (1 / (2 : ℝ)))
          (gameSamplingCutoff errataSimplex (95 / 100) 2) ∧
        (∀ I : Fin 3,
          gameSamplingThresholdSum errataSimplex 2 I ≤ 95 / 100 →
            I ≤ gameSamplingCutoff errataSimplex (95 / 100) 2) := by
  have hp : ∀ i : Fin 3, 0 < errataSimplex.weights i :=
    ((isSortedPosSimplex_iff errataSimplex).mp isSortedPosSimplex_errataSimplex).1
  refine ⟨fun I ↦ gameSamplingThresholdSum_nonneg isSortedPosSimplex_errataSimplex
      (by norm_num) I,
    hp, gameSamplingDist_isPrefixProportional errataSimplex (95 / 100) 2 hp,
    (gameSamplingCutoff_spec errataSimplex (by norm_num : (0 : ℝ) ≤ 95 / 100) 2).2⟩

end MultiStepAndAlgorithmBenchmarks

end Papers.arxiv_2410_03968
