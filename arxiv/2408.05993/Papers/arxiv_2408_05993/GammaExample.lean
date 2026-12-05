module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, "Auto-Calibration Tests
   for Discrete Finite Regression Functions", arXiv:2408.05993 (v1),
   https://arxiv.org/abs/2408.05993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05993.QuadraticTests
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Gamma Distribution Example and Joint Non-Vacuity Model

Formalizes the Supplementary Gamma Example (`Manuscript.tex`, lines 558–640, Table 1) of
Mario V. Wüthrich, *Auto-Calibration Tests for Discrete Finite Regression Functions*
(`arXiv:2408.05993v1`), constructs an explicit joint probability model verifying that every
hypothesis of Proposition 2.1, Corollary 2.2, and Corollary 3.1 holds simultaneously on a
non-degenerate intended-domain example, and documents the lift-plot summation index erratum:
1. `K = 6` ordered regression levels `(π_1, …, π_6) = (10, 11, 12, 13, 14, 15)`.
2. Level probabilities `(p_1, …, p_6) = (10/100, 15/100, 25/100, 25/100, 15/100, 10/100)`
   summing to `1` with `p_k > 0`.
3. Conditional Gamma responses `Y | {π(X) = π_k} ~ Γ(γ_k, c_k)` with shape `γ_k = 3 π_k` and
   rate `c_k = 3`, yielding conditional mean `𝔼[Y | π(X) = π_k] = π_k` (auto-calibration) and
   conditional variance `τ_k^2 = π_k / 3 = (10/3, 11/3, 12/3, 13/3, 14/3, 15/3)` (Table 1).
4. Infinite product-space i.i.d. sequence `(Y_i, X_i)_{i ≥ 0}` satisfying all hypotheses of
   Proposition 2.1 simultaneously (`exists_gammaExample_autoCalibrated_clt`).
5. Repaired lift-plot normalization identity `empScore_eq_empFreq_mul_empLevelMean_sub` and
   explicit two-level counterexample `erratum_liftPlot_sum_discrepancy` to the upper summation
   limit `∑_{i=1}^k` printed in `Manuscript.tex` line 635.

## Main declarations
- `Papers.arxiv_2408_05993.gammaExampleLevels`
- `Papers.arxiv_2408_05993.gammaExampleProbs`
- `Papers.arxiv_2408_05993.gammaExampleVars`
- `Papers.arxiv_2408_05993.gammaExample_cond_mean`
- `Papers.arxiv_2408_05993.gammaExample_cond_variance`
- `Papers.arxiv_2408_05993.gammaExample_sum_probs_eq_one`
- `Papers.arxiv_2408_05993.exists_gammaExample_autoCalibrated_clt`
- `Papers.arxiv_2408_05993.empScore_eq_empFreq_mul_empLevelMean_sub`
- `Papers.arxiv_2408_05993.erratum_liftPlot_sum_discrepancy`

## Source correspondence
- `Manuscript.tex` (`arXiv:2408.05993v1`), Supplementary
  Example, lines 558–640 and Table 1.

## Formalization Notes
- `Manuscript.tex` (line 635) writes `S_n^{(k)} = (n⁻¹ ∑_{i=1}^k 𝟏_{π(X_i) = π_k}) (ȳ_k - π_k)`
  with upper limit `k` instead of `n`; see `empScore_eq_empFreq_mul_empLevelMean_sub`,
  `erratum_liftPlot_sum_discrepancy`, and `README.md#formalization-notes`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05993

public section

section GammaExampleParameters

/-- The `K = 6` expected response levels `(10, 11, 12, 13, 14, 15)` (`Manuscript.tex`, Table 1). -/
def gammaExampleLevels : Fin 6 → ℝ :=
  ![10, 11, 12, 13, 14, 15]

/-- The `K = 6` level probabilities `(10/100, 15/100, 25/100, 25/100, 15/100, 10/100)`
(`Manuscript.tex`, Table 1). -/
noncomputable def gammaExampleProbs : Fin 6 → ℝ :=
  ![10 / 100, 15 / 100, 25 / 100, 25 / 100, 15 / 100, 10 / 100]

/-- The `K = 6` conditional variances `τ_k^2 = π_k / 3` (`Manuscript.tex`, Table 1). -/
noncomputable def gammaExampleVars : Fin 6 → ℝ :=
  ![10 / 3, 11 / 3, 12 / 3, 13 / 3, 14 / 3, 15 / 3]

private lemma gammaExampleLevels_pos (k : Fin 6) : 0 < gammaExampleLevels k := by
  fin_cases k <;> simp [gammaExampleLevels]

theorem strictMono_gammaExampleLevels : StrictMono gammaExampleLevels := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [gammaExampleLevels] <;> norm_num

theorem gammaExampleProbs_pos (k : Fin 6) : 0 < gammaExampleProbs k := by
  fin_cases k <;> simp [gammaExampleProbs]

theorem gammaExample_sum_probs_eq_one : ∑ k : Fin 6, gammaExampleProbs k = 1 := by
  simp [Fin.sum_univ_six, gammaExampleProbs]
  norm_num

theorem gammaExampleVars_eq_div_three (k : Fin 6) :
    gammaExampleVars k = gammaExampleLevels k / 3 := by
  fin_cases k <;> simp [gammaExampleVars, gammaExampleLevels]

/-- Conditional mean `𝔼[Γ(3 π_k, 3)] = (3 π_k) / 3 = π_k` (`Manuscript.tex`, line 575). -/
theorem gammaExample_cond_mean (k : Fin 6) :
    ∫ x, x ∂(gammaMeasure (3 * gammaExampleLevels k) 3) = gammaExampleLevels k := by
  have hpos := gammaExampleLevels_pos k
  rw [TauCeti.Probability.integral_id_gammaMeasure (by linarith) (by norm_num)]
  ring

/-- Conditional variance `Var(Γ(3 π_k, 3)) = (3 π_k) / 3^2 = π_k / 3 = τ_k^2`
(`Manuscript.tex`, line 575 and Table 1). -/
theorem gammaExample_cond_variance (k : Fin 6) :
    variance id (gammaMeasure (3 * gammaExampleLevels k) 3) = gammaExampleVars k := by
  have hpos := gammaExampleLevels_pos k
  rw [TauCeti.Probability.variance_id_gammaMeasure (by linarith) (by norm_num),
    gammaExampleVars_eq_div_three]
  ring

/-- Product of level probability and conditional variance `p_k τ_k^2` in Table 1:
`(1/3, 11/20, 1, 13/12, 7/10, 1/2)` (`Manuscript.tex`, eq. (A.1)). -/
theorem gammaExample_prob_mul_var_values :
    (fun k : Fin 6 ↦ gammaExampleProbs k * gammaExampleVars k) =
      ![1 / 3, 11 / 20, 1, 13 / 12, 7 / 10, 1 / 2] := by
  ext k
  fin_cases k <;> simp [gammaExampleProbs, gammaExampleVars] <;> norm_num

end GammaExampleParameters

section JointNonVacuityWitness

private noncomputable def gammaExampleComponent (k : Fin 6) : Measure (ℝ × Fin 6) :=
  (gammaMeasure (3 * gammaExampleLevels k) 3).prod (Measure.dirac k)

private lemma isProbabilityMeasure_gammaExampleGamma (k : Fin 6) :
    IsProbabilityMeasure (gammaMeasure (3 * gammaExampleLevels k) 3) :=
  isProbabilityMeasure_gammaMeasure (by linarith [gammaExampleLevels_pos k]) (by norm_num)

private lemma isProbabilityMeasure_gammaExampleComponent (k : Fin 6) :
    IsProbabilityMeasure (gammaExampleComponent k) := by
  have := isProbabilityMeasure_gammaExampleGamma k
  exact Measure.prod.instIsProbabilityMeasure _ _

private noncomputable def gammaExampleSingleMeasure : Measure (ℝ × Fin 6) :=
  Measure.sum fun k : Fin 6 ↦
    ENNReal.ofReal (gammaExampleProbs k) • gammaExampleComponent k

private lemma isProbabilityMeasure_gammaExampleSingleMeasure :
    IsProbabilityMeasure gammaExampleSingleMeasure := by
  refine ⟨?_⟩
  simp only [gammaExampleSingleMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
    smul_apply, smul_eq_mul]
  have huniv (k : Fin 6) : gammaExampleComponent k Set.univ = 1 := by
    have := isProbabilityMeasure_gammaExampleComponent k
    exact measure_univ
  simp_rw [huniv, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (gammaExampleProbs_pos k).le),
    gammaExample_sum_probs_eq_one, ENNReal.ofReal_one]

private noncomputable def gammaExampleProductMeasure : Measure (ℕ → ℝ × Fin 6) :=
  Measure.infinitePi fun _ : ℕ ↦ gammaExampleSingleMeasure

private lemma isProbabilityMeasure_gammaExampleProductMeasure :
    IsProbabilityMeasure gammaExampleProductMeasure := by
  have := isProbabilityMeasure_gammaExampleSingleMeasure
  unfold gammaExampleProductMeasure
  infer_instance

private lemma integrable_fin_succ_sum_measure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {f : α → E} : ∀ {n : ℕ} (μ : Fin (n + 1) → Measure α),
    (∀ i : Fin (n + 1), Integrable f (μ i)) → Integrable f (Measure.sum μ)
  | 0, μ, h => by
    have h0 : Measure.sum μ = μ 0 := by ext t ht; simp
    rw [h0]
    exact h 0
  | n + 1, μ, h => by
    have hsum : Measure.sum μ = μ 0 + Measure.sum (fun i : Fin (n + 1) ↦ μ i.succ) := by
      ext t ht
      simp only [Measure.sum_apply _ ht, add_apply, tsum_fintype, Fin.sum_univ_succ]
    rw [hsum]
    exact (h 0).add_measure (integrable_fin_succ_sum_measure _ fun i ↦ h i.succ)

private lemma memLp_fin_succ_sum_measure {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {f : α → E} {p : ℝ≥0∞} : ∀ {n : ℕ} (μ : Fin (n + 1) → Measure α),
    (∀ i : Fin (n + 1), MemLp f p (μ i)) → MemLp f p (Measure.sum μ)
  | 0, μ, h => by
    have h0 : Measure.sum μ = μ 0 := by
      ext t ht
      simp
    rw [h0]
    exact h 0
  | n + 1, μ, h => by
    have hsum : Measure.sum μ = μ 0 + Measure.sum (fun i : Fin (n + 1) ↦ μ i.succ) := by
      ext t ht
      simp only [Measure.sum_apply _ ht, add_apply, tsum_fintype, Fin.sum_univ_succ]
    rw [hsum]
    exact (h 0).add_measure (memLp_fin_succ_sum_measure _ fun i ↦ h i.succ)

private lemma integrable_comp_fst_prod_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (k : β) {g : α → ℝ} (hg : Integrable g μ) :
    Integrable (fun p : α × β ↦ g p.1) (μ.prod (Measure.dirac k)) := by
  have hmp : MeasurePreserving (Prod.fst : α × β → α) (μ.prod (Measure.dirac k)) μ :=
    measurePreserving_fst
  change Integrable (g ∘ (Prod.fst : α × β → α)) (μ.prod (Measure.dirac k))
  refine (integrable_map_measure (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)
    measurable_fst.aemeasurable).mp ?_
  rwa [hmp.map_eq]

private lemma setIntegral_prod_dirac_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsProbabilityMeasure μ] (k : β)
    {g : α → ℝ} (hg : Integrable g μ) :
    ∫ p in (Set.univ : Set α) ×ˢ ({k} : Set β), g p.1 ∂(μ.prod (Measure.dirac k)) =
      ∫ x, g x ∂μ := by
  rw [← Measure.prod_restrict]
  have h1 : IsProbabilityMeasure (μ.restrict (Set.univ : Set α)) := by
    rw [Measure.restrict_univ]; infer_instance
  have hdirac : (Measure.dirac k).restrict ({k} : Set β) = Measure.dirac k := by simp
  rw [hdirac]
  have hint_prod : Integrable (fun p : α × β ↦ g p.1)
      ((μ.restrict (Set.univ : Set α)).prod (Measure.dirac k)) :=
    integrable_comp_fst_prod_dirac (μ.restrict (Set.univ : Set α)) k
      (by rw [Measure.restrict_univ]; exact hg)
  rw [integral_prod _ hint_prod]
  simp

/-- **Concrete joint domain model (`Manuscript.tex`, Supplementary Example)**:
constructs a probability space `(Ω, P)` with response `Y`, covariate `X : Ω → Fin 6`, regression
function `π = gammaExampleLevels`, and an i.i.d. sample sequence `(Y_i, X_i)_{i ≥ 0}` such that:
- `Y ∈ L²(P)`, `π` and `X` are measurable,
- `π` is auto-calibrated for `(Y, X)` under `P`,
- `levelProb P X π gammaExampleLevels k = gammaExampleProbs k > 0`,
- `condVarLevel P Y X π gammaExampleLevels k = gammaExampleVars k`, and
- `√n 𝐒_n` converges in distribution to `𝒩(0, diag(p_1 τ_1^2, …, p_6 τ_6^2))`. -/
theorem exists_gammaExample_autoCalibrated_clt :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → ℝ) (X : Ω → Fin 6) (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → Fin 6),
      MemLp Y 2 P ∧
      Measurable X ∧
      IsAutoCalibrated P Y X gammaExampleLevels ∧
      (∀ ω, gammaExampleLevels (X ω) ∈ Set.range gammaExampleLevels) ∧
      (∀ k : Fin 6, levelProb P X gammaExampleLevels gammaExampleLevels k =
        gammaExampleProbs k) ∧
      (∀ k : Fin 6, condVarLevel P Y X gammaExampleLevels gammaExampleLevels k =
        gammaExampleVars k) ∧
      iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P ∧
      (∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq gammaExampleLevels
          gammaExampleLevels n ω)
        Filter.atTop (id : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
        (fun _ ↦ P)
        (multivariateGaussian 0 (scoreCovMatrix P Y X gammaExampleLevels gammaExampleLevels)) := by
  let Ω := ℕ → ℝ × Fin 6
  let P : Measure Ω := gammaExampleProductMeasure
  have hP₀_prob : IsProbabilityMeasure gammaExampleSingleMeasure :=
    isProbabilityMeasure_gammaExampleSingleMeasure
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_gammaExampleProductMeasure
  let Y_seq : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1
  let X_seq : ℕ → Ω → Fin 6 := fun i ω ↦ (ω i).2
  let Y : Ω → ℝ := Y_seq 0
  let X : Ω → Fin 6 := X_seq 0
  have hindep_coord : iIndepFun (fun i (ω : Ω) ↦ ω i) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hident_coord (i : ℕ) : IdentDistrib (fun ω : Ω ↦ ω i) (fun ω : Ω ↦ ω 0) P P := by
    refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    dsimp only [P, gammaExampleProductMeasure]
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gammaExampleSingleMeasure) i).map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gammaExampleSingleMeasure) 0).map_eq]
  have hmap0 : P.map (fun ω : Ω ↦ ω 0) = gammaExampleSingleMeasure := by
    dsimp only [P, gammaExampleProductMeasure]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gammaExampleSingleMeasure) 0).map_eq
  have hm0 : Measurable (fun ω : Ω ↦ ω 0) := measurable_pi_apply 0
  have hY_meas : Measurable Y := measurable_fst.comp hm0
  have hX_meas : Measurable X := measurable_snd.comp hm0
  have hlevel_prob : ∀ k : Fin 6,
      levelProb P X gammaExampleLevels gammaExampleLevels k = gammaExampleProbs k := by
    intro k
    have hev : levelEvent X gammaExampleLevels (gammaExampleLevels k) =
        (fun ω : Ω ↦ ω 0) ⁻¹' (Prod.snd ⁻¹' {k}) := by
      ext ω
      simp only [mem_levelEvent, Set.mem_preimage, Set.mem_singleton_iff, X, X_seq]
      exact strictMono_gammaExampleLevels.injective.eq_iff
    rw [levelProb_def, measureReal_def, hev,
      ← Measure.map_apply hm0 (measurable_snd (measurableSet_singleton k)), hmap0]
    have hprod_set : (Prod.snd ⁻¹' ({k} : Set (Fin 6)) : Set (ℝ × Fin 6)) =
        Set.univ ×ˢ ({k} : Set (Fin 6)) := by
      ext p; simp
    rw [hprod_set]
    simp only [gammaExampleSingleMeasure,
      Measure.sum_apply _ (MeasurableSet.univ.prod (measurableSet_singleton k)),
      tsum_fintype, smul_apply, smul_eq_mul, gammaExampleComponent]
    rw [Finset.sum_eq_single k]
    · have := isProbabilityMeasure_gammaExampleGamma k
      rw [Measure.prod_prod, measure_univ, Measure.dirac_apply_of_mem (Set.mem_singleton k),
        one_mul, mul_one, ENNReal.toReal_ofReal (gammaExampleProbs_pos k).le]
    · intro j _ hjk
      rw [Measure.prod_prod, Measure.dirac_apply' j (measurableSet_singleton k),
        Set.indicator_of_notMem (fun h ↦ hjk (Set.mem_singleton_iff.mp h)), mul_zero, mul_zero]
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  have hp_pos : ∀ k : Fin 6, 0 < levelProb P X gammaExampleLevels gammaExampleLevels k := by
    intro k; rw [hlevel_prob k]; exact gammaExampleProbs_pos k
  have hY_Lp : MemLp Y 2 P := by
    have hcomp : Y = Prod.fst ∘ (fun ω : Ω ↦ ω 0) := rfl
    rw [hcomp, memLp_map_measure_iff measurable_fst.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable |>.symm, hmap0]
    refine memLp_fin_succ_sum_measure _ fun k ↦ ?_
    refine MemLp.smul_measure ?_ ENNReal.ofReal_ne_top
    have := isProbabilityMeasure_gammaExampleGamma k
    have h1 := TauCeti.Probability.memLp_id_gammaMeasure (a := 3 * gammaExampleLevels k) (r := 3)
      (by linarith [gammaExampleLevels_pos k]) (by norm_num)
    have hmp : MeasurePreserving (Prod.fst : ℝ × Fin 6 → ℝ) (gammaExampleComponent k)
        (gammaMeasure (3 * gammaExampleLevels k) 3) :=
      measurePreserving_fst
    change MemLp (id ∘ (Prod.fst : ℝ × Fin 6 → ℝ)) 2 (gammaExampleComponent k)
    rw [memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable |>.symm,
      hmp.map_eq]
    exact h1
  have hset_int_Y (k : Fin 6) :
      ∫ ω in levelEvent X gammaExampleLevels (gammaExampleLevels k), Y ω ∂P =
        gammaExampleProbs k * gammaExampleLevels k := by
    have hev : levelEvent X gammaExampleLevels (gammaExampleLevels k) =
        (fun ω : Ω ↦ ω 0) ⁻¹' (Set.univ ×ˢ {k}) := by
      ext ω
      simp only [mem_levelEvent, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
        Set.mem_singleton_iff, true_and, X, X_seq]
      exact strictMono_gammaExampleLevels.injective.eq_iff
    have hmeas_prod : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({k} : Set (Fin 6))) :=
      MeasurableSet.univ.prod (measurableSet_singleton k)
    have hset : ∫ ω in (fun ω : Ω ↦ ω 0) ⁻¹' ((Set.univ : Set ℝ) ×ˢ {k}), (ω 0).1 ∂P =
        ∫ p in (Set.univ : Set ℝ) ×ˢ ({k} : Set (Fin 6)), p.1 ∂(P.map (fun ω : Ω ↦ ω 0)) :=
      (setIntegral_map (f := fun p : ℝ × Fin 6 ↦ p.1) hmeas_prod
        measurable_fst.aestronglyMeasurable hm0.aemeasurable).symm
    rw [hev]
    change ∫ ω in (fun ω : Ω ↦ ω 0) ⁻¹' ((Set.univ : Set ℝ) ×ˢ {k}), (ω 0).1 ∂P = _
    rw [hset, hmap0]
    simp only [gammaExampleSingleMeasure, Measure.restrict_sum _ hmeas_prod]
    rw [integral_sum_measure, tsum_fintype]
    · rw [Finset.sum_eq_single k]
      · rw [Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (gammaExampleProbs_pos k).le, smul_eq_mul]
        congr 1
        have := isProbabilityMeasure_gammaExampleGamma k
        have h1 := (TauCeti.Probability.memLp_id_gammaMeasure (a := 3 * gammaExampleLevels k)
          (r := 3) (by linarith [gammaExampleLevels_pos k]) (by norm_num)).integrable one_le_two
        rw [gammaExampleComponent, setIntegral_prod_dirac_fst (g := fun x : ℝ ↦ x) _ _ h1,
          gammaExample_cond_mean k]
      · intro j _ hjk
        rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
        have hzero : ∫ p in (Set.univ : Set ℝ) ×ˢ ({k} : Set (Fin 6)), p.1
            ∂(gammaExampleComponent j) = 0 := by
          have hnull : gammaExampleComponent j ((Set.univ : Set ℝ) ×ˢ ({k} : Set (Fin 6))) = 0 := by
            simp [gammaExampleComponent, Measure.prod_prod, Measure.dirac_apply',
              Set.indicator_of_notMem (fun h ↦ hjk (Set.mem_singleton_iff.mp h))]
          rw [setIntegral_measure_zero _ hnull]
        rw [hzero, mul_zero]
      · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
    · refine integrable_fin_succ_sum_measure _ fun j ↦ ?_
      rw [Measure.restrict_smul]
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      have := isProbabilityMeasure_gammaExampleGamma j
      have h1 := (TauCeti.Probability.memLp_id_gammaMeasure (a := 3 * gammaExampleLevels j)
        (r := 3) (by linarith [gammaExampleLevels_pos j]) (by norm_num)).integrable one_le_two
      exact (integrable_comp_fst_prod_dirac _ j h1).integrableOn
  have hcal : IsAutoCalibrated P Y X gammaExampleLevels := by
    rw [isAutoCalibrated_iff_forall_condExpEvent_eq (hY_Lp.integrable one_le_two)
      (measurable_of_finite _) hX_meas
      (Filter.Eventually.of_forall fun ω ↦ ⟨X ω, rfl⟩) hp_pos]
    intro k
    rw [condExpEvent_def, ← levelProb_def, hlevel_prob k, hset_int_Y k]
    have hp_ne : gammaExampleProbs k ≠ 0 := (gammaExampleProbs_pos k).ne'
    field_simp [hp_ne]
  have hcond_var : ∀ k : Fin 6,
      condVarLevel P Y X gammaExampleLevels gammaExampleLevels k = gammaExampleVars k := by
    intro k
    have hcond_eq : condExpEvent P Y (levelEvent X gammaExampleLevels (gammaExampleLevels k)) =
        gammaExampleLevels k := by
      rw [condExpEvent_def, ← levelProb_def, hlevel_prob k, hset_int_Y k]
      have hp_ne : gammaExampleProbs k ≠ 0 := (gammaExampleProbs_pos k).ne'
      field_simp [hp_ne]
    rw [condVarLevel_def, condVarEvent_def, hcond_eq, ← levelProb_def, hlevel_prob k]
    have hev : levelEvent X gammaExampleLevels (gammaExampleLevels k) =
        (fun ω : Ω ↦ ω 0) ⁻¹' ((Set.univ : Set ℝ) ×ˢ {k}) := by
      ext ω
      simp only [mem_levelEvent, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
        Set.mem_singleton_iff, true_and, X, X_seq]
      exact strictMono_gammaExampleLevels.injective.eq_iff
    have hmeas_prod : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({k} : Set (Fin 6))) :=
      MeasurableSet.univ.prod (measurableSet_singleton k)
    have hset : ∫ ω in (fun ω : Ω ↦ ω 0) ⁻¹' ((Set.univ : Set ℝ) ×ˢ {k}),
        ((ω 0).1 - gammaExampleLevels k) ^ 2 ∂P =
        ∫ p in (Set.univ : Set ℝ) ×ˢ ({k} : Set (Fin 6)), (p.1 - gammaExampleLevels k) ^ 2
          ∂(P.map (fun ω : Ω ↦ ω 0)) :=
      (setIntegral_map (f := fun p : ℝ × Fin 6 ↦ (p.1 - gammaExampleLevels k) ^ 2) hmeas_prod
        (by fun_prop) hm0.aemeasurable).symm
    have hset_int_sq : ∫ ω in levelEvent X gammaExampleLevels (gammaExampleLevels k),
        (Y ω - gammaExampleLevels k) ^ 2 ∂P =
        gammaExampleProbs k * gammaExampleVars k := by
      rw [hev]
      change ∫ ω in (fun ω : Ω ↦ ω 0) ⁻¹' (Set.univ ×ˢ {k}),
        ((ω 0).1 - gammaExampleLevels k) ^ 2 ∂P = _
      rw [hset, hmap0]
      simp only [gammaExampleSingleMeasure, Measure.restrict_sum _ hmeas_prod]
      rw [integral_sum_measure, tsum_fintype]
      · rw [Finset.sum_eq_single k]
        · rw [Measure.restrict_smul, integral_smul_measure,
            ENNReal.toReal_ofReal (gammaExampleProbs_pos k).le, smul_eq_mul]
          congr 1
          have := isProbabilityMeasure_gammaExampleGamma k
          have h1 := TauCeti.Probability.memLp_id_gammaMeasure (a := 3 * gammaExampleLevels k)
            (r := 3) (by linarith [gammaExampleLevels_pos k]) (by norm_num)
          have h2 : Integrable (fun x : ℝ ↦ (x - gammaExampleLevels k) ^ 2)
              (gammaMeasure (3 * gammaExampleLevels k) 3) :=
            (h1.sub (memLp_const _)).integrable_sq
          have hsub : (fun x : ℝ ↦ (x - gammaExampleLevels k) ^ 2) =
              fun x : ℝ ↦ (id x - ∫ y, id y ∂gammaMeasure (3 * gammaExampleLevels k) 3) ^ 2 := by
            simp [gammaExample_cond_mean k]
          rw [gammaExampleComponent, setIntegral_prod_dirac_fst _ _ h2, hsub,
            ← variance_eq_integral h1.aemeasurable, gammaExample_cond_variance k]
        · intro j _ hjk
          rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
          have hnull : gammaExampleComponent j (Set.univ ×ˢ ({k} : Set (Fin 6))) = 0 := by
            simp [gammaExampleComponent, Measure.prod_prod, Measure.dirac_apply',
              Set.indicator_of_notMem (fun h ↦ hjk (Set.mem_singleton_iff.mp h))]
          rw [setIntegral_measure_zero _ hnull, mul_zero]
        · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
      · refine integrable_fin_succ_sum_measure _ fun j ↦ ?_
        rw [Measure.restrict_smul]
        refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        have := isProbabilityMeasure_gammaExampleGamma j
        have h1 := TauCeti.Probability.memLp_id_gammaMeasure (a := 3 * gammaExampleLevels j)
          (r := 3) (by linarith [gammaExampleLevels_pos j]) (by norm_num)
        have h2 : Integrable (fun x : ℝ ↦ (x - gammaExampleLevels k) ^ 2)
            (gammaMeasure (3 * gammaExampleLevels j) 3) :=
          (h1.sub (memLp_const _)).integrable_sq
        exact (integrable_comp_fst_prod_dirac _ j h2).integrableOn
    rw [hset_int_sq]
    have hp_ne : gammaExampleProbs k ≠ 0 := (gammaExampleProbs_pos k).ne'
    field_simp [hp_ne]
  let μ_lim := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 6))
    (scoreCovMatrix P Y X gammaExampleLevels gammaExampleLevels)
  have hprob_lim : IsProbabilityMeasure μ_lim := inferInstance
  refine ⟨Ω, inferInstance, P, hP_prob, Y, X, Y_seq, X_seq, hY_Lp, hX_meas, hcal,
    fun ω ↦ ⟨X ω, rfl⟩, hlevel_prob, hcond_var, hindep_coord, hident_coord, ?_⟩
  exact tendstoInDistribution_sqrt_mul_empScoreVec hY_Lp (measurable_of_finite _) hX_meas
    hcal strictMono_gammaExampleLevels (Filter.Eventually.of_forall fun ω ↦ ⟨X ω, rfl⟩)
    hp_pos hindep_coord hident_coord HasLaw.id

end JointNonVacuityWitness

section LiftPlotIdentityAndErratum

/-- **Repaired lift-plot identity (`Manuscript.tex`, line 635)**:
Whenever level `k` occurs at least once among the first `n` observations,
`S_n^{(k)} = (n⁻¹ ∑_{i < n} 𝟏_{π(X_i) = π_k}) (ȳ_k - π_k)`. -/
theorem empScore_eq_empFreq_mul_empLevelMean_sub {K : ℕ} {Ω 𝒳 : Type*}
    (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ)
    (k : Fin K) (n : ℕ) (ω : Ω) (hcnt : empLevelCount X_seq π levels k n ω ≠ 0) :
    empScore Y_seq X_seq π levels k n ω =
      ((n : ℝ)⁻¹ * empLevelCount X_seq π levels k n ω) *
        (empLevelMean Y_seq X_seq π levels k n ω - levels k) := by
  classical
  have hcnt' :
      (∑ i ∈ Finset.range n,
        (levelEvent (X_seq i) π (levels k)).indicator (fun _ ↦ (1 : ℝ)) ω) ≠ 0 := by
    simpa [empLevelCount_def] using hcnt
  rw [empScore_def, empLevelMean_def, empLevelCount_def, mul_assoc]
  congr 1
  have hmul :
      (∑ i ∈ Finset.range n,
        (levelEvent (X_seq i) π (levels k)).indicator (fun _ ↦ (1 : ℝ)) ω) *
      ((∑ i ∈ Finset.range n,
          (levelEvent (X_seq i) π (levels k)).indicator (fun _ ↦ (1 : ℝ)) ω)⁻¹ *
        (∑ i ∈ Finset.range n,
          (levelEvent (X_seq i) π (levels k)).indicator (Y_seq i) ω) - levels k) =
      (∑ i ∈ Finset.range n,
        (levelEvent (X_seq i) π (levels k)).indicator (Y_seq i) ω) -
      (∑ i ∈ Finset.range n,
        (levelEvent (X_seq i) π (levels k)).indicator (fun _ ↦ (1 : ℝ)) ω) * levels k := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hcnt', one_mul]
  rw [hmul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmem : ω ∈ levelEvent (X_seq i) π (levels k)
  · have hpi : π (X_seq i ω) = levels k := hmem
    simp [singleScore_def, hpi]
  · simp [singleScore_def, Set.indicator_of_notMem hmem]

/-- **Counterexample to `Manuscript.tex` line 635 (lift-plot upper summation limit)**:
With `K = 2`, `levels = ![10, 11]`, `n = 2`, and two observations `(X_0, Y_0) = (1, 11)` and
`(X_1, Y_1) = (0, 12)` where `π = ![10, 11]`, at level `k = 0` (`π_0 = 10`) we have `ȳ_0 = 12` and
`S_2^{(0)} = 1`, whereas the formula `n⁻¹ (∑_{i < k} 𝟏_{π(X_i) = π_k}) (ȳ_k - π_k)` with upper
limit `k = 1` (1-indexed) evaluates to `0 ≠ 1`. -/
theorem erratum_liftPlot_sum_discrepancy :
    ∃ (Ω 𝒳 : Type) (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ)
      (levels : Fin 2 → ℝ) (ω : Ω),
      StrictMono levels ∧
      empLevelCount X_seq π levels 0 2 ω ≠ 0 ∧
      empScore Y_seq X_seq π levels 0 2 ω = 1 ∧
      ((2 : ℝ)⁻¹ * ∑ i ∈ Finset.range 1,
        (levelEvent (X_seq i) π (levels 0)).indicator (fun _ ↦ (1 : ℝ)) ω) *
        (empLevelMean Y_seq X_seq π levels 0 2 ω - levels 0) = 0 ∧
      empScore Y_seq X_seq π levels 0 2 ω ≠
        ((2 : ℝ)⁻¹ * ∑ i ∈ Finset.range 1,
          (levelEvent (X_seq i) π (levels 0)).indicator (fun _ ↦ (1 : ℝ)) ω) *
          (empLevelMean Y_seq X_seq π levels 0 2 ω - levels 0) := by
  let levels : Fin 2 → ℝ := ![10, 11]
  let π : Fin 2 → ℝ := ![10, 11]
  let X_seq : ℕ → Unit → Fin 2 := fun i _ ↦ if i = 0 then 1 else 0
  let Y_seq : ℕ → Unit → ℝ := fun i _ ↦ if i = 0 then 11 else 12
  have hMono : StrictMono levels := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [levels]
    norm_num
  have hcnt : empLevelCount X_seq π levels 0 2 () = 1 := by
    simp [empLevelCount_def, Finset.sum_range_succ, mem_levelEvent, X_seq, π, levels]
  have hmean : empLevelMean Y_seq X_seq π levels 0 2 () = 12 := by
    rw [empLevelMean_def, hcnt]
    simp [Finset.sum_range_succ, mem_levelEvent, X_seq, Y_seq, π, levels]
  have hscore : empScore Y_seq X_seq π levels 0 2 () = 1 := by
    rw [empScore_eq_empFreq_mul_empLevelMean_sub Y_seq X_seq π levels 0 2 () (by simp [hcnt]),
      hcnt, hmean]
    simp [levels]
    norm_num
  have herr :
      ((2 : ℝ)⁻¹ * ∑ i ∈ Finset.range 1,
        (levelEvent (X_seq i) π (levels 0)).indicator (fun _ ↦ (1 : ℝ)) ()) *
        (empLevelMean Y_seq X_seq π levels 0 2 () - levels 0) = 0 := by
    simp [mem_levelEvent, X_seq, π, levels]
  refine ⟨Unit, Fin 2, Y_seq, X_seq, π, levels, (), hMono, by simp [hcnt], hscore, herr, ?_⟩
  linarith

end LiftPlotIdentityAndErratum

end

end Papers.arxiv_2408_05993
