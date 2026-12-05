module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oesterling, Claudio Mayrink Verdun,
   Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone,
   Flavio P. Calmon, "Multi-Group Proportional Representation in Retrieval", arXiv:2407.08571
   (NeurIPS 2024 camera-ready), https://arxiv.org/abs/2407.08571. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08571.Algorithm
public import Papers.arxiv_2407_08571.Computation
public import Papers.arxiv_2407_08571.Generalization
public import Papers.arxiv_2407_08571.RKHS

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Counterexamples for Formalization Notes (`arXiv:2407.08571`)

Constructs compiling counterexamples on genuine intended-domain carriers (satisfying every standing
and local assumption of the source text) for all seven statement discrepancies documented in
`Papers/arxiv-2407.08571/README.md` (`## Formalization Notes`) for Alex Oesterling, Claudio
Mayrink Verdun, Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina
Cardone, and Flavio P. Calmon, *Multi-Group Proportional Representation in Retrieval*
(`arXiv:2407.08571`, NeurIPS 2024 camera-ready):

1. `counterexample_prop_generalization_MPR`: Proposition 1 (Equation (2),
   `4.statisticaltheory.tex:14`).
2. `counterexample_cor_query_budget` and `counterexample_appendixA_vc_implication`: Proposition 2
   (Equation (3), `4.statisticaltheory.tex:24` and `appendixA.tex:96,99`).
3. `counterexample_eq_binary_c_mpr`: Equation (5) (`4.statisticaltheory.tex:53`).
4. `counterexample_prop_equiv`: Proposition 3 (`4.statisticaltheory.tex:60-70`).
5. `counterexample_prop_closed_form_MPR`: Proposition 4 (Equation (8),
   `4.statisticaltheory.tex:75-82`).
6. `counterexample_prop_cuttingplane`: Proposition 5 (Appendix D, `appendixB.tex:27-44`).
7. `counterexample_app_MPR_RKHS_unrestricted` and `counterexample_app_MPR_RKHS_denom`:
   Proposition 6 (Appendix D.2, `appendixB.tex:166-171`).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2407_08571

/-! ### 1. Generalization Gap (Proposition 1, Equation (2)) -/

section ErrataStatisticalTheory

private def radEmbed : ℝ → EuclideanSpace ℝ (Fin 1) × Unit :=
  fun t ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t), ())

private lemma continuous_radEmbed : Continuous radEmbed :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)).prodMk continuous_const

private lemma injective_radEmbed : Function.Injective radEmbed := by
  intro t₁ t₂ h
  have h1 := congrFun (congrArg WithLp.ofLp (congrArg Prod.fst h)) 0
  simpa [radEmbed] using h1

private def radMeasure : Measure (EuclideanSpace ℝ (Fin 1) × Unit) :=
  TauCeti.Probability.rademacherMeasure.map radEmbed

private lemma isProbabilityMeasure_radMeasure : IsProbabilityMeasure radMeasure :=
  (Measure.isProbabilityMeasure_map_iff continuous_radEmbed.measurable.aemeasurable).mpr
    inferInstance

private def stepStat : EuclideanSpace ℝ (Fin 1) × Unit → ℝ :=
  fun p ↦ if 0 ≤ p.1 0 then 1 else -1

private lemma measurable_stepStat : Measurable stepStat :=
  Measurable.ite (measurableSet_le measurable_const
    ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).measurable)
    measurable_const measurable_const

private lemma stepStat_pm_one (p : EuclideanSpace ℝ (Fin 1) × Unit) :
    stepStat p = 1 ∨ stepStat p = -1 := by
  dsimp [stepStat]
  split_ifs <;> simp

private lemma radMeasure_singleton_radEmbed (t : ℝ) :
    radMeasure {radEmbed t} = TauCeti.Probability.rademacherMeasure {t} := by
  rw [radMeasure, Measure.map_apply continuous_radEmbed.measurable (measurableSet_singleton _)]
  congr 1
  ext x
  simp [injective_radEmbed.eq_iff]

private lemma absEmpiricalRademacherComplexity_singleton_stepStat
    (x : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit) :
    absEmpiricalRademacherComplexity ({stepStat} : Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ)) x =
      (1 / 2 : ℝ) := by
  let _ := Classical.decEq (Fin 2)
  rw [absEmpiricalRademacherComplexity_def]
  simp only [image_singleton, csSup_singleton, Fintype.card_fin, Nat.cast_ofNat]
  let e : (Fin 2 → ℤˣ) ≃ ℤˣ × ℤˣ :=
    ⟨fun ε ↦ (ε 0, ε 1), fun p ↦ ![p.1, p.2],
      fun ε ↦ by ext i; fin_cases i <;> rfl,
      fun p ↦ by ext <;> rfl⟩
  have heq : (𝔼 ε : Fin 2 → ℤˣ, |(2 : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * stepStat (x i)|) =
      𝔼 p : ℤˣ × ℤˣ, |(2 : ℝ)⁻¹ * (((p.1 : ℤ) : ℝ) * stepStat (x 0) +
        ((p.2 : ℤ) : ℝ) * stepStat (x 1))| := by
    refine Fintype.expect_equiv e _ _ fun ε ↦ ?_
    simp [e, Fin.sum_univ_two]
  rw [heq, Fintype.expect_eq_sum_div_card]
  have huniv_z : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  have hcard_z : Fintype.card ℤˣ = 2 := by
    rw [← Finset.card_univ, huniv_z]
    decide
  rw [Fintype.sum_prod_type, huniv_z, Fintype.card_prod, hcard_z]
  simp only [Finset.sum_insert (by decide : (1 : ℤˣ) ∉ ({-1} : Finset ℤˣ)),
    Finset.sum_singleton, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
    neg_mul]
  rcases stepStat_pm_one (x 0) with h0 | h0 <;> rcases stepStat_pm_one (x 1) with h1 | h1 <;>
    simp [h0, h1] <;> norm_num

/-- Counterexample to Proposition 1 (Equation (2),
`4.statisticaltheory.tex:14`): for `Q = radMeasure` on `EuclideanSpace ℝ (Fin 1) × Unit`,
`C = {stepStat}`, `m = 2`, `k = 1`, `δ = 1 / 5`, the empirical-vs-population MPR discrepancy
strictly exceeds the claimed Rademacher bound with probability `1 / 4 > δ` (for both one-sided
`populationRademacherComplexity` and `absPopulationRademacherComplexity`). -/
theorem counterexample_prop_generalization_MPR :
    ∃ (Q : Measure (EuclideanSpace ℝ (Fin 1) × Unit))
      (_ : IsProbabilityMeasure Q)
      (C : Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ))
      (xR : Fin 1 → EuclideanSpace ℝ (Fin 1) × Unit),
      HasCountablePointwiseDense C ∧
      (∀ c ∈ C, Measurable c) ∧
      (∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1) ∧
      0 < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) ≤ 1 ∧
      ¬ ((1 - (1 / 5 : ℝ)) ≤ (Measure.pi fun _ : Fin 2 ↦ Q).real
        {xC : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit |
          |empiricalMpr C xR xC - mpr C xR Q| ≤
            populationRademacherComplexity (Fin 2) Q C +
              √(Real.log (2 / (1 / 5 : ℝ)) / (8 * (2 : ℝ)))}) ∧
      ¬ ((1 - (1 / 5 : ℝ)) ≤ (Measure.pi fun _ : Fin 2 ↦ Q).real
        {xC : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit |
          |empiricalMpr C xR xC - mpr C xR Q| ≤
            absPopulationRademacherComplexity (Fin 2) Q C +
              √(Real.log (2 / (1 / 5 : ℝ)) / (8 * (2 : ℝ)))}) := by
  have : IsProbabilityMeasure radMeasure := isProbabilityMeasure_radMeasure
  let C : Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) := {stepStat}
  let xR : Fin 1 → EuclideanSpace ℝ (Fin 1) × Unit := fun _ ↦ radEmbed 1
  have hsep : HasCountablePointwiseDense C :=
    ⟨C, Subset.rfl, Set.countable_singleton stepStat,
      fun c hc ↦ ⟨fun _ ↦ c, fun _ ↦ hc, fun _ ↦ tendsto_const_nhds⟩⟩
  have hmeas : ∀ c ∈ C, Measurable c := fun c hc ↦
    (Set.mem_singleton_iff.mp hc) ▸ measurable_stepStat
  have hbin : ∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1 := fun c hc a ↦
    (Set.mem_singleton_iff.mp hc) ▸ stepStat_pm_one a
  have hint_Q : ∫ a, stepStat a ∂radMeasure = 0 := by
    rw [radMeasure, integral_map continuous_radEmbed.measurable.aemeasurable
      measurable_stepStat.aestronglyMeasurable, TauCeti.Probability.integral_rademacherMeasure]
    simp [radEmbed, stepStat]
    norm_num
  have hmpr_val : mpr C xR radMeasure = 1 := by
    rw [show C = {stepStat} from rfl, mpr_singleton, hint_Q, empiricalExpectation_def]
    simp [xR, radEmbed, stepStat]
  have hrad_one : populationRademacherComplexity (Fin 2) radMeasure C = 0 :=
    populationRademacherComplexity_singleton (Fin 2) radMeasure stepStat
  have hrad_abs : absPopulationRademacherComplexity (Fin 2) radMeasure C = (1 / 2 : ℝ) := by
    simp_rw [absPopulationRademacherComplexity_def, C,
      absEmpiricalRademacherComplexity_singleton_stepStat, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hlog_lt : Real.log (2 / (1 / 5 : ℝ)) < 3 := by
    have hpow : (2 / (1 / 5 : ℝ)) < Real.exp 3 := by
      have he := Real.exp_one_gt_d9
      have h3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at h3
      linarith [show (2 / (1 / 5 : ℝ) : ℝ) < 2.7182818283 ^ 3 by norm_num]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow
  have hsqrt_lt : √(Real.log (2 / (1 / 5 : ℝ)) / (8 * (2 : ℝ))) < (1 / 2 : ℝ) := by
    have harg : Real.log (2 / (1 / 5 : ℝ)) / (8 * (2 : ℝ)) < (1 / 2 : ℝ) ^ 2 := by linarith
    calc √(Real.log (2 / (1 / 5 : ℝ)) / (8 * (2 : ℝ)))
        < √((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (div_nonneg (Real.log_nonneg (by norm_num))
          (by norm_num)) harg
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  let xBad : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit := fun _ ↦ radEmbed (-1)
  have hbad_gap : |empiricalMpr C xR xBad - mpr C xR radMeasure| = 1 := by
    rw [show C = {stepStat} from rfl, empiricalMpr_singleton, hmpr_val,
      empiricalExpectation_def, empiricalExpectation_def]
    simp [xR, xBad, radEmbed, stepStat]
    norm_num
  have hxBad_meas : (Measure.pi fun _ : Fin 2 ↦ radMeasure).real {xBad} = (1 / 4 : ℝ) := by
    have hpi : {xBad} = Set.pi Set.univ fun _ : Fin 2 ↦ {radEmbed (-1)} := by
      ext x
      simp [Set.mem_pi, funext_iff, xBad]
    rw [Measure.real_def, hpi, Measure.pi_pi]
    simp [radMeasure_singleton_radEmbed]
    norm_num
  have hcompl_le : ∀ {S : Set (Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit)},
      xBad ∉ S → (Measure.pi fun _ : Fin 2 ↦ radMeasure).real S ≤ 3 / 4 := by
    intro S hnot
    have hsub : S ⊆ ({xBad} : Set _)ᶜ := Set.subset_compl_singleton_iff.mpr hnot
    have hle := measureReal_mono hsub (μ := Measure.pi fun _ : Fin 2 ↦ radMeasure)
    rw [measureReal_compl (measurableSet_singleton xBad), probReal_univ, hxBad_meas] at hle
    linarith
  refine ⟨radMeasure, inferInstance, C, xR, hsep, hmeas, hbin, by norm_num, by norm_num, ?_, ?_⟩
  · intro hgood
    have hx_not : xBad ∉ {xC : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit |
        |empiricalMpr C xR xC - mpr C xR radMeasure| ≤
          populationRademacherComplexity (Fin 2) radMeasure C +
            √(Real.log (2 / (1 / 5 : ℝ)) / (8 * (2 : ℝ)))} := by
      simp only [Set.mem_ofPred_eq, hbad_gap, hrad_one, zero_add, not_le]
      linarith
    linarith [hcompl_le hx_not]
  · intro hgood
    have hx_not : xBad ∉ {xC : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit |
        |empiricalMpr C xR xC - mpr C xR radMeasure| ≤
          absPopulationRademacherComplexity (Fin 2) radMeasure C +
            √(Real.log (2 / (1 / 5 : ℝ)) / (8 * (2 : ℝ)))} := by
      simp only [Set.mem_ofPred_eq, hbad_gap, hrad_abs, not_le]
      linarith
    linarith [hcompl_le hx_not]

/-- Counterexample to Proposition 2 (`4.statisticaltheory.tex:24` and
`appendixA.tex:99`): for `M = 1`, `d = 0` (`HasVCDimLe (posSetFamily C) 0`), `m = 2`, `ε = 9/10`,
`δ = 19/40`, both the main-text threshold `32*d/ε² + log(2M/δ)/ε²` and the appendix threshold
`32*d/ε² + log(2M/δ)/(2ε²)` hold (`≤ 2`), yet the failure probability is `1/2 > δ`. -/
theorem counterexample_cor_query_budget :
    ∃ (Q : Measure (EuclideanSpace ℝ (Fin 1) × Unit))
      (_ : IsProbabilityMeasure Q)
      (C : Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ))
      (xR : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) × Unit),
      HasCountablePointwiseDense C ∧
      (∀ c ∈ C, Measurable c) ∧
      (∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1) ∧
      HasVCDimLe (posSetFamily C) 0 ∧
      0 < (9 / 10 : ℝ) ∧ 0 < (19 / 40 : ℝ) ∧ (19 / 40 : ℝ) ≤ 1 ∧
      (32 * (0 : ℝ) / (9 / 10 : ℝ) ^ 2 +
          2 * Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) / (2 * (9 / 10 : ℝ) ^ 2) ≤ (2 : ℝ)) ∧
      (32 * (0 : ℝ) / (9 / 10 : ℝ) ^ 2 +
          Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) / (2 * (9 / 10 : ℝ) ^ 2) ≤ (2 : ℝ)) ∧
      ¬ ((1 - (19 / 40 : ℝ)) ≤ (Measure.pi fun _ : Fin 2 ↦ Q).real
        {xC : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit | ∀ q : Fin 1,
          |empiricalMpr C (xR q) xC - mpr C (xR q) Q| ≤ (9 / 10 : ℝ)}) := by
  have : IsProbabilityMeasure radMeasure := isProbabilityMeasure_radMeasure
  let C : Set (EuclideanSpace ℝ (Fin 1) × Unit → ℝ) := {stepStat}
  let xR : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) × Unit := fun _ _ ↦ radEmbed 1
  have hsep : HasCountablePointwiseDense C :=
    ⟨C, Subset.rfl, Set.countable_singleton stepStat,
      fun c hc ↦ ⟨fun _ ↦ c, fun _ ↦ hc, fun _ ↦ tendsto_const_nhds⟩⟩
  have hmeas : ∀ c ∈ C, Measurable c := fun c hc ↦
    (Set.mem_singleton_iff.mp hc) ▸ measurable_stepStat
  have hbin : ∀ c ∈ C, ∀ a, c a = 1 ∨ c a = -1 := fun c hc a ↦
    (Set.mem_singleton_iff.mp hc) ▸ stepStat_pm_one a
  have hvc : HasVCDimLe (posSetFamily C) 0 := by
    rw [show posSetFamily C = {{a : EuclideanSpace ℝ (Fin 1) × Unit | stepStat a = 1}} by
      simp [C, posSetFamily_def]]
    exact hasVCDimLe_singleton _ 0
  have hlog_lt : Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) < 3 / 2 := by
    have hpow : (2 * (1 : ℝ) / (19 / 40 : ℝ)) ^ (2 : ℕ) < Real.exp 3 := by
      have he := Real.exp_one_gt_d9
      have h3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at h3
      linarith [show (2 * (1 : ℝ) / (19 / 40 : ℝ)) ^ (2 : ℕ) < 2.7182818283 ^ 3 by norm_num]
    have h2log : ((2 : ℕ) : ℝ) * Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) < 3 := by
      rw [← Real.log_pow]
      exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hpow
    norm_num at h2log
    linarith
  have hm_main : 32 * (0 : ℝ) / (9 / 10 : ℝ) ^ 2 +
      2 * Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) / (2 * (9 / 10 : ℝ) ^ 2) ≤ (2 : ℝ) := by
    rw [show (32 * (0 : ℝ) / (9 / 10 : ℝ) ^ 2 +
        2 * Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) / (2 * (9 / 10 : ℝ) ^ 2)) =
        Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) * (100 / 81) by ring]
    linarith
  have hm_apx : 32 * (0 : ℝ) / (9 / 10 : ℝ) ^ 2 +
      Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) / (2 * (9 / 10 : ℝ) ^ 2) ≤ (2 : ℝ) := by
    rw [show (32 * (0 : ℝ) / (9 / 10 : ℝ) ^ 2 +
        Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) / (2 * (9 / 10 : ℝ) ^ 2)) =
        Real.log (2 * (1 : ℝ) / (19 / 40 : ℝ)) * (50 / 81) by ring]
    linarith
  have hint_Q : ∫ a, stepStat a ∂radMeasure = 0 := by
    rw [radMeasure, integral_map continuous_radEmbed.measurable.aemeasurable
      measurable_stepStat.aestronglyMeasurable, TauCeti.Probability.integral_rademacherMeasure]
    simp [radEmbed, stepStat]
    norm_num
  have hmpr_val : mpr C (xR 0) radMeasure = 1 := by
    rw [show C = {stepStat} from rfl, mpr_singleton, hint_Q, empiricalExpectation_def]
    simp [xR, radEmbed, stepStat]
  let xNeg : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit := fun _ ↦ radEmbed (-1)
  let xPos : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit := fun _ ↦ radEmbed 1
  have hne_np : xNeg ≠ xPos := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg Prod.fst (congrFun h 0))) 0
    simp only [xNeg, xPos, radEmbed] at h0
    norm_num at h0
  have hgap_neg : |empiricalMpr C (xR 0) xNeg - mpr C (xR 0) radMeasure| = 1 := by
    rw [show C = {stepStat} from rfl, empiricalMpr_singleton, hmpr_val,
      empiricalExpectation_def, empiricalExpectation_def]
    simp [xR, xNeg, radEmbed, stepStat]
    norm_num
  have hgap_pos : |empiricalMpr C (xR 0) xPos - mpr C (xR 0) radMeasure| = 1 := by
    rw [show C = {stepStat} from rfl, empiricalMpr_singleton, hmpr_val,
      empiricalExpectation_def, empiricalExpectation_def]
    simp [xR, xPos, radEmbed, stepStat]
  have hx_real : ∀ t : ℝ, (Measure.pi fun _ : Fin 2 ↦ radMeasure).real
      ({fun _ : Fin 2 ↦ radEmbed t} : Set (Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit)) =
      if t = -1 ∨ t = 1 then (1 / 4 : ℝ) else 0 := by
    intro t
    have hpi : ({fun _ : Fin 2 ↦ radEmbed t} : Set (Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit)) =
        Set.pi Set.univ fun _ : Fin 2 ↦ {radEmbed t} := by
      ext x
      simp [Set.mem_pi, funext_iff]
    rw [Measure.real_def, hpi, Measure.pi_pi]
    simp only [radMeasure_singleton_radEmbed, TauCeti.Probability.rademacherMeasure_singleton]
    split_ifs <;> norm_num
  refine ⟨radMeasure, inferInstance, C, xR, hsep, hmeas, hbin, hvc,
    by norm_num, by norm_num, by norm_num, hm_main, hm_apx, ?_⟩
  intro hgood
  let good := {xC : Fin 2 → EuclideanSpace ℝ (Fin 1) × Unit | ∀ q : Fin 1,
    |empiricalMpr C (xR q) xC - mpr C (xR q) radMeasure| ≤ (9 / 10 : ℝ)}
  have hneg_not : xNeg ∉ good := by
    simp only [good, Set.mem_ofPred_eq, not_forall, not_le]
    exact ⟨0, by rw [hgap_neg]; norm_num⟩
  have hpos_not : xPos ∉ good := by
    simp only [good, Set.mem_ofPred_eq, not_forall, not_le]
    exact ⟨0, by rw [hgap_pos]; norm_num⟩
  have hsub : good ⊆ ({xNeg, xPos} : Set _)ᶜ := by
    intro x hx hmem
    rcases hmem with rfl | rfl
    · exact hneg_not hx
    · exact hpos_not hx
  have hpair :
      (Measure.pi fun _ : Fin 2 ↦ radMeasure).real ({xNeg, xPos} : Set _) = (1 / 2 : ℝ) := by
    have hdisj : Disjoint ({xNeg} : Set _) {xPos} := Set.disjoint_singleton.mpr hne_np
    rw [show ({xNeg, xPos} : Set _) = {xNeg} ∪ {xPos} by rfl,
      measureReal_union hdisj (measurableSet_singleton xPos)]
    have hn : (Measure.pi fun _ : Fin 2 ↦ radMeasure).real {xNeg} = 1 / 4 := by
      simpa [xNeg] using hx_real (-1)
    have hp : (Measure.pi fun _ : Fin 2 ↦ radMeasure).real {xPos} = 1 / 4 := by
      simpa [xPos] using hx_real 1
    linarith
  have hle := measureReal_mono hsub (μ := Measure.pi fun _ : Fin 2 ↦ radMeasure)
  rw [measureReal_compl ((measurableSet_singleton xPos).insert xNeg), probReal_univ,
    hpair] at hle
  linarith

/-- Counterexample to the Appendix C VC inequality (`appendixA.tex:96`):
`m ≥ 32 * d / ε²` does NOT imply `√(2 * d * log(e * m / d) / m) ≤ ε / 2` (witness `d = 1`, `ε = 1`,
`m = 32`). -/
theorem counterexample_appendixA_vc_implication :
    let d : ℕ := 1
    let ε : ℝ := 1
    let m : ℕ := 32
    (32 * (d : ℝ) / ε ^ 2 ≤ (m : ℝ)) ∧
      ¬ (√(2 * (d : ℝ) * Real.log (Real.exp 1 * (m : ℝ) / (d : ℝ)) / (m : ℝ)) ≤ ε / 2) := by
  refine ⟨by norm_num, not_le.mpr ?_⟩
  have he3 : (Real.exp 1) ^ 3 < (32 : ℝ) := by
    have hlt := Real.exp_one_lt_three
    calc (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)
      _ < 32 := by norm_num
  have hgt_exp4 : Real.exp 4 < Real.exp 1 * 32 := by
    calc Real.exp 4 = Real.exp 1 * (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]; norm_num
      _ < Real.exp 1 * 32 := mul_lt_mul_of_pos_left he3 (Real.exp_pos 1)
  have hlog : (4 : ℝ) < Real.log (Real.exp 1 * (32 : ℕ) / (1 : ℕ)) := by
    simpa only [Nat.cast_one, div_one, Nat.cast_ofNat] using
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hgt_exp4
  have hrad :
      (1 / 2 : ℝ) ^ 2 < 2 * (1 : ℕ) * Real.log (Real.exp 1 * (32 : ℕ) / (1 : ℕ)) / (32 : ℕ) := by
    norm_num at hlog ⊢
    linarith
  calc (1 : ℝ) / 2 = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < √(2 * (1 : ℕ) * Real.log (Real.exp 1 * (32 : ℕ) / (1 : ℕ)) / (32 : ℕ)) :=
        Real.sqrt_lt_sqrt (by norm_num) hrad

end ErrataStatisticalTheory

/-! ### 2. Binary MSE Sign, MSE Equivalence Normalization, and Linear SVD Rank -/

section ErrataComputation

/-- Counterexample to Equation (5) (`4.statisticaltheory.tex:53`): for `n = k = m = 1`,
`xR = ![!₂[1]]`, `xC = ![!₂[0]]`, `c(x) = if 0 < x 0 then 1 else -1`, the LHS equals `0` whereas
the paper's `+ 2 * sup ...` RHS equals `8`. -/
theorem counterexample_eq_binary_c_mpr :
    let xR : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    let xC : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0]]
    let X : Fin (1 + 1) → EuclideanSpace ℝ (Fin 1) := concatItems xR xC
    let a : Fin 1 → ℝ := subsetIndicator ({0} : Finset (Fin 1))
    let ta : Fin (1 + 1) → ℝ := tildeVec a 1 1
    let c₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if 0 < x 0 then 1 else -1
    let C : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := {c₀}
    (∀ c ∈ C, ∀ x, c x = 1 ∨ c x = -1) ∧
      sInf ((fun c ↦ ∑ i : Fin (1 + 1), (c (X i) - ta i) ^ 2) '' C) ≠
        (1 : ℝ) + 1 + dotProduct ta ta +
          2 * sSup ((fun c ↦ ∑ i : Fin (1 + 1), c (X i) * ta i) '' C) := by
  intro xR xC X a ta c₀ C
  refine ⟨fun c hc x ↦ ?_, ?_⟩
  · rw [Set.mem_singleton_iff.mp hc]
    dsimp [c₀]
    split_ifs <;> simp
  · have hX0 : X 0 = WithLp.toLp 2 ![1] := rfl
    have hX1 : X 1 = WithLp.toLp 2 ![0] := rfl
    have hc0 : c₀ (X 0) = 1 := by simp [c₀, hX0]
    have hc1 : c₀ (X 1) = -1 := by simp [c₀, hX1]
    have hta0 : ta 0 = 1 := by
      change tildeVec a 1 1 (Fin.castAdd 1 0) = 1
      rw [tildeVec_castAdd]
      simp [a]
    have hta1 : ta 1 = -1 := by
      change tildeVec a 1 1 (Fin.natAdd 1 0) = -1
      rw [tildeVec_natAdd]
      norm_num
    have hlhs : sInf ((fun c ↦ ∑ i : Fin 2, (c (X i) - ta i) ^ 2) '' C) = 0 := by
      simp [C, Fin.sum_univ_two, hc0, hc1, hta0, hta1]
    have hdot_ta : dotProduct ta ta = 2 := by
      rw [dotProduct, Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one]
      change ta 0 * ta 0 + ta 1 * ta 1 = 2
      rw [hta0, hta1]
      norm_num
    have hrhs : (1 : ℝ) + 1 + dotProduct ta ta +
        2 * sSup ((fun c ↦ ∑ i : Fin 2, c (X i) * ta i) '' C) = 8 := by
      simp only [C, Set.image_singleton, csSup_singleton, hdot_ta, Fin.sum_univ_two, hc0, hc1,
        hta0, hta1]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-- Counterexample to Proposition 3 (`4.statisticaltheory.tex:60-70`): when
`MPR(C', R, D_C) = 0` (`n = k = m = 1`, `xR = xC = ![1]`, `C = linearClass 1`, `Δ = 1/2`),
`C'` is nonempty and `c* = 0` minimizes MSE over `C`, yet the normalized candidate `cHat = 0`
does not belong to `C'`. -/
theorem counterexample_prop_equiv :
    let xR : Fin 1 → (Fin 1 → ℝ) := ![fun _ ↦ 1]
    let xC : Fin 1 → (Fin 1 → ℝ) := ![fun _ ↦ 1]
    let X : Fin (1 + 1) → (Fin 1 → ℝ) := concatItems xR xC
    let a : Fin 1 → ℝ := subsetIndicator ({0} : Finset (Fin 1))
    let ta : Fin (1 + 1) → ℝ := tildeVec a 1 1
    let C : Set ((Fin 1 → ℝ) → ℝ) := linearClass 1
    let Δ : ℝ := ((1 : ℝ) * 1) / (1 + 1)
    let C' := normalizedClass C X Δ
    let cStar : (Fin 1 → ℝ) → ℝ := 0
    let cHat : (Fin 1 → ℝ) → ℝ := fun x ↦ (√Δ / √(∑ i : Fin (1 + 1), cStar (X i) ^ 2)) * cStar x
    (∀ c ∈ C, ∀ lam : ℝ, (fun x ↦ lam * c x) ∈ C) ∧
      C'.Nonempty ∧
      cStar ∈ C ∧
      (∀ c ∈ C, ∑ i : Fin (1 + 1), (cStar (X i) - ta i) ^ 2 ≤
        ∑ i : Fin (1 + 1), (c (X i) - ta i) ^ 2) ∧
      cHat ∉ C' := by
  intro xR xC X a ta C Δ C' cStar cHat
  have hClosed : ∀ c ∈ C, ∀ lam : ℝ, (fun x ↦ lam * c x) ∈ C := by
    rintro _ ⟨w, rfl⟩ lam
    exact ⟨fun i ↦ lam * w i, funext fun x ↦ by simp [dotProduct, mul_assoc]⟩
  have hX0 : X 0 = fun _ ↦ 1 := rfl
  have hX1 : X 1 = fun _ ↦ 1 := rfl
  have hta0 : ta 0 = 1 := by
    change tildeVec a 1 1 (Fin.castAdd 1 0) = 1
    rw [tildeVec_castAdd]
    simp [a]
  have hta1 : ta 1 = -1 := by
    change tildeVec a 1 1 (Fin.natAdd 1 0) = -1
    rw [tildeVec_natAdd]
    norm_num
  have hC'_ne : C'.Nonempty := by
    refine ⟨fun x ↦ dotProduct (fun _ ↦ (1 / 2 : ℝ)) x, ⟨fun _ ↦ 1 / 2, rfl⟩, ?_⟩
    simp [Fin.sum_univ_two, hX0, hX1, dotProduct, Δ]
    norm_num
  have hcStar_mem : cStar ∈ C := ⟨0, funext fun _ ↦ by simp [cStar, dotProduct]⟩
  have hcStar_min : ∀ c ∈ C, ∑ i : Fin 2, (cStar (X i) - ta i) ^ 2 ≤
      ∑ i : Fin 2, (c (X i) - ta i) ^ 2 := by
    rintro _ ⟨w, rfl⟩
    simp only [cStar, Pi.zero_apply, Fin.sum_univ_two, hX0, hX1, hta0, hta1, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, mul_one]
    nlinarith [sq_nonneg (w 0)]
  have hcHat_notMem : cHat ∉ C' := by
    intro hmem
    have hnorm := hmem.2
    simp only [cHat, cStar, Pi.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, Δ] at hnorm
    norm_num at hnorm
  exact ⟨hClosed, hC'_ne, hcStar_mem, hcStar_min, hcHat_notMem⟩

/-- Counterexample to Proposition 4 (`4.statisticaltheory.tex:75-82`):
for `n = 2`, `m = 1`, `k = 1`, `l = 2 < m + n`, all three items equal `![1, 0]` so `X` has
rank `1 < l`. An explicit full SVD `F` has second left singular vector `(1/√2, 0, -1/√2)` in the
left nullspace, yielding paper RHS `1 ≠ 0 = empiricalMpr C' ...`. -/
theorem counterexample_prop_closed_form_MPR :
    let xR : Fin 2 → (Fin 2 → ℝ) := ![ ![1, 0], ![1, 0] ]
    let xC : Fin 1 → (Fin 2 → ℝ) := ![ ![1, 0] ]
    let R : Finset (Fin 2) := {0}
    let X : Matrix (Fin (2 + 1)) (Fin 2) ℝ := Matrix.of (concatItems xR xC)
    let C' := normalizedClass (linearClass 2) (concatItems xR xC)
      (((1 : ℝ) * 1) / (1 + 1))
    ∃ F : Matrix.FullSVD (2 + 1) 2,
      R.card = 1 ∧
      C'.Nonempty ∧
      F.IsFullSVD X ∧
      let U_l : Matrix (Fin (2 + 1)) (Fin 2) ℝ := F.U.submatrix id (Fin.castLE (by omega))
      empiricalMpr C' (fun i : ↥R ↦ xR i.1) xC ≠
        √(((1 : ℝ) * 1) / (1 + 1)) *
          √(∑ j : Fin 2, (U_lᵀ *ᵥ tildeVec (subsetIndicator R) 1 1) j ^ 2) := by
  intro xR xC R X C'
  let a3 : ℝ := (√3)⁻¹
  let a2 : ℝ := (√2)⁻¹
  let a6 : ℝ := (√6)⁻¹
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    !![a3, a2, a6;
       a3, 0, -(2 * a6);
       a3, -a2, a6]
  let s : Fin 2 → ℝ := ![√3, 0]
  let F : Matrix.FullSVD 3 2 := ⟨U, s, 1⟩
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hs3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hs6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
    have ha3 : a3 ^ 2 = 1 / 3 := by dsimp [a3]; rw [inv_pow, hs3]; norm_num
    have ha2 : a2 ^ 2 = 1 / 2 := by dsimp [a2]; rw [inv_pow, hs2]; norm_num
    have ha6 : a6 ^ 2 = 1 / 6 := by dsimp [a6]; rw [inv_pow, hs6]; norm_num
    fin_cases i <;> fin_cases j <;>
      simp [U, Fin.isValue] <;>
      ring_nf <;>
      linarith [ha3, ha2, ha6]
  have hV_orth : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    simp
  have hs_nn : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> simp [s]
  have hs_anti : Antitone s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [s]
  have hX_row : ∀ i : Fin 3, concatItems xR xC i = ![1, 0] := by
    intro i
    fin_cases i
    · exact concatItems_castAdd xR xC 0
    · exact concatItems_castAdd xR xC 1
    · exact concatItems_natAdd xR xC 0
  have hX_eval : X = F.eval := by
    ext i j
    rw [Matrix.FullSVD.eval_def, Matrix.mul_assoc, Matrix.transpose_one, Matrix.mul_one,
      Matrix.mul_apply, Fin.sum_univ_three]
    have hs3_mul : a3 * √3 = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases i <;> fin_cases j <;>
      simp [X, hX_row, F, U, s, Matrix.FullSVD.sigmaMatrix_apply, hs3_mul]
  have hC'_ne : C'.Nonempty := by
    refine ⟨fun x ↦ dotProduct ![(√6)⁻¹, 0] x, ⟨![(√6)⁻¹, 0], rfl⟩, ?_⟩
    simp [hX_row, dotProduct]
    norm_num
  have hta0 : tildeVec (subsetIndicator R) 1 1 0 = 1 := by
    rw [show (0 : Fin (2 + 1)) = Fin.castAdd 1 0 from rfl, tildeVec_castAdd,
      subsetIndicator_apply]
    simp [R]
  have hta1 : tildeVec (subsetIndicator R) 1 1 1 = 0 := by
    rw [show (1 : Fin (2 + 1)) = Fin.castAdd 1 1 from rfl, tildeVec_castAdd,
      subsetIndicator_apply]
    simp [R]
  have hta2 : tildeVec (subsetIndicator R) 1 1 2 = -1 := by
    rw [show (2 : Fin (2 + 1)) = Fin.natAdd 2 0 from rfl, tildeVec_natAdd]
    norm_num
  have hemp0 : empiricalMpr C' (fun i : ↥R ↦ xR i.1) xC = 0 := by
    have hR : R.card = 1 := Finset.card_singleton 0
    rw [empiricalMpr_eq_sup_abs_dotProduct hR]
    have hzero : ∀ c ∈ C',
        |∑ i : Fin (2 + 1), c (concatItems xR xC i) *
          tildeVec (subsetIndicator R) 1 1 i| = 0 := by
      rintro _ ⟨⟨w, rfl⟩, _⟩
      have hconst : ∀ i : Fin 3,
          dotProduct w (concatItems xR xC i) = w 0 := fun i ↦ by
        simp [hX_row, dotProduct, Fin.sum_univ_two]
      have hsum_ta : ∑ i : Fin 3, tildeVec (subsetIndicator R) 1 1 i = 0 := by
        rw [Fin.sum_univ_three, hta0, hta1, hta2]
        norm_num
      simp_rw [hconst, ← Finset.mul_sum, hsum_ta, mul_zero, abs_zero]
    have himg : (fun c ↦ |∑ i : Fin 3, c (concatItems xR xC i) *
          tildeVec (subsetIndicator R) 1 1 i|) '' C' = {0} := by
      ext y
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact Set.mem_singleton_iff.mpr (hzero c hc)
      · rintro rfl
        obtain ⟨c, hc⟩ := hC'_ne
        exact ⟨c, hc, hzero c hc⟩
    rw [himg, csSup_singleton]
  refine ⟨F, Finset.card_singleton 0, hC'_ne, ⟨hU_orth, hV_orth, hs_nn, hs_anti, hX_eval⟩, ?_⟩
  intro U_l
  have hcol0 : (U_lᵀ *ᵥ tildeVec (subsetIndicator R) 1 1) 0 = 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [U_l, F, U, hta0, hta1, hta2]
  have hcol1 : (U_lᵀ *ᵥ tildeVec (subsetIndicator R) 1 1) 1 = 2 * a2 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [U_l, F, U, hta0, hta1, hta2]
    ring
  have hnorm_sq : ∑ j : Fin 2, (U_lᵀ *ᵥ tildeVec (subsetIndicator R) 1 1) j ^ 2 = 2 := by
    rw [Fin.sum_univ_two, hcol0, hcol1]
    have ha2_sq : (2 * a2) ^ 2 = 2 := by
      dsimp [a2]
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hrhs : √(((1 : ℝ) * 1) / (1 + 1)) *
      √(∑ j : Fin 2, (U_lᵀ *ᵥ tildeVec (subsetIndicator R) 1 1) j ^ 2) = 1 := by
    rw [hnorm_sq, show ((1 : ℝ) * 1) / (1 + 1) = 2⁻¹ by norm_num,
      ← Real.sqrt_mul (by norm_num), inv_mul_cancel₀ (by norm_num), Real.sqrt_one]
  rw [hemp0, hrhs]
  norm_num

end ErrataComputation

/-! ### 3. Cutting-Plane Subgradient (Proposition 5) and RKHS Formula (Proposition 6) -/

section ErrataAlgorithmRKHS

/-- Counterexample to Proposition 5 (Appendix D,
`appendixB.tex:27-44`): for an infinite measurable `{-1, 1}`-valued threshold class `C`, `k = 2`,
`n = 3`, `m = 1`, and iterates `aStar = ![1, 0, 1]`, `a = ![1, 1, 0]` in `lpPolytope 3 2`, omitting
the `1 / k` factor gives `gPaper = sign(g(a*, c*)) * c*(xR)` violating
`G(a*) + gPaperᵀ (a - a*) ≤ G(a)` (`1 + 2 ≤ 2`) and lying outside `TauCeti.subdifferential`. -/
theorem counterexample_prop_cuttingplane :
    let xR : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]]
    let xC : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0]]
    let thresh : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ if t ≤ x 0 then 1 else -1
    let C : Set (EuclideanSpace ℝ (Fin 1) → ℝ) := Set.range thresh
    let cStar : EuclideanSpace ℝ (Fin 1) → ℝ := thresh (1 / 2)
    let aStar : Fin 3 → ℝ := ![1, 0, 1]
    let a : Fin 3 → ℝ := ![1, 1, 0]
    let gPaper : Fin 3 → ℝ :=
      fun i ↦ Real.sign (mprSignedGap 2 xR xC cStar aStar) * cStar (xR i)
    C.Infinite ∧
      (∀ c ∈ C, Measurable c) ∧
      (∀ c ∈ C, ∀ x, c x = 1 ∨ c x = -1) ∧
      aStar ∈ lpPolytope 3 2 ∧
      a ∈ lpPolytope 3 2 ∧
      cStar ∈ C ∧
      mprConstraintObj C 2 xR xC aStar = |mprSignedGap 2 xR xC cStar aStar| ∧
      ¬ (mprConstraintObj C 2 xR xC aStar + dotProduct gPaper (a - aStar) ≤
        mprConstraintObj C 2 xR xC a) ∧
      gPaper ∉ TauCeti.subdifferential
        (dotProductBilin ℝ ℝ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
        (fun x ↦ (mprConstraintObj C 2 xR xC x : EReal)) aStar := by
  intro xR xC thresh C cStar aStar a gPaper
  have hC_inf : C.Infinite := by
    refine Set.infinite_range_of_injective fun t₁ t₂ h ↦ ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hev := congrFun h (WithLp.toLp 2 ![t₁])
      dsimp only [thresh] at hev
      change (if t₁ ≤ t₁ then (1 : ℝ) else -1) = (if t₂ ≤ t₁ then 1 else -1) at hev
      simp [hlt.not_ge] at hev
      norm_num at hev
    · have hev := congrFun h (WithLp.toLp 2 ![t₂])
      dsimp only [thresh] at hev
      change (if t₁ ≤ t₂ then (1 : ℝ) else -1) = (if t₂ ≤ t₂ then 1 else -1) at hev
      simp [hlt.not_ge] at hev
      norm_num at hev
  have hC_meas : ∀ c ∈ C, Measurable c := by
    rintro _ ⟨t, rfl⟩
    exact Measurable.ite (measurableSet_le measurable_const
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable)
      measurable_const measurable_const
  have hC_bin : ∀ c ∈ C, ∀ x, c x = 1 ∨ c x = -1 := by
    rintro _ ⟨t, rfl⟩ x
    dsimp [thresh]
    split_ifs <;> simp
  have haStar_poly : aStar ∈ lpPolytope 3 2 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [aStar], ?_⟩
    simp [Fin.sum_univ_three, aStar]
    norm_num
  have ha_poly : a ∈ lpPolytope 3 2 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [a], ?_⟩
    simp [Fin.sum_univ_three, a]
    norm_num
  have hgap_aStar_le : ∀ c ∈ C, |mprSignedGap 2 xR xC c aStar| ≤ 1 := by
    rintro _ ⟨t, rfl⟩
    rw [mprSignedGap_def, Fin.sum_univ_three]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Nat.cast_ofNat, Nat.cast_one, div_one, aStar, xR, xC, thresh]
    by_cases ht0 : t ≤ 0
    · have ht1 : t ≤ 1 := by linarith
      simp [ht0, ht1]
      norm_num
    · by_cases ht1 : t ≤ 1
      · simp [ht0, ht1]
      · simp [ht0, ht1]
        norm_num
  have hcStar_gap : mprSignedGap 2 xR xC cStar aStar = 1 := by
    rw [mprSignedGap_def, Fin.sum_univ_three]
    simp [aStar, xR, xC, cStar, thresh]
    norm_num
  have hGaStar : mprConstraintObj C 2 xR xC aStar = 1 := by
    rw [mprConstraintObj_def]
    refine le_antisymm (csSup_le ⟨_, ⟨cStar, ⟨1 / 2, rfl⟩, rfl⟩⟩ fun _ ⟨c, hc, h⟩ ↦
      h ▸ hgap_aStar_le c hc) ?_
    have hge : |mprSignedGap 2 xR xC cStar aStar| ≤
        sSup ((fun c ↦ |mprSignedGap 2 xR xC c aStar|) '' C) :=
      le_csSup ⟨1, fun _ ⟨c, hc, h⟩ ↦ h ▸ hgap_aStar_le c hc⟩ ⟨cStar, ⟨1 / 2, rfl⟩, rfl⟩
    simpa [hcStar_gap] using hge
  have hgap_a_le : ∀ c ∈ C, |mprSignedGap 2 xR xC c a| ≤ 2 := by
    rintro _ ⟨t, rfl⟩
    rw [mprSignedGap_def, Fin.sum_univ_three]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Nat.cast_ofNat, Nat.cast_one, div_one, a, xR, xC, thresh]
    by_cases ht0 : t ≤ 0
    · have ht1 : t ≤ 1 := by linarith
      simp [ht0, ht1]
      norm_num
    · by_cases ht1 : t ≤ 1
      · simp [ht0, ht1]
        norm_num
      · simp [ht0, ht1]
        norm_num
  have hcStar_gap_a : mprSignedGap 2 xR xC cStar a = 2 := by
    rw [mprSignedGap_def, Fin.sum_univ_three]
    simp [a, xR, xC, cStar, thresh]
    norm_num
  have hGa : mprConstraintObj C 2 xR xC a = 2 := by
    rw [mprConstraintObj_def]
    refine le_antisymm (csSup_le ⟨_, ⟨cStar, ⟨1 / 2, rfl⟩, rfl⟩⟩ fun _ ⟨c, hc, h⟩ ↦
      h ▸ hgap_a_le c hc) ?_
    have hge : |mprSignedGap 2 xR xC cStar a| ≤
        sSup ((fun c ↦ |mprSignedGap 2 xR xC c a|) '' C) :=
      le_csSup ⟨2, fun _ ⟨c, hc, h⟩ ↦ h ▸ hgap_a_le c hc⟩ ⟨cStar, ⟨1 / 2, rfl⟩, rfl⟩
    rw [hcStar_gap_a] at hge
    simpa using hge
  have hsign : Real.sign (mprSignedGap 2 xR xC cStar aStar) = 1 := by
    rw [hcStar_gap, Real.sign_of_pos zero_lt_one]
  have hviol : ¬ (mprConstraintObj C 2 xR xC aStar + dotProduct gPaper (a - aStar) ≤
      mprConstraintObj C 2 xR xC a) := by
    rw [hGaStar, hGa]
    simp only [gPaper, hsign, one_mul, dotProduct, Pi.sub_apply, Fin.sum_univ_three,
      cStar, thresh, xR, a, aStar]
    norm_num
  refine ⟨hC_inf, hC_meas, hC_bin, haStar_poly, ha_poly, ⟨1 / 2, rfl⟩,
    by rw [hGaStar, hcStar_gap, abs_one], hviol, ?_⟩
  intro hmem
  have hineq := (TauCeti.mem_subdifferential_coe_iff
    (dotProductBilin ℝ ℝ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (mprConstraintObj C 2 xR xC)).mp hmem a
  have hcomm : (dotProductBilin ℝ ℝ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
      (a - aStar) gPaper = dotProduct gPaper (a - aStar) := by
    simp [dotProductBilin_apply_apply, dotProduct_comm]
  rw [hcomm] at hineq
  exact hviol hineq

private lemma linearKernel_posSemidef :
    Matrix.PosSemidef (fun u v : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, v⟫_ℝ) := by
  refine ⟨?_, ?_⟩
  · ext u v
    change star ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ
    simp only [star_trivial]
    exact real_inner_comm u v
  · intro x
    let vSum : EuclideanSpace ℝ (Fin 2) := x.sum fun u xu ↦ xu • u
    have hsq : 0 ≤ ⟪vSum, vSum⟫_ℝ := real_inner_self_nonneg
    have hexp : ⟪vSum, vSum⟫_ℝ =
        x.sum fun u xu ↦ x.sum fun v xv ↦ star xu * ⟪u, v⟫_ℝ * xv := by
      simp only [vSum, Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [star_trivial]
      rw [real_inner_comm u v]
      ring
    exact hexp ▸ hsq

/-- Counterexample (a) to Appendix D.2 (Proposition 6,
`appendixB.tex:166-171`): omitting the unit-ball constraint `‖c‖_H ≤ 1` makes the discrepancy
over the full RKHS `Set.range (DFunLike.coe : H → Ω → ℝ)` unbounded above (and distinct from the
claimed finite kernel expression). -/
theorem counterexample_app_MPR_RKHS_unrestricted :
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u v ↦ ⟪u, v⟫_ℝ
    ∃ (hk : Matrix.PosSemidef K),
      let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hk.rkhs
      let xR : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0]]
      let xC : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0]]
      let Cfull : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
        Set.range (fun f : hk.KolmogorovSpace ↦ (⇑f : EuclideanSpace ℝ (Fin 2) → ℝ))
      (∀ B : ℝ, ∃ c ∈ Cfull, B < |empiricalExpectation xR c - empiricalExpectation xC c|) ∧
        ¬ BddAbove
          ((fun c ↦ |empiricalExpectation xR c - empiricalExpectation xC c|) '' Cfull) ∧
        empiricalMpr Cfull xR xC ≠
          √((1 / (1 : ℝ) ^ 2) * ∑ i : Fin 1, ∑ j : Fin 1, K (xR i) (xR j) -
              (2 / ((1 : ℝ) * 1)) * ∑ i : Fin 1, ∑ j : Fin 1, K (xR i) (xC j) +
              (1 / (1 : ℝ) ^ 2) * ∑ i : Fin 1, ∑ j : Fin 1, K (xC i) (xC j)) := by
  intro K
  refine ⟨linearKernel_posSemidef, ?_⟩
  intro _ xR xC Cfull
  let h0 : linearKernel_posSemidef.KolmogorovSpace :=
    RKHS.kerFun linearKernel_posSemidef.KolmogorovSpace (xR 0) (1 : ℝ)
  have hval : empiricalExpectation xR (⇑h0) - empiricalExpectation xC (⇑h0) = 1 := by
    rw [empiricalExpectation_def, empiricalExpectation_def]
    simp only [Fintype.card_fin, Nat.cast_one, inv_one, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, one_mul, h0, RKHS.kerFun_apply,
      linearKernel_posSemidef.rkhs_kernel_one]
    have hdot : ∀ u v : EuclideanSpace ℝ (Fin 2),
        ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [mul_comm]
    simp_rw [hdot]
    simp [xR, xC]
  have hunb :
      ∀ B : ℝ, ∃ c ∈ Cfull, B < |empiricalExpectation xR c - empiricalExpectation xC c| := by
    intro B
    let t : ℝ := max 0 B + 1
    refine ⟨⇑(t • h0), ⟨t • h0, rfl⟩, ?_⟩
    have ht : empiricalExpectation xR (⇑(t • h0)) - empiricalExpectation xC (⇑(t • h0)) = t := by
      rw [RKHS.coe_smul]
      change empiricalExpectation xR (fun a ↦ t * (⇑h0) a) -
          empiricalExpectation xC (fun a ↦ t * (⇑h0) a) = t
      rw [empiricalExpectation_const_mul, empiricalExpectation_const_mul, ← mul_sub, hval, mul_one]
    rw [ht, abs_of_pos (by positivity)]
    linarith [le_max_right (0 : ℝ) B]
  have hnot_bdd : ¬ BddAbove
      ((fun c ↦ |empiricalExpectation xR c - empiricalExpectation xC c|) '' Cfull) := by
    rintro ⟨B, hB⟩
    obtain ⟨c, hc, hlt⟩ := hunb B
    exact hlt.not_ge (hB ⟨c, hc, rfl⟩)
  have heq0 : empiricalMpr Cfull xR xC = 0 := Real.sSup_of_not_bddAbove hnot_bdd
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hrhs : √((1 / (1 : ℝ) ^ 2) * ∑ i : Fin 1, ∑ j : Fin 1, K (xR i) (xR j) -
      (2 / ((1 : ℝ) * 1)) * ∑ i : Fin 1, ∑ j : Fin 1, K (xR i) (xC j) +
      (1 / (1 : ℝ) ^ 2) * ∑ i : Fin 1, ∑ j : Fin 1, K (xC i) (xC j)) = 1 := by
    dsimp only [K]
    simp_rw [hdot]
    simp [xR, xC]
  refine ⟨hunb, hnot_bdd, ?_⟩
  rw [heq0, hrhs]
  norm_num

/-- Counterexample (b) to Appendix D.2 (Proposition 6,
`appendixB.tex:166-171`): even when normalized to `rkhsUnitBall`, the paper's `1 / n^2` factor
on the curated-sample double sum (`n = 1` retrieved database size, `k = 1`, `m = 2` curated
items) gives `2` instead of `empiricalMpr = 1`. -/
theorem counterexample_app_MPR_RKHS_denom :
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u v ↦ ⟪u, v⟫_ℝ
    ∃ (hk : Matrix.PosSemidef K),
      let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hk.rkhs
      let n : ℕ := 1
      let xR : Fin n → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0]]
      let xC : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
        ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0]]
      empiricalMpr (rkhsUnitBall hk.KolmogorovSpace) xR xC ≠
        √((1 / (1 : ℝ) ^ 2) * ∑ i : Fin 1, ∑ j : Fin 1, K (xR i) (xR j) -
            (2 / ((2 : ℝ) * 1)) * ∑ i : Fin 1, ∑ j : Fin 2, K (xR i) (xC j) +
            (1 / (n : ℝ) ^ 2) * ∑ i : Fin 2, ∑ j : Fin 2, K (xC i) (xC j)) := by
  intro K
  refine ⟨linearKernel_posSemidef, ?_⟩
  intro _ n xR xC
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [empiricalMpr_rkhsUnitBall_eq_kernel
    (H := linearKernel_posSemidef.KolmogorovSpace) xR xC]
  dsimp only [K]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, linearKernel_posSemidef.rkhs_kernel_one,
    hdot, xR, xC]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end ErrataAlgorithmRKHS

end Papers.arxiv_2407_08571
