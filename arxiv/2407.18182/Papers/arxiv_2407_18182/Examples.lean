module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18182.ConvergenceRates
public import Papers.arxiv_2407_18182.Examples.HarmonicOscillator
public import Papers.arxiv_2407_18182.Examples.Models
public import Papers.arxiv_2407_18182.Examples.VaccinationCutoff

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Section 8 End-to-End Instantiations: Harmonic Oscillator and SEIR Vaccination Scheduling

Umbrella synthesis for Section 8 of Melnikov and Milz
(`arXiv:2407.18182v2`), publicly re-exporting `Examples.Models`,
`Examples.HarmonicOscillator`, and `Examples.VaccinationCutoff` together with `ConvergenceRates`,
and proving end-to-end instantiations of nominal-expectation equivalence, Birge `VSS`
nonnegativity, Theorem 5.1 (`ControlRegularity`), Theorem 6.1 (`convergence_optimal_values`),
Theorem 7.1 (`convergence_criticality`), and the uniform $\alpha$-explicit Section 1.1 rate
bounds (`rateConvergenceConst`) for both numerical illustrations under standard Lean axioms.

## Main declarations

- Section 8.1 (Harmonic oscillator): `harmonicNominalReducedCost_eq_bochner`,
  `harmonic_valueStochasticSol_nonneg`, `harmonic_isCriticalPoint_trueMinimizer`,
  `harmonic_isSAACriticalPoint_minimizer`, `harmonic_controlRegularity`,
  `harmonic_convergence_optimal_values`, `harmonic_convergence_criticality`,
  `harmonic_convergence_optimal_values_alpha_rate`, `harmonic_convergence_criticality_alpha_rate`,
  `harmonic_exists_uniform_convergence_rates_alpha_indep`, `harmonicSampleMeasure`,
  `harmonic_productSample_joint_rates`.
- Section 8.2 (SEIR vaccination scheduling): `vaccinationEquiv`, `vaccinationMeasure`,
  `isProbabilityMeasure_vaccinationMeasure`, `polishSpace_vaccinationXi`,
  `compactSpace_vaccinationXi`, `map_coord_vaccinationMeasure`, `iIndepFun_vaccinationMeasure`,
  `integral_val_vaccinationMeasure`, `effectiveDomain_vaccinationPsi`,
  `memLp_reducedCost_vaccinationCutoff`, `vaccinationCutoff_valueStochasticSol_nonneg`,
  `vaccinationCutoff_controlRegularity`,
  `vaccinationCutoff_exists_uniform_convergence_rates_alpha_indep`, `vaccinationSampleMeasure`,
  `vaccinationCutoff_productSample_rates`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Section 8 (`\label{sec:numericalillustrations}`, lines 1222–1520).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. Section 8.1 Harmonic Oscillator: Nominal Bridge, VSS, and Rate Instantiations -/

section HarmonicEndToEnd

private noncomputable def harmonicParamF0 (x : StateSpace 2) (p : HarmonicParam) :
    StateSpace 2 :=
  WithLp.toLp 2 ![-(p 0) * x 1 + p 1, p 0 * x 0 + p 2]

private noncomputable def harmonicParamF1 (_ : StateSpace 2) (_ : HarmonicParam) :
    ControlMatrix 2 2 :=
  ContinuousLinearMap.id ℝ (StateSpace 2)

private noncomputable def harmonicParamCost (x : StateSpace 2) (_ : HarmonicParam) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

private noncomputable def harmonicParamX0 (p : HarmonicParam) : StateSpace 2 :=
  WithLp.toLp 2 ![1 + p 3, p 4]

private lemma norm_harmonicParamF0_sub_le (x y : StateSpace 2) (p : HarmonicParam) :
    ‖harmonicParamF0 x p - harmonicParamF0 y p‖ ≤ |p 0| * ‖x - y‖ := by
  have hsq : ‖harmonicParamF0 x p - harmonicParamF0 y p‖ ^ 2 = (|p 0| * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, harmonicParamF0, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _))]

private lemma caratheodory_harmonicParam (u : ControlSpace 2) (p : HarmonicParam) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ affineControlRHS harmonicParamF0 harmonicParamF1 x (u t) p) 0 1
      (fun _ ↦ |p 0|) := by
  have hu_asm : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact Lp.aestronglyMeasurable u
  refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ abs_nonneg _, fun x ↦
      aestronglyMeasurable_const.add
        ((harmonicParamF1 x p).continuous.comp_aestronglyMeasurable hu_asm),
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((harmonicParamF1 0 p).integrable_comp (integrableOn_Icc_of_control u).1),
    Eventually.of_forall fun t x y ↦ ?_⟩
  have hsub : affineControlRHS harmonicParamF0 harmonicParamF1 x (u t) p -
      affineControlRHS harmonicParamF0 harmonicParamF1 y (u t) p =
      harmonicParamF0 x p - harmonicParamF0 y p := by
    simp only [affineControlRHS_apply, harmonicParamF1, ContinuousLinearMap.id_apply]
    abel
  rw [hsub]
  exact norm_harmonicParamF0_sub_le x y p

/-- Exact agreement between `bochnerNominalReducedCost` (evaluating the harmonic oscillator
dynamics at the Bochner expectation $\mathbb{E}[\xi] \in \mathbb{R}^5$ under `harmonicMeasure`)
and `nominalReducedCost` at `harmonicNominalXi` for every `u ∈ lInftyOpenBall 2 (2 * 3√2)`. -/
theorem harmonicNominalReducedCost_eq_bochner {u : ControlSpace 2}
    (hu : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius)) :
    bochnerNominalReducedCost
      (fun x (p : HarmonicParam) ↦ WithLp.toLp 2 ![-(p 0) * x 1 + p 1, p 0 * x 0 + p 2])
      (fun _ (_ : HarmonicParam) ↦ ContinuousLinearMap.id ℝ (StateSpace 2))
      (fun x (_ : HarmonicParam) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun p : HarmonicParam ↦ WithLp.toLp 2 ![1 + p 3, p 4])
      harmonicMeasure Subtype.val u =
      nominalReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicNominalXi u := by
  rw [bochnerNominalReducedCost_apply, nominalReducedCost_apply, integral_val_harmonicMeasure]
  change reducedCost harmonicParamF0 harmonicParamF1 harmonicParamCost harmonicParamX0 u
      harmonicNominalVec =
    reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u harmonicNominalXi
  let x := stateTraj harmonicF0 harmonicF1 harmonicX0 u harmonicNominalXi
  have hx_sol := isStateSolution_stateTraj hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu harmonicNominalXi
  have hvec_eq : harmonicNominalVec = (harmonicNominalXi : HarmonicParam) :=
    harmonicNominalXi_coe.symm
  have hx_param_sol : IsStateSolution harmonicParamF0 harmonicParamF1 harmonicParamX0 u
      harmonicNominalVec x := by
    refine ⟨hx_sol.continuousOn, fun t ht ↦ ?_⟩
    have hx_t := hx_sol.2 t ht
    have hrhs_eq : ∀ s,
        affineControlRHS harmonicParamF0 harmonicParamF1 (x s) (u s) harmonicNominalVec =
          affineControlRHS harmonicF0 harmonicF1 (x s) (u s) harmonicNominalXi := fun s ↦ by
      simp only [affineControlRHS_apply, harmonicParamF0, harmonicParamF1, harmonicF0_apply,
        harmonicF1_apply, hvec_eq]
    have hx0_eq : harmonicParamX0 harmonicNominalVec = harmonicX0 harmonicNominalXi := by
      simp only [harmonicParamX0, harmonicX0_apply, hvec_eq]
    simpa only [hx0_eq, hrhs_eq] using hx_t
  have hex : ∃ z, IsStateSolution harmonicParamF0 harmonicParamF1 harmonicParamX0 u
      harmonicNominalVec z := ⟨x, hx_param_sol⟩
  have hdef := stateTraj_def harmonicParamF0 harmonicParamF1 harmonicParamX0 u harmonicNominalVec
  rw [dite_eq_left hex] at hdef
  let y := hex.choose
  have hy_sol : IsStateSolution harmonicParamF0 harmonicParamF1 harmonicParamX0 u
      harmonicNominalVec y := hex.choose_spec
  have hcar := caratheodory_harmonicParam u harmonicNominalVec
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun t z ↦ affineControlRHS harmonicParamF0 harmonicParamF1 z (u t) harmonicNominalVec)
    hcar hy_sol.continuousOn hx_param_sol.continuousOn
    (hcar.integrableOn_comp hx_param_sol.continuousOn)
    (fun r hr ↦ by rw [hy_sol.initial]; exact hy_sol.2 r hr)
    (fun r hr ↦ by rw [hx_param_sol.initial]; exact hx_param_sol.2 r hr)
    1 (right_mem_Icc.mpr zero_le_one)
  simp only [hy_sol.initial, hx_param_sol.initial, sub_self, norm_zero, zero_add,
    intervalIntegral.integral_const, smul_eq_mul, mul_zero, zero_mul, norm_le_zero_iff] at hbnd
  have hy1 : stateTraj harmonicParamF0 harmonicParamF1 harmonicParamX0 u harmonicNominalVec 1 =
      x 1 := by
    rw [congrFun hdef 1, Set.projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)]
    exact sub_eq_zero.mp hbnd
  rw [reducedCost_apply, reducedCost_apply, hy1]
  simp only [harmonicParamCost, harmonicCost_apply]
  dsimp only [x]

/-- **Nonnegativity of Birge's Value of the Stochastic Solution (`0 ≤ VSS`)** for the uncertain
harmonic oscillator for any reference sample size `Nref`, sample vector `ζ`, and admissible
nominal policy `uNom ∈ harmonicBoxSet`. -/
theorem harmonic_valueStochasticSol_nonneg (Nref : ℕ) (ζ : Fin Nref → HarmonicXi)
    {uNom : ControlSpace 2} (huNom : uNom ∈ harmonicBoxSet) :
    0 ≤ valueStochasticSol harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi ζ uNom :=
  valueStochasticSol_nonneg_of_isMinOn
    (isProperPotential_harmonicPsi.ne_bot _) (isMinOn_harmonicSAAMinimizer Nref ζ)
    (effectiveDomain_harmonicPsi ▸ huNom)

/-- First-order criticality of the unique global minimizer `harmonicTrueMinimizer`. -/
theorem harmonic_isCriticalPoint_trueMinimizer :
    IsCriticalPoint harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
      harmonicAlpha harmonicBoxRadius harmonicMeasure id harmonicTrueMinimizer := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  exact isCriticalPoint_of_isMinOn isBoundedControlRegularizer_harmonicPsi
    isProperPotential_harmonicPsi lowerSemicontinuous_harmonicPsi
    isStronglyConvexPotential_harmonicPsi hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 aemeasurable_id
    (integrable_reducedCost_harmonic
      (zero_mem_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])))
    isMinOn_harmonicTrueMinimizer

/-- First-order SAA criticality of `harmonicSAAMinimizer N (fun i ↦ ξ i ω)` for any sample map
`ξ : Fin N → Ω → HarmonicXi` and realization `ω`. -/
theorem harmonic_isSAACriticalPoint_minimizer {N : ℕ} {Ω : Type*} (ξ : Fin N → Ω → HarmonicXi)
    (ω : Ω) :
    IsSAACriticalPoint harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
      harmonicAlpha harmonicBoxRadius ξ ω (harmonicSAAMinimizer N (fun i ↦ ξ i ω)) := by
  have heq : saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω =
      refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 (fun i ↦ ξ i ω) := by
    ext u; simp [saaReducedCost_apply, refReducedCost_apply]
  have hmin : IsMinOn
      (VariationalAnalysis.compositeObj (saaReducedCost harmonicF0 harmonicF1 harmonicCost
        harmonicX0 ξ ω) harmonicPsi)
      (VariationalAnalysis.effectiveDomain harmonicPsi)
      (harmonicSAAMinimizer N (fun i ↦ ξ i ω)) := by
    rw [heq, ← refCompositeObj_def]
    exact isMinOn_harmonicSAAMinimizer N (fun i ↦ ξ i ω)
  exact isSAACriticalPoint_of_isMinOn isBoundedControlRegularizer_harmonicPsi
    isProperPotential_harmonicPsi lowerSemicontinuous_harmonicPsi
    isStronglyConvexPotential_harmonicPsi hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic ξ ω hmin

/-- **Theorem 5.1 (Control Regularity)** instantiated for the uncertain harmonic oscillator under
`harmonicMeasure`. -/
theorem harmonic_controlRegularity :
    let R := gradSobolevRadius harmonicLf harmonicLF' harmonicBoxRadius harmonicV0
    let C := criticalControlSet 2 harmonicPsi harmonicAlpha R
    Metric.diam C ≤ 2 * harmonicBoxRadius ∧
      (∀ ν : ℝ, 0 < ν →
        Real.logb 2 ((Metric.coveringNumber (Real.toNNReal ν) C).toNat : ℝ) ≤
          MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt 2 *
            (R * 2 / (harmonicAlpha * ν))) ∧
      (∫ ε in (0 : ℝ)..harmonicBoxRadius, ProbabilityTheory.coveringEntropyIntegrand C ε ≤
        2 * Real.sqrt (harmonicBoxRadius * MeasureTheory.sobolevIntervalCoveringConst *
          (R * ((2 : ℝ) ^ ((3 : ℝ) / 2) / harmonicAlpha))) + harmonicBoxRadius) ∧
      (∀ u, IsCriticalPoint harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        harmonicAlpha harmonicBoxRadius harmonicMeasure id u → u ∈ C) ∧
      (∀ (N' : ℕ) (ξ : Fin N' → HarmonicXi → HarmonicXi) (ω : HarmonicXi)
        (u : ControlSpace 2),
        IsSAACriticalPoint harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
          harmonicAlpha harmonicBoxRadius ξ ω u → u ∈ C) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have hV₀_nn : 0 ≤ harmonicV0 := by rw [harmonicV0_def]; exact Real.sqrt_nonneg _
  exact controlRegularity_theorem isBoundedControlRegularizer_harmonicPsi
    isProperPotential_harmonicPsi lowerSemicontinuous_harmonicPsi
    isStronglyConvexPotential_harmonicPsi hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 hV₀_nn norm_harmonicX0_le
    aemeasurable_id
    (integrable_reducedCost_harmonic
      (zero_mem_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])))

private lemma expectedReducedCost_harmonic_eq_of_measurePreserving {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ_base : Ω → HarmonicXi}
    (hmp : MeasurePreserving ξ_base P harmonicMeasure) {u : ControlSpace 2}
    (hu : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius)) :
    expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base u =
      expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id u := by
  have hm := measurable_reducedCost hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 hu
  rw [expectedReducedCost_apply, expectedReducedCost_apply]
  calc ∫ ω, reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ξ_base ω) ∂P
    _ = ∫ z, reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u z
          ∂(Measure.map ξ_base P) :=
        (integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ z, reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (id z)
          ∂harmonicMeasure := by rw [hmp.map_eq]; rfl

private lemma harmonicTrueMinimizer_mem_openBall :
    harmonicTrueMinimizer ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
  lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
    (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
      (by
        rw [← VariationalAnalysis.mem_effectiveDomain_iff_ne_top, effectiveDomain_harmonicPsi]
        exact harmonicTrueMinimizer_mem_boxSet))

private lemma isMinOn_harmonicTrueMinimizer_of_measurePreserving {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ_base : Ω → HarmonicXi}
    (hmp : MeasurePreserving ξ_base P harmonicMeasure) :
    IsMinOn
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base) harmonicPsi)
      (VariationalAnalysis.effectiveDomain harmonicPsi) harmonicTrueMinimizer := by
  rw [isMinOn_iff]
  intro u hu
  have hu_op : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
      (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu))
  simp only [VariationalAnalysis.compositeObj_apply]
  rw [expectedReducedCost_harmonic_eq_of_measurePreserving hmp
      harmonicTrueMinimizer_mem_openBall,
    expectedReducedCost_harmonic_eq_of_measurePreserving hmp hu_op]
  exact isMinOn_harmonicTrueMinimizer hu

private lemma integrable_reducedCost_harmonic_zero_of_measurePreserving {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ_base : Ω → HarmonicXi}
    (hmp : MeasurePreserving ξ_base P harmonicMeasure) :
    Integrable (fun ω ↦ reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0
      (ξ_base ω)) P :=
  ((memLp_reducedCost_harmonic
    (zero_mem_lInftyOpenBall (by linarith [harmonicBoxRadius_pos]))).comp_measurePreserving
    hmp).integrable one_le_two

private lemma trueCriticality_harmonic_eq_of_measurePreserving {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ_base : Ω → HarmonicXi}
    (hmp : MeasurePreserving ξ_base P harmonicMeasure) {u : ControlSpace 2}
    (hu : u ∈ VariationalAnalysis.effectiveDomain harmonicPsi) :
    trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        harmonicAlpha harmonicBoxRadius P ξ_base u =
      trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        harmonicAlpha harmonicBoxRadius harmonicMeasure id u := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have hint₀ := integrable_reducedCost_harmonic_zero_of_measurePreserving hmp
  have hint₀_base : Integrable (fun z : HarmonicXi ↦
      reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z) harmonicMeasure :=
    integrable_reducedCost_harmonic
      (zero_mem_lInftyOpenBall (by linarith [harmonicBoxRadius_pos]))
  have hu_op : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
      (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu))
  have hm_grad := stronglyMeasurable_reducedGradL2 hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 hu_op
  rw [trueCriticality_apply, trueCriticality_apply,
    relGateauxGrad_expectedReducedCost_eq isBoundedControlRegularizer_harmonicPsi
      hasInvariantCompactTube_harmonic hasDynamicalCostRegularity_harmonic measurable_harmonicX0
      hmp.measurable.aemeasurable hint₀ hu,
    relGateauxGrad_expectedReducedCost_eq isBoundedControlRegularizer_harmonicPsi
      hasInvariantCompactTube_harmonic hasDynamicalCostRegularity_harmonic measurable_harmonicX0
      aemeasurable_id hint₀_base hu]
  congr 1
  calc ∫ ω, reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ξ_base ω) ∂P
    _ = ∫ z, reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u z
          ∂(Measure.map ξ_base P) :=
        (integral_map hmp.measurable.aemeasurable hm_grad.aestronglyMeasurable).symm
    _ = ∫ z, reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u (id z)
          ∂harmonicMeasure := by rw [hmp.map_eq]; rfl

/-- **Theorem 6.1 (Mean convergence rate for SAA optimal values)** instantiated on the uncertain
harmonic oscillator for `harmonicTrueMinimizer` and `harmonicSAAMinimizer`. -/
theorem harmonic_convergence_optimal_values {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    {ξ : Fin N → Ω → HarmonicXi} {ξ_base : Ω → HarmonicXi}
    (hξ : ∀ i, Measurable (ξ i))
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (hmp : MeasurePreserving ξ_base P harmonicMeasure)
    {u₀ : ControlSpace 2}
    (hu₀ : u₀ ∈ criticalControlSet 2 harmonicPsi harmonicAlpha
      (gradSobolevRadius harmonicLf harmonicLF' harmonicBoxRadius harmonicV0)) :
    let vStar : ℝ :=
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
        harmonicPsi harmonicTrueMinimizer).toReal
    let vHatNStar : Ω → ℝ := fun ω ↦
      (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        (fun i ↦ ξ i ω) (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal
    let R := gradSobolevRadius harmonicLf harmonicLF' harmonicBoxRadius harmonicV0
    ∫ ω, |vHatNStar ω - vStar| ∂P ≤
      Real.sqrt (∫ z : HarmonicXi,
          (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z -
            expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
              harmonicMeasure id u₀) ^ 2 ∂harmonicMeasure) / Real.sqrt N +
        (16 * Real.sqrt 3 * reducedCostLipschitzConst harmonicLf harmonicLF' harmonicBoxRadius /
          Real.sqrt N) *
          (Real.sqrt (harmonicBoxRadius * MeasureTheory.sobolevIntervalCoveringConst *
            (R * ((2 : ℝ) ^ ((3 : ℝ) / 2) / harmonicAlpha))) + harmonicBoxRadius) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have hu₀_dom : u₀ ∈ VariationalAnalysis.effectiveDomain harmonicPsi :=
    criticalControlSet_subset_effectiveDomain isProperPotential_harmonicPsi
      lowerSemicontinuous_harmonicPsi isStronglyConvexPotential_harmonicPsi hu₀
  have hu₀_op : u₀ ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
      (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu₀_dom))
  have hlp₀ : MemLp (fun ω ↦ reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀
      (ξ_base ω)) 2 P :=
    (memLp_reducedCost_harmonic hu₀_op).comp_measurePreserving hmp
  have hmin_star := isMinOn_harmonicTrueMinimizer_of_measurePreserving hmp
  have hmin_N : ∀ ω, IsMinOn
      (VariationalAnalysis.compositeObj
        (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω) harmonicPsi)
      (VariationalAnalysis.effectiveDomain harmonicPsi)
      (harmonicSAAMinimizer N (fun i ↦ ξ i ω)) := fun ω ↦ by
    have heq : saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω =
        refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 (fun i ↦ ξ i ω) := by
      ext u; simp [saaReducedCost_apply, refReducedCost_apply]
    rw [heq, ← refCompositeObj_def]
    exact isMinOn_harmonicSAAMinimizer N (fun i ↦ ξ i ω)
  have hv_eq : ∀ ω,
      (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        (fun i ↦ ξ i ω) (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal =
      (VariationalAnalysis.compositeObj
        (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω)
        harmonicPsi (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal := fun ω ↦ by
    simp only [VariationalAnalysis.compositeObj_apply, refCompositeObj_apply,
      saaReducedCost_apply, refReducedCost_apply]
  have hconv := convergence_optimal_values isBoundedControlRegularizer_harmonicPsi
    isProperPotential_harmonicPsi lowerSemicontinuous_harmonicPsi
    isStronglyConvexPotential_harmonicPsi hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 norm_harmonicX0_le hN
    h_indep h_ident hmin_star hmin_N (measurable_harmonicSAAMinimizer_val_comp hξ)
    (fun _ ↦ rfl) hu₀ hlp₀
  have hvStar_eq :
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base)
        harmonicPsi harmonicTrueMinimizer).toReal =
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
        harmonicPsi harmonicTrueMinimizer).toReal := by
    simp only [VariationalAnalysis.compositeObj_apply,
      expectedReducedCost_harmonic_eq_of_measurePreserving hmp
        harmonicTrueMinimizer_mem_openBall]
  have hdev_eq :
      ∫ ω, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ (ξ_base ω) -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base u₀) ^ 2 ∂P =
      ∫ z : HarmonicXi, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
            harmonicMeasure id u₀) ^ 2 ∂harmonicMeasure := by
    rw [expectedReducedCost_harmonic_eq_of_measurePreserving hmp hu₀_op]
    have hm_sub : Measurable (fun z : HarmonicXi ↦
        (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
            harmonicMeasure id u₀) ^ 2) :=
      ((measurable_reducedCost hasInvariantCompactTube_harmonic
        hasDynamicalCostRegularity_harmonic measurable_harmonicX0 hu₀_op).sub
        measurable_const).pow_const 2
    calc ∫ ω, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ (ξ_base ω) -
            expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
              harmonicMeasure id u₀) ^ 2 ∂P
      _ = ∫ z, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z -
            expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
              harmonicMeasure id u₀) ^ 2 ∂(Measure.map ξ_base P) :=
          (integral_map hmp.measurable.aemeasurable hm_sub.aestronglyMeasurable).symm
      _ = _ := by rw [hmp.map_eq]
  have hint_eq :
      ∫ ω, |(refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
          (fun i ↦ ξ i ω) (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal -
        (VariationalAnalysis.compositeObj
          (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
          harmonicPsi harmonicTrueMinimizer).toReal| ∂P =
      ∫ ω, |(VariationalAnalysis.compositeObj
          (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω)
          harmonicPsi (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal -
        (VariationalAnalysis.compositeObj
          (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
          harmonicPsi harmonicTrueMinimizer).toReal| ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hv_eq ω])
  dsimp only
  dsimp only at hconv
  rw [hvStar_eq, hdev_eq, show ((2 : ℕ) : ℝ) = 2 by norm_num] at hconv
  exact hint_eq.trans_le hconv

/-- **Theorem 7.1 (Mean convergence rate for SAA critical points)** instantiated on the uncertain
harmonic oscillator for `harmonicSAAMinimizer`. -/
theorem harmonic_convergence_criticality {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    {ξ : Fin N → Ω → HarmonicXi} {ξ_base : Ω → HarmonicXi}
    (hξ : ∀ i, Measurable (ξ i))
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (hmp : MeasurePreserving ξ_base P harmonicMeasure)
    {u₀ : ControlSpace 2}
    (hu₀ : u₀ ∈ criticalControlSet 2 harmonicPsi harmonicAlpha
      (gradSobolevRadius harmonicLf harmonicLF' harmonicBoxRadius harmonicV0)) :
    let uNStar : Ω → ControlSpace 2 := fun ω ↦ harmonicSAAMinimizer N (fun i ↦ ξ i ω)
    let R := gradSobolevRadius harmonicLf harmonicLF' harmonicBoxRadius harmonicV0
    ∫ ω, trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        harmonicAlpha harmonicBoxRadius harmonicMeasure id (uNStar ω) ∂P ≤
      Real.sqrt (∫ z : HarmonicXi,
          ‖reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z -
            ∫ z', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z'
              ∂harmonicMeasure‖ ^ 2 ∂harmonicMeasure) / Real.sqrt N +
        (16 * Real.sqrt 3 * reducedGradLipschitzConst harmonicLf harmonicLF' harmonicBoxRadius /
          Real.sqrt N) *
          (Real.sqrt (harmonicBoxRadius * MeasureTheory.sobolevIntervalCoveringConst *
            (R * ((2 : ℝ) ^ ((3 : ℝ) / 2) / harmonicAlpha))) + harmonicBoxRadius) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have hint₀ := integrable_reducedCost_harmonic_zero_of_measurePreserving hmp
  have hu₀_dom : u₀ ∈ VariationalAnalysis.effectiveDomain harmonicPsi :=
    criticalControlSet_subset_effectiveDomain isProperPotential_harmonicPsi
      lowerSemicontinuous_harmonicPsi isStronglyConvexPotential_harmonicPsi hu₀
  have hu₀_op : u₀ ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
      (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu₀_dom))
  have hconv := convergence_criticality isBoundedControlRegularizer_harmonicPsi
    isProperPotential_harmonicPsi lowerSemicontinuous_harmonicPsi
    isStronglyConvexPotential_harmonicPsi hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 norm_harmonicX0_le hN
    h_indep h_ident hint₀ (stronglyMeasurable_harmonicSAAMinimizer_comp hξ)
    (fun ω ↦ harmonic_isSAACriticalPoint_minimizer ξ ω) hu₀
  have hchi_eq : (fun ω ↦ trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0
        harmonicPsi harmonicAlpha harmonicBoxRadius P ξ_base
        (harmonicSAAMinimizer N (fun i ↦ ξ i ω))) =
      fun ω ↦ trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        harmonicAlpha harmonicBoxRadius harmonicMeasure id
        (harmonicSAAMinimizer N (fun i ↦ ξ i ω)) := by
    ext ω
    exact trueCriticality_harmonic_eq_of_measurePreserving hmp
      (effectiveDomain_harmonicPsi ▸ harmonicSAAMinimizer_mem_boxSet N (fun i ↦ ξ i ω))
  have hm_grad := stronglyMeasurable_reducedGradL2 hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 hu₀_op
  have hexp_grad : ∫ ω', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀
        (ξ_base ω') ∂P =
      ∫ z', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z'
        ∂harmonicMeasure := by
    calc ∫ ω', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ (ξ_base ω') ∂P
      _ = ∫ z', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z'
            ∂(Measure.map ξ_base P) :=
          (integral_map hmp.measurable.aemeasurable hm_grad.aestronglyMeasurable).symm
      _ = _ := by rw [hmp.map_eq]
  have hvar_eq : ∫ ω, ‖reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ (ξ_base ω) -
        ∫ ω', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀
          (ξ_base ω') ∂P‖ ^ 2 ∂P =
      ∫ z : HarmonicXi, ‖reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z -
        ∫ z', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z'
          ∂harmonicMeasure‖ ^ 2 ∂harmonicMeasure := by
    rw [hexp_grad]
    have hm_sq : StronglyMeasurable (fun z : HarmonicXi ↦
        ‖reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z -
          ∫ z', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z'
            ∂harmonicMeasure‖ ^ 2) :=
      ((hm_grad.sub stronglyMeasurable_const).norm).pow 2
    calc ∫ ω, ‖reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ (ξ_base ω) -
            ∫ z', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z'
              ∂harmonicMeasure‖ ^ 2 ∂P
      _ = ∫ z, ‖reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z -
            ∫ z', reducedGradL2 harmonicF0 harmonicF1 harmonicCost harmonicX0 u₀ z'
              ∂harmonicMeasure‖ ^ 2 ∂(Measure.map ξ_base P) :=
          (integral_map hmp.measurable.aemeasurable hm_sq.aestronglyMeasurable).symm
      _ = _ := by rw [hmp.map_eq]
  rw [hchi_eq, hvar_eq] at hconv
  exact hconv

/-- **Section 1.1 Contribution (a)** instantiated on the uncertain harmonic oscillator with
explicit $\alpha$- and $N$-independent constant `rateConvergenceConst`. -/
theorem harmonic_convergence_optimal_values_alpha_rate {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    {ξ : Fin N → Ω → HarmonicXi} {ξ_base : Ω → HarmonicXi}
    (hξ : ∀ i, Measurable (ξ i))
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (hmp : MeasurePreserving ξ_base P harmonicMeasure) :
    let vStar : ℝ :=
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
        harmonicPsi harmonicTrueMinimizer).toReal
    let vHatNStar : Ω → ℝ := fun ω ↦
      (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        (fun i ↦ ξ i ω) (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal
    let T₀DevL2 : ℝ := Real.sqrt (∫ z : HarmonicXi,
      (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
        expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
          harmonicMeasure id 0) ^ 2 ∂harmonicMeasure)
    ∫ ω, |vHatNStar ω - vStar| ∂P ≤
      (rateConvergenceConst 2 harmonicLf harmonicLF' harmonicBoxRadius harmonicV0 T₀DevL2 /
        Real.sqrt N) * (1 + 1 / Real.sqrt harmonicAlpha) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have h0_op : (0 : ControlSpace 2) ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    zero_mem_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
  have hlp₀ : MemLp (fun ω ↦ reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0
      (ξ_base ω)) 2 P :=
    (memLp_reducedCost_harmonic h0_op).comp_measurePreserving hmp
  have hmin_star := isMinOn_harmonicTrueMinimizer_of_measurePreserving hmp
  have hmin_N : ∀ ω, IsMinOn
      (VariationalAnalysis.compositeObj
        (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω) harmonicPsi)
      (VariationalAnalysis.effectiveDomain harmonicPsi)
      (harmonicSAAMinimizer N (fun i ↦ ξ i ω)) := fun ω ↦ by
    have heq : saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω =
        refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 (fun i ↦ ξ i ω) := by
      ext u; simp [saaReducedCost_apply, refReducedCost_apply]
    rw [heq, ← refCompositeObj_def]
    exact isMinOn_harmonicSAAMinimizer N (fun i ↦ ξ i ω)
  have hv_eq : ∀ ω,
      (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        (fun i ↦ ξ i ω) (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal =
      (VariationalAnalysis.compositeObj
        (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω)
        harmonicPsi (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal := fun ω ↦ by
    simp only [VariationalAnalysis.compositeObj_apply, refCompositeObj_apply,
      saaReducedCost_apply, refReducedCost_apply]
  have hconv := convergence_optimal_values_alpha_rate isBoundedControlRegularizer_harmonicPsi
    isProperPotential_harmonicPsi lowerSemicontinuous_harmonicPsi
    isStronglyConvexPotential_harmonicPsi hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 norm_harmonicX0_le hN
    h_indep h_ident hlp₀ hmin_star hmin_N (measurable_harmonicSAAMinimizer_val_comp hξ)
    (fun _ ↦ rfl)
  have hvStar_eq :
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base)
        harmonicPsi harmonicTrueMinimizer).toReal =
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
        harmonicPsi harmonicTrueMinimizer).toReal := by
    simp only [VariationalAnalysis.compositeObj_apply,
      expectedReducedCost_harmonic_eq_of_measurePreserving hmp
        harmonicTrueMinimizer_mem_openBall]
  have hdev_eq :
      ∫ ω, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 (ξ_base ω) -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base 0) ^ 2 ∂P =
      ∫ z : HarmonicXi, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
            harmonicMeasure id 0) ^ 2 ∂harmonicMeasure := by
    rw [expectedReducedCost_harmonic_eq_of_measurePreserving hmp h0_op]
    have hm_sub : Measurable (fun z : HarmonicXi ↦
        (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
            harmonicMeasure id 0) ^ 2) :=
      ((measurable_reducedCost hasInvariantCompactTube_harmonic
        hasDynamicalCostRegularity_harmonic measurable_harmonicX0 h0_op).sub
        measurable_const).pow_const 2
    calc ∫ ω, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 (ξ_base ω) -
            expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
              harmonicMeasure id 0) ^ 2 ∂P
      _ = ∫ z, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
            expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
              harmonicMeasure id 0) ^ 2 ∂(Measure.map ξ_base P) :=
          (integral_map hmp.measurable.aemeasurable hm_sub.aestronglyMeasurable).symm
      _ = _ := by rw [hmp.map_eq]
  have hint_eq :
      ∫ ω, |(refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
          (fun i ↦ ξ i ω) (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal -
        (VariationalAnalysis.compositeObj
          (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
          harmonicPsi harmonicTrueMinimizer).toReal| ∂P =
      ∫ ω, |(VariationalAnalysis.compositeObj
          (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω)
          harmonicPsi (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal -
        (VariationalAnalysis.compositeObj
          (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
          harmonicPsi harmonicTrueMinimizer).toReal| ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hv_eq ω])
  dsimp only
  dsimp only at hconv
  rw [hvStar_eq, hdev_eq] at hconv
  exact hint_eq.trans_le hconv

/-- **Section 1.1 Contribution (b)** instantiated on the uncertain harmonic oscillator with the
**same** $\alpha$- and $N$-independent constant `rateConvergenceConst` as Contribution (a). -/
theorem harmonic_convergence_criticality_alpha_rate {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    {ξ : Fin N → Ω → HarmonicXi} {ξ_base : Ω → HarmonicXi}
    (hξ : ∀ i, Measurable (ξ i))
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (hmp : MeasurePreserving ξ_base P harmonicMeasure) :
    let uNStar : Ω → ControlSpace 2 := fun ω ↦ harmonicSAAMinimizer N (fun i ↦ ξ i ω)
    let T₀DevL2 : ℝ := Real.sqrt (∫ z : HarmonicXi,
      (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
        expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
          harmonicMeasure id 0) ^ 2 ∂harmonicMeasure)
    ∫ ω, trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        harmonicAlpha harmonicBoxRadius harmonicMeasure id (uNStar ω) ∂P ≤
      (rateConvergenceConst 2 harmonicLf harmonicLF' harmonicBoxRadius harmonicV0 T₀DevL2 /
        Real.sqrt N) * (1 + 1 / Real.sqrt harmonicAlpha) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have h0_op : (0 : ControlSpace 2) ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    zero_mem_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
  have h_lp_zero := (memLp_reducedCost_harmonic h0_op).comp_measurePreserving hmp
  have hconv := convergence_criticality_alpha_rate
    isBoundedControlRegularizer_harmonicPsi isProperPotential_harmonicPsi
    lowerSemicontinuous_harmonicPsi isStronglyConvexPotential_harmonicPsi
    hasInvariantCompactTube_harmonic hasDynamicalCostRegularity_harmonic measurable_harmonicX0
    norm_harmonicX0_le hN h_indep h_ident h_lp_zero
    (stronglyMeasurable_harmonicSAAMinimizer_comp hξ)
    (fun ω ↦ harmonic_isSAACriticalPoint_minimizer ξ ω)
  have hdev_eq :
      ∫ ω, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 (ξ_base ω) -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base 0) ^ 2 ∂P =
      ∫ z : HarmonicXi, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
            harmonicMeasure id 0) ^ 2 ∂harmonicMeasure := by
    rw [expectedReducedCost_harmonic_eq_of_measurePreserving hmp h0_op]
    have hm_sub : Measurable (fun z : HarmonicXi ↦
        (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
          expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
            harmonicMeasure id 0) ^ 2) :=
      ((measurable_reducedCost hasInvariantCompactTube_harmonic
        hasDynamicalCostRegularity_harmonic measurable_harmonicX0 h0_op).sub
        measurable_const).pow_const 2
    calc ∫ ω, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 (ξ_base ω) -
            expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
              harmonicMeasure id 0) ^ 2 ∂P
      _ = ∫ z, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
            expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
              harmonicMeasure id 0) ^ 2 ∂(Measure.map ξ_base P) :=
          (integral_map hmp.measurable.aemeasurable hm_sub.aestronglyMeasurable).symm
      _ = _ := by rw [hmp.map_eq]
  have hchi_eq : (fun ω ↦ trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0
        harmonicPsi harmonicAlpha harmonicBoxRadius P ξ_base
        (harmonicSAAMinimizer N (fun i ↦ ξ i ω))) =
      fun ω ↦ trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        harmonicAlpha harmonicBoxRadius harmonicMeasure id
        (harmonicSAAMinimizer N (fun i ↦ ξ i ω)) := by
    ext ω
    exact trueCriticality_harmonic_eq_of_measurePreserving hmp
      (effectiveDomain_harmonicPsi ▸ harmonicSAAMinimizer_mem_boxSet N (fun i ↦ ξ i ω))
  dsimp only at hconv ⊢
  rw [hdev_eq] at hconv
  rwa [hchi_eq] at hconv

/-- **Joint Uniform $\alpha$- and $N$-Independent Constant Statement** instantiated on the
uncertain harmonic oscillator across all `N > 0`, `α > 0`, and admissible regularizers `ψ`. -/
theorem harmonic_exists_uniform_convergence_rates_alpha_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ_base : Ω → HarmonicXi}
    (hmp : MeasurePreserving ξ_base P harmonicMeasure) :
    ∃ Const : ℝ, 0 ≤ Const ∧
      ∀ (N : ℕ), 0 < N → ∀ (α : ℝ) (ψ : ControlSpace 2 → EReal),
        IsBoundedControlRegularizer ψ harmonicBoxRadius →
        VariationalAnalysis.IsProperPotential ψ →
        LowerSemicontinuous ψ →
        VariationalAnalysis.IsStronglyConvexPotential ψ α →
        ∀ (ξ : Fin N → Ω → HarmonicXi),
          ProbabilityTheory.iIndepFun ξ P →
          (∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P) →
          (∀ (uStar : ControlSpace 2),
            IsMinOn
              (VariationalAnalysis.compositeObj
                (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base) ψ)
              (VariationalAnalysis.effectiveDomain ψ) uStar →
            ∀ (uNStar : Ω → ControlSpace 2),
              (∀ ω, IsMinOn
                (VariationalAnalysis.compositeObj
                  (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω) ψ)
                (VariationalAnalysis.effectiveDomain ψ) (uNStar ω)) →
              ∀ (vHatNStar : Ω → ℝ), Measurable vHatNStar →
                (∀ ω, vHatNStar ω =
                  (VariationalAnalysis.compositeObj
                    (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω) ψ
                    (uNStar ω)).toReal) →
                ∫ ω, |vHatNStar ω - (VariationalAnalysis.compositeObj
                    (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 P ξ_base) ψ
                    uStar).toReal| ∂P ≤
                  (Const / Real.sqrt N) * (1 + 1 / Real.sqrt α)) ∧
          (∀ (uNStar : Ω → ControlSpace 2), StronglyMeasurable uNStar →
            (∀ ω, IsSAACriticalPoint harmonicF0 harmonicF1 harmonicCost harmonicX0 ψ
              α harmonicBoxRadius ξ ω (uNStar ω)) →
            ∫ ω, trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0 ψ
                α harmonicBoxRadius P ξ_base (uNStar ω) ∂P ≤
              (Const / Real.sqrt N) * (1 + 1 / Real.sqrt α)) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have h0_op : (0 : ControlSpace 2) ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    zero_mem_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
  exact exists_uniform_convergence_rates_alpha_indep harmonicBoxRadius_pos
    hasInvariantCompactTube_harmonic hasDynamicalCostRegularity_harmonic measurable_harmonicX0
    ((memLp_reducedCost_harmonic h0_op).comp_measurePreserving hmp)

/-- Canonical i.i.d. $N$-sample product probability measure `Measure.pi (fun _ ↦ harmonicMeasure)`
on `Fin N → HarmonicXi`. -/
noncomputable def harmonicSampleMeasure (N : ℕ) : Measure (Fin N → HarmonicXi) :=
  Measure.pi fun _ ↦ harmonicMeasure

theorem harmonicSampleMeasure_def (N : ℕ) :
    harmonicSampleMeasure N = Measure.pi fun _ ↦ harmonicMeasure := by rfl

theorem isProbabilityMeasure_harmonicSampleMeasure (N : ℕ) :
    IsProbabilityMeasure (harmonicSampleMeasure N) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  rw [harmonicSampleMeasure_def]
  infer_instance

/-- **Unconditional Joint Harmonic Oscillator Product-Sample Witness**: on the canonical i.i.d.
product space `(Fin N → HarmonicXi, harmonicSampleMeasure N)` with $N > 0$, all standing
probability, independence, identical-distribution, measurability, minimality, and nonasymptotic
$\mathcal{O}(N^{-1/2}(1 + \alpha^{-1/2}))$ rate bounds hold simultaneously with no extra
assumptions. -/
theorem harmonic_productSample_joint_rates {N : ℕ} (hN : 0 < N) :
    let P := harmonicSampleMeasure N
    let vStar : ℝ :=
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
        harmonicPsi harmonicTrueMinimizer).toReal
    let vHatNStar : (Fin N → HarmonicXi) → ℝ := fun ζ ↦
      (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        ζ (harmonicSAAMinimizer N ζ)).toReal
    let T₀DevL2 : ℝ := Real.sqrt (∫ z : HarmonicXi,
      (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 0 z -
        expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
          harmonicMeasure id 0) ^ 2 ∂harmonicMeasure)
    (∫ ζ, |vHatNStar ζ - vStar| ∂P ≤
      (rateConvergenceConst 2 harmonicLf harmonicLF' harmonicBoxRadius harmonicV0 T₀DevL2 /
        Real.sqrt N) * (1 + 1 / Real.sqrt harmonicAlpha)) ∧
    (∫ ζ, trueCriticality harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        harmonicAlpha harmonicBoxRadius harmonicMeasure id (harmonicSAAMinimizer N ζ) ∂P ≤
      (rateConvergenceConst 2 harmonicLf harmonicLF' harmonicBoxRadius harmonicV0 T₀DevL2 /
        Real.sqrt N) * (1 + 1 / Real.sqrt harmonicAlpha)) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have : IsProbabilityMeasure (harmonicSampleMeasure N) :=
    isProbabilityMeasure_harmonicSampleMeasure N
  let i₀ : Fin N := ⟨0, hN⟩
  let ξ : Fin N → (Fin N → HarmonicXi) → HarmonicXi := fun i ζ ↦ ζ i
  let ξ_base : (Fin N → HarmonicXi) → HarmonicXi := fun ζ ↦ ζ i₀
  have hξ : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have h_indep : ProbabilityTheory.iIndepFun ξ (harmonicSampleMeasure N) := by
    rw [harmonicSampleMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hmp : ∀ i, MeasurePreserving (ξ i) (harmonicSampleMeasure N) harmonicMeasure := fun i ↦ by
    rw [harmonicSampleMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ ↦ harmonicMeasure) i
  have h_ident : ∀ i,
      ProbabilityTheory.IdentDistrib (ξ i) ξ_base (harmonicSampleMeasure N)
        (harmonicSampleMeasure N) := fun i ↦
    ⟨(hξ i).aemeasurable, (hξ i₀).aemeasurable, by rw [(hmp i).map_eq, (hmp i₀).map_eq]⟩
  exact ⟨harmonic_convergence_optimal_values_alpha_rate hN hξ h_indep h_ident (hmp i₀),
    harmonic_convergence_criticality_alpha_rate hN hξ h_indep h_ident (hmp i₀)⟩

end HarmonicEndToEnd

/-! ### 2. Section 8.2 SEIR Vaccination Scheduling: Measure, VSS, and Rate Instantiations -/

section VaccinationEndToEnd

private lemma vaccinationSupport_eq_hyperrectSupport :
    vaccinationSupport = hyperrectSupport vaccinationLo vaccinationHi := by
  rw [vaccinationSupport_def, hyperrectSupport_def]

/-- Measurable equivalence identifying `↥(hyperrectSupport vaccinationLo vaccinationHi)` with
`VaccinationXi`. -/
noncomputable def vaccinationEquiv :
    ↥(hyperrectSupport vaccinationLo vaccinationHi) ≃ᵐ VaccinationXi where
  toFun ξ := ⟨ξ.1, by rw [vaccinationSupport_eq_hyperrectSupport]; exact ξ.2⟩
  invFun ξ := ⟨ξ.1, by rw [← vaccinationSupport_eq_hyperrectSupport]; exact ξ.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  measurable_toFun := Measurable.subtype_mk measurable_subtype_coe
    (h := fun ξ ↦ by rw [vaccinationSupport_eq_hyperrectSupport]; exact ξ.2)
  measurable_invFun := Measurable.subtype_mk measurable_subtype_coe
    (h := fun ξ ↦ by rw [← vaccinationSupport_eq_hyperrectSupport]; exact ξ.2)

@[simp, grind =]
theorem vaccinationEquiv_coe (ξ : ↥(hyperrectSupport vaccinationLo vaccinationHi)) :
    (vaccinationEquiv ξ : Fin 6 → ℝ) = (ξ : Fin 6 → ℝ) := by rfl

@[simp, grind =]
theorem vaccinationEquiv_symm_coe (ξ : VaccinationXi) :
    (vaccinationEquiv.symm ξ : Fin 6 → ℝ) = (ξ : Fin 6 → ℝ) := by rfl

/-- Product uniform probability measure on `VaccinationXi`. -/
noncomputable def vaccinationMeasure : Measure VaccinationXi :=
  Measure.map vaccinationEquiv (hyperrectMeasure vaccinationLo vaccinationHi)

theorem vaccinationMeasure_def :
    vaccinationMeasure =
      Measure.map vaccinationEquiv (hyperrectMeasure vaccinationLo vaccinationHi) := by rfl

/-- `vaccinationMeasure` is a probability measure on `VaccinationXi`. -/
theorem isProbabilityMeasure_vaccinationMeasure : IsProbabilityMeasure vaccinationMeasure := by
  have : IsProbabilityMeasure (hyperrectMeasure vaccinationLo vaccinationHi) :=
    isProbabilityMeasure_hyperrectMeasure vaccinationLo_lt_vaccinationHi
  refine ⟨?_⟩
  rw [vaccinationMeasure_def, Measure.map_apply vaccinationEquiv.measurable MeasurableSet.univ,
    Set.preimage_univ]
  exact measure_univ

/-- Polish space structure on `VaccinationXi`. -/
theorem polishSpace_vaccinationXi : PolishSpace VaccinationXi := by
  have hcl : IsClosed vaccinationSupport := by
    rw [vaccinationSupport_eq_hyperrectSupport]
    exact isClosed_hyperrectSupport vaccinationLo vaccinationHi
  exact hcl.polishSpace

/-- Compactness of `VaccinationXi`. -/
theorem compactSpace_vaccinationXi : CompactSpace VaccinationXi := by
  have hcpt : IsCompact vaccinationSupport := by
    rw [vaccinationSupport_eq_hyperrectSupport]
    exact isCompact_hyperrectSupport vaccinationLo vaccinationHi
  exact isCompact_iff_compactSpace.mp hcpt

/-- Coordinate marginals under `vaccinationMeasure` are uniform interval measures. -/
theorem map_coord_vaccinationMeasure (j : Fin 6) :
    Measure.map (fun ξ : VaccinationXi ↦ (ξ : Fin 6 → ℝ) j) vaccinationMeasure =
      uniformIntervalMeasure (vaccinationLo j) (vaccinationHi j) := by
  have hm : Measurable (fun ξ : VaccinationXi ↦ (ξ : Fin 6 → ℝ) j) :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  rw [vaccinationMeasure_def, Measure.map_map hm vaccinationEquiv.measurable]
  have hcomp : (fun ξ : VaccinationXi ↦ (ξ : Fin 6 → ℝ) j) ∘ ⇑vaccinationEquiv =
      fun ξ : ↥(hyperrectSupport vaccinationLo vaccinationHi) ↦ (ξ : Fin 6 → ℝ) j := rfl
  rw [hcomp]
  exact map_coord_hyperrectMeasure vaccinationLo_lt_vaccinationHi j

/-- Mutual independence of the six SEIR uncertainty coordinates under `vaccinationMeasure`. -/
theorem iIndepFun_vaccinationMeasure :
    ProbabilityTheory.iIndepFun (fun j (ξ : VaccinationXi) ↦ (ξ : Fin 6 → ℝ) j)
      vaccinationMeasure := by
  have : IsProbabilityMeasure vaccinationMeasure := isProbabilityMeasure_vaccinationMeasure
  have hmeas : ∀ j, Measurable (fun ξ : VaccinationXi ↦ (ξ : Fin 6 → ℝ) j) :=
    fun j ↦ (measurable_pi_apply j).comp measurable_subtype_coe
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (f := fun j (ξ : VaccinationXi) ↦ (ξ : Fin 6 → ℝ) j) (fun j ↦ (hmeas j).aemeasurable)]
  simp_rw [map_coord_vaccinationMeasure]
  rw [vaccinationMeasure_def, Measure.map_map measurable_subtype_coe vaccinationEquiv.measurable]
  have hcomp : (Subtype.val : VaccinationXi → Fin 6 → ℝ) ∘ ⇑vaccinationEquiv = Subtype.val := rfl
  rw [hcomp]
  exact map_subtype_hyperrectMeasure vaccinationLo_lt_vaccinationHi

/-- Exact Bochner expectation $\mathbb{E}[\xi] = \bar\xi = (0.2, 0.525, 0.001, 0.5, 0.5, 0.1)$
under `vaccinationMeasure`. -/
theorem integral_val_vaccinationMeasure :
    ∫ ξ : VaccinationXi, (ξ : Fin 6 → ℝ) ∂vaccinationMeasure = vaccinationNominalVec := by
  rw [vaccinationMeasure_def, integral_map vaccinationEquiv.measurable.aemeasurable
    measurable_subtype_coe.aestronglyMeasurable]
  have hcoe : (fun ξ : ↥(hyperrectSupport vaccinationLo vaccinationHi) ↦
        (vaccinationEquiv ξ : Fin 6 → ℝ)) = Subtype.val := rfl
  rw [hcoe, integral_val_hyperrectMeasure vaccinationLo_lt_vaccinationHi]
  ext j
  simp only [vaccinationLo_def, vaccinationHi_def]
  ring

@[simp, grind =]
theorem effectiveDomain_vaccinationPsi :
    VariationalAnalysis.effectiveDomain vaccinationPsi = vaccinationRescaledAdmissible := by
  have heq : vaccinationPsi = fun w ↦
      ((vaccinationRescaledAlpha / 2 * ‖w‖ ^ 2 + (0 : ℝ) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator vaccinationRescaledAdmissible w :=
    funext fun w ↦ by rw [vaccinationPsi_def, add_zero]
  rw [heq]
  exact VariationalAnalysis.effectiveDomain_quad_add_indicator
    vaccinationRescaledAdmissible 0 vaccinationRescaledAlpha

/-- $L^2(\mathrm{vaccinationMeasure})$ integrability (`MemLp 2`) of the Scagliotti cutoff SEIR
reduced cost across all controls `w ∈ lInftyOpenBall 1 (2 * vaccinationBoxRadius)`. -/
theorem memLp_reducedCost_vaccinationCutoff {w : ControlSpace 1}
    (hw : w ∈ lInftyOpenBall 1 (2 * vaccinationBoxRadius)) :
    MeasureTheory.MemLp
      (fun ξ : VaccinationXi ↦ reducedCost vaccinationCutoffF0 vaccinationCutoffF1
        vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) w ξ)
      2 vaccinationMeasure := by
  have : IsProbabilityMeasure vaccinationMeasure := isProbabilityMeasure_vaccinationMeasure
  have hm := measurable_reducedCost hasInvariantCompactTube_vaccinationCutoff
    hasDynamicalCostRegularity_vaccinationCutoff measurable_const hw
  refine MemLp.of_bound hm.aestronglyMeasurable (2 * seirCostShift)
    (Eventually.of_forall fun ξ ↦ ?_)
  let y := stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0) w ξ 1
  have hcost_nn : 0 ≤ vaccinationCutoffCost y ξ := vaccinationCutoffCost_nonneg y ξ
  rw [reducedCost_apply, Real.norm_of_nonneg hcost_nn, vaccinationCutoffCost_apply]
  by_cases hy : ‖y‖ ≤ seirCostShift
  · have hy4 : |y 4| ≤ seirCostShift := by
      have h := PiLp.norm_apply_le (x := y) 4
      rw [Real.norm_eq_abs] at h
      exact h.trans hy
    have hsum_nn : 0 ≤ y 4 + seirCostShift := by linarith [neg_abs_le (y 4)]
    have hsum_le : y 4 + seirCostShift ≤ 2 * seirCostShift := by linarith [le_abs_self (y 4)]
    calc seirBump y * (y 4 + seirCostShift)
      _ ≤ 1 * (2 * seirCostShift) := mul_le_mul seirBump.le_one hsum_le hsum_nn zero_le_one
      _ = 2 * seirCostShift := one_mul _
  · have hzero : seirBump y = 0 := by
      refine seirBump.zero_of_le_dist ?_
      rw [dist_zero_right, seirBump_rOut, ← seirCostShift_def]
      exact (not_le.mp hy).le
    rw [hzero, zero_mul]
    linarith [seirCostShift_pos]

/-- **Nonnegativity of Birge's Value of the Stochastic Solution (`0 ≤ VSS`)** for the Scagliotti
cutoff SEIR vaccination scheduling problem for any reference sample size `Nref`, sample vector
`ζ`, and admissible rescaled vaccination schedule `wNom ∈ vaccinationRescaledAdmissible`. -/
theorem vaccinationCutoff_valueStochasticSol_nonneg (Nref : ℕ) (ζ : Fin Nref → VaccinationXi)
    {wNom : ControlSpace 1} (hwNom : wNom ∈ vaccinationRescaledAdmissible) :
    0 ≤ valueStochasticSol vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
      (fun _ ↦ vaccinationAugX0) vaccinationPsi ζ wNom := by
  refine valueStochasticSol_refPerf_nonneg (c := 0) (fun w ↦ ?_)
    (effectiveDomain_vaccinationPsi ▸ hwNom)
  rw [refCompositeObj_apply, refReducedCost_apply, smul_eq_mul]
  have hcost_nn : 0 ≤ (Nref : ℝ)⁻¹ * ∑ i : Fin Nref,
      reducedCost vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
        (fun _ ↦ vaccinationAugX0) w (ζ i) := by
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Nref))
      (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [reducedCost_apply]
    exact vaccinationCutoffCost_nonneg _ _
  have hpsi_nn : (0 : EReal) ≤ vaccinationPsi w := by
    rw [vaccinationPsi_def]
    refine add_nonneg ?_ ?_
    · rw [EReal.coe_nonneg]
      have ha : 0 ≤ vaccinationRescaledAlpha := by rw [vaccinationRescaledAlpha_def]; norm_num
      positivity
    · exact VariationalAnalysis.charIndicator_nonneg vaccinationRescaledAdmissible w
  calc (0 : EReal) = (0 : EReal) + 0 := (add_zero 0).symm
    _ ≤ ((Nref : ℝ)⁻¹ * ∑ i : Fin Nref,
          reducedCost vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
            (fun _ ↦ vaccinationAugX0) w (ζ i) : EReal) + vaccinationPsi w :=
        add_le_add (EReal.coe_le_coe_iff.mpr hcost_nn) hpsi_nn

/-- **Theorem 5.1 (Control Regularity)** instantiated for the Scagliotti cutoff SEIR vaccination
scheduling problem under `vaccinationMeasure`. -/
theorem vaccinationCutoff_controlRegularity :
    let R := gradSobolevRadius vaccinationCutoffLf vaccinationCutoffLF' vaccinationBoxRadius
      seirInvRadius
    let C := criticalControlSet 1 vaccinationPsi vaccinationRescaledAlpha R
    Metric.diam C ≤ 2 * vaccinationBoxRadius ∧
      (∀ ν : ℝ, 0 < ν →
        Real.logb 2 ((Metric.coveringNumber (Real.toNNReal ν) C).toNat : ℝ) ≤
          MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt 1 *
            (R * 1 / (vaccinationRescaledAlpha * ν))) ∧
      (∫ ε in (0 : ℝ)..vaccinationBoxRadius, ProbabilityTheory.coveringEntropyIntegrand C ε ≤
        2 * Real.sqrt (vaccinationBoxRadius * MeasureTheory.sobolevIntervalCoveringConst *
          (R * ((1 : ℝ) ^ ((3 : ℝ) / 2) / vaccinationRescaledAlpha))) + vaccinationBoxRadius) ∧
      (∀ u, IsCriticalPoint vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
        (fun _ ↦ vaccinationAugX0) vaccinationPsi vaccinationRescaledAlpha
        vaccinationBoxRadius vaccinationMeasure id u → u ∈ C) ∧
      (∀ (N' : ℕ) (ξ : Fin N' → VaccinationXi → VaccinationXi) (ω : VaccinationXi)
        (u : ControlSpace 1),
        IsSAACriticalPoint vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
          (fun _ ↦ vaccinationAugX0) vaccinationPsi vaccinationRescaledAlpha
          vaccinationBoxRadius ξ ω u → u ∈ C) := by
  have : IsProbabilityMeasure vaccinationMeasure := isProbabilityMeasure_vaccinationMeasure
  have hrψ_pos : (0 : ℝ) < vaccinationBoxRadius := by rw [vaccinationBoxRadius_def]; norm_num
  have hint₀ : Integrable (fun ξ : VaccinationXi ↦ reducedCost vaccinationCutoffF0
      vaccinationCutoffF1 vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) 0 ξ)
      vaccinationMeasure :=
    (memLp_reducedCost_vaccinationCutoff (zero_mem_lInftyOpenBall (by positivity))).integrable
      one_le_two
  simpa using controlRegularity_theorem isBoundedControlRegularizer_vaccinationPsi
    isProperPotential_vaccinationPsi lowerSemicontinuous_vaccinationPsi
    isStronglyConvexPotential_vaccinationPsi hasInvariantCompactTube_vaccinationCutoff
    hasDynamicalCostRegularity_vaccinationCutoff measurable_const seirInvRadius_pos.le
    (fun _ ↦ norm_augX0_lt_seirInvRadius.le) aemeasurable_id hint₀

/-- **Joint Uniform $\alpha$- and $N$-Independent Constant Statement** instantiated for the
Scagliotti cutoff SEIR vaccination scheduling problem across all `N > 0`, `α > 0`, and admissible
regularizers `ψ`. -/
theorem vaccinationCutoff_exists_uniform_convergence_rates_alpha_indep {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ_base : Ω → VaccinationXi}
    (hmp : MeasurePreserving ξ_base P vaccinationMeasure) :
    ∃ Const : ℝ, 0 ≤ Const ∧
      ∀ (N : ℕ), 0 < N → ∀ (α : ℝ) (ψ : ControlSpace 1 → EReal),
        IsBoundedControlRegularizer ψ vaccinationBoxRadius →
        VariationalAnalysis.IsProperPotential ψ →
        LowerSemicontinuous ψ →
        VariationalAnalysis.IsStronglyConvexPotential ψ α →
        ∀ (ξ : Fin N → Ω → VaccinationXi),
          ProbabilityTheory.iIndepFun ξ P →
          (∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P) →
          (∀ (uStar : ControlSpace 1),
            IsMinOn
              (VariationalAnalysis.compositeObj (expectedReducedCost vaccinationCutoffF0
                vaccinationCutoffF1 vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) P ξ_base) ψ)
              (VariationalAnalysis.effectiveDomain ψ) uStar →
            ∀ (uNStar : Ω → ControlSpace 1),
              (∀ ω, IsMinOn
                (VariationalAnalysis.compositeObj (saaReducedCost vaccinationCutoffF0
                  vaccinationCutoffF1 vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) ξ ω) ψ)
                (VariationalAnalysis.effectiveDomain ψ) (uNStar ω)) →
              ∀ (vHatNStar : Ω → ℝ), Measurable vHatNStar →
                (∀ ω, vHatNStar ω =
                  (VariationalAnalysis.compositeObj (saaReducedCost vaccinationCutoffF0
                    vaccinationCutoffF1 vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) ξ ω) ψ
                    (uNStar ω)).toReal) →
                ∫ ω, |vHatNStar ω - (VariationalAnalysis.compositeObj
                    (expectedReducedCost vaccinationCutoffF0 vaccinationCutoffF1
                      vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) P ξ_base) ψ uStar).toReal|
                    ∂P ≤
                  (Const / Real.sqrt N) * (1 + 1 / Real.sqrt α)) ∧
          (∀ (uNStar : Ω → ControlSpace 1), StronglyMeasurable uNStar →
            (∀ ω, IsSAACriticalPoint vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
              (fun _ ↦ vaccinationAugX0) ψ α vaccinationBoxRadius ξ ω (uNStar ω)) →
            ∫ ω, trueCriticality vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
                (fun _ ↦ vaccinationAugX0) ψ α vaccinationBoxRadius P ξ_base (uNStar ω) ∂P ≤
              (Const / Real.sqrt N) * (1 + 1 / Real.sqrt α)) := by
  have : IsProbabilityMeasure vaccinationMeasure := isProbabilityMeasure_vaccinationMeasure
  have hrψ_pos : (0 : ℝ) < vaccinationBoxRadius := by rw [vaccinationBoxRadius_def]; norm_num
  exact exists_uniform_convergence_rates_alpha_indep hrψ_pos
    hasInvariantCompactTube_vaccinationCutoff hasDynamicalCostRegularity_vaccinationCutoff
    measurable_const
    ((memLp_reducedCost_vaccinationCutoff
      (zero_mem_lInftyOpenBall (by positivity))).comp_measurePreserving hmp)

/-- Canonical i.i.d. $N$-sample product probability measure
`Measure.pi (fun _ ↦ vaccinationMeasure)` on `Fin N → VaccinationXi`. -/
noncomputable def vaccinationSampleMeasure (N : ℕ) : Measure (Fin N → VaccinationXi) :=
  Measure.pi fun _ ↦ vaccinationMeasure

theorem vaccinationSampleMeasure_def (N : ℕ) :
    vaccinationSampleMeasure N = Measure.pi fun _ ↦ vaccinationMeasure := by rfl

theorem isProbabilityMeasure_vaccinationSampleMeasure (N : ℕ) :
    IsProbabilityMeasure (vaccinationSampleMeasure N) := by
  have : IsProbabilityMeasure vaccinationMeasure := isProbabilityMeasure_vaccinationMeasure
  rw [vaccinationSampleMeasure_def]
  infer_instance

/-- **Section 1.1 Contributions (a)–(b) and Theorems 6.1 / 7.1** for the Scagliotti cutoff SEIR
vaccination scheduling problem on the canonical i.i.d. product space
`(Fin N → VaccinationXi, vaccinationSampleMeasure N)` with explicit constant
`rateConvergenceConst` independent of `N` and `α = 40`. -/
theorem vaccinationCutoff_productSample_rates {N : ℕ} (hN : 0 < N) :
    let P := vaccinationSampleMeasure N
    let ξ : Fin N → (Fin N → VaccinationXi) → VaccinationXi := fun i ζ ↦ ζ i
    let ξ_base : (Fin N → VaccinationXi) → VaccinationXi := fun ζ ↦ ζ ⟨0, hN⟩
    let T₀DevL2 : ℝ := Real.sqrt (∫ ζ,
      (reducedCost vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
          (fun _ ↦ vaccinationAugX0) 0 (ξ_base ζ) -
        expectedReducedCost vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
          (fun _ ↦ vaccinationAugX0) P ξ_base 0) ^ 2 ∂P)
    let Const := rateConvergenceConst 1 vaccinationCutoffLf vaccinationCutoffLF'
      vaccinationBoxRadius seirInvRadius T₀DevL2
    (∀ (uStar : ControlSpace 1),
      IsMinOn
        (VariationalAnalysis.compositeObj (expectedReducedCost vaccinationCutoffF0
          vaccinationCutoffF1 vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) P ξ_base)
          vaccinationPsi)
        (VariationalAnalysis.effectiveDomain vaccinationPsi) uStar →
      ∀ (uNStar : (Fin N → VaccinationXi) → ControlSpace 1),
        (∀ ζ, IsMinOn
          (VariationalAnalysis.compositeObj (saaReducedCost vaccinationCutoffF0
            vaccinationCutoffF1 vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) ξ ζ)
            vaccinationPsi)
          (VariationalAnalysis.effectiveDomain vaccinationPsi) (uNStar ζ)) →
        ∀ (vHatNStar : (Fin N → VaccinationXi) → ℝ), Measurable vHatNStar →
          (∀ ζ, vHatNStar ζ =
            (VariationalAnalysis.compositeObj (saaReducedCost vaccinationCutoffF0
              vaccinationCutoffF1 vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) ξ ζ)
              vaccinationPsi (uNStar ζ)).toReal) →
          ∫ ζ, |vHatNStar ζ - (VariationalAnalysis.compositeObj
              (expectedReducedCost vaccinationCutoffF0 vaccinationCutoffF1
                vaccinationCutoffCost (fun _ ↦ vaccinationAugX0) P ξ_base)
              vaccinationPsi uStar).toReal| ∂P ≤
            (Const / Real.sqrt N) * (1 + 1 / Real.sqrt vaccinationRescaledAlpha)) ∧
    (∀ (uNStar : (Fin N → VaccinationXi) → ControlSpace 1), StronglyMeasurable uNStar →
      (∀ ζ, IsSAACriticalPoint vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
        (fun _ ↦ vaccinationAugX0) vaccinationPsi vaccinationRescaledAlpha
        vaccinationBoxRadius ξ ζ (uNStar ζ)) →
      ∫ ζ, trueCriticality vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
          (fun _ ↦ vaccinationAugX0) vaccinationPsi vaccinationRescaledAlpha
          vaccinationBoxRadius P ξ_base (uNStar ζ) ∂P ≤
        (Const / Real.sqrt N) * (1 + 1 / Real.sqrt vaccinationRescaledAlpha)) := by
  have : IsProbabilityMeasure vaccinationMeasure := isProbabilityMeasure_vaccinationMeasure
  have : IsProbabilityMeasure (vaccinationSampleMeasure N) :=
    isProbabilityMeasure_vaccinationSampleMeasure N
  let i₀ : Fin N := ⟨0, hN⟩
  let ξ : Fin N → (Fin N → VaccinationXi) → VaccinationXi := fun i ζ ↦ ζ i
  let ξ_base : (Fin N → VaccinationXi) → VaccinationXi := fun ζ ↦ ζ i₀
  have h_indep : ProbabilityTheory.iIndepFun ξ (vaccinationSampleMeasure N) := by
    rw [vaccinationSampleMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hmp : ∀ i, MeasurePreserving (ξ i) (vaccinationSampleMeasure N) vaccinationMeasure :=
    fun i ↦ by
      rw [vaccinationSampleMeasure_def]
      exact MeasureTheory.measurePreserving_eval (fun _ ↦ vaccinationMeasure) i
  have h_ident : ∀ i,
      ProbabilityTheory.IdentDistrib (ξ i) ξ_base (vaccinationSampleMeasure N)
        (vaccinationSampleMeasure N) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply i₀).aemeasurable,
      by rw [(hmp i).map_eq, (hmp i₀).map_eq]⟩
  have hrψ_pos : (0 : ℝ) < vaccinationBoxRadius := by rw [vaccinationBoxRadius_def]; norm_num
  have h0_op : (0 : ControlSpace 1) ∈ lInftyOpenBall 1 (2 * vaccinationBoxRadius) :=
    zero_mem_lInftyOpenBall (by positivity)
  have hlp₀ := (memLp_reducedCost_vaccinationCutoff h0_op).comp_measurePreserving (hmp i₀)
  refine ⟨?_, ?_⟩
  · intro uStar huStar uNStar huNStar vHatNStar hvHatN_meas hvHatN
    exact convergence_optimal_values_alpha_rate isBoundedControlRegularizer_vaccinationPsi
      isProperPotential_vaccinationPsi lowerSemicontinuous_vaccinationPsi
      isStronglyConvexPotential_vaccinationPsi hasInvariantCompactTube_vaccinationCutoff
      hasDynamicalCostRegularity_vaccinationCutoff measurable_const
      (fun _ ↦ norm_augX0_lt_seirInvRadius.le) hN h_indep h_ident hlp₀ huStar huNStar
      hvHatN_meas hvHatN
  · intro uNStar huN_meas huN_crit
    exact convergence_criticality_alpha_rate
      isBoundedControlRegularizer_vaccinationPsi isProperPotential_vaccinationPsi
      lowerSemicontinuous_vaccinationPsi isStronglyConvexPotential_vaccinationPsi
      hasInvariantCompactTube_vaccinationCutoff hasDynamicalCostRegularity_vaccinationCutoff
      measurable_const (fun _ ↦ norm_augX0_lt_seirInvRadius.le) hN h_indep h_ident
      hlp₀ huN_meas huN_crit

end VaccinationEndToEnd

end Papers.arxiv_2407_18182
