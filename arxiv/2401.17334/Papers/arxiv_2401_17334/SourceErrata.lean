module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Medovikov, Valentyn Panchenko, Artem
   Prokhorov, "Efficient estimation of parameters in marginals in semiparametric multivariate
   models", arXiv:2401.17334 (v1), https://arxiv.org/abs/2401.17334. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_17334.GaussianIndepWitness

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Quantile

/-!
# Source Discrepancy Disproofs and Repairs (`arXiv:2401.17334v1`)

Provides compiling Lean counterexamples and repairs for two statement discrepancies in the compiled
source `sieve_v2.tex` (`arXiv:2401.17334v1`) under standard Lean axioms:

1. **Codomain `[0, 1]` collapse** (`sieve_v2.tex`, lines 195–196): restricting copula densities
   `c ∈ Γ` to `[0, 1]^m → [0, 1]` forces `c = 1` a.e. and excludes `fgmHalfCopula` and the `J = 2`
   FGM Bernstein–Kantorovich copula (`3 / 2 > 1`).
2. **Scalar zero-mean tangent constraint** (`sieve_v2.tex`, lines 407, 427, 528): replacing the
   marginal-slice constraint `IsCopulaTangentDensity` by the scalar zero-mean condition
   `E[c⁻¹ g] = 0` or `∫ g / c = 0` collapses the nuisance variance infimum on `gaussLocPDF` from
   `1` to `0`.

## Main declarations

* `Papers.«arxiv-2401.17334».erratum1_codomain_unitInterval_collapses`,
  `Papers.«arxiv-2401.17334».erratum1_fgm_half_violates_unitInterval`,
  `Papers.«arxiv-2401.17334».erratum1_bernstein_violates_unitInterval`: `[0, 1]`-codomain
  collapse to independence and FGM / Bernstein–Kantorovich counterexamples.
* `Papers.«arxiv-2401.17334».erratum2_scalar_zero_mean_collapses_variance_to_zero`: counterexample
  and infimum collapse `sInf S_scalar = 0` vs `sInf S_tan = 1`.

## Source correspondence

* `sieve_v2.tex` (`arXiv:2401.17334v1`, Section `\label{section::sieve_mle}`, lines 195–196):
  `erratum1_*`.
* `sieve_v2.tex` (`arXiv:2401.17334v1`, Section 2.2, lines 407, 427, 528,
  `\label{eq:variance_problem}`, `\label{eq:score}`, `\label{eq:asvar}`):
  `erratum2_scalar_zero_mean_collapses_variance_to_zero`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

section SourceErrata

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (h : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (h.map_eq ▸ hg)]

/-- **Erratum 1 (`sieve_v2.tex`, lines 195–196)**: requiring a copula density `c` on `[0, 1]^m`
to take values in `[0, 1]` collapses `c = 1` a.e. and `hc.measure` to the independence copula. -/
theorem erratum1_codomain_unitInterval_collapses {m : ℕ} {c : (Fin m → ℝ) → ℝ}
    (hc : ProbabilityTheory.IsMultivariateCopulaDensity m c)
    (h01 : ∀ u ∈ copulaUnitCube (Fin m), c u ∈ Set.Icc (0 : ℝ) 1) :
    c =ᵐ[unitCubeMeasure (Fin m)] (MultivariateCopulaDensity.indep m : (Fin m → ℝ) → ℝ) ∧
      hc.measure = (MultivariateCopulaDensity.indep m).measure := by
  have hae1 := ProbabilityTheory.ae_eq_one_of_isMultivariateCopulaDensity_of_ae_le_one hc (by
    filter_upwards [ProbabilityTheory.ae_mem_copulaUnitCube (Fin m)] with u hu
    exact (h01 u hu).2)
  refine ⟨hae1.mono fun u hu ↦ by simp [hu], ?_⟩
  rw [IsMultivariateCopulaDensity.measure_def, MultivariateCopulaDensity.measure_def]
  exact withDensity_congr_ae (hae1.mono fun u hu ↦ by simp [hu])

/-- **Erratum 1 counterexample (FGM `θ = 1 / 2`)**: `fgmHalfCopula` is a genuine copula density
on `[0, 1]^2` whose value at `(0, 0) ∈ [0, 1]^2` is `3 / 2 > 1`. -/
theorem erratum1_fgm_half_violates_unitInterval :
    ProbabilityTheory.IsMultivariateCopulaDensity 2 fgmHalfCopula ∧
      (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ copulaUnitCube (Fin 2) ∧
      fgmHalfCopula (fun _ ↦ 0) = 3 / 2 ∧
      fgmHalfCopula (fun _ ↦ 0) ∉ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(isHolderLogCopulaDensity_iff.mp
      (mem_boundedHolderCopulaSpace_iff.mp fgmHalfCopula_mem_boundedHolderCopulaSpace).1).1,
    mem_copulaUnitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simp only [fgmHalfCopula_apply]; norm_num
  · simp only [fgmHalfCopula_apply, Set.mem_Icc, not_and, not_le]; intro _; norm_num

/-- **Erratum 1 counterexample (Bernstein–Kantorovich sieve)**: the `J = 2` Bernstein–Kantorovich
copula density with FGM weights (`θ = 1 / 2`) also reaches `3 / 2 > 1` at `0`. -/
theorem erratum1_bernstein_violates_unitInterval :
    let ω : (Fin 2 → Fin 2) → ℝ := fun v ↦ (1 + (-1 : ℝ) ^ ((v 0 : ℕ) + (v 1 : ℕ)) * (1 / 2)) / 4
    let hω := ProbabilityTheory.isBernsteinCopulaWeights_fgm
      (show (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    let c := ProbabilityTheory.bernsteinKantorovichCopulaDensity ω hω
    ProbabilityTheory.IsMultivariateCopulaDensity 2 c ∧
      (c (fun _ ↦ 0) = 3 / 2) ∧ (c (fun _ ↦ 0) ∉ Set.Icc (0 : ℝ) 1) := by
  intro ω hω c
  have hfgm : (c : (Fin 2 → ℝ) → ℝ) = fgmHalfCopula := by
    ext u; rw [fgmHalfCopula_def]
    exact congrFun (congrArg (fun d : MultivariateCopulaDensity 2 ↦ (d : (Fin 2 → ℝ) → ℝ))
      (ProbabilityTheory.bernsteinKantorovichCopulaDensity_two_eq_fgm
        (show (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩))) u
  refine ⟨c.isMultivariateCopulaDensity, ?_, ?_⟩
  · rw [hfgm]; exact erratum1_fgm_half_violates_unitInterval.2.2.1
  · rw [hfgm]; exact erratum1_fgm_half_violates_unitInterval.2.2.2

/-- **Erratum 2 (`sieve_v2.tex`, lines 407, 427, 528)**: replacing the marginal-slice condition
`IsCopulaTangentDensity` by the scalar zero-mean condition (`E[c₀⁻¹ g] = 0` or `∫ g / c₀ = 0`)
collapses the nuisance variance infimum on the Gaussian location model from `1`
(`efficientFisherInfo = 1`) to `0`. -/
theorem erratum2_scalar_zero_mean_collapses_variance_to_zero :
    let P₀ := jointMeasure gaussLocPDF 0 gaussLocIndepCopula
    let hci : ProbabilityTheory.IsMultivariateCopulaDensity 2 gaussLocIndepCopula :=
      (isHolderLogCopulaDensity_iff.mp
        (mem_boundedHolderCopulaSpace_iff.mp gaussLocIndepCopula_mem_boundedHolderCopulaSpace).1).1
    let S_scalar : Set ℝ := {v : ℝ | ∃ g : (Fin 2 → ℝ) → ℝ,
      Integrable g (unitCubeMeasure (Fin 2)) ∧
      (∫ u, (gaussLocIndepCopula u)⁻¹ * g u ∂hci.measure = 0) ∧
      (∫ u, g u / gaussLocIndepCopula u ∂unitCubeMeasure (Fin 2) = 0) ∧
      MemLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g) 2 P₀ ∧
      v = ∫ y, (componentScoreFun gaussLocPDF 0 gaussLocIndepCopula 0 y +
        copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g y) ^ 2 ∂P₀}
    let S_tan : Set ℝ := {v : ℝ | ∃ g : (Fin 2 → ℝ) → ℝ,
      IsCopulaTangentDensity 2 g ∧
      MemLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g) 2 P₀ ∧
      v = ∫ y, (componentScoreFun gaussLocPDF 0 gaussLocIndepCopula 0 y +
        copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g y) ^ 2 ∂P₀}
    (∃ g : (Fin 2 → ℝ) → ℝ,
      Integrable g (unitCubeMeasure (Fin 2)) ∧
      (∫ u, (gaussLocIndepCopula u)⁻¹ * g u ∂hci.measure = 0) ∧
      (∫ u, g u / gaussLocIndepCopula u ∂unitCubeMeasure (Fin 2) = 0) ∧
      ¬ IsCopulaTangentDensity 2 g ∧
      MemLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g) 2 P₀ ∧
      ∫ y, (componentScoreFun gaussLocPDF 0 gaussLocIndepCopula 0 y +
        copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g y) ^ 2 ∂P₀ = 0) ∧
      sInf S_scalar = 0 ∧ sInf S_tan = 1 := by
  intro P₀ hci S_scalar S_tan
  let g : (Fin 2 → ℝ) → ℝ := fun u ↦ -(gaussianReal 0 1).quantile (u 0)
  have hmp_u : MeasurePreserving (fun u : Fin 2 → ℝ ↦ u 0)
      (unitCubeMeasure (Fin 2)) unitUniformMeasure := by
    rw [unitCubeMeasure_eq_pi_unitUniformMeasure]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ unitUniformMeasure) 0
  have hq_int : Integrable (gaussianReal 0 1).quantile unitUniformMeasure := by
    rw [ProbabilityTheory.unitUniformMeasure_def, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    exact (MeasureTheory.Measure.integrableOn_quantile_iff (gaussianReal 0 1)).mpr
      ((ProbabilityTheory.memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl)
  have hg_int : Integrable g (unitCubeMeasure (Fin 2)) :=
    (hmp_u.integrable_comp_of_integrable hq_int).neg
  have hg_mean : ∫ u, g u ∂unitCubeMeasure (Fin 2) = 0 := by
    rw [show ∫ u, g u ∂unitCubeMeasure (Fin 2) =
        -∫ u, (gaussianReal 0 1).quantile (u 0) ∂unitCubeMeasure (Fin 2) from integral_neg _,
      integral_comp_mp hmp_u (gaussianReal 0 1).quantile
        (MeasureTheory.Measure.measurable_quantile _).aestronglyMeasurable,
      ProbabilityTheory.unitUniformMeasure_def, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
      MeasureTheory.Measure.setIntegral_quantile_eq_integral (gaussianReal 0 1)]
    simp [ProbabilityTheory.integral_id_gaussianReal]
  have hg_meas_mean : ∫ u, (gaussLocIndepCopula u)⁻¹ * g u ∂hci.measure = 0 := by
    have hm : hci.measure = unitCubeMeasure (Fin 2) := by
      rw [IsMultivariateCopulaDensity.measure_def]; simp [gaussLocIndepCopula_apply]
    simpa [hm, gaussLocIndepCopula_apply] using hg_mean
  have hg_div_mean : ∫ u, g u / gaussLocIndepCopula u ∂unitCubeMeasure (Fin 2) = 0 := by
    simpa [gaussLocIndepCopula_apply] using hg_mean
  have hg_not_tan : ¬ IsCopulaTangentDensity 2 g := by
    intro hg_tan
    have hae0 : ∀ᵐ t ∂unitUniformMeasure, (gaussianReal 0 1).quantile t = 0 := by
      filter_upwards [(isCopulaTangentDensity_iff.mp hg_tan).2 0] with t ht
      have hconst : (fun w : {j : Fin 2 // j ≠ 0} → ℝ ↦ g (splitInsert 0 t w)) =
          fun _ ↦ -(gaussianReal 0 1).quantile t := funext fun _ ↦ by simp [g, splitInsert_self]
      rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul, neg_eq_zero] at ht; exact ht
    have hmap_eq : unitUniformMeasure.map (gaussianReal 0 1).quantile =
        unitUniformMeasure.map (fun _ : ℝ ↦ (0 : ℝ)) := Measure.map_congr hae0
    have hlhs : unitUniformMeasure.map (gaussianReal 0 1).quantile = gaussianReal 0 1 := by
      rw [ProbabilityTheory.unitUniformMeasure_def, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
      exact MeasureTheory.Measure.map_quantile_volume_Ioo (gaussianReal 0 1)
    rw [hlhs, Measure.map_const, measure_univ, one_smul,
      ← ProbabilityTheory.gaussianReal_zero_var 0] at hmap_eq
    exact one_ne_zero (ProbabilityTheory.gaussianReal_ext_iff.mp hmap_eq).2
  have hscore_ae : copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g =ᵐ[P₀]
      fun y ↦ -componentScoreFun gaussLocPDF 0 gaussLocIndepCopula 0 y := by
    have hmp : MeasurePreserving (fun y : Fin 2 → ℝ ↦ y 0) P₀ (gaussianReal 0 1) := by
      dsimp [P₀]; rw [jointMeasure_gaussLocPDF_indep 0]
      simpa using MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (MeasureTheory.Measure.quantile_cdf_ae (gaussianReal 0 1))] with y hy
    rw [copulaScoreFun_apply, gaussLocIndepCopula_apply, inv_one, one_mul,
      componentScoreFun_gaussLoc_indep]
    dsimp [g]; rw [cdfTransform_apply, marginalCDF_gaussLocPDF]; simpa using congrArg Neg.neg hy
  have hg_memLp : MemLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g) 2 P₀ :=
    (gaussLoc_indep_memLp 0).neg.ae_eq hscore_ae.symm
  have hvar_zero : ∫ y, (componentScoreFun gaussLocPDF 0 gaussLocIndepCopula 0 y +
      copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g y) ^ 2 ∂P₀ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hscore_ae] with y hy
    change (componentScoreFun gaussLocPDF 0 gaussLocIndepCopula 0 y +
      copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g y) ^ 2 = 0
    rw [hy, add_neg_cancel, sq, mul_zero]
  have hsInf_scalar : sInf S_scalar = 0 :=
    le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, _, _, _, hv⟩ ↦ hv ▸ integral_nonneg fun _ ↦ sq_nonneg _⟩
      ⟨g, hg_int, hg_meas_mean, hg_div_mean, hg_memLp, hvar_zero.symm⟩)
      (le_csInf ⟨0, g, hg_int, hg_meas_mean, hg_div_mean, hg_memLp, hvar_zero.symm⟩
        fun _ ⟨_, _, _, _, _, hv⟩ ↦ hv ▸ integral_nonneg fun _ ↦ sq_nonneg _)
  have hsInf_tan : sInf S_tan = 1 := by
    have h := sInf_copulaTangentDensity_variance_eq gaussLocPDF 0 gaussLocIndepCopula
      gaussLoc_indep_memLp 0
    rw [efficientFisherInfo_gaussLoc_indep, Matrix.one_apply_eq] at h; exact h
  exact ⟨⟨g, hg_int, hg_meas_mean, hg_div_mean, hg_not_tan, hg_memLp, hvar_zero⟩,
    hsInf_scalar, hsInf_tan⟩

end SourceErrata

end Papers.arxiv_2401_17334

end
