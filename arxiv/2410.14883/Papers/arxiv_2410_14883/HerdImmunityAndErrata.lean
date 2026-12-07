module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jesús Lopez-Herrero, Diana Taipe,
   "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", arXiv:2410.14883 (v3),
   https://arxiv.org/abs/2410.14883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14883.Stationary
public import Papers.arxiv_2410_14883.GeneratorBlocks
public import Papers.arxiv_2410_14883.OutbreakProcess
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary Vaccinated Marginal, Herd Immunity Thresholds, and Source Discrepancies

Formalization of the Section 4 stationary binomial law for the vaccine-protected compartment `V`,
its stationary expectation `E[V]`, the control reproduction number `R_c`, herd immunity critical
coverage thresholds, the booster vaccination rate criterion, and exact Table 2 verifications,
together with exact `N = 2` benchmark evaluations on `default : SVIRSRates` and compiling
counterexamples to two literal un-repaired recursive formulas in Section 3 of María Jesús
Lopez-Herrero and Diana Taipe, *Disease Incidence in a Stochastic SVIRS Model with Waning Immunity*
(`arXiv:2410.14883v3`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.14883».vaccinatedSuccessProb`,
  `Papers.«arxiv-2410.14883».stationaryMeasure`,
  `Papers.«arxiv-2410.14883».stationaryVaccinatedMarginal`,
  `Papers.«arxiv-2410.14883».hasLaw_v_stationaryMeasure`,
  `Papers.«arxiv-2410.14883».tendsto_ctmc_vaccinated_marginal`,
  `Papers.«arxiv-2410.14883».stationaryExpectedVaccinated`: bridge from the CTMC stationary
  distribution to Mathlib's `ProbabilityTheory.binomial`, weak/pointwise convergence of `V(t)`
  marginals to `Binomial(N, ρ / (ρ + θ))`, and closed-form expectation
  `E[V] = N * (ρ / θ) / (1 + ρ / θ) = N * (ρ / (ρ + θ))`.
* `Papers.«arxiv-2410.14883».deterministicR0`,
  `Papers.«arxiv-2410.14883».controlReproductionNumber`,
  `Papers.«arxiv-2410.14883».herdImmunityCriticalCoverage`,
  `Papers.«arxiv-2410.14883».controlReproductionNumber_lt_one_iff`,
  `Papers.«arxiv-2410.14883».boosterVaccinationCriterion_iff`,
  `Papers.«arxiv-2410.14883».herdImmunity_and_boosterCriterion`,
  `Papers.«arxiv-2410.14883».section4_table2_thresholds`: control reproduction number
  `R_c = R_0 (1 - (1 - h) f)`, critical vaccination coverage `f > (R_0 - 1) / (R_0 (1 - h))`,
  booster rate criterion `ρ ≥ (v_c / (N - v_c)) * θ`, and exact rational verification of the nine
  `(R_0, h)` parameter pairs of Table 2 at `N = 100`.
* `Papers.«arxiv-2410.14883».outbreakTailProb_fin_two_default`,
  `Papers.«arxiv-2410.14883».outbreakFactorialMoment_fin_two_default`,
  `Papers.«arxiv-2410.14883».schurDiagBlock_fin_two_default`: exact rational closed-form
  evaluations at `N = 2` on `default : SVIRSRates` (`1/5` and `2/5` for order-1 tail
  probabilities, `1/4` and `1/2` for order-1 factorial moments, and `-8/5` for `B_{2,2}`).
* `Papers.«arxiv-2410.14883».erratum1_levelBlock_upper_not_square`,
  `Papers.«arxiv-2410.14883».erratum1_unrepaired_formula_false`,
  `Papers.«arxiv-2410.14883».erratum2_unrepaired_schur_false`: compiling counterexamples refuting
  the literal un-repaired tail-probability forcing and Schur-complement block formulas.

## Source correspondence

* `Eurocast24LH_DT.tex` (`arXiv:2410.14883v3`):
  - Section 4 (Numerical Results, Table 2): stationary binomial distribution of `V`,
    `E[V] = N (ρ / θ) / (1 + ρ / θ)`, `R_0 = β / (N γ)`, `R_c = R_0 (1 - (1 - h) f)`, critical
    coverage `f > (R_0 - 1) / (R_0 (1 - h))`, booster rate criterion `ρ ≥ (v_c / (N - v_c)) θ`,
    and Table 2 critical thresholds for `R_0 ∈ {1.2, 2.5, 4.2}` and `h ∈ {0.05, 0.1, 0.2}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_14883

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology unitInterval

/-! ### 1. Stationary Binomial Marginal Distribution and Expectation of `V` -/

/-- Long-run probability `p = ρ / (ρ + θ) ∈ [0, 1]` of occupying the vaccine-protected
compartment `V` in the pathogen-free equilibrium. -/
noncomputable def vaccinatedSuccessProb (rates : SVIRSRates) : unitInterval :=
  ⟨rates.ρ / (rates.ρ + rates.θ),
    div_nonneg rates.ρ_nonneg (add_pos rates.ρ_pos rates.θ_pos).le,
    div_le_one_of_le₀ (le_add_of_nonneg_right rates.θ_nonneg) (add_pos rates.ρ_pos rates.θ_pos).le⟩

/-- Definitional expansion of `vaccinatedSuccessProb`. -/
theorem vaccinatedSuccessProb_def (rates : SVIRSRates) :
    (vaccinatedSuccessProb rates : ℝ) = rates.ρ / (rates.ρ + rates.θ) := rfl

/-- Division form `(vaccinatedSuccessProb rates : ℝ) = ρ / (ρ + θ)`. -/
@[simp, grind =]
theorem vaccinatedSuccessProb_coe_eq_div (rates : SVIRSRates) :
    (vaccinatedSuccessProb rates : ℝ) = rates.ρ / (rates.ρ + rates.θ) := rfl

/-- Ratio parameterization `(vaccinatedSuccessProb rates : ℝ) = (ρ / θ) / (1 + ρ / θ)`. -/
theorem vaccinatedSuccessProb_coe_eq_ratio (rates : SVIRSRates) :
    (vaccinatedSuccessProb rates : ℝ) = (rates.ρ / rates.θ) / (1 + rates.ρ / rates.θ) := by
  have hθ : rates.θ ≠ 0 := rates.θ_pos.ne'
  have hsum : rates.ρ + rates.θ ≠ 0 := (add_pos rates.ρ_pos rates.θ_pos).ne'
  have hsum' : rates.θ + rates.ρ ≠ 0 := (add_pos rates.θ_pos rates.ρ_pos).ne'
  rw [vaccinatedSuccessProb_coe_eq_div]
  field_simp
  ring

private lemma one_sub_vaccinatedSuccessProb_coe (rates : SVIRSRates) :
    1 - (vaccinatedSuccessProb rates : ℝ) = rates.θ / (rates.θ + rates.ρ) := by
  have hsum : rates.ρ + rates.θ ≠ 0 := (add_pos rates.ρ_pos rates.θ_pos).ne'
  have hsum' : rates.θ + rates.ρ ≠ 0 := (add_pos rates.θ_pos rates.ρ_pos).ne'
  rw [vaccinatedSuccessProb_coe_eq_div]
  field_simp
  ring

/-- Stationary probability measure on `SVIRSState N` induced by `stationaryDist N rates`. -/
noncomputable def stationaryMeasure (N : ℕ) (rates : SVIRSRates) : Measure (SVIRSState N) :=
  ∑ x : SVIRSState N, ENNReal.ofReal (stationaryDist N rates x) • Measure.dirac x

/-- Definitional expansion of `stationaryMeasure`. -/
theorem stationaryMeasure_def (N : ℕ) (rates : SVIRSRates) :
    stationaryMeasure N rates =
      ∑ x : SVIRSState N, ENNReal.ofReal (stationaryDist N rates x) • Measure.dirac x := rfl

/-- Singleton evaluation of `stationaryMeasure N rates` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem stationaryMeasure_apply_singleton (N : ℕ) (rates : SVIRSRates) (x : SVIRSState N) :
    stationaryMeasure N rates {x} = ENNReal.ofReal (stationaryDist N rates x) := by
  rw [stationaryMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.singleton x)]
  refine (tsum_eq_single x fun y hyx ↦ ?_).trans (by simp)
  simp [hyx.symm]

/-- Real-valued singleton evaluation of `stationaryMeasure N rates`. -/
@[simp, grind =]
theorem stationaryMeasure_real_singleton (N : ℕ) (rates : SVIRSRates) (x : SVIRSState N) :
    (stationaryMeasure N rates).real {x} = stationaryDist N rates x := by
  rw [MeasureTheory.measureReal_def, stationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (stationaryDist_nonneg N rates x)]

/-- `stationaryMeasure N rates` is a probability measure on `SVIRSState N`. -/
instance isProbabilityMeasure_stationaryMeasure (N : ℕ) (rates : SVIRSRates) :
    IsProbabilityMeasure (stationaryMeasure N rates) where
  measure_univ := by
    rw [stationaryMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    simp only [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ stationaryDist_nonneg N rates x),
      sum_stationaryDist, ENNReal.ofReal_one]

/-- Stationary marginal probability mass of observing `v` vaccine-protected individuals. -/
noncomputable def stationaryVaccinatedMarginal (N : ℕ) (rates : SVIRSRates) (v : ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : SVIRSState N ↦ x.v = v), stationaryDist N rates x

/-- Definitional expansion of `stationaryVaccinatedMarginal`. -/
theorem stationaryVaccinatedMarginal_def (N : ℕ) (rates : SVIRSRates) (v : ℕ) :
    stationaryVaccinatedMarginal N rates v =
      ∑ x ∈ Finset.univ.filter (fun x : SVIRSState N ↦ x.v = v), stationaryDist N rates x := rfl

/-- The stationary marginal distribution of the vaccinated compartment `V` equals
`ProbabilityTheory.binomial N (vaccinatedSuccessProb rates)` at every `v : ℕ`. -/
theorem stationaryVaccinatedMarginal_eq_binomial (N : ℕ) (rates : SVIRSRates) (v : ℕ) :
    stationaryVaccinatedMarginal N rates v =
      (ProbabilityTheory.binomial N (vaccinatedSuccessProb rates)).real {v} := by
  rw [stationaryVaccinatedMarginal_def, ProbabilityTheory.binomial_real_singleton,
    one_sub_vaccinatedSuccessProb_coe, vaccinatedSuccessProb_coe_eq_div]
  by_cases hv : v ≤ N
  · let s : Fin (N + 1) := ⟨N - v, by omega⟩
    let x₀ : SVIRSState N := absorbingStateOfSusceptible N s
    have hx₀_s : x₀.s = N - v := rfl
    have hx₀_v : x₀.v = v := by simp [x₀, s]; omega
    have hx₀_mem : x₀ ∈ Finset.univ.filter (fun x : SVIRSState N ↦ x.v = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_v⟩
    rw [← Finset.add_sum_erase _ (stationaryDist N rates) hx₀_mem]
    have hrest : ∑ x ∈ (Finset.univ.filter (fun x : SVIRSState N ↦ x.v = v)).erase x₀,
        stationaryDist N rates x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      have hxv : x.v = v := (Finset.mem_filter.mp hmem).2
      refine stationaryDist_eq_zero_of_not_mem_absorbingSet N rates fun hxabs ↦ hne ?_
      have hx' := (mem_absorbingSet_iff x).mp hxabs
      have hx_sv := hx'.2
      exact SVIRSState.ext hx'.1 (by omega) (hxv.trans hx₀_v.symm)
    rw [hrest, add_zero, stationaryDist_apply_absorbingStateOfSusceptible,
      stationarySusceptibleProb_def]
    simp only [s, Nat.choose_symm hv, show N - (N - v) = v by omega]
    ring
  · have hemp : Finset.univ.filter (fun x : SVIRSState N ↦ x.v = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hxv
      have := x.v_le
      omega
    rw [hemp, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]

/-- Under `stationaryMeasure N rates`, the vaccine-protected compartment count `SVIRSState.v` has
law `ProbabilityTheory.binomial N (vaccinatedSuccessProb rates)`. -/
theorem hasLaw_v_stationaryMeasure (N : ℕ) (rates : SVIRSRates) :
    ProbabilityTheory.HasLaw SVIRSState.v
      (ProbabilityTheory.binomial N (vaccinatedSuccessProb rates))
      (stationaryMeasure N rates) where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := by
    refine Measure.ext_of_singleton fun v ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton v),
      stationaryMeasure_def, ← Measure.sum_fintype,
      Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
    have hdirac : ∀ x : SVIRSState N,
        (ENNReal.ofReal (stationaryDist N rates x) • Measure.dirac x)
          (SVIRSState.v ⁻¹' {v}) =
          if x.v = v then ENNReal.ofReal (stationaryDist N rates x) else 0 := by
      intro x
      rw [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' x MeasurableSet.of_discrete]
      by_cases hxv : x.v = v <;> simp [hxv]
    simp_rw [hdirac, ← Finset.sum_filter,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ stationaryDist_nonneg N rates x),
      ← stationaryVaccinatedMarginal_def, stationaryVaccinatedMarginal_eq_binomial,
      MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Long-run marginal distribution of the vaccine-protected compartment `V(t)`: for any
`v : Fin (N + 1)` and initial probability distribution `μ`, `P(V(t) = v)` converges to
`(ProbabilityTheory.binomial N (vaccinatedSuccessProb rates)).real {v.1}` as `t → ∞`. -/
theorem tendsto_ctmc_vaccinated_marginal (N : ℕ) (rates : SVIRSRates)
    {μ : SVIRSState N → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (v : Fin (N + 1)) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∑ x ∈ Finset.univ.filter (fun x : SVIRSState N ↦ x.v = v.1),
        (μ ᵥ* NormedSpace.exp (t • svirsGenerator N rates)) x)
      Filter.atTop
      (nhds ((ProbabilityTheory.binomial N (vaccinatedSuccessProb rates)).real {v.1})) := by
  rw [← stationaryVaccinatedMarginal_eq_binomial N rates v.1, stationaryVaccinatedMarginal_def]
  exact tendsto_finsetSum (Finset.univ.filter (fun x : SVIRSState N ↦ x.v = v.1))
    fun x _ ↦ tendsto_exp_smul_svirsGenerator_apply N rates hμ x

/-- Stationary expected number of vaccine-protected individuals `E[V]` under
`stationaryMeasure N rates`. -/
noncomputable def stationaryExpectedVaccinated (N : ℕ) (rates : SVIRSRates) : ℝ :=
  ∫ x, (x.v : ℝ) ∂stationaryMeasure N rates

/-- Definitional expansion of `stationaryExpectedVaccinated`. -/
theorem stationaryExpectedVaccinated_def (N : ℕ) (rates : SVIRSRates) :
    stationaryExpectedVaccinated N rates = ∫ x, (x.v : ℝ) ∂stationaryMeasure N rates := rfl

/-- Stationary expectation `E[V] = N * (ρ / (ρ + θ))` of the vaccine-protected compartment. -/
theorem stationaryExpectedVaccinated_eq_div (N : ℕ) (rates : SVIRSRates) :
    stationaryExpectedVaccinated N rates = (N : ℝ) * (rates.ρ / (rates.ρ + rates.θ)) := by
  have hlaw : ProbabilityTheory.HasLaw (fun x : SVIRSState N ↦ (x.v : ℝ))
      ((ProbabilityTheory.binomial N (vaccinatedSuccessProb rates)).map (Nat.cast : ℕ → ℝ))
      (stationaryMeasure N rates) :=
    (ProbabilityTheory.hasLaw_map Measurable.of_discrete.aemeasurable).comp
      (hasLaw_v_stationaryMeasure N rates)
  rw [stationaryExpectedVaccinated_def, ProbabilityTheory.integral_of_hasLaw_binomial hlaw,
    vaccinatedSuccessProb_coe_eq_div, mul_comm]

/-- Ratio parameterization `E[V] = N * ((ρ / θ) / (1 + ρ / θ))` of the stationary expectation
of vaccine-protected individuals. -/
theorem stationaryExpectedVaccinated_eq_ratio (N : ℕ) (rates : SVIRSRates) :
    stationaryExpectedVaccinated N rates =
      (N : ℝ) * ((rates.ρ / rates.θ) / (1 + rates.ρ / rates.θ)) := by
  rw [stationaryExpectedVaccinated_eq_div, ← vaccinatedSuccessProb_coe_eq_div,
    vaccinatedSuccessProb_coe_eq_ratio]

/-! ### 2. Herd Immunity Thresholds, Booster Criterion, and Table 2 Verification -/

/-- Basic reproduction number `R_0 = β / (N * γ)` of the corresponding deterministic SVIRS
model. -/
noncomputable def deterministicR0 (N : ℕ) (rates : SVIRSRates) : ℝ :=
  rates.β / ((N : ℝ) * rates.γ)

/-- Definitional expansion of `deterministicR0`. -/
theorem deterministicR0_def (N : ℕ) (rates : SVIRSRates) :
    deterministicR0 N rates = rates.β / ((N : ℝ) * rates.γ) := rfl

/-- Nonnegativity of `deterministicR0 N rates`. -/
theorem deterministicR0_nonneg (N : ℕ) (rates : SVIRSRates) : 0 ≤ deterministicR0 N rates :=
  div_nonneg rates.β_nonneg (mul_nonneg (Nat.cast_nonneg N) rates.γ_nonneg)

/-- Control reproduction number `R_c = R_0 * (1 - (1 - h) * f)` under vaccine failure
probability `h` and vaccinated population fraction `f`. -/
noncomputable def controlReproductionNumber (R₀ h f : ℝ) : ℝ :=
  R₀ * (1 - (1 - h) * f)

/-- Definitional expansion of `controlReproductionNumber`. -/
theorem controlReproductionNumber_def (R₀ h f : ℝ) :
    controlReproductionNumber R₀ h f = R₀ * (1 - (1 - h) * f) := rfl

/-- Critical vaccination coverage threshold `f_c = (R_0 - 1) / (R_0 * (1 - h))` required to
reduce the control reproduction number below `1`. -/
noncomputable def herdImmunityCriticalCoverage (R₀ h : ℝ) : ℝ :=
  (R₀ - 1) / (R₀ * (1 - h))

/-- Definitional expansion of `herdImmunityCriticalCoverage`. -/
theorem herdImmunityCriticalCoverage_def (R₀ h : ℝ) :
    herdImmunityCriticalCoverage R₀ h = (R₀ - 1) / (R₀ * (1 - h)) := rfl

/-- Equivalent quotient form `(1 - 1 / R_0) / (1 - h)` of `herdImmunityCriticalCoverage` for
`R_0 ≠ 0`. -/
theorem herdImmunityCriticalCoverage_eq_one_sub_inv {R₀ : ℝ} (hR₀ : R₀ ≠ 0) (h : ℝ) :
    herdImmunityCriticalCoverage R₀ h = (1 - 1 / R₀) / (1 - h) := by
  rw [herdImmunityCriticalCoverage_def]
  field_simp

/-- Herd immunity threshold equivalence: for `0 < R_0` and `h < 1`, the control reproduction
number satisfies `R_c < 1` iff the vaccinated fraction exceeds `herdImmunityCriticalCoverage R_0 h`.
-/
theorem controlReproductionNumber_lt_one_iff {R₀ h f : ℝ} (hR₀ : 0 < R₀) (hh : h < 1) :
    controlReproductionNumber R₀ h f < 1 ↔ herdImmunityCriticalCoverage R₀ h < f := by
  have h1h : 0 < 1 - h := sub_pos.mpr hh
  have hden : 0 < R₀ * (1 - h) := mul_pos hR₀ h1h
  rw [controlReproductionNumber_def, herdImmunityCriticalCoverage_def, div_lt_iff₀ hden]
  constructor <;> intro hlt <;> nlinarith

/-- Perfect-vaccine specialization (`h = 0`): for `0 < R_0`, `R_c < 1` iff `1 - 1 / R_0 < f`. -/
theorem perfectVaccine_controlReproductionNumber_lt_one_iff {R₀ f : ℝ} (hR₀ : 0 < R₀) :
    controlReproductionNumber R₀ 0 f < 1 ↔ 1 - 1 / R₀ < f := by
  rw [controlReproductionNumber_lt_one_iff hR₀ zero_lt_one,
    herdImmunityCriticalCoverage_eq_one_sub_inv hR₀.ne' 0, sub_zero, div_one]

/-- Booster vaccination rate criterion: for `0 < N` and `0 ≤ v_c < N`, the stationary expected
vaccinated population satisfies `v_c ≤ E[V]` iff `ρ ≥ (v_c / (N - v_c)) * θ`. -/
theorem boosterVaccinationCriterion_iff (N : ℕ) (rates : SVIRSRates) (hN : 0 < N)
    {v_c : ℝ} (hv0 : 0 ≤ v_c) (hvN : v_c < N) :
    v_c ≤ stationaryExpectedVaccinated N rates ↔
      (v_c / ((N : ℝ) - v_c)) * rates.θ ≤ rates.ρ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNv_pos : 0 < (N : ℝ) - v_c := sub_pos.mpr hvN
  have hsum_pos : 0 < rates.ρ + rates.θ := add_pos rates.ρ_pos rates.θ_pos
  have hv_nn : 0 ≤ v_c * rates.θ := mul_nonneg hv0 rates.θ_nonneg
  rw [stationaryExpectedVaccinated_eq_div, ← mul_div_assoc, le_div_iff₀ hsum_pos,
    div_mul_eq_mul_div, div_le_iff₀ hNv_pos]
  constructor <;> intro h <;> nlinarith [hN_pos, hv_nn]

/-- Ratio form of the booster vaccination rate criterion: for `0 < N` and `0 < v_c < N`,
`v_c ≤ E[V]` iff `θ / ρ ≤ (N - v_c) / v_c`. -/
theorem boosterVaccinationCriterion_ratio_iff (N : ℕ) (rates : SVIRSRates) (hN : 0 < N)
    {v_c : ℝ} (hv0 : 0 < v_c) (hvN : v_c < N) :
    v_c ≤ stationaryExpectedVaccinated N rates ↔
      rates.θ / rates.ρ ≤ ((N : ℝ) - v_c) / v_c := by
  have hNv_pos : 0 < (N : ℝ) - v_c := sub_pos.mpr hvN
  rw [boosterVaccinationCriterion_iff N rates hN hv0.le hvN, div_mul_eq_mul_div,
    div_le_iff₀ hNv_pos, div_le_div_iff₀ rates.ρ_pos hv0]
  constructor <;> intro h <;> linarith

/-- Combined herd-immunity and booster-rate design criterion: whenever vaccine failure `h < 1`,
coverage `f ≥ 0` exceeds the critical threshold `herdImmunityCriticalCoverage R_0 h` with target
vaccinated count `v_c = N * f < N`, and the booster rate satisfies `ρ ≥ (v_c / (N - v_c)) * θ`,
both `R_c < 1` and `v_c ≤ E[V]` hold simultaneously. -/
theorem herdImmunity_and_boosterCriterion (N : ℕ) (hN : 0 < N) (rates : SVIRSRates)
    (hh : rates.h < 1) {f v_c : ℝ} (hf0 : 0 ≤ f)
    (hcov : herdImmunityCriticalCoverage (deterministicR0 N rates) rates.h < f)
    (hv_def : v_c = (N : ℝ) * f) (hvN : v_c < N)
    (hρ : (v_c / ((N : ℝ) - v_c)) * rates.θ ≤ rates.ρ) :
    controlReproductionNumber (deterministicR0 N rates) rates.h f < 1 ∧
      v_c ≤ stationaryExpectedVaccinated N rates := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hv0 : 0 ≤ v_c := hv_def ▸ mul_nonneg hN_pos.le hf0
  refine ⟨?_, (boosterVaccinationCriterion_iff N rates hN hv0 hvN).mpr hρ⟩
  rcases eq_or_lt_of_le (deterministicR0_nonneg N rates) with hR₀ | hR₀
  · rw [← hR₀, controlReproductionNumber_def, zero_mul]
    exact zero_lt_one
  · exact (controlReproductionNumber_lt_one_iff hR₀ hh).mpr hcov

/-- Exact rational verification of the nine benchmark `(R_0, h)` threshold pairs at
population size `N = 100` (`R_0 ∈ {6/5, 5/2, 21/5}` and `h ∈ {1/20, 1/10, 1/5}`): verifies exact
critical vaccinated counts `100 * f_c`, exact critical ratios
`(100 - 100 f_c) / (100 f_c)`, integer target vaccinated counts
`v_c ∈ {18, 19, 21, 64, 67, 75, 81, 85, 96}`, and strict herd immunity `R_c < 1` at the
stationary expectation whenever `θ / ρ` meets the corresponding threshold
`{4.55, 4.26, 3.76, 0.56, 0.49, 0.32, 0.23, 0.17, 0.04}`. -/
theorem section4_table2_thresholds :
    let table : List (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
      [ (6 / 5, 1 / 20, 1000 / 57, 47 / 10, 18, 91 / 20),
        (6 / 5, 1 / 10, 500 / 27, 22 / 5, 19, 213 / 50),
        (6 / 5, 1 / 5, 125 / 6, 19 / 5, 21, 94 / 25),
        (5 / 2, 1 / 20, 1200 / 19, 7 / 12, 64, 14 / 25),
        (5 / 2, 1 / 10, 200 / 3, 1 / 2, 67, 49 / 100),
        (5 / 2, 1 / 5, 75, 1 / 3, 75, 8 / 25),
        (21 / 5, 1 / 20, 32000 / 399, 79 / 320, 81, 23 / 100),
        (21 / 5, 1 / 10, 16000 / 189, 29 / 160, 85, 17 / 100),
        (21 / 5, 1 / 5, 2000 / 21, 1 / 20, 96, 1 / 25) ]
    ∀ entry ∈ table,
      100 * herdImmunityCriticalCoverage entry.1 entry.2.1 = entry.2.2.1 ∧
        (100 - entry.2.2.1) / entry.2.2.1 = entry.2.2.2.1 ∧
        entry.2.2.1 ≤ entry.2.2.2.2.1 ∧
        entry.2.2.2.2.2 ≤ (100 - entry.2.2.2.2.1) / entry.2.2.2.2.1 ∧
        entry.2.2.2.2.2 < entry.2.2.2.1 := by
  intro table entry hentry
  dsimp only [table] at hentry
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [herdImmunityCriticalCoverage_def]

/-! ### 3. Exact `N = 2` Benchmark Evaluations and Compiling Source Discrepancy Counterexamples -/

/-- Uniformization clock rate `Λ = 5` strictly dominating all state sojourn rates for `N = 2`
and `default : SVIRSRates` (`β = 1, h = 0, γ = 1, ε = 1, ρ = 1, θ = 1`). -/
noncomputable def defaultFinTwoUnifRate : ℝ := 5

/-- Definitional expansion of `defaultFinTwoUnifRate`. -/
theorem defaultFinTwoUnifRate_def : defaultFinTwoUnifRate = 5 := rfl

/-- Strict uniformization bound `sojournRate default x < defaultFinTwoUnifRate` for all
`x : SVIRSState 2`. -/
theorem sojournRate_lt_defaultFinTwoUnifRate (x : SVIRSState 2) :
    sojournRate default x < defaultFinTwoUnifRate := by
  have hsum : (x.i : ℝ) + x.s + x.v + x.r = 2 := by exact_mod_cast x.sum_add_r
  have hi : (0 : ℝ) ≤ x.i := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ x.s := Nat.cast_nonneg _
  have hv : (0 : ℝ) ≤ x.v := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ x.r := Nat.cast_nonneg _
  have his : (x.i : ℝ) * x.s ≤ 1 := by nlinarith [sq_nonneg ((x.i : ℝ) - x.s)]
  rw [defaultFinTwoUnifRate_def, sojournRate_def]
  change (1 : ℝ) * x.i * (x.s + 0 * x.v) + 1 * x.i + 1 * x.s + 1 * x.v + 1 * x.r < 5
  linarith

private lemma default_rates_eq :
    (default : SVIRSRates) =
      ⟨1, 0, 1, 1, 1, 1, zero_le_one, le_rfl, zero_le_one,
        zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩ := rfl

/-- Exact rational closed-form order-1 tail probabilities `x_{(i,s,v)}^1` on `(N = 2, default)`:
`x_{(1,1,0)}^1 = 2 / 5` and `x_{(1,0,1)}^1 = x_{(1,0,0)}^1 = x_{(2,0,0)}^1 = 1 / 5`. -/
theorem outbreakTailProb_fin_two_default (Λ : ℝ)
    (hbound : ∀ x : SVIRSState 2, sojournRate default x < Λ) :
    outbreakTailProb 2 default Λ hbound ⟨1, 1, 0, by omega⟩ 1 = 2 / 5 ∧
      outbreakTailProb 2 default Λ hbound ⟨1, 0, 1, by omega⟩ 1 = 1 / 5 ∧
      outbreakTailProb 2 default Λ hbound ⟨1, 0, 0, by omega⟩ 1 = 1 / 5 ∧
      outbreakTailProb 2 default Λ hbound ⟨2, 0, 0, by omega⟩ 1 = 1 / 5 := by
  let x110 : SVIRSState 2 := ⟨1, 1, 0, by omega⟩
  let x101 : SVIRSState 2 := ⟨1, 0, 1, by omega⟩
  let x100 : SVIRSState 2 := ⟨1, 0, 0, by omega⟩
  let x200 : SVIRSState 2 := ⟨2, 0, 0, by omega⟩
  have h110 :=
    outbreakTailProb_firstStep 2 default Λ hbound (x := x110) (k := 1) (by decide) (by decide)
  have h101 :=
    outbreakTailProb_firstStep 2 default Λ hbound (x := x101) (k := 1) (by decide) (by decide)
  have h100 :=
    outbreakTailProb_firstStep 2 default Λ hbound (x := x100) (k := 1) (by decide) (by decide)
  have h200 :=
    outbreakTailProb_firstStep 2 default Λ hbound (x := x200) (k := 1) (by decide) (by decide)
  have hs101 : ∀ hle, (⟨x110.i, x110.s - 1, x110.v + 1, hle⟩ : SVIRSState 2) = x101 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hs110a : ∀ hle, (⟨x101.i, x101.s + 1, x101.v - 1, hle⟩ : SVIRSState 2) = x110 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hs110b : ∀ hle, (⟨x100.i, x100.s + 1, x100.v, hle⟩ : SVIRSState 2) = x110 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hs100 : ∀ hle, (⟨x200.i - 1, x200.s, x200.v, hle⟩ : SVIRSState 2) = x100 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hz110 : ∀ hle,
      outbreakTailProb 2 default Λ hbound ⟨x110.i - 1, x110.s, x110.v, hle⟩ 1 = 0 :=
    fun _ ↦ outbreakTailProb_of_i_eq_zero 2 default Λ hbound rfl (by decide)
  have hz101 : ∀ hle,
      outbreakTailProb 2 default Λ hbound ⟨x101.i - 1, x101.s, x101.v, hle⟩ 1 = 0 :=
    fun _ ↦ outbreakTailProb_of_i_eq_zero 2 default Λ hbound rfl (by decide)
  have hz100 : ∀ hle,
      outbreakTailProb 2 default Λ hbound ⟨x100.i - 1, x100.s, x100.v, hle⟩ 1 = 0 :=
    fun _ ↦ outbreakTailProb_of_i_eq_zero 2 default Λ hbound rfl (by decide)
  have hbase : ∀ hle,
      outbreakTailProb 2 default Λ hbound ⟨x110.i + 1, x110.s - 1, x110.v, hle⟩ (1 - 1) = 1 :=
    fun _ ↦ outbreakTailProb_zero 2 default Λ hbound _
  have hq110 : sojournRate default x110 = 3 := by
    norm_num [sojournRate_def, SVIRSState.r_def, default_rates_eq, x110]
  have hq101 : sojournRate default x101 = 2 := by
    norm_num [sojournRate_def, SVIRSState.r_def, default_rates_eq, x101]
  have hq100 : sojournRate default x100 = 2 := by
    norm_num [sojournRate_def, SVIRSState.r_def, default_rates_eq, x100]
  have hq200 : sojournRate default x200 = 2 := by
    norm_num [sojournRate_def, SVIRSState.r_def, default_rates_eq, x200]
  have hr100 : (x100.r : ℝ) = 1 := by norm_num [SVIRSState.r_def, x100]
  have hβ : (default : SVIRSRates).β = 1 := rfl
  have hh : (default : SVIRSRates).h = 0 := rfl
  have hγ : (default : SVIRSRates).γ = 1 := rfl
  have hε : (default : SVIRSRates).ε = 1 := rfl
  have hρ : (default : SVIRSRates).ρ = 1 := rfl
  have hθ : (default : SVIRSRates).θ = 1 := rfl
  simp only [hs101, hs110a, hs110b, hs100, hz110, hz101, hz100, hbase,
    hq110, hq101, hq100, hq200, hr100, hβ, hh, hγ, hε, hρ, hθ] at h110 h101 h100 h200
  norm_num at h110 h101 h100 h200
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact rational closed-form order-1 factorial moments `m_{(i,s,v)}^1` on `(N = 2, default)`:
`m_{(1,1,0)}^1 = 1 / 2` and `m_{(1,0,1)}^1 = m_{(1,0,0)}^1 = m_{(2,0,0)}^1 = 1 / 4`. -/
theorem outbreakFactorialMoment_fin_two_default (Λ : ℝ)
    (hbound : ∀ x : SVIRSState 2, sojournRate default x < Λ) :
    outbreakFactorialMoment 2 default Λ hbound ⟨1, 1, 0, by omega⟩ 1 = 1 / 2 ∧
      outbreakFactorialMoment 2 default Λ hbound ⟨1, 0, 1, by omega⟩ 1 = 1 / 4 ∧
      outbreakFactorialMoment 2 default Λ hbound ⟨1, 0, 0, by omega⟩ 1 = 1 / 4 ∧
      outbreakFactorialMoment 2 default Λ hbound ⟨2, 0, 0, by omega⟩ 1 = 1 / 4 := by
  let x110 : SVIRSState 2 := ⟨1, 1, 0, by omega⟩
  let x101 : SVIRSState 2 := ⟨1, 0, 1, by omega⟩
  let x100 : SVIRSState 2 := ⟨1, 0, 0, by omega⟩
  let x200 : SVIRSState 2 := ⟨2, 0, 0, by omega⟩
  have h110 := outbreakFactorialMoment_firstStep 2 default Λ hbound
    (x := x110) (k := 1) (by decide) (by decide)
  have h101 := outbreakFactorialMoment_firstStep 2 default Λ hbound
    (x := x101) (k := 1) (by decide) (by decide)
  have h100 := outbreakFactorialMoment_firstStep 2 default Λ hbound
    (x := x100) (k := 1) (by decide) (by decide)
  have h200 := outbreakFactorialMoment_firstStep 2 default Λ hbound
    (x := x200) (k := 1) (by decide) (by decide)
  have hs101 : ∀ hle, (⟨x110.i, x110.s - 1, x110.v + 1, hle⟩ : SVIRSState 2) = x101 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hs110a : ∀ hle, (⟨x101.i, x101.s + 1, x101.v - 1, hle⟩ : SVIRSState 2) = x110 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hs110b : ∀ hle, (⟨x100.i, x100.s + 1, x100.v, hle⟩ : SVIRSState 2) = x110 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hs100 : ∀ hle, (⟨x200.i - 1, x200.s, x200.v, hle⟩ : SVIRSState 2) = x100 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hs200 : ∀ hle, (⟨x110.i + 1, x110.s - 1, x110.v, hle⟩ : SVIRSState 2) = x200 :=
    fun _ ↦ SVIRSState.ext rfl rfl rfl
  have hz110 : ∀ hle,
      outbreakFactorialMoment 2 default Λ hbound ⟨x110.i - 1, x110.s, x110.v, hle⟩ 1 = 0 :=
    fun _ ↦ outbreakFactorialMoment_of_i_eq_zero 2 default Λ hbound rfl (by decide)
  have hz101 : ∀ hle,
      outbreakFactorialMoment 2 default Λ hbound ⟨x101.i - 1, x101.s, x101.v, hle⟩ 1 = 0 :=
    fun _ ↦ outbreakFactorialMoment_of_i_eq_zero 2 default Λ hbound rfl (by decide)
  have hz100 : ∀ hle,
      outbreakFactorialMoment 2 default Λ hbound ⟨x100.i - 1, x100.s, x100.v, hle⟩ 1 = 0 :=
    fun _ ↦ outbreakFactorialMoment_of_i_eq_zero 2 default Λ hbound rfl (by decide)
  have hbase : outbreakFactorialMoment 2 default Λ hbound x200 (1 - 1) = 1 :=
    outbreakFactorialMoment_zero 2 default Λ hbound _
  have hq110 : sojournRate default x110 = 3 := by
    norm_num [sojournRate_def, SVIRSState.r_def, default_rates_eq, x110]
  have hq101 : sojournRate default x101 = 2 := by
    norm_num [sojournRate_def, SVIRSState.r_def, default_rates_eq, x101]
  have hq100 : sojournRate default x100 = 2 := by
    norm_num [sojournRate_def, SVIRSState.r_def, default_rates_eq, x100]
  have hq200 : sojournRate default x200 = 2 := by
    norm_num [sojournRate_def, SVIRSState.r_def, default_rates_eq, x200]
  have hr100 : (x100.r : ℝ) = 1 := by norm_num [SVIRSState.r_def, x100]
  have hβ : (default : SVIRSRates).β = 1 := rfl
  have hh : (default : SVIRSRates).h = 0 := rfl
  have hγ : (default : SVIRSRates).γ = 1 := rfl
  have hε : (default : SVIRSRates).ε = 1 := rfl
  have hρ : (default : SVIRSRates).ρ = 1 := rfl
  have hθ : (default : SVIRSRates).θ = 1 := rfl
  simp only [hs101, hs110a, hs110b, hs100, hs200, hz110, hz101, hz100, hbase,
    hq110, hq101, hq100, hq200, hr100, hβ, hh, hγ, hε, hρ, hθ] at h110 h101 h100 h200
  norm_num at h110 h101 h100 h200
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma svirsLevel_fin_two_one_cases (y : SVIRSLevel 2 ⟨1, by omega⟩) :
    y = ⟨0, 0, by decide⟩ ∨ y = ⟨0, 1, by decide⟩ ∨ y = ⟨1, 0, by decide⟩ := by
  rcases y with ⟨s, v, hle⟩
  dsimp only at hle
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl | rfl
  · have hv : v = 0 ∨ v = 1 := by omega
    rcases hv with rfl | rfl
    · left; rfl
    · right; left; rfl
  · have hv : v = 0 := by omega
    subst hv
    right; right; rfl

private abbrev finTwoOne : Fin 3 := ⟨1, by omega⟩
private abbrev finTwoTwo : Fin 3 := ⟨2, by omega⟩

private lemma schurDiagBlock_fin_two_one_inv_mulVec :
    let u12 : SVIRSLevel 2 finTwoOne → ℝ :=
      levelBlock 2 default finTwoOne finTwoTwo *ᵥ fun _ ↦ 1
    let w12 : SVIRSLevel 2 finTwoOne → ℝ := fun y ↦ if y.s = 1 then -2 / 5 else -1 / 5
    (schurDiagBlock 2 default finTwoOne)⁻¹ *ᵥ u12 = w12 ∧
      (-(levelBlock 2 default finTwoOne finTwoOne))⁻¹ *ᵥ u12 = -w12 := by
  intro u12 w12
  have hmul : schurDiagBlock 2 default finTwoOne *ᵥ w12 = u12 := by
    ext y
    dsimp only [u12]
    rw [schurDiagBlock_one 2 default (by omega), levelBlock_diag_mulVec_apply,
      @levelBlock_upper_mulVec_apply 2 default finTwoOne (by decide)]
    rcases svirsLevel_fin_two_one_cases y with rfl | rfl | rfl <;>
      simp [sojournRate_def, SVIRSState.r_def, w12, default_rates_eq] <;> norm_num
  have hunit1 : IsUnit (schurDiagBlock 2 default finTwoOne) :=
    isUnit_schurDiagBlock 2 default finTwoOne (by decide)
  have hdet1 : IsUnit (schurDiagBlock 2 default finTwoOne).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit1
  have hinv1 : (schurDiagBlock 2 default finTwoOne)⁻¹ *ᵥ u12 = w12 := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet1, Matrix.one_mulVec]
  have hmul_neg : (-levelBlock 2 default finTwoOne finTwoOne) *ᵥ (-w12) = u12 := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, ← schurDiagBlock_one 2 default (by omega),
      hmul]
  have hunit2 : IsUnit (-levelBlock 2 default finTwoOne finTwoOne) :=
    isUnit_neg_levelBlock default finTwoOne (by decide)
  have hdet2 : IsUnit (-levelBlock 2 default finTwoOne finTwoOne).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit2
  have hinv2 : (-(levelBlock 2 default finTwoOne finTwoOne))⁻¹ *ᵥ u12 = -w12 := by
    rw [← hmul_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet2, Matrix.one_mulVec]
  exact ⟨hinv1, hinv2⟩

private lemma fin_two_schur_coupling_entry :
    let y₀ : SVIRSLevel 2 finTwoTwo := ⟨0, 0, by omega⟩
    (levelBlock 2 default finTwoTwo finTwoOne *
      (schurDiagBlock 2 default finTwoOne)⁻¹ *
      levelBlock 2 default finTwoOne finTwoTwo) y₀ y₀ = -2 / 5 := by
  intro y₀
  have hcol : (levelBlock 2 default finTwoOne finTwoTwo *ᵥ fun _ ↦ (1 : ℝ)) =
      fun z ↦ levelBlock 2 default finTwoOne finTwoTwo z y₀ := by
    ext z
    rw [Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ y₀, mul_one]
  have hmul : (levelBlock 2 default finTwoTwo finTwoOne *
      (schurDiagBlock 2 default finTwoOne)⁻¹ *
      levelBlock 2 default finTwoOne finTwoTwo) y₀ y₀ =
      (levelBlock 2 default finTwoTwo finTwoOne *ᵥ
        ((schurDiagBlock 2 default finTwoOne)⁻¹ *ᵥ
          (levelBlock 2 default finTwoOne finTwoTwo *ᵥ fun _ ↦ 1))) y₀ := by
    have hrhs : (levelBlock 2 default finTwoTwo finTwoOne *ᵥ
        ((schurDiagBlock 2 default finTwoOne)⁻¹ *ᵥ
          (levelBlock 2 default finTwoOne finTwoTwo *ᵥ fun _ ↦ 1))) y₀ =
        ((levelBlock 2 default finTwoTwo finTwoOne *
          (schurDiagBlock 2 default finTwoOne)⁻¹ *
          levelBlock 2 default finTwoOne finTwoTwo) *ᵥ fun _ ↦ (1 : ℝ)) y₀ := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hrhs, Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ y₀, mul_one]
  rw [hmul, schurDiagBlock_fin_two_one_inv_mulVec.1]
  change (levelBlock 2 default finTwoTwo ⟨2 - 1, by omega⟩ *ᵥ
    fun y ↦ if y.s = 1 then -2 / 5 else -1 / 5) y₀ = -2 / 5
  rw [@levelBlock_lower_mulVec_apply 2 default finTwoTwo (by decide)]
  simp [default_rates_eq]
  norm_num

/-- Exact rational closed-form evaluation of the repaired Schur complement diagonal block
`schurDiagBlock 2 default ⟨2, by omega⟩` at the unique top-level state `⟨0, 0, by omega⟩`:
`B_{2,2} = A_{2,2} - A_{2,1} B_{1,1}⁻¹ A_{1,2} = -2 - (-2 / 5) = -8 / 5`. -/
theorem schurDiagBlock_fin_two_default :
    schurDiagBlock 2 default ⟨2, by omega⟩ ⟨0, 0, by omega⟩ ⟨0, 0, by omega⟩ = -8 / 5 := by
  rw [schurDiagBlock_add_two 2 default 0 (by omega)]
  simp only [Matrix.sub_apply]
  rw [levelBlock_N_N_eq 2 default ⟨0, 0, by omega⟩ ⟨0, 0, by omega⟩, fin_two_schur_coupling_entry]
  simp [default_rates_eq]
  norm_num

/-- Source erratum 1 (part 1): the upper level block `A_{1,2}` at `N = 2` is a `3 × 1`
rectangular matrix (`Fintype.card (SVIRSLevel 2 1) = 3 ≠ 1 = Fintype.card (SVIRSLevel 2 2)`) and
admits no right inverse `R` satisfying `levelBlock 2 default 1 2 * R = 1`. -/
theorem erratum1_levelBlock_upper_not_square :
    Fintype.card (SVIRSLevel 2 ⟨1, by omega⟩) = 3 ∧
      Fintype.card (SVIRSLevel 2 ⟨2, by omega⟩) = 1 ∧
      ¬ ∃ R : Matrix (SVIRSLevel 2 ⟨2, by omega⟩) (SVIRSLevel 2 ⟨1, by omega⟩) ℝ,
        levelBlock 2 default ⟨1, by omega⟩ ⟨2, by omega⟩ * R = 1 := by
  refine ⟨by rw [card_svirsLevel]; norm_num, by rw [card_svirsLevel]; norm_num, ?_⟩
  rintro ⟨R, hR⟩
  let y₀ : SVIRSLevel 2 finTwoOne := ⟨0, 0, by omega⟩
  have hmul : (levelBlock 2 default finTwoOne finTwoTwo * R) y₀ y₀ = 0 := by
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ ⟨0, 0, by omega⟩, levelBlock_apply]
    have hzero : svirsRate default (levelToState finTwoOne y₀)
        (levelToState finTwoTwo ⟨0, 0, by omega⟩) = 0 := by
      refine svirsRate_eq_zero_of_forall_eventTarget_ne default
        (levelToState_ne_of_ne (by decide) _ _) fun e he ↦ ?_
      cases e <;> simp only [eventTarget_a1_eq_some_iff, eventTarget_a2_eq_some_iff,
        eventTarget_a3_eq_some_iff, eventTarget_a4_eq_some_iff,
        eventTarget_a5_eq_some_iff, eventTarget_a6_eq_some_iff,
        levelToState_i, levelToState_s, levelToState_v] at he <;> simp [y₀] at he
    rw [hzero, zero_mul]
  have hone : (levelBlock 2 default finTwoOne finTwoTwo * R) y₀ y₀ = 1 := by
    rw [hR, Matrix.one_apply_eq]
  linarith

/-- Ordered lower-block chain product `(∏_{j=m}^{i-1} A_{j+1,j} (-A_{j,j}⁻¹)) *ᵥ w` mapping
level-`m` vectors to level-`i` vectors (`m ≤ i ≤ N`). -/
noncomputable def levelLowerChainMul (N : ℕ) (rates : SVIRSRates) :
    ∀ (i m : ℕ) (hi : i < N + 1) (hm : m < N + 1),
      (SVIRSLevel N ⟨m, hm⟩ → ℝ) → (SVIRSLevel N ⟨i, hi⟩ → ℝ)
  | 0, m, hi, hm, w =>
      if him : m = 0 then fun y ↦ w ((Fin.ext him : (⟨m, hm⟩ : Fin (N + 1)) = ⟨0, hi⟩) ▸ y)
      else 0
  | i + 1, m, hi, hm, w =>
      if him : m = i + 1 then
        fun y ↦ w ((Fin.ext him : (⟨m, hm⟩ : Fin (N + 1)) = ⟨i + 1, hi⟩) ▸ y)
      else
        levelBlock N rates ⟨i + 1, hi⟩ ⟨i, by omega⟩ *ᵥ
          ((-(levelBlock N rates ⟨i, by omega⟩ ⟨i, by omega⟩))⁻¹ *ᵥ
            levelLowerChainMul N rates i m (by omega) hm w)

/-- Base-level evaluation of `levelLowerChainMul`. -/
theorem levelLowerChainMul_zero_eq (N : ℕ) (rates : SVIRSRates)
    (m : ℕ) (hi : 0 < N + 1) (hm : m < N + 1) (w : SVIRSLevel N ⟨m, hm⟩ → ℝ) :
    levelLowerChainMul N rates 0 m hi hm w =
      if him : m = 0 then fun y ↦ w ((Fin.ext him : (⟨m, hm⟩ : Fin (N + 1)) = ⟨0, hi⟩) ▸ y)
      else 0 := rfl

/-- Inductive-step evaluation of `levelLowerChainMul`. -/
theorem levelLowerChainMul_succ (N : ℕ) (rates : SVIRSRates)
    (i m : ℕ) (hi : i + 1 < N + 1) (hm : m < N + 1) (w : SVIRSLevel N ⟨m, hm⟩ → ℝ) :
    levelLowerChainMul N rates (i + 1) m hi hm w =
      if him : m = i + 1 then
        fun y ↦ w ((Fin.ext him : (⟨m, hm⟩ : Fin (N + 1)) = ⟨i + 1, hi⟩) ▸ y)
      else
        levelBlock N rates ⟨i + 1, hi⟩ ⟨i, by omega⟩ *ᵥ
          ((-(levelBlock N rates ⟨i, by omega⟩ ⟨i, by omega⟩))⁻¹ *ᵥ
            levelLowerChainMul N rates i m (by omega) hm w) := rfl

private lemma levelLowerChainMul_zero (N : ℕ) (rates : SVIRSRates) :
    ∀ (i m : ℕ) (hi : i < N + 1) (hm : m < N + 1),
      levelLowerChainMul N rates i m hi hm 0 = 0
  | 0, m, hi, hm => by
      rw [levelLowerChainMul]
      split_ifs <;> rfl
  | i + 1, m, hi, hm => by
      rw [levelLowerChainMul]
      split_ifs
      · rfl
      · rw [levelLowerChainMul_zero N rates i m (by omega) hm,
          Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Literal un-repaired tail-probability vector `x_i^{k,lit}` produced by using the forcing
`d_m^{k,lit} = -(1 - δ_{i,N}) A_{m,m+1} x_{m+1}^{k-1}` in the forward-elimination scheme. -/
noncomputable def unrepairedTailVec (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (k : ℕ) : SVIRSLevel N i → ℝ :=
  (-(levelBlock N rates i i))⁻¹ *ᵥ
    (∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ 1 ≤ m.1 ∧ m.1 ≤ i.1),
      let d : SVIRSLevel N m → ℝ :=
        if hmN : m.1 < N then
          let xNext : SVIRSLevel N ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ → ℝ :=
            fun z ↦ outbreakTailProb N rates Λ hbound
              (levelToState ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ z) (k - 1)
          (-(1 - if i.1 = N then (1 : ℝ) else 0)) •
            (levelBlock N rates m ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ *ᵥ xNext)
        else 0
      levelLowerChainMul N rates i.1 m.1 i.2 m.2 d)

/-- Definitional expansion of `unrepairedTailVec`. -/
theorem unrepairedTailVec_def (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ)
    (i : Fin (N + 1)) (k : ℕ) :
    unrepairedTailVec N rates Λ hbound i k =
      (-(levelBlock N rates i i))⁻¹ *ᵥ
        (∑ m ∈ Finset.univ.filter (fun m : Fin (N + 1) ↦ 1 ≤ m.1 ∧ m.1 ≤ i.1),
          let d : SVIRSLevel N m → ℝ :=
            if hmN : m.1 < N then
              let xNext : SVIRSLevel N ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ → ℝ :=
                fun z ↦ outbreakTailProb N rates Λ hbound
                  (levelToState ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ z) (k - 1)
              (-(1 - if i.1 = N then (1 : ℝ) else 0)) •
                (levelBlock N rates m ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ *ᵥ xNext)
            else 0
          levelLowerChainMul N rates i.1 m.1 i.2 m.2 d) := rfl

private lemma unrepairedTailVec_top_eq_zero (N : ℕ) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (k : ℕ) :
    unrepairedTailVec N rates Λ hbound ⟨N, Nat.lt_succ_self N⟩ k = 0 := by
  rw [unrepairedTailVec]
  dsimp only
  have hd0 : ∀ m : Fin (N + 1),
      (if hmN : m.1 < N then
        (-(1 - if N = N then (1 : ℝ) else 0)) •
          (levelBlock N rates m ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ *ᵥ
            fun z ↦ outbreakTailProb N rates Λ hbound
              (levelToState ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ z) (k - 1))
      else 0) = 0 := by
    intro m
    by_cases hmN : m.1 < N
    · rw [dite_eq_left hmN, ite_eq_left rfl, sub_self, neg_zero, zero_smul]
    · rw [dite_eq_right hmN]
  have hsum0 : (∑ m ∈ Finset.univ.filter
      (fun m : Fin (N + 1) ↦ 1 ≤ m.1 ∧ m.1 ≤ (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).1),
      levelLowerChainMul N rates (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).1 m.1
        (Nat.lt_succ_self N) m.2
        (if hmN : m.1 < N then
          (-(1 - if (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).1 = N then (1 : ℝ) else 0)) •
            (levelBlock N rates m ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ *ᵥ
              fun z ↦ outbreakTailProb N rates Λ hbound
                (levelToState ⟨m.1 + 1, Nat.succ_lt_succ hmN⟩ z) (k - 1))
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    dsimp only
    rw [hd0 m, levelLowerChainMul_zero]
  rw [hsum0, Matrix.mulVec_zero]

private lemma unrepairedTailVec_one_eq {N : ℕ} (hN : 1 < N) (rates : SVIRSRates) (Λ : ℝ)
    (hbound : ∀ x : SVIRSState N, sojournRate rates x < Λ) (k : ℕ) :
    let i1 : Fin (N + 1) := ⟨1, by omega⟩
    let i2 : Fin (N + 1) := ⟨2, by omega⟩
    unrepairedTailVec N rates Λ hbound i1 k =
      -((-(levelBlock N rates i1 i1))⁻¹ *ᵥ
        (levelBlock N rates i1 i2 *ᵥ
          fun z ↦ outbreakTailProb N rates Λ hbound (levelToState i2 z) (k - 1))) := by
  intro i1 i2
  rw [unrepairedTailVec]
  dsimp only
  have hfilt : Finset.univ.filter
      (fun m : Fin (N + 1) ↦ 1 ≤ m.1 ∧ m.1 ≤ i1.1) = {i1} := by
    ext m
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hm1, hm2⟩; exact Fin.ext (Nat.le_antisymm hm2 hm1)
    · rintro rfl; exact ⟨Finset.mem_univ _, le_rfl, le_rfl⟩
  rw [hfilt, Finset.sum_singleton]
  rw [dite_eq_left hN, ite_eq_right hN.ne, sub_zero]
  have hchain : ∀ w : SVIRSLevel N i1 → ℝ,
      levelLowerChainMul N rates 1 1 (Nat.lt_succ_of_lt hN) (Nat.lt_succ_of_lt hN) w = w :=
    fun w ↦ by rw [levelLowerChainMul, dite_eq_left rfl]
  rw [hchain, neg_smul, one_smul, Matrix.mulVec_neg]

/-- Source erratum 1 (part 2): even after replacing `A_{m,m+1}⁻¹` by `A_{m,m+1}`, the literal
un-repaired forcing `d_m^{k,lit} = -(1 - δ_{i,N}) A_{m,m+1} x_{m+1}^{k-1}` at `(N = 2, default)`:
(a) evaluates to `0` at `(i = 2, k = 1)`, whereas
    `outbreakTailProb 2 default Λ hbound ⟨2, 0, 0, _⟩ 1 = 1 / 5 ≠ 0`;
(b) evaluates to `-2 / 5` at `(i = 1, k = 1)` on `(1, 1, 0)` due to the spurious minus sign,
    whereas `outbreakTailProb 2 default Λ hbound ⟨1, 1, 0, _⟩ 1 = 2 / 5 ≠ -2 / 5`. -/
theorem erratum1_unrepaired_formula_false (Λ : ℝ)
    (hbound : ∀ x : SVIRSState 2, sojournRate default x < Λ) :
    unrepairedTailVec 2 default Λ hbound ⟨2, by omega⟩ 1 ⟨0, 0, by decide⟩ = 0 ∧
      outbreakTailProb 2 default Λ hbound ⟨2, 0, 0, by omega⟩ 1 = 1 / 5 ∧
      unrepairedTailVec 2 default Λ hbound ⟨1, by omega⟩ 1 ⟨1, 0, by decide⟩ = -2 / 5 ∧
      outbreakTailProb 2 default Λ hbound ⟨1, 1, 0, by omega⟩ 1 = 2 / 5 := by
  obtain ⟨ht110, _, _, ht200⟩ := outbreakTailProb_fin_two_default Λ hbound
  refine ⟨?_, ht200, ?_, ht110⟩
  · rw [unrepairedTailVec_top_eq_zero, Pi.zero_apply]
  · rw [unrepairedTailVec_one_eq (by omega)]
    have hx0 : (fun z : SVIRSLevel 2 finTwoTwo ↦
        outbreakTailProb 2 default Λ hbound (levelToState finTwoTwo z) (1 - 1)) =
        fun _ ↦ 1 := by
      ext z; exact outbreakTailProb_zero 2 default Λ hbound _
    rw [hx0, Pi.neg_apply, schurDiagBlock_fin_two_one_inv_mulVec.2]
    norm_num

/-- Literal un-repaired top-level diagonal Schur block
`B_{2,2}^{lit} := D_2^1 - A_{2,1} B_{1,1}⁻¹ A_{1,2}` at `N = 2` and `k = 1`, where `D_2^1 = 0`. -/
noncomputable def unrepairedSchurTopBlock (rates : SVIRSRates) :
    Matrix (SVIRSLevel 2 ⟨2, by omega⟩) (SVIRSLevel 2 ⟨2, by omega⟩) ℝ :=
  0 - levelBlock 2 rates ⟨2, by omega⟩ ⟨1, by omega⟩ *
    (schurDiagBlock 2 rates ⟨1, by omega⟩)⁻¹ *
    levelBlock 2 rates ⟨1, by omega⟩ ⟨2, by omega⟩

/-- Definitional expansion of `unrepairedSchurTopBlock`. -/
theorem unrepairedSchurTopBlock_def (rates : SVIRSRates) :
    unrepairedSchurTopBlock rates =
      0 - levelBlock 2 rates ⟨2, by omega⟩ ⟨1, by omega⟩ *
        (schurDiagBlock 2 rates ⟨1, by omega⟩)⁻¹ *
        levelBlock 2 rates ⟨1, by omega⟩ ⟨2, by omega⟩ := rfl

/-- Literal un-repaired top-level forcing vector `C_2^1 = -A_{2,1} B_{1,1}⁻¹ A_{1,2} m_2^0` at
`N = 2` and `k = 1`. -/
noncomputable def unrepairedMomentForcingTop (rates : SVIRSRates) :
    SVIRSLevel 2 ⟨2, by omega⟩ → ℝ :=
  -(levelBlock 2 rates ⟨2, by omega⟩ ⟨1, by omega⟩ *ᵥ
    ((schurDiagBlock 2 rates ⟨1, by omega⟩)⁻¹ *ᵥ
      (levelBlock 2 rates ⟨1, by omega⟩ ⟨2, by omega⟩ *ᵥ fun _ ↦ 1)))

/-- Definitional expansion of `unrepairedMomentForcingTop`. -/
theorem unrepairedMomentForcingTop_def (rates : SVIRSRates) :
    unrepairedMomentForcingTop rates =
      -(levelBlock 2 rates ⟨2, by omega⟩ ⟨1, by omega⟩ *ᵥ
        ((schurDiagBlock 2 rates ⟨1, by omega⟩)⁻¹ *ᵥ
          (levelBlock 2 rates ⟨1, by omega⟩ ⟨2, by omega⟩ *ᵥ fun _ ↦ 1))) := rfl

/-- Source erratum 2: for `(N = 2, rates = default, i = 2, k = 1)`, the literal un-repaired
`1 × 1` diagonal Schur block `B_{2,2}^{lit} := D_2^1 - A_{2,1} B_{1,1}⁻¹ A_{1,2}` (with `D_2^1 = 0`)
evaluates to `2 / 5` at `y₀ = ⟨0, 0, by omega⟩` whereas
`schurDiagBlock 2 default ⟨2, by omega⟩ y₀ y₀ = -8 / 5 ≠ 2 / 5`, and substituting `B_{2,2}^{lit}`
into the top-level factorial-moment equation yields `-1` whereas
`outbreakFactorialMoment 2 default Λ hbound ⟨2, 0, 0, by omega⟩ 1 = 1 / 4 ≠ -1`. -/
theorem erratum2_unrepaired_schur_false (Λ : ℝ)
    (hbound : ∀ x : SVIRSState 2, sojournRate default x < Λ) :
    let y₀ : SVIRSLevel 2 ⟨2, by omega⟩ := ⟨0, 0, by omega⟩
    unrepairedSchurTopBlock default y₀ y₀ = 2 / 5 ∧
      schurDiagBlock 2 default ⟨2, by omega⟩ y₀ y₀ = -8 / 5 ∧
      (-(unrepairedSchurTopBlock default)⁻¹ *ᵥ unrepairedMomentForcingTop default) y₀ = -1 ∧
      outbreakFactorialMoment 2 default Λ hbound ⟨2, 0, 0, by omega⟩ 1 = 1 / 4 := by
  intro y₀
  have hB : unrepairedSchurTopBlock default y₀ y₀ = 2 / 5 := by
    rw [unrepairedSchurTopBlock, Matrix.sub_apply, Matrix.zero_apply, fin_two_schur_coupling_entry]
    norm_num
  have hC : unrepairedMomentForcingTop default y₀ = 2 / 5 := by
    rw [unrepairedMomentForcingTop, Pi.neg_apply, schurDiagBlock_fin_two_one_inv_mulVec.1]
    change -(levelBlock 2 default ⟨2, by omega⟩ ⟨2 - 1, by omega⟩ *ᵥ
      fun y ↦ if y.s = 1 then -2 / 5 else -1 / 5) y₀ = 2 / 5
    rw [@levelBlock_lower_mulVec_apply 2 default ⟨2, by omega⟩ (by decide)]
    simp [default_rates_eq]
    norm_num
  have hunit : IsUnit (unrepairedSchurTopBlock default) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_eq_elem_of_subsingleton _ y₀, hB]
    norm_num
  have hdet : IsUnit (unrepairedSchurTopBlock default).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : unrepairedSchurTopBlock default *ᵥ (fun _ ↦ (1 : ℝ)) =
      unrepairedMomentForcingTop default := by
    ext z
    obtain rfl : z = y₀ := Subsingleton.elim z y₀
    rw [Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ y₀, mul_one, hB, hC]
  have hsol : (-(unrepairedSchurTopBlock default)⁻¹ *ᵥ unrepairedMomentForcingTop default) y₀ =
      -1 := by
    rw [Matrix.neg_mulVec, Pi.neg_apply, ← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact ⟨hB, schurDiagBlock_fin_two_default, hsol,
    (outbreakFactorialMoment_fin_two_default Λ hbound).2.2.2⟩

end Papers.arxiv_2410_14883
