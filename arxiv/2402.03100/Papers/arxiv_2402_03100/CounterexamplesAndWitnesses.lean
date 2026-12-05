module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v1),
   https://arxiv.org/abs/2402.03100v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03100.Defs
public import Papers.arxiv_2402_03100.EdgeJustificationAndMoments
public import Papers.arxiv_2402_03100.BranchingProjection
public import Papers.arxiv_2402_03100.StrategyComparison
public import Papers.arxiv_2402_03100.SpectralAnalysis
public import Papers.arxiv_2402_03100.BranchingExpectationAndBridges
public import Papers.arxiv_2402_03100.RankOneSurvivalBridge
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Joint Intended-Domain Witnesses and Moment Divergence Verification

This module establishes non-vacuity and joint instantiability across all main hypotheses of
`arXiv:2402.03100v1` on heavy-tailed Pareto (`powerLawCityMeasure`) and log-normal
(`logNormalMeasure`) city-size distributions, together with the extended-real moment divergence
witness complementing `counterexample_strU_reg`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_03100.isNonDirac_paretoMeasure`,
  `Papers.arxiv_2402_03100.isNonDirac_powerLawCityMeasure`
* `Papers.arxiv_2402_03100.cityMomentENNReal_eq_top_of_not_integrable`,
  `Papers.arxiv_2402_03100.cityMomentENNReal_powerLaw_top_witness`
* `Papers.arxiv_2402_03100.witness_spectral_and_reproduction_pareto`
* `Papers.arxiv_2402_03100.witness_strategyComparison_pareto_gt_one`,
  `Papers.arxiv_2402_03100.witness_strategyComparison_pareto_eq_one`,
  `Papers.arxiv_2402_03100.witness_strategyComparison_pareto_lt_one`
* `Papers.arxiv_2402_03100.witness_logNormal_moments_and_repro`

## Source correspondence

* `arXiv:2402.03100v1`, `JTB_ELS_Main_content.tex`:
  `\label{beta}`, `\label{p_Comp3}`.
* `arXiv:2402.03100v1`, `JTB_Supplementary_material.tex`:
  `\label{sec_ineq}`, `\label{SDT}`.

## Formalization Notes

See `README.md#formalization-notes` for all verified errata; in this module,
`cityMomentENNReal_powerLaw_top_witness` complements `counterexample_strU_reg` by establishing
that the off-diagonal moments diverge to `⊤` as `ℝ≥0∞` integrals when `\eqref{strU_reg}` holds
with `a < 1` or `b < 0`.
-/

public section

namespace Papers.arxiv_2402_03100

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

private lemma ae_pos_of_Iic_zero' {β : Measure ℝ} (hβ : β (Set.Iic 0) = 0) : ∀ᵐ y ∂β, 0 < y := by
  rw [ae_iff]; convert hβ using 2; ext y; exact not_lt

private lemma integral_pos_of_pos_on_Ioi' {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) {w : ℝ → ℝ} (hw_pos : ∀ y > 0, 0 < w y) (hw_int : Integrable w β) :
    0 < ∫ y, w y ∂β := by
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ (hw_pos y hy).le) hw_int]
  have hs : (Function.support w : Set ℝ) =ᵐ[β] Set.univ :=
    ae_eq_univ.mpr ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦
      Function.mem_support.mpr (hw_pos y hy).ne')
  rw [measure_congr hs, measure_univ]; exact zero_lt_one

/-- Every non-degenerate Pareto law `paretoMeasure t r` (`0 < t`, `0 < r`) is non-Dirac. -/
theorem isNonDirac_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    IsNonDirac (paretoMeasure t r) := by
  have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  refine (isNonDirac_iff_exists_measurableSet (paretoMeasure t r)).mpr
    ⟨Set.Iic (2 * t), measurableSet_Iic, ?_, ?_⟩
  · have hcdf : cdf (paretoMeasure t r) (2 * t) = 1 - (1 / 2 : ℝ) ^ r := by
      rw [cdf_paretoMeasure_eq ht hr (2 * t), ite_eq_right (not_lt.mpr (by linarith))]
      congr 2; field_simp [ht.ne']
    have hlt1 : (1 / 2 : ℝ) ^ r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
    have hpos : 0 < cdf (paretoMeasure t r) (2 * t) := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (paretoMeasure t r) (Set.Iic (2 * t))),
      ← measureReal_def, ← cdf_eq_real]
    exact ENNReal.ofReal_pos.mpr hpos
  · have hcdf : cdf (paretoMeasure t r) (2 * t) = 1 - (1 / 2 : ℝ) ^ r := by
      rw [cdf_paretoMeasure_eq ht hr (2 * t), ite_eq_right (not_lt.mpr (by linarith))]
      congr 2; field_simp [ht.ne']
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
    have hlt1 : cdf (paretoMeasure t r) (2 * t) < 1 := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (paretoMeasure t r) (Set.Iic (2 * t))),
      ← measureReal_def, ← cdf_eq_real, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt1

/-- Every power-law city-size distribution `powerLawCityMeasure xL φ` (`0 < xL`, `1 < φ`) is
non-Dirac. -/
theorem isNonDirac_powerLawCityMeasure {xL φ : ℝ} (hxL : 0 < xL) (hφ : 1 < φ) :
    IsNonDirac (powerLawCityMeasure xL φ) := by
  rw [powerLawCityMeasure_def]
  exact isNonDirac_paretoMeasure hxL (sub_pos.mpr hφ)

/-- For a measure supported on `(0, ∞)`, non-integrability of `x ↦ x ^ γ` forces the extended-real
moment `cityMomentENNReal β γ` to equal `⊤`. -/
theorem cityMomentENNReal_eq_top_of_not_integrable {β : Measure ℝ}
    (hβ0 : β (Set.Iic 0) = 0) {γ : ℝ} (hnot : ¬ Integrable (fun x : ℝ ↦ x ^ γ) β) :
    cityMomentENNReal β γ = ⊤ := by
  by_contra hne
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[β] fun x ↦ x ^ γ :=
    (ae_pos_of_Iic_zero' hβ0).mono fun x hx ↦ (Real.rpow_pos_of_pos hx γ).le
  have hfin : HasFiniteIntegral (fun x : ℝ ↦ x ^ γ) β := by
    rw [hasFiniteIntegral_iff_ofReal hnn]
    rw [cityMomentENNReal_def] at hne
    exact lt_top_iff_ne_top.mpr hne
  exact hnot ⟨(measurable_id.pow_const γ).aestronglyMeasurable, hfin⟩

/-- Extended-real moment-divergence witness complementing `counterexample_strU_reg`: at `xL = 1`,
`φ = 3 / 2`, `a = 3 / 5`, `b = -2 / 5`, the inequalities of `\eqref{strU_reg}` hold while both
`cityMomentENNReal β a = ⊤` and `cityMomentENNReal β (1 + b) = ⊤`. -/
theorem cityMomentENNReal_powerLaw_top_witness :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 / 2 ∧
      (1 + 2 * (-2 / 5 : ℝ) - 3 / 2 < -1 ∧ 2 * (3 / 5 : ℝ) - 1 - 3 / 2 < -1) ∧
      cityMomentENNReal (powerLawCityMeasure 1 (3 / 2)) (3 / 5) = ⊤ ∧
      cityMomentENNReal (powerLawCityMeasure 1 (3 / 2)) (1 + (-2 / 5)) = ⊤ := by
  rcases counterexample_strU_reg with ⟨hxL, hφ, hreg, hnot_a, hnot_b⟩
  have hβ0 : powerLawCityMeasure 1 (3 / 2) (Set.Iic 0) = 0 :=
    powerLawCityMeasure_Iic_zero hxL
  exact ⟨hxL, hφ, hreg, cityMomentENNReal_eq_top_of_not_integrable hβ0 hnot_a,
    cityMomentENNReal_eq_top_of_not_integrable hβ0 hnot_b⟩

/-- Joint intended-domain witness for `transferOp_spectral_convergence`, `reproductionLimit`,
`tendsto_expectedPopCount_root_eq_dominantEigenvalue`, and `pVee_eq_of_eq_basicRepro_rankOne` on
the heavy-tailed Pareto city-size distribution `powerLawCityMeasure 1 5` (`φ = 5`, `a = 1`,
`b = 0`, `kB = 1`, `lVee = 3 / 4`, `pVee = 1 / 2`). -/
theorem witness_spectral_and_reproduction_pareto :
    let β := powerLawCityMeasure 1 5
    let L := uniformThreshold (3 / 4)
    let K := fwdRate 1 L 1 0 β
    let ν := fwdMeasure β 1 0
    let W := transmissionMatrix K ν
    IsProbabilityMeasure β ∧ β (Set.Iic 0) = 0 ∧ IsNonDirac β ∧
      cityMoment β 1 = 4 / 3 ∧ cityMoment β 2 = 2 ∧
      (W .inside .inside = 1 ∧ W .outside .outside = 1 ∧
        W .inside .outside = 1 ∧ W .outside .inside = 1) ∧
      dominantEigenvalue W = 2 ∧ subdominantEigenvalue W = 0 ∧
      basicReproU 1 (3 / 4) β 1 0 = 2 ∧ basicReproP 1 (1 / 2) β 1 0 = 2 ∧
      (1 / 2 : ℝ) = (3 / 4) * cityMoment β (1 + 2 * 0) / cityMoment β (2 + 2 * 0) ∧
      reproductionLimit K ν 1 = 2 ∧
      Tendsto (fun k : ℕ ↦ (∫ pop, typedPopCount pop ∂typedGenLaw K ν
          (Measure.dirac (singleCityPop 1)) k) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 2) ∧
      ∃ (h₁ : ℝ → ℝ) (q₁ : SignedMeasure ℝ) (C : ℝ),
        0 < C ∧ (∀ x > 0, |h₁ x| ≤ C * max (K .inside x) (K .outside x)) ∧
        q₁.totalVariation ≤ ENNReal.ofReal C • (ν .inside ⊔ ν .outside) ∧
        ∀ {k : ℕ}, 1 ≤ k → ∀ {f : ℝ → ℝ}, (∀ m, Integrable f (ν m)) → ∀ x,
          (dominantEigenvalue W) ^ (-(k : ℤ)) * (transferOp K ν)^[k] f x -
              leadingEigenfunction K ν x * (∫ y, f y ∂leadingEigenmeasure K ν) =
            (subdominantEigenvalue W / dominantEigenvalue W) ^ k * h₁ x * (∫ᵛ y, f y ∂<•q₁) := by
  let β := powerLawCityMeasure 1 5
  let L := uniformThreshold (3 / 4)
  let K := fwdRate 1 L 1 0 β
  let ν := fwdMeasure β 1 0
  let W := transmissionMatrix K ν
  have hprob : IsProbabilityMeasure β :=
    isProbabilityMeasure_powerLawCityMeasure zero_lt_one (by norm_num)
  have hβ0 : β (Set.Iic 0) = 0 := powerLawCityMeasure_Iic_zero zero_lt_one
  have hND : IsNonDirac β := isNonDirac_powerLawCityMeasure zero_lt_one (by norm_num)
  have hr1 : Integrable (fun y : ℝ ↦ y ^ (1 : ℝ)) β :=
    (integrable_rpow_powerLawCityMeasure_iff zero_lt_one (by norm_num) 1).mpr (by norm_num)
  have hr2 : Integrable (fun y : ℝ ↦ y ^ (2 : ℝ)) β :=
    (integrable_rpow_powerLawCityMeasure_iff zero_lt_one (by norm_num) 2).mpr (by norm_num)
  have hm1 : cityMoment β 1 = 4 / 3 := by
    rw [cityMoment_powerLawCityMeasure zero_lt_one (by norm_num) (by norm_num)]; norm_num
  have hm2 : cityMoment β 2 = 2 := by
    rw [cityMoment_powerLawCityMeasure zero_lt_one (by norm_num) (by norm_num)]; norm_num
  have hb : Integrable (fun y : ℝ ↦ y ^ (1 + (0 : ℝ))) β := by simpa using hr1
  have hab : Integrable (fun y ↦ L y * y ^ ((1 : ℝ) + 0)) β := by
    simpa [L, uniformThreshold_apply] using hr1.const_mul (3 / 4)
  have h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * (0 : ℝ))) β := by
    simpa [L, uniformThreshold_apply] using hr1.const_mul (3 / 4)
  have h2a : Integrable (fun y ↦ L y * y ^ (2 * (1 : ℝ) - 1)) β := by
    rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num]
    simpa [L, uniformThreshold_apply] using hr1.const_mul (3 / 4)
  have hW_entries : W .inside .inside = 1 ∧ W .outside .outside = 1 ∧
      W .inside .outside = 1 ∧ W .outside .inside = 1 := by
    rcases transmissionMatrix_uniform_entries (kB := 1) (lVee := 3 / 4) (a := 1) (b := 0)
      hβ0 hr1 hb (by simpa using hr1) (by simpa using hr1)
      (by rw [show 2 * (1 : ℝ) - 1 = (1 : ℝ) by norm_num]; exact hr1) with ⟨-, hOO, hOI, hIO, hII⟩
    have hZ1 : cityMoment β (1 + (0 : ℝ)) = 4 / 3 := by simpa using hm1
    have hZ2a1 : cityMoment β (2 * (1 : ℝ) - 1) = 4 / 3 := by
      rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num]; exact hm1
    have hZ12b : cityMoment β (1 + 2 * (0 : ℝ)) = 4 / 3 := by simpa using hm1
    dsimp [W, K, ν, L]
    rw [hOO, hOI, hIO, hII, hZ1, hZ2a1, hZ12b, hm1]
    norm_num
  have hdom : dominantEigenvalue W = 2 := by
    rw [dominantEigenvalue_def, hW_entries.1, hW_entries.2.1, hW_entries.2.2.1, hW_entries.2.2.2]
    norm_num
  have hsub : subdominantEigenvalue W = 0 := by
    rw [subdominantEigenvalue_def, hW_entries.1, hW_entries.2.1, hW_entries.2.2.1, hW_entries.2.2.2]
    norm_num
  have hRU : basicReproU 1 (3 / 4) β 1 0 = 2 := by
    rw [basicReproU_def, reproFactorU_def, show (1 : ℝ) + 0 = 1 by norm_num,
      show 2 * (1 : ℝ) - 1 = 1 by norm_num, show 2 * (0 : ℝ) + 1 = 1 by norm_num, hm1,
      Real.sqrt_mul_self (by norm_num)]
    norm_num
  have hRP : basicReproP 1 (1 / 2) β 1 0 = 2 := by
    rw [basicReproP_def, reproFactorP_def, show 1 + (1 : ℝ) + 0 = 2 by norm_num,
      show 2 * (1 : ℝ) = 2 by norm_num, show 2 + 2 * (0 : ℝ) = 2 by norm_num, hm2,
      Real.sqrt_mul_self (by norm_num)]
    norm_num
  have hp_cal := (pVee_eq_of_eq_basicRepro_rankOne hβ0 (by norm_num : (1 : ℝ) = 1 + 0) zero_lt_one
    (by simpa using hr1) (by simpa using hr2) (hRU.trans hRP.symm)).2.2
  have hlim_spec := reproductionLimit_fwd_eq_dominantEigenvalue hβ0 zero_lt_one
    (measurable_uniformThreshold (3 / 4)) (fun _ _ ↦ by norm_num)
    hr1 hb hab h2b h2a zero_lt_one
  have hroot := tendsto_expectedPopCount_root_eq_dominantEigenvalue hβ0 zero_lt_one
    (measurable_uniformThreshold (3 / 4)) (fun _ _ ↦ by norm_num)
    hr1 hb hab h2b h2a zero_lt_one
  dsimp only at hlim_spec hroot
  rw [hdom] at hroot
  have hSDT := transferOp_spectral_convergence hβ0 zero_lt_one
    (fun _ _ ↦ by dsimp only [L]; norm_num) hr1 hb hab h2b h2a
  refine ⟨hprob, hβ0, hND, hm1, hm2, hW_entries, hdom, hsub, hRU, hRP, hp_cal, ?_, hroot, hSDT⟩
  exact hlim_spec.2.2.trans hdom

private lemma integrable_mul_rankOneProfile {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0)
    {w : ℝ → ℝ} (hw : Integrable w β) (a γ : ℝ) (hγ : 0 ≤ γ) :
    Integrable (fun y ↦ w y * rankOneProfile a γ y) β := by
  refine hw.mono
    (hw.aestronglyMeasurable.mul (measurable_rankOneProfile a γ).aestronglyMeasurable) ?_
  filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
  rw [norm_mul, Real.norm_eq_abs (rankOneProfile a γ y), abs_of_nonneg (by
    rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [Real.rpow_pos_of_pos hy a])]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ * y ^ a)])

private lemma comparison_witness_of_eq_expectedIsolated {a b : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hND : IsNonDirac β)
    (hab : a = b + 1) (hInt1 : Integrable (fun x ↦ x) β)
    (hInt_a : Integrable (fun y ↦ y ^ a) β) (hInt_2a : Integrable (fun y ↦ y ^ (2 * a)) β)
    (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β)
    (hInt_2am1 : Integrable (fun y ↦ y ^ (2 * a - 1)) β) :
    let pVee := pVeeOfGamma 1 a β 1
    let lVee := lVeeOfGamma 1 a β 1
    let πP := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVee) a b β)
      (bwdMeasure β (proportionalThreshold pVee) a b)
    let πU := asympSurvivalProb (bwdRate 1 (uniformThreshold lVee) a b β)
      (bwdMeasure β (uniformThreshold lVee) a b)
    0 < pVee ∧ 0 < lVee ∧
      1 < 2 * 1 * pVee * cityMoment β (2 * a) ∧
      1 < 2 * 1 * lVee * cityMoment β (2 * a - 1) ∧
      0 < expectedIsolated πP β ∧
      expectedIsolated πU β = expectedIsolated πP β ∧
      (a = 1 → expectedInfectedU lVee πU β = expectedInfectedP pVee πP β) ∧
      (a < 1 → expectedInfectedU lVee πU β < expectedInfectedP pVee πP β) ∧
      (1 < a → expectedInfectedP pVee πP β < expectedInfectedU lVee πU β) := by
  let pVee := pVeeOfGamma 1 a β 1
  let lVee := lVeeOfGamma 1 a β 1
  let πP := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVee) a b β)
    (bwdMeasure β (proportionalThreshold pVee) a b)
  let πU := asympSurvivalProb (bwdRate 1 (uniformThreshold lVee) a b β)
    (bwdMeasure β (uniformThreshold lVee) a b)
  rcases supercriticalP_and_asympSurvivalProb_of_pVeeOfGamma (kB := 1) (a := a) (b := b) (γ := 1)
    hβ0 hab zero_lt_one zero_lt_one hInt_a hInt_2a with ⟨hpVee, hsupP, hprofP⟩
  rcases supercriticalU_and_asympSurvivalProb_of_lVeeOfGamma (kB := 1) (a := a) (b := b) (γ := 1)
    hβ0 hab zero_lt_one zero_lt_one hInt_am1 hInt_2am1 with ⟨hlVee, hsupU, hprofU⟩
  have hprofP' : ∀ x > 0, πP x = rankOneProfile a 1 x := hprofP
  have hprofU' : ∀ x > 0, πU x = rankOneProfile a 1 x := hprofU
  have hZa_pos : 0 < ∫ y, y ^ a * rankOneProfile a 1 y ∂β :=
    integral_pos_of_pos_on_Ioi' hβ0 (fun y hy ↦ mul_pos (Real.rpow_pos_of_pos hy a) (by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hy a]))
      (integrable_mul_rankOneProfile hβ0 hInt_a a 1 zero_le_one)
  have hZam1_pos : 0 < ∫ y, y ^ (a - 1) * rankOneProfile a 1 y ∂β :=
    integral_pos_of_pos_on_Ioi' hβ0 (fun y hy ↦ mul_pos (Real.rpow_pos_of_pos hy (a - 1)) (by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hy a]))
      (integrable_mul_rankOneProfile hβ0 hInt_am1 a 1 zero_le_one)
  have hp_cal : 1 = 2 * 1 * pVee * ∫ y, y ^ a * rankOneProfile a 1 y ∂β := by
    dsimp [pVee]; rw [pVeeOfGamma_apply]; field_simp [hZa_pos.ne']
  have hl_cal : 1 = 2 * 1 * lVee * ∫ y, y ^ (a - 1) * rankOneProfile a 1 y ∂β := by
    dsimp [lVee]; rw [lVeeOfGamma_apply]; field_simp [hZam1_pos.ne']
  have hπP_nn : ∀ x > 0, 0 ≤ πP x := fun x hx ↦ by
    rw [hprofP' x hx, rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [Real.rpow_pos_of_pos hx a]
  have hπU_nn : ∀ x > 0, 0 ≤ πU x := fun x hx ↦ by
    rw [hprofU' x hx, rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [Real.rpow_pos_of_pos hx a]
  have hπP_fp : ∀ x > 0, πP x = infectionOpP 1 pVee a b β πP x := fun x hx ↦ by
    rw [infectionOpP_apply, ← hab]
    have hI1 : (∫ y, y ^ a * πP y ∂β) = ∫ y, y ^ a * rankOneProfile a 1 y ∂β :=
      integral_congr_ae ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ by
        dsimp only; rw [hprofP' y hy])
    rw [hI1, hprofP' x hx, rankOneProfile_apply]
    congr 2; linear_combination x ^ a * hp_cal.symm
  have hπU_fp : ∀ x > 0, πU x = infectionOpU 1 lVee a b β πU x := fun x hx ↦ by
    have hb : b = a - 1 := by linarith
    rw [infectionOpU_apply, ← hab]
    simp_rw [hb]
    have hI1 : (∫ y, y ^ (a - 1) * πU y ∂β) = ∫ y, y ^ (a - 1) * rankOneProfile a 1 y ∂β :=
      integral_congr_ae ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ by
        dsimp only; rw [hprofU' y hy])
    rw [hI1, hprofU' x hx, rankOneProfile_apply]
    congr 2; linear_combination x ^ a * hl_cal.symm
  have hQP_pos : 0 < expectedIsolated πP β := by
    rw [expectedIsolated_def]
    refine (integral_pos_of_pos_on_Ioi' hβ0 (fun x hx ↦ mul_pos hx (by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hx a]))
      (integrable_mul_rankOneProfile hβ0 hInt1 a 1 zero_le_one)).trans_eq ?_
    exact integral_congr_ae
      ((ae_pos_of_Iic_zero' hβ0).mono fun x hx ↦ by dsimp only; rw [hprofP' x hx])
  have hQ_eq : expectedIsolated πU β = expectedIsolated πP β := by
    rw [expectedIsolated_def, expectedIsolated_def]
    exact integral_congr_ae
      ((ae_pos_of_Iic_zero' hβ0).mono fun x hx ↦ by
        dsimp only; rw [hprofU' x hx, hprofP' x hx])
  have hcmp :=
    expectedInfected_comparison_of_eq_expectedIsolated hβ0 hND hab zero_lt_one hpVee hlVee
      hQP_pos hInt1 hInt_a hInt_am1 hπP_nn hπU_nn hπP_fp hπU_fp hQ_eq rfl
  exact ⟨hpVee, hlVee, hsupP, hsupU, hQP_pos, hQ_eq, hcmp⟩

private lemma exists_pos_gammaP_eq_expectedInfected {a : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0)
    (hInt1 : Integrable (fun x ↦ x) β) (hInt_a : Integrable (fun y ↦ y ^ a) β)
    (hInt_2a : Integrable (fun y ↦ y ^ (2 * a)) β) {iStar : ℝ} (hiStar : 0 < iStar) :
    ∃ γP > 0, expectedInfectedP (pVeeOfGamma 1 a β γP) (rankOneProfile a γP) β = iStar := by
  let D : ℝ → ℝ := fun γ ↦ ∫ y, y ^ a * rankOneProfile a γ y ∂β
  let N : ℝ → ℝ := fun γ ↦ ∫ x, x * rankOneProfile a γ x ∂β
  let F : ℝ → ℝ := fun γ ↦ pVeeOfGamma 1 a β γ * N γ
  have hD_pos : ∀ γ > 0, 0 < D γ := fun γ hγ ↦
    integral_pos_of_pos_on_Ioi' hβ0 (fun y hy ↦ mul_pos (Real.rpow_pos_of_pos hy a) (by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hy a])) (integrable_mul_rankOneProfile hβ0 hInt_a a γ hγ.le)
  have hN_pos : ∀ γ > 0, 0 < N γ := fun γ hγ ↦
    integral_pos_of_pos_on_Ioi' hβ0 (fun x hx ↦ mul_pos hx (by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hx a])) (integrable_mul_rankOneProfile hβ0 hInt1 a γ hγ.le)
  have hD_cont : ContinuousOn D (Set.Ioi 0) := by
    refine continuousOn_of_dominated
      (fun γ _ ↦
        hInt_a.aestronglyMeasurable.mul (measurable_rankOneProfile a γ).aestronglyMeasurable)
      (fun γ hγ ↦ by
        have hγ' : 0 < γ := hγ
        filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hy a).le, Real.norm_of_nonneg (by
          rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
          nlinarith [Real.rpow_pos_of_pos hy a])]
        exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hy a).le
          (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ * y ^ a)]))
      hInt_a ?_
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with y _
    have hcont : ContinuousOn (fun δ : ℝ ↦ y ^ a * (1 - Real.exp (-δ * y ^ a))) (Set.Ioi 0) :=
      continuousOn_const.mul (continuousOn_const.sub
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn)
    simpa only [rankOneProfile_apply] using hcont
  have hN_cont : ContinuousOn N (Set.Ioi 0) := by
    refine continuousOn_of_dominated
      (fun γ _ ↦
        hInt1.aestronglyMeasurable.mul (measurable_rankOneProfile a γ).aestronglyMeasurable)
      (fun γ hγ ↦ by
        have hγ' : 0 < γ := hγ
        filter_upwards [ae_pos_of_Iic_zero' hβ0] with x hx
        rw [norm_mul, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (by
          rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
          nlinarith [Real.rpow_pos_of_pos hx a])]
        exact mul_le_of_le_one_right hx.le
          (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ * x ^ a)]))
      hInt1 ?_
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with x _
    have hcont : ContinuousOn (fun δ : ℝ ↦ x * (1 - Real.exp (-δ * x ^ a))) (Set.Ioi 0) :=
      continuousOn_const.mul (continuousOn_const.sub
        (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn)
    simpa only [rankOneProfile_apply] using hcont
  have hF_cont : ContinuousOn F (Set.Ioi 0) := by
    have hFp : ContinuousOn (fun γ ↦ (γ / (2 * 1 * D γ)) * N γ) (Set.Ioi 0) :=
      (continuousOn_id.div (continuousOn_const.mul hD_cont)
        fun γ hγ ↦ mul_ne_zero (by norm_num) (hD_pos γ hγ).ne').mul hN_cont
    simpa only [F, pVeeOfGamma_apply] using hFp
  let g : ℝ → ℝ := fun γ ↦ ∫ y, y ^ a * (rankOneProfile a γ y / γ) ∂β
  have hgm : ∀ γ, AEStronglyMeasurable (fun y ↦ y ^ a * (rankOneProfile a γ y / γ)) β :=
    fun γ ↦
      ((measurable_id.pow_const a).mul
        ((measurable_rankOneProfile a γ).div_const γ)).aestronglyMeasurable
  have hgd : ∀ γ > 0, ∀ᵐ y ∂β, ‖y ^ a * (rankOneProfile a γ y / γ)‖ ≤ y ^ (2 * a) := fun γ hγ ↦ by
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
    have hya := Real.rpow_pos_of_pos hy a
    have hrop : 0 < rankOneProfile a γ y := by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]; nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hya (div_pos hrop hγ)),
      show y ^ (2 * a) = y ^ a * y ^ a by rw [← Real.rpow_add hy]; ring_nf]
    refine mul_le_mul_of_nonneg_left ?_ hya.le
    rw [rankOneProfile_apply, div_le_iff₀ hγ]; linarith [Real.add_one_le_exp (-γ * y ^ a)]
  have hg_seq : Tendsto (fun n : ℕ ↦ g (1 / ((n : ℝ) + 1))) atTop (𝓝 (cityMoment β (2 * a))) := by
    rw [cityMoment_def]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ y ^ (2 * a))
      (fun _ ↦ hgm _) hInt_2a (fun _ ↦ hgd _ (by positivity)) ?_
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
    have hlim : Tendsto (fun γ : ℝ ↦ rankOneProfile a γ y / γ) (𝓝[≠] 0) (𝓝 (y ^ a)) := by
      simpa [rankOneProfile_apply, div_eq_inv_mul, smul_eq_mul, sub_eq_add_neg, add_comm] using
        ((hasDerivAt_neg (0 : ℝ)).mul_const (y ^ a)).exp.neg.tendsto_slope_zero
    rw [show y ^ (2 * a) = y ^ a * y ^ a by rw [← Real.rpow_add hy]; ring_nf]
    exact tendsto_const_nhds.mul (hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ tendsto_one_div_add_atTop_nhds_zero_nat
      (.of_forall fun _ ↦ one_div_ne_zero (by positivity))))
  have hN_seq : Tendsto (fun n : ℕ ↦ N (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (fun x ↦ x)
      (fun n ↦ (measurable_id.mul
        (measurable_rankOneProfile a (1 / ((n : ℝ) + 1)))).aestronglyMeasurable)
      hInt1 (fun n ↦ by
        filter_upwards [ae_pos_of_Iic_zero' hβ0] with x hx
        rw [Pi.mul_apply, id_eq, norm_mul, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (by
          rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
          nlinarith [Real.rpow_pos_of_pos hx a, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])]
        exact mul_le_of_le_one_right hx.le
          (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-(1 / ((n : ℝ) + 1)) * x ^ a)]))
      (by
        filter_upwards [ae_pos_of_Iic_zero' hβ0] with x _
        have hexp : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(1 / ((n : ℝ) + 1)) * x ^ a)) atTop
            (𝓝 (1 - Real.exp 0)) := by
          refine tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp ?_)
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.neg).mul_const (x ^ a)
        rw [Real.exp_zero, sub_self] at hexp
        simpa [rankOneProfile_apply] using tendsto_const_nhds.mul hexp)
    simpa [N] using h0
  have hZ2a_pos : 0 < cityMoment β (2 * a) := by
    rw [cityMoment_def]
    exact integral_pos_of_pos_on_Ioi' hβ0 (fun y hy ↦ Real.rpow_pos_of_pos hy (2 * a)) hInt_2a
  have hF_seq : Tendsto (fun n : ℕ ↦ F (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (2 * g (1 / ((n : ℝ) + 1)))⁻¹ * N (1 / ((n : ℝ) + 1)))
        atTop (𝓝 ((2 * cityMoment β (2 * a))⁻¹ * 0)) :=
      ((tendsto_const_nhds.mul hg_seq).inv₀ (mul_ne_zero two_ne_zero hZ2a_pos.ne')).mul hN_seq
    rw [mul_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    have hgn : (2 * g (1 / ((n : ℝ) + 1))) = 2 * D (1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) := by
      dsimp [g, D]; simp_rw [← mul_div_assoc, integral_div]; ring
    dsimp [F]
    rw [pVeeOfGamma_apply, hgn, mul_one, inv_div, div_eq_mul_inv]
  rcases (hF_seq.eventually (gt_mem_nhds hiStar)).exists with ⟨n₁, hn₁⟩
  let γ₁ : ℝ := 1 / ((n₁ : ℝ) + 1)
  have hγ₁ : 0 < γ₁ := by positivity
  have hγ₁_le_one : γ₁ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let q₁ := N 1
  have hq₁ : 0 < q₁ := hN_pos 1 zero_lt_one
  let mA := ∫ y, y ^ a ∂β
  have hmA : 0 < mA := integral_pos_of_pos_on_Ioi' hβ0 (fun y hy ↦ Real.rpow_pos_of_pos hy a) hInt_a
  let γ₂ : ℝ := max 1 (2 * mA * iStar / q₁ + 1)
  have hγ₂_ge_one : 1 ≤ γ₂ := le_max_left _ _
  have hγ₁_le_γ₂ : γ₁ ≤ γ₂ := hγ₁_le_one.trans hγ₂_ge_one
  have hγ₂_pos : 0 < γ₂ := zero_lt_one.trans_le hγ₂_ge_one
  have hD_le : D γ₂ ≤ mA := by
    refine integral_mono_ae (integrable_mul_rankOneProfile hβ0 hInt_a a γ₂ hγ₂_pos.le) hInt_a ?_
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with y hy
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hy a).le
      (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ₂ * y ^ a)])
  have hN_ge : q₁ ≤ N γ₂ := by
    refine integral_mono_ae (integrable_mul_rankOneProfile hβ0 hInt1 a 1 zero_le_one)
      (integrable_mul_rankOneProfile hβ0 hInt1 a γ₂ hγ₂_pos.le) ?_
    filter_upwards [ae_pos_of_Iic_zero' hβ0] with x hx
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    rw [rankOneProfile_apply, rankOneProfile_apply, sub_le_sub_iff_left, Real.exp_le_exp]
    nlinarith [Real.rpow_pos_of_pos hx a]
  have hp_ge : γ₂ / (2 * mA) ≤ pVeeOfGamma 1 a β γ₂ := by
    rw [pVeeOfGamma_apply, mul_one]
    exact div_le_div_of_nonneg_left hγ₂_pos.le (mul_pos two_pos (hD_pos γ₂ hγ₂_pos))
      (mul_le_mul_of_nonneg_left hD_le two_pos.le)
  have hiStar_lt_Fγ₂ : iStar < F γ₂ := by
    have h1 : γ₂ / (2 * mA) * q₁ ≤ F γ₂ :=
      mul_le_mul hp_ge hN_ge hq₁.le ((div_nonneg hγ₂_pos.le (by positivity)).trans hp_ge)
    have h2 : iStar < (2 * mA * iStar / q₁ + 1) / (2 * mA) * q₁ := by
      have heq : (2 * mA * iStar / q₁ + 1) / (2 * mA) * q₁ = iStar + q₁ / (2 * mA) := by
        field_simp [hmA.ne', hq₁.ne']
      linarith [div_pos hq₁ (mul_pos two_pos hmA)]
    have h3 : (2 * mA * iStar / q₁ + 1) / (2 * mA) * q₁ ≤ γ₂ / (2 * mA) * q₁ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) hq₁.le
    linarith
  rcases intermediate_value_Icc hγ₁_le_γ₂ (hF_cont.mono fun _ hx ↦ hγ₁.trans_le hx.1)
    ⟨hn₁.le, hiStar_lt_Fγ₂.le⟩ with ⟨γP, hγPI, hFγP⟩
  refine ⟨γP, hγ₁.trans_le hγPI.1, ?_⟩
  simpa only [F, expectedInfectedP_def, mul_assoc, integral_const_mul] using hFγP

private lemma comparison_witness_of_eq_expectedInfected {a b : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hND : IsNonDirac β)
    (hab : a = b + 1) (hInt1 : Integrable (fun x ↦ x) β)
    (hInt_a : Integrable (fun y ↦ y ^ a) β) (hInt_2a : Integrable (fun y ↦ y ^ (2 * a)) β)
    (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β)
    (hInt_2am1 : Integrable (fun y ↦ y ^ (2 * a - 1)) β) :
    let lVee := lVeeOfGamma 1 a β 1
    let πU := asympSurvivalProb (bwdRate 1 (uniformThreshold lVee) a b β)
      (bwdMeasure β (uniformThreshold lVee) a b)
    ∃ pVee : ℝ,
      let πP := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVee) a b β)
        (bwdMeasure β (proportionalThreshold pVee) a b)
      0 < pVee ∧ 0 < lVee ∧
        1 < 2 * 1 * pVee * cityMoment β (2 * a) ∧
        1 < 2 * 1 * lVee * cityMoment β (2 * a - 1) ∧
        0 < expectedInfectedU lVee πU β ∧
        expectedInfectedU lVee πU β = expectedInfectedP pVee πP β ∧
        (a = 1 → expectedIsolated πU β = expectedIsolated πP β) ∧
        (a < 1 → expectedIsolated πP β < expectedIsolated πU β) ∧
        (1 < a → expectedIsolated πU β < expectedIsolated πP β) := by
  let lVee := lVeeOfGamma 1 a β 1
  let πU := asympSurvivalProb (bwdRate 1 (uniformThreshold lVee) a b β)
    (bwdMeasure β (uniformThreshold lVee) a b)
  rcases supercriticalU_and_asympSurvivalProb_of_lVeeOfGamma (kB := 1) (a := a) (b := b) (γ := 1)
    hβ0 hab zero_lt_one zero_lt_one hInt_am1 hInt_2am1 with ⟨hlVee, hsupU, hprofU⟩
  have hprofU' : ∀ x > 0, πU x = rankOneProfile a 1 x := hprofU
  have hZam1_pos : 0 < ∫ y, y ^ (a - 1) * rankOneProfile a 1 y ∂β :=
    integral_pos_of_pos_on_Ioi' hβ0 (fun y hy ↦ mul_pos (Real.rpow_pos_of_pos hy (a - 1)) (by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hy a]))
      (integrable_mul_rankOneProfile hβ0 hInt_am1 a 1 zero_le_one)
  have hl_cal : 1 = 2 * 1 * lVee * ∫ y, y ^ (a - 1) * rankOneProfile a 1 y ∂β := by
    dsimp [lVee]; rw [lVeeOfGamma_apply]; field_simp [hZam1_pos.ne']
  have hIU_pos : 0 < expectedInfectedU lVee πU β := by
    rw [expectedInfectedU_def, integral_const_mul]
    refine mul_pos hlVee ?_
    refine (integral_pos_of_pos_on_Ioi' hβ0 (fun x hx ↦ by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hx a])
      (integrable_mul_rankOneProfile hβ0 (integrable_const (1 : ℝ)) a 1 zero_le_one |>.congr
        (Eventually.of_forall fun _ ↦ one_mul _))).trans_eq ?_
    exact integral_congr_ae
      ((ae_pos_of_Iic_zero' hβ0).mono fun x hx ↦ (hprofU' x hx).symm)
  rcases exists_pos_gammaP_eq_expectedInfected hβ0 hInt1 hInt_a hInt_2a hIU_pos with
    ⟨γP, hγP, hFP⟩
  let pVee := pVeeOfGamma 1 a β γP
  let πP := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVee) a b β)
    (bwdMeasure β (proportionalThreshold pVee) a b)
  rcases supercriticalP_and_asympSurvivalProb_of_pVeeOfGamma (kB := 1) (a := a) (b := b) (γ := γP)
    hβ0 hab zero_lt_one hγP hInt_a hInt_2a with ⟨hpVee, hsupP, hprofP⟩
  have hprofP' : ∀ x > 0, πP x = rankOneProfile a γP x := hprofP
  have hZa_pos : 0 < ∫ y, y ^ a * rankOneProfile a γP y ∂β :=
    integral_pos_of_pos_on_Ioi' hβ0 (fun y hy ↦ mul_pos (Real.rpow_pos_of_pos hy a) (by
      rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]
      nlinarith [Real.rpow_pos_of_pos hy a]))
      (integrable_mul_rankOneProfile hβ0 hInt_a a γP hγP.le)
  have hp_cal : γP = 2 * 1 * pVee * ∫ y, y ^ a * rankOneProfile a γP y ∂β := by
    dsimp [pVee]; rw [pVeeOfGamma_apply]; field_simp [hZa_pos.ne']
  have hπP_nn : ∀ x > 0, 0 ≤ πP x := fun x hx ↦ by
    rw [hprofP' x hx, rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [Real.rpow_pos_of_pos hx a]
  have hπU_nn : ∀ x > 0, 0 ≤ πU x := fun x hx ↦ by
    rw [hprofU' x hx, rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [Real.rpow_pos_of_pos hx a]
  have hπP_fp : ∀ x > 0, πP x = infectionOpP 1 pVee a b β πP x := fun x hx ↦ by
    rw [infectionOpP_apply, ← hab]
    have hI1 : (∫ y, y ^ a * πP y ∂β) = ∫ y, y ^ a * rankOneProfile a γP y ∂β :=
      integral_congr_ae ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ by
        dsimp only; rw [hprofP' y hy])
    rw [hI1, hprofP' x hx, rankOneProfile_apply]
    congr 2; linear_combination x ^ a * hp_cal.symm
  have hπU_fp : ∀ x > 0, πU x = infectionOpU 1 lVee a b β πU x := fun x hx ↦ by
    have hb : b = a - 1 := by linarith
    rw [infectionOpU_apply, ← hab]
    simp_rw [hb]
    have hI1 : (∫ y, y ^ (a - 1) * πU y ∂β) = ∫ y, y ^ (a - 1) * rankOneProfile a 1 y ∂β :=
      integral_congr_ae ((ae_pos_of_Iic_zero' hβ0).mono fun y hy ↦ by
        dsimp only; rw [hprofU' y hy])
    rw [hI1, hprofU' x hx, rankOneProfile_apply]
    congr 2; linear_combination x ^ a * hl_cal.symm
  have hIP_eq : expectedInfectedP pVee πP β = expectedInfectedU lVee πU β := by
    rw [expectedInfectedP_def]
    calc ∫ x, pVee * x * πP x ∂β
        = ∫ x, pVee * x * rankOneProfile a γP x ∂β :=
          integral_congr_ae ((ae_pos_of_Iic_zero' hβ0).mono fun x hx ↦ by
            dsimp only; rw [hprofP' x hx])
      _ = expectedInfectedP pVee (rankOneProfile a γP) β := by rw [expectedInfectedP_def]
      _ = expectedInfectedU lVee πU β := hFP
  have hcmp :=
    expectedIsolated_comparison_of_eq_expectedInfected hβ0 hND hab zero_lt_one hpVee hlVee
      hIU_pos hInt1 hInt_a hInt_am1 hπP_nn hπU_nn hπP_fp hπU_fp rfl hIP_eq
  exact ⟨pVee, hpVee, hlVee, hsupP, hsupU, hIU_pos, hIP_eq.symm, hcmp⟩

private lemma pareto_six_setup :
    let β := powerLawCityMeasure 1 6
    IsProbabilityMeasure β ∧ β (Set.Iic 0) = 0 ∧ IsNonDirac β ∧
      Integrable (fun x : ℝ ↦ x) β ∧ ∀ s < (5 : ℝ), Integrable (fun y : ℝ ↦ y ^ s) β := by
  let β := powerLawCityMeasure 1 6
  have hprob : IsProbabilityMeasure β :=
    isProbabilityMeasure_powerLawCityMeasure zero_lt_one (by norm_num)
  have hβ0 : β (Set.Iic 0) = 0 := powerLawCityMeasure_Iic_zero zero_lt_one
  have hND : IsNonDirac β := isNonDirac_powerLawCityMeasure zero_lt_one (by norm_num)
  have hr : ∀ s < (5 : ℝ), Integrable (fun y : ℝ ↦ y ^ s) β := fun s hs ↦
    (integrable_rpow_powerLawCityMeasure_iff zero_lt_one (by norm_num) s).mpr (by linarith)
  have h1 : Integrable (fun x : ℝ ↦ x) β := by simpa [Real.rpow_one] using hr 1 (by norm_num)
  exact ⟨hprob, hβ0, hND, h1, hr⟩

/-- Joint Pareto witness (`powerLawCityMeasure 1 6`) for Proposition `ineq` in the `a > 1` regime
(`a = 2`, `b = 1`): both strategies are realized on supercritical `asympSurvivalProb` solutions. -/
theorem witness_strategyComparison_pareto_gt_one :
    let β := powerLawCityMeasure 1 6
    let lVeeQ := lVeeOfGamma 1 2 β 1
    let pVeeQ := pVeeOfGamma 1 2 β 1
    let πPQ := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVeeQ) 2 1 β)
      (bwdMeasure β (proportionalThreshold pVeeQ) 2 1)
    let πUQ := asympSurvivalProb (bwdRate 1 (uniformThreshold lVeeQ) 2 1 β)
      (bwdMeasure β (uniformThreshold lVeeQ) 2 1)
    IsProbabilityMeasure β ∧ β (Set.Iic 0) = 0 ∧ IsNonDirac β ∧
      (0 < pVeeQ ∧ 0 < lVeeQ ∧
        1 < 2 * 1 * pVeeQ * cityMoment β (2 * 2) ∧
        1 < 2 * 1 * lVeeQ * cityMoment β (2 * 2 - 1) ∧
        expectedIsolated πUQ β = expectedIsolated πPQ β ∧
        expectedInfectedP pVeeQ πPQ β < expectedInfectedU lVeeQ πUQ β) ∧
      ∃ pVeeI : ℝ,
        let πPI := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVeeI) 2 1 β)
          (bwdMeasure β (proportionalThreshold pVeeI) 2 1)
        let πUI := asympSurvivalProb (bwdRate 1 (uniformThreshold lVeeQ) 2 1 β)
          (bwdMeasure β (uniformThreshold lVeeQ) 2 1)
        0 < pVeeI ∧ 1 < 2 * 1 * pVeeI * cityMoment β (2 * 2) ∧
          expectedInfectedU lVeeQ πUI β = expectedInfectedP pVeeI πPI β ∧
          expectedIsolated πUI β < expectedIsolated πPI β := by
  rcases pareto_six_setup with ⟨hprob, hβ0, hND, h1, hr⟩
  have hQ := comparison_witness_of_eq_expectedIsolated (a := 2) (b := 1) hβ0 hND (by norm_num) h1
    (hr 2 (by norm_num)) (hr (2 * 2) (by norm_num)) (hr (2 - 1) (by norm_num))
    (hr (2 * 2 - 1) (by norm_num))
  have hI := comparison_witness_of_eq_expectedInfected (a := 2) (b := 1) hβ0 hND (by norm_num) h1
    (hr 2 (by norm_num)) (hr (2 * 2) (by norm_num)) (hr (2 - 1) (by norm_num))
    (hr (2 * 2 - 1) (by norm_num))
  rcases hQ with ⟨hpQ, hlQ, hsPQ, hsUQ, -, hQeq, -, -, hgtQ⟩
  rcases hI with ⟨pVeeI, hpI, -, hsPI, -, -, hIeq, -, -, hgtI⟩
  exact ⟨hprob, hβ0, hND, ⟨hpQ, hlQ, hsPQ, hsUQ, hQeq, hgtQ (by norm_num)⟩,
    ⟨pVeeI, hpI, hsPI, hIeq, hgtI (by norm_num)⟩⟩

/-- Joint Pareto witness (`powerLawCityMeasure 1 6`) for Proposition `ineq` in the `a = 1` regime
(`a = 1`, `b = 0`): both strategies match identically at equal isolation and equal infection. -/
theorem witness_strategyComparison_pareto_eq_one :
    let β := powerLawCityMeasure 1 6
    let lVeeQ := lVeeOfGamma 1 1 β 1
    let pVeeQ := pVeeOfGamma 1 1 β 1
    let πPQ := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVeeQ) 1 0 β)
      (bwdMeasure β (proportionalThreshold pVeeQ) 1 0)
    let πUQ := asympSurvivalProb (bwdRate 1 (uniformThreshold lVeeQ) 1 0 β)
      (bwdMeasure β (uniformThreshold lVeeQ) 1 0)
    IsProbabilityMeasure β ∧ β (Set.Iic 0) = 0 ∧ IsNonDirac β ∧
      (0 < pVeeQ ∧ 0 < lVeeQ ∧
        1 < 2 * 1 * pVeeQ * cityMoment β (2 * 1) ∧
        1 < 2 * 1 * lVeeQ * cityMoment β (2 * 1 - 1) ∧
        expectedIsolated πUQ β = expectedIsolated πPQ β ∧
        expectedInfectedU lVeeQ πUQ β = expectedInfectedP pVeeQ πPQ β) ∧
      ∃ pVeeI : ℝ,
        let πPI := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVeeI) 1 0 β)
          (bwdMeasure β (proportionalThreshold pVeeI) 1 0)
        let πUI := asympSurvivalProb (bwdRate 1 (uniformThreshold lVeeQ) 1 0 β)
          (bwdMeasure β (uniformThreshold lVeeQ) 1 0)
        0 < pVeeI ∧ 1 < 2 * 1 * pVeeI * cityMoment β (2 * 1) ∧
          expectedInfectedU lVeeQ πUI β = expectedInfectedP pVeeI πPI β ∧
          expectedIsolated πUI β = expectedIsolated πPI β := by
  rcases pareto_six_setup with ⟨hprob, hβ0, hND, h1, hr⟩
  have hQ := comparison_witness_of_eq_expectedIsolated (a := 1) (b := 0) hβ0 hND (by norm_num) h1
    (hr 1 (by norm_num)) (hr (2 * 1) (by norm_num)) (hr (1 - 1) (by norm_num))
    (hr (2 * 1 - 1) (by norm_num))
  have hI := comparison_witness_of_eq_expectedInfected (a := 1) (b := 0) hβ0 hND (by norm_num) h1
    (hr 1 (by norm_num)) (hr (2 * 1) (by norm_num)) (hr (1 - 1) (by norm_num))
    (hr (2 * 1 - 1) (by norm_num))
  rcases hQ with ⟨hpQ, hlQ, hsPQ, hsUQ, -, hQeq, heqQ, -, -⟩
  rcases hI with ⟨pVeeI, hpI, -, hsPI, -, -, hIeq, heqI, -, -⟩
  exact ⟨hprob, hβ0, hND, ⟨hpQ, hlQ, hsPQ, hsUQ, hQeq, heqQ rfl⟩,
    ⟨pVeeI, hpI, hsPI, hIeq, heqI rfl⟩⟩

/-- Joint Pareto witness (`powerLawCityMeasure 1 6`) for Proposition `ineq` in the `a < 1` regime
(`a = 1 / 2`, `b = -1 / 2`): both strategies are realized on supercritical `asympSurvivalProb`
solutions. -/
theorem witness_strategyComparison_pareto_lt_one :
    let β := powerLawCityMeasure 1 6
    let lVeeQ := lVeeOfGamma 1 (1 / 2) β 1
    let pVeeQ := pVeeOfGamma 1 (1 / 2) β 1
    let πPQ := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVeeQ) (1 / 2) (-1 / 2) β)
      (bwdMeasure β (proportionalThreshold pVeeQ) (1 / 2) (-1 / 2))
    let πUQ := asympSurvivalProb (bwdRate 1 (uniformThreshold lVeeQ) (1 / 2) (-1 / 2) β)
      (bwdMeasure β (uniformThreshold lVeeQ) (1 / 2) (-1 / 2))
    IsProbabilityMeasure β ∧ β (Set.Iic 0) = 0 ∧ IsNonDirac β ∧
      (0 < pVeeQ ∧ 0 < lVeeQ ∧
        1 < 2 * 1 * pVeeQ * cityMoment β (2 * (1 / 2)) ∧
        1 < 2 * 1 * lVeeQ * cityMoment β (2 * (1 / 2) - 1) ∧
        expectedIsolated πUQ β = expectedIsolated πPQ β ∧
        expectedInfectedU lVeeQ πUQ β < expectedInfectedP pVeeQ πPQ β) ∧
      ∃ pVeeI : ℝ,
        let πPI := asympSurvivalProb (bwdRate 1 (proportionalThreshold pVeeI) (1 / 2) (-1 / 2) β)
          (bwdMeasure β (proportionalThreshold pVeeI) (1 / 2) (-1 / 2))
        let πUI := asympSurvivalProb (bwdRate 1 (uniformThreshold lVeeQ) (1 / 2) (-1 / 2) β)
          (bwdMeasure β (uniformThreshold lVeeQ) (1 / 2) (-1 / 2))
        0 < pVeeI ∧ 1 < 2 * 1 * pVeeI * cityMoment β (2 * (1 / 2)) ∧
          expectedInfectedU lVeeQ πUI β = expectedInfectedP pVeeI πPI β ∧
          expectedIsolated πPI β < expectedIsolated πUI β := by
  rcases pareto_six_setup with ⟨hprob, hβ0, hND, h1, hr⟩
  have hQ := comparison_witness_of_eq_expectedIsolated (a := 1 / 2) (b := -1 / 2) hβ0 hND
    (by norm_num) h1 (hr (1 / 2) (by norm_num)) (hr (2 * (1 / 2)) (by norm_num))
    (hr (1 / 2 - 1) (by norm_num)) (hr (2 * (1 / 2) - 1) (by norm_num))
  have hI := comparison_witness_of_eq_expectedInfected (a := 1 / 2) (b := -1 / 2) hβ0 hND
    (by norm_num) h1 (hr (1 / 2) (by norm_num)) (hr (2 * (1 / 2)) (by norm_num))
    (hr (1 / 2 - 1) (by norm_num)) (hr (2 * (1 / 2) - 1) (by norm_num))
  rcases hQ with ⟨hpQ, hlQ, hsPQ, hsUQ, -, hQeq, -, hltQ, -⟩
  rcases hI with ⟨pVeeI, hpI, -, hsPI, -, -, hIeq, -, hltI, -⟩
  exact ⟨hprob, hβ0, hND, ⟨hpQ, hlQ, hsPQ, hsUQ, hQeq, hltQ (by norm_num)⟩,
    ⟨pVeeI, hpI, hsPI, hIeq, hltI (by norm_num)⟩⟩

/-- Joint intended-domain witness on `logNormalMeasure 0 1` (`m = 0`, `v = 1`, `a = 1`, `b = 0`,
`kB = 1`, `lVee = 1`): all moments and both `L^1(\beta \otimes \beta)` asymptotic kernels are
integrable, `basicReproU = 2 * exp(1 / 2)`, calibrated `pVee = exp (-3 / 2)`, `reproductionLimit`,
`tendsto_expectedPopCount_root_eq_dominantEigenvalue`, and `transferOp_spectral_convergence` all
hold jointly. -/
theorem witness_logNormal_moments_and_repro :
    let β := TauCeti.Probability.logNormalMeasure 0 1
    let L := uniformThreshold 1
    let K := fwdRate 1 L 1 0 β
    let ν := fwdMeasure β 1 0
    let W := transmissionMatrix K ν
    IsProbabilityMeasure β ∧ β (Set.Iic 0) = 0 ∧
      Integrable (fun p : ℝ × ℝ ↦ asymptoticKernel 1 L 1 0 p.1 p.2) (β.prod β) ∧
      Integrable (fun p : ℝ × ℝ ↦
        asymptoticKernel 1 (proportionalThreshold (Real.exp (-3 / 2))) 1 0 p.1 p.2) (β.prod β) ∧
      cityMoment β 1 = Real.exp (1 / 2) ∧ cityMoment β 2 = Real.exp 2 ∧
      basicReproU 1 1 β 1 0 = 2 * Real.exp (1 / 2) ∧
      basicReproP 1 (Real.exp (-3 / 2)) β 1 0 = 2 * Real.exp (1 / 2) ∧
      reproductionLimit K ν 1 = 2 * Real.exp (1 / 2) ∧
      Tendsto (fun k : ℕ ↦ (∫ pop, typedPopCount pop ∂typedGenLaw K ν
          (Measure.dirac (singleCityPop 1)) k) ^ ((1 : ℝ) / (k : ℝ)))
        atTop (𝓝 (2 * Real.exp (1 / 2))) ∧
      ∃ (h₁ : ℝ → ℝ) (q₁ : SignedMeasure ℝ) (C : ℝ),
        0 < C ∧ (∀ x > 0, |h₁ x| ≤ C * max (K .inside x) (K .outside x)) ∧
        q₁.totalVariation ≤ ENNReal.ofReal C • (ν .inside ⊔ ν .outside) ∧
        ∀ {k : ℕ}, 1 ≤ k → ∀ {f : ℝ → ℝ}, (∀ m, Integrable f (ν m)) → ∀ x,
          (dominantEigenvalue W) ^ (-(k : ℤ)) * (transferOp K ν)^[k] f x -
              leadingEigenfunction K ν x * (∫ y, f y ∂leadingEigenmeasure K ν) =
            (subdominantEigenvalue W / dominantEigenvalue W) ^ k * h₁ x * (∫ᵛ y, f y ∂<•q₁) := by
  let β := TauCeti.Probability.logNormalMeasure 0 1
  let L := uniformThreshold 1
  let K := fwdRate 1 L 1 0 β
  let ν := fwdMeasure β 1 0
  let W := transmissionMatrix K ν
  have hprob : IsProbabilityMeasure β :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMeasure 0 1
  have hm := logNormalMeasure_support_and_cityMoment 0 1
  have hβ0 : β (Set.Iic 0) = 0 := (hm 1).1
  have hk_int := integrable_asymptoticKernel_logNormalMeasure 0 1 1 1 (Real.exp (-3 / 2)) 1 0
  have hm1 : cityMoment β 1 = Real.exp (1 / 2) := by
    have h := (hm 1).2.2; norm_num at h; exact h
  have hm2 : cityMoment β 2 = Real.exp 2 := by
    have h := (hm 2).2.2; norm_num at h; exact h
  have hr1 : Integrable (fun y : ℝ ↦ y ^ (1 : ℝ)) β := (hm 1).2.1
  have hr2 : Integrable (fun y : ℝ ↦ y ^ (2 : ℝ)) β := (hm 2).2.1
  have hb : Integrable (fun y : ℝ ↦ y ^ (1 + (0 : ℝ))) β := by simpa using hr1
  have hab : Integrable (fun y ↦ L y * y ^ ((1 : ℝ) + 0)) β := by
    simpa [L, uniformThreshold_apply] using hr1
  have h2b : Integrable (fun y ↦ L y * y ^ (1 + 2 * (0 : ℝ))) β := by
    simpa [L, uniformThreshold_apply] using hr1
  have h2a : Integrable (fun y ↦ L y * y ^ (2 * (1 : ℝ) - 1)) β := by
    rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num]
    simpa [L, uniformThreshold_apply] using hr1
  have hRU : basicReproU 1 1 β 1 0 = 2 * Real.exp (1 / 2) := by
    rw [basicReproU_def, reproFactorU_def, show (1 : ℝ) + 0 = 1 by norm_num,
      show 2 * (1 : ℝ) - 1 = 1 by norm_num, show 2 * (0 : ℝ) + 1 = 1 by norm_num, hm1,
      Real.sqrt_mul_self (Real.exp_pos _).le]
    ring
  have hRP : basicReproP 1 (Real.exp (-3 / 2)) β 1 0 = 2 * Real.exp (1 / 2) := by
    rw [basicReproP_def, reproFactorP_def, show 1 + (1 : ℝ) + 0 = 2 by norm_num,
      show 2 * (1 : ℝ) = 2 by norm_num, show 2 + 2 * (0 : ℝ) = 2 by norm_num, hm2,
      Real.sqrt_mul_self (Real.exp_pos _).le]
    calc (1 : ℝ) * Real.exp (-3 / 2) * (Real.exp 2 + Real.exp 2)
        = 2 * (Real.exp (-3 / 2) * Real.exp 2) := by ring
      _ = 2 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have hW_entries : W .inside .inside = Real.exp (1 / 2) ∧
      W .outside .outside = Real.exp (1 / 2) ∧
      W .inside .outside = Real.exp (1 / 2) ∧
      W .outside .inside = Real.exp (1 / 2) := by
    rcases transmissionMatrix_uniform_entries (kB := 1) (lVee := 1) (a := 1) (b := 0)
      hβ0 hr1 hb (by simpa using hr1) (by simpa using hr1)
      (by rw [show 2 * (1 : ℝ) - 1 = (1 : ℝ) by norm_num]; exact hr1) with ⟨-, hOO, hOI, hIO, hII⟩
    have hZ1 : cityMoment β (1 + (0 : ℝ)) = Real.exp (1 / 2) := by simpa using hm1
    have hZ2a1 : cityMoment β (2 * (1 : ℝ) - 1) = Real.exp (1 / 2) := by
      rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num]; exact hm1
    have hZ12b : cityMoment β (1 + 2 * (0 : ℝ)) = Real.exp (1 / 2) := by simpa using hm1
    dsimp [W, K, ν, L]
    rw [hOO, hOI, hIO, hII, hZ1, hZ2a1, hZ12b, hm1]
    exact ⟨by simp, by simp, by simp, by simp⟩
  have hdom : dominantEigenvalue W = 2 * Real.exp (1 / 2) := by
    rw [dominantEigenvalue_def, hW_entries.1, hW_entries.2.1, hW_entries.2.2.1, hW_entries.2.2.2,
      sub_self, zero_pow two_ne_zero, zero_div, zero_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le]
    ring
  have hlim_spec := reproductionLimit_fwd_eq_dominantEigenvalue hβ0 zero_lt_one
    (measurable_uniformThreshold 1) (fun _ _ ↦ by norm_num)
    hr1 hb hab h2b h2a zero_lt_one
  have hroot := tendsto_expectedPopCount_root_eq_dominantEigenvalue hβ0 zero_lt_one
    (measurable_uniformThreshold 1) (fun _ _ ↦ by norm_num)
    hr1 hb hab h2b h2a zero_lt_one
  dsimp only at hlim_spec hroot
  rw [hdom] at hroot
  have hSDT := transferOp_spectral_convergence hβ0 zero_lt_one
    (fun _ _ ↦ by dsimp only [L]; norm_num) hr1 hb hab h2b h2a
  refine ⟨hprob, hβ0, hk_int.1, hk_int.2, hm1, hm2, hRU, hRP, ?_, hroot, hSDT⟩
  exact hlim_spec.2.2.trans hdom

end

end Papers.arxiv_2402_03100
