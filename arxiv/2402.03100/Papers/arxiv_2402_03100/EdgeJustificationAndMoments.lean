module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v4),
   https://arxiv.org/abs/2402.03100v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03100.Defs
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.Statistics.LinearModel.SimpleOLS

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Probability.Distributions.Pareto.PowerBias
import TauCeti.Probability.Distributions.LogNormal.PowerBias

/-!
# Edge-Probability Justification, Heavy-Tailed Moments, and Goodness-of-Fit Analysis

This module formalizes three analytical components of `arXiv:2402.03100v4` under standard Lean
axioms: (1) the citizen-pair and infection-age Tonelli justifications for exponential inter-city
edge probabilities, (2) heavy-tailed power-law and log-normal city-size distributions, exact
`L^1(\beta \otimes \beta)` and transmission-matrix moment regimes, and empirical degree proxies,
and (3) log-scale ordinary least squares calibration of `(a, b)` together with the `R^2`
bias-variance analysis.

## Main declarations

* `Papers.arxiv_2402_03100.visitPairProb`, `Papers.arxiv_2402_03100.tendsto_one_sub_pow_visit`,
  `Papers.arxiv_2402_03100.one_sub_prod_complement_visitPair`,
  `Papers.arxiv_2402_03100.tendsto_visit_outsideEdgeProb`,
  `Papers.arxiv_2402_03100.tendsto_visit_insideEdgeProb`
* `Papers.arxiv_2402_03100.integral_exponential_incidence_Ioi`,
  `Papers.arxiv_2402_03100.integratedInfectivity`,
  `Papers.arxiv_2402_03100.integral_exp_mul_setIntegral_Ioo`,
  `Papers.arxiv_2402_03100.integral_incidence_infectivity_eq`,
  `Papers.arxiv_2402_03100.integral_incidence_infectivity_proportional_growth`
* `Papers.arxiv_2402_03100.powerLawNormalizingConst`,
  `Papers.arxiv_2402_03100.powerLawCityMeasure`,
  `Papers.arxiv_2402_03100.powerLawCityMeasure_eq_withDensity_indicator`,
  `Papers.arxiv_2402_03100.integrable_rpow_powerLawCityMeasure_iff`,
  `Papers.arxiv_2402_03100.cityMoment_powerLawCityMeasure`
* `Papers.arxiv_2402_03100.integrable_asymptoticKernel_uniformThreshold_powerLaw_iff`,
  `Papers.arxiv_2402_03100.integrable_asymptoticKernel_proportionalThreshold_powerLaw_iff`,
  `Papers.arxiv_2402_03100.counterexample_convergenceProperty_P`,
  `Papers.arxiv_2402_03100.integrable_wMoments_proportionalThreshold_powerLaw_iff`,
  `Papers.arxiv_2402_03100.integrable_wMoments_uniformThreshold_powerLaw_iff`,
  `Papers.arxiv_2402_03100.counterexample_strU_reg`
* `Papers.arxiv_2402_03100.empiricalCityMeasure`,
  `Papers.arxiv_2402_03100.tgIndegreeProxyP_eq_mul_kgIndegreeProxyP`,
  `Papers.arxiv_2402_03100.tgOutdegreeProxyP_eq_mul_kgOutdegreeProxyP`,
  `Papers.arxiv_2402_03100.tgIndegreeProxyU_eq_mul_kgIndegreeProxyU`,
  `Papers.arxiv_2402_03100.tgOutdegreeProxyU_eq_mul_kgOutdegreeProxyU`
* `Papers.arxiv_2402_03100.olsSlope_log_inbound_powerLaw`,
  `Papers.arxiv_2402_03100.olsSlope_log_outbound_powerLaw`,
  `Papers.arxiv_2402_03100.residualSumSquares_bias_variance_decomp`,
  `Papers.arxiv_2402_03100.varianceAccountedFor_olsFitted_mem_Icc`,
  `Papers.arxiv_2402_03100.exists_biased_predictor_varianceAccountedFor_neg`

## Source correspondence

* `arXiv:2402.03100v4`, `JTB_Supplementary_material.tex`:
  `\label{sec_exp_form_prob}`, `\label{strP_reg}`.
* `arXiv:2402.03100v4`, `JTB_ELS_Main_content.tex`:
  `\label{sec_inf_cities}`, `\label{sec_degree}`.

## Formalization Notes

1. Under proportional containment `L_P(x) = p_\vee x`, multiplying `L(x)` by `x` shifts only the
   first-variable exponents `(b, a - 1)` of `asymptoticKernel` to `(1 + b, a)` while leaving the
   second-variable exponents `(a, 1 + b)` unchanged. Thus `L^1(\beta \otimes \beta)` integrability
   under `powerLawCityMeasure xL φ` holds iff `1 + b - φ < -1 ∧ a - φ < -1` rather than
   `2 + b - φ < -1 ∧ 1 + a - φ < -1` in `\eqref{ConvergenceProperty_P}`
   (`counterexample_convergenceProperty_P`).
2. Under uniform containment `L_U(x) = L_\vee`, the forward rates and size-biased measures also
   require finite moments of orders `a` and `1 + b`; when `a < 1` or `b < 0`, `\eqref{strU_reg}`
   does not imply their integrability (`counterexample_strU_reg`), and the exact condition is
   `max a (2 * a - 1) - φ < -1 ∧ max (1 + b) (1 + 2 * b) - φ < -1`.
-/

public section

namespace Papers.arxiv_2402_03100

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Microscopic justification for exponential edge probabilities -/

/-- Individual visit-pair infection proxy `p^v_{ij} = kC * (Mij / (xi * xj)) * (L xi / xi)` for a
citizen of source city `i` visiting a citizen of target city `j` prior to isolation at `L xi`. -/
def visitPairProb (kC Mij : ℝ) (L : ℝ → ℝ) (xi xj : ℝ) : ℝ :=
  kC * (Mij / (xi * xj)) * (L xi / xi)

lemma visitPairProb_def (kC Mij : ℝ) (L : ℝ → ℝ) (xi xj : ℝ) :
    visitPairProb kC Mij L xi xj = kC * (Mij / (xi * xj)) * (L xi / xi) := by rfl

@[simp]
lemma visitPairProb_apply (kC Mij : ℝ) (L : ℝ → ℝ) (xi xj : ℝ) :
    visitPairProb kC Mij L xi xj = kC * (Mij / (xi * xj)) * (L xi / xi) := by rfl

/-- Rearrangement expressing `visitPairProb` as total contact intensity divided by `xi * xj`. -/
theorem visitPairProb_eq_div (kC Mij : ℝ) (L : ℝ → ℝ) (xi xj : ℝ) :
    visitPairProb kC Mij L xi xj = (kC * Mij * (L xi / xi)) / (xi * xj) := by
  rw [visitPairProb_def]; ring

/-- Over `Fin nx × Fin ny` independent citizen pairs with per-pair probability `p`, the complement
product `1 - ∏ (1 - p)` equals `1 - (1 - p) ^ (nx * ny)`. -/
theorem one_sub_prod_complement_visitPair (nx ny : ℕ) (p : ℝ) :
    1 - (∏ _ : Fin nx × Fin ny, (1 - p)) = 1 - (1 - p) ^ (nx * ny) := by
  simp [Finset.prod_const]

/-- Poisson-type exponential limit: `1 - (1 - c / n) ^ n` tends to `1 - exp(-c)` as `n → ∞`. -/
theorem tendsto_one_sub_pow_visit (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - c / (n : ℝ)) ^ n) atTop (𝓝 (1 - Real.exp (-c))) :=
  (tendsto_const_nhds.sub (Real.tendsto_one_add_div_pow_exp (-c))).congr fun _ ↦ by ring

/-- Large-pair-count limit recovering `outsideEdgeProb kC M L x i j`. -/
theorem tendsto_visit_outsideEdgeProb {ι : Type*} (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ)
    (x : ι → ℝ) (i j : ι) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - kC * M i j * (L (x i) / x i) / (n : ℝ)) ^ n)
      atTop (𝓝 (outsideEdgeProb kC M L x i j)) := by
  have h := tendsto_one_sub_pow_visit (kC * M i j * (L (x i) / x i))
  rwa [show -(kC * M i j * (L (x i) / x i)) = -kC * M i j * (L (x i) / x i) by ring,
    ← outsideEdgeProb_apply] at h

/-- Large-pair-count limit recovering `insideEdgeProb kC M L x i j`. -/
theorem tendsto_visit_insideEdgeProb {ι : Type*} (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ)
    (x : ι → ℝ) (i j : ι) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - kC * M j i * (L (x i) / x i) / (n : ℝ)) ^ n)
      atTop (𝓝 (insideEdgeProb kC M L x i j)) := by
  have h := tendsto_one_sub_pow_visit (kC * M j i * (L (x i) / x i))
  rwa [show -(kC * M j i * (L (x i) / x i)) = -kC * M j i * (L (x i) / x i) by ring,
    ← insideEdgeProb_apply] at h

/-- Cumulative pre-isolation incidence under exponential within-city growth at rate `0 < ρ`. -/
theorem integral_exponential_incidence_Ioi {ρ : ℝ} (hρ : 0 < ρ) (F_Ti : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), F_Ti * Real.exp (-ρ * t)) = ρ⁻¹ * F_Ti := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hρ) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hρ.ne']

/-- Laplace-weighted integrated infectivity `∫_{(0, ∞)} lam(u) * exp(-ρ * u) du` of an
infection-age infectivity profile `lam` under exponential epidemic growth rate `ρ`. -/
def integratedInfectivity (ρ : ℝ) (lam : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), lam u * Real.exp (-ρ * u)

lemma integratedInfectivity_def (ρ : ℝ) (lam : ℝ → ℝ) :
    integratedInfectivity ρ lam = ∫ u in Set.Ioi (0 : ℝ), lam u * Real.exp (-ρ * u) := by rfl

private lemma integrableOn_Ioo_of_exp_decay {ρ : ℝ} (hρ : 0 < ρ) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ u, 0 < u → 0 ≤ lam u)
    (hlam_int : IntegrableOn (fun u ↦ lam u * Real.exp (-ρ * u)) (Set.Ioi (0 : ℝ))) (t : ℝ) :
    IntegrableOn lam (Set.Ioo (0 : ℝ) t) := by
  refine ((hlam_int.mono_set Set.Ioo_subset_Ioi_self).const_mul (Real.exp (ρ * t))).mono'
    hlam_meas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with u ⟨hu_pos, hut⟩
  rw [Real.norm_of_nonneg (hlam_nonneg u hu_pos)]
  have hexp : 1 ≤ Real.exp (ρ * t) * Real.exp (-ρ * u) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
  have hnn : 0 ≤ lam u := hlam_nonneg u hu_pos
  nlinarith

private lemma setIntegral_Ioo_sub_left (lam : ℝ → ℝ) (t : ℝ) :
    (∫ s in Set.Ioo (0 : ℝ) t, lam (t - s)) = ∫ u in Set.Ioo (0 : ℝ) t, lam u := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Set.Ioo_eq_empty_of_le ht]
  · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_sub_left lam t, sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Tonelli identity for the infection-age factor: for `0 < ρ` and non-negative measurable `lam`
with `lam(u) * exp(-ρ * u)` integrable on `(0, ∞)`,
`∫_{(0, ∞)} exp(-ρ * t) * (∫_{(0, t)} lam(u) du) dt = ρ⁻¹ * integratedInfectivity ρ lam`. -/
theorem integral_exp_mul_setIntegral_Ioo {ρ : ℝ} (hρ : 0 < ρ) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ u, 0 < u → 0 ≤ lam u)
    (hlam_int : IntegrableOn (fun u ↦ lam u * Real.exp (-ρ * u)) (Set.Ioi (0 : ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-ρ * t) * (∫ u in Set.Ioo (0 : ℝ) t, lam u)) =
      ρ⁻¹ * integratedInfectivity ρ lam := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ≥0∞ := fun t u ↦
    if u < t then ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (lam u) else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((((measurable_const.mul measurable_fst).exp).ennreal_ofReal).mul
        ((hlam_meas.comp measurable_snd).ennreal_ofReal)) measurable_const
  have hinner_t : ∀ t, 0 < t → (∫⁻ u, F t u ∂μ0) =
      ENNReal.ofReal (Real.exp (-ρ * t) * ∫ u in Set.Ioo (0 : ℝ) t, lam u) := by
    intro t _
    have hnn_t : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t)] lam := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with u hu using hlam_nonneg u hu.1
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioo_of_exp_decay hρ hlam_meas hlam_nonneg hlam_int t) hnn_t,
      ← lintegral_const_mul _ hlam_meas.ennreal_ofReal,
      show Set.Ioo (0 : ℝ) t = Set.Iio t ∩ Set.Ioi (0 : ℝ) by ext u; simp [Set.mem_Ioo, and_comm],
      ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u _; by_cases hut : u < t <;> simp [F, hut]
  have hinner_u : ∀ u, 0 < u →
      (∫⁻ t, F t u ∂μ0) = ENNReal.ofReal (ρ⁻¹ * (lam u * Real.exp (-ρ * u))) := by
    intro u hu
    have hswap_ind : (∫⁻ t, F t u ∂μ0) =
        (∫⁻ t in Set.Ioi u, ENNReal.ofReal (Real.exp (-ρ * t))) * ENNReal.ofReal (lam u) := by
      rw [← lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop)),
        ← Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hu.le),
        ← Measure.restrict_restrict measurableSet_Ioi]
      conv_rhs => rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t _; by_cases hut : u < t <;> simp [F, hut]
    have hexp_lint : (∫⁻ t in Set.Ioi u, ENNReal.ofReal (Real.exp (-ρ * t))) =
        ENNReal.ofReal (ρ⁻¹ * Real.exp (-ρ * u)) := by
      have hexp_val : (∫ t in Set.Ioi u, Real.exp (-ρ * t)) = ρ⁻¹ * Real.exp (-ρ * u) := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hρ) u]; field_simp [hρ.ne']
      rw [← hexp_val]
      exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) u)
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
    rw [hswap_ind, hexp_lint, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have htonelli : (∫⁻ t, (∫⁻ u, F t u ∂μ0) ∂μ0) =
      ENNReal.ofReal (ρ⁻¹ * integratedInfectivity ρ lam) := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hcongr : (∫⁻ u, (∫⁻ t, F t u ∂μ0) ∂μ0) =
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ⁻¹ * (lam u * Real.exp (-ρ * u))) := by
      refine lintegral_congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with u hu using hinner_u u hu
    rw [hcongr, integratedInfectivity_def, ← MeasureTheory.integral_const_mul]
    refine (ofReal_integral_eq_lintegral_ofReal (hlam_int.const_mul ρ⁻¹) ?_).symm
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    exact mul_nonneg (inv_nonneg.mpr hρ.le) (mul_nonneg (hlam_nonneg u hu) (Real.exp_pos _).le)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * ∫ u in Set.Ioo (0 : ℝ) t, lam u
  have hg_nonneg : ∀ t, 0 < t → 0 ≤ g t := fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu ↦ hlam_nonneg u hu.1)
  have hg_eq_toReal : g =ᵐ[μ0] fun t ↦ (∫⁻ u, F t u ∂μ0).toReal := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht using by rw [hinner_t t ht, ENNReal.toReal_ofReal (hg_nonneg t ht)]
  have hg_nn_ae : 0 ≤ᵐ[μ0] g := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht using hg_nonneg t ht
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hg_nn_ae
    (hF_meas.lintegral_prod_right'.ennreal_toReal.aestronglyMeasurable.congr hg_eq_toReal.symm)]
  have hlint_eq : (∫⁻ t, ENNReal.ofReal (g t) ∂μ0) = ∫⁻ t, (∫⁻ u, F t u ∂μ0) ∂μ0 := by
    refine lintegral_congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht using (hinner_t t ht).symm
  have hrhs_nn : 0 ≤ ρ⁻¹ * integratedInfectivity ρ lam :=
    mul_nonneg (inv_nonneg.mpr hρ.le) (MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      fun u hu ↦ mul_nonneg (hlam_nonneg u hu) (Real.exp_pos _).le)
  rw [hlint_eq, htonelli, ENNReal.toReal_ofReal hrhs_nn]

/-- Cumulative pre-isolation infectivity identity: under exponential incidence `F_Ti * exp(-ρ * t)`
(`0 < ρ`) and non-negative measurable infection-age profile `lam`, the double integral over
`0 < s < t` equals `(ρ⁻¹ * integratedInfectivity ρ lam) * F_Ti`. -/
theorem integral_incidence_infectivity_eq {ρ : ℝ} (hρ : 0 < ρ) (F_Ti : ℝ) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ u, 0 < u → 0 ≤ lam u)
    (hlam_int : IntegrableOn (fun u ↦ lam u * Real.exp (-ρ * u)) (Set.Ioi (0 : ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ),
        (F_Ti * Real.exp (-ρ * t)) * (∫ s in Set.Ioo (0 : ℝ) t, lam (t - s))) =
      (ρ⁻¹ * integratedInfectivity ρ lam) * F_Ti := by
  have hpull : (fun t : ℝ ↦ (F_Ti * Real.exp (-ρ * t)) * (∫ s in Set.Ioo (0 : ℝ) t, lam (t - s))) =
      fun t : ℝ ↦ F_Ti * (Real.exp (-ρ * t) * ∫ u in Set.Ioo (0 : ℝ) t, lam u) := by
    ext t; rw [setIntegral_Ioo_sub_left, mul_assoc]
  rw [hpull, MeasureTheory.integral_const_mul,
    integral_exp_mul_setIntegral_Ioo hρ hlam_meas hlam_nonneg hlam_int]; ring

/-- Exact proportionality between cumulative pre-isolation infectivity and cumulative exponential
incidence: the double infectivity integral equals `integratedInfectivity ρ lam` times
`∫_{(0, ∞)} F_Ti * exp(-ρ * t) dt`. -/
theorem integral_incidence_infectivity_proportional_growth {ρ : ℝ} (hρ : 0 < ρ) (F_Ti : ℝ)
    {lam : ℝ → ℝ} (hlam_meas : Measurable lam) (hlam_nonneg : ∀ u, 0 < u → 0 ≤ lam u)
    (hlam_int : IntegrableOn (fun u ↦ lam u * Real.exp (-ρ * u)) (Set.Ioi (0 : ℝ))) :
    (∫ t in Set.Ioi (0 : ℝ),
        (F_Ti * Real.exp (-ρ * t)) * (∫ s in Set.Ioo (0 : ℝ) t, lam (t - s))) =
      integratedInfectivity ρ lam * (∫ t in Set.Ioi (0 : ℝ), F_Ti * Real.exp (-ρ * t)) := by
  rw [integral_incidence_infectivity_eq hρ F_Ti hlam_meas hlam_nonneg hlam_int,
    integral_exponential_incidence_Ioi hρ F_Ti]; ring

/-! ### Heavy-tailed city-size distributions, moment regimes, and empirical degree proxies -/

/-- Normalizing constant `Z = xL ^ (1 - φ) / (φ - 1)` of the power-law density
`Z⁻¹ * 1_{x > xL} * x ^ (-φ)`. -/
def powerLawNormalizingConst (xL φ : ℝ) : ℝ :=
  xL ^ (1 - φ) / (φ - 1)

lemma powerLawNormalizingConst_def (xL φ : ℝ) :
    powerLawNormalizingConst xL φ = xL ^ (1 - φ) / (φ - 1) := by rfl

@[simp]
lemma powerLawNormalizingConst_apply (xL φ : ℝ) :
    powerLawNormalizingConst xL φ = xL ^ (1 - φ) / (φ - 1) := by rfl

/-- Power-law city-size probability measure with minimum city size `xL` and density exponent `φ`,
defined via `paretoMeasure xL (φ - 1)`. -/
def powerLawCityMeasure (xL φ : ℝ) : Measure ℝ :=
  paretoMeasure xL (φ - 1)

lemma powerLawCityMeasure_def (xL φ : ℝ) :
    powerLawCityMeasure xL φ = paretoMeasure xL (φ - 1) := by rfl

/-- For `0 < xL` and `1 < φ`, `powerLawCityMeasure xL φ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_powerLawCityMeasure {xL φ : ℝ} (hxL : 0 < xL) (hφ : 1 < φ) :
    IsProbabilityMeasure (powerLawCityMeasure xL φ) := by
  rw [powerLawCityMeasure_def]; exact isProbabilityMeasure_paretoMeasure hxL (sub_pos.mpr hφ)

/-- Exact density representation matching `Z⁻¹ * 1_{x > xL} * x ^ (-φ)` with
`Z = powerLawNormalizingConst xL φ`. -/
theorem powerLawCityMeasure_eq_withDensity_indicator {xL φ : ℝ} (hxL : 0 < xL) (hφ : 1 < φ) :
    powerLawCityMeasure xL φ =
      volume.withDensity (fun x ↦
        ENNReal.ofReal ((Set.Ioi xL).indicator
          (fun y ↦ y ^ (-φ) / powerLawNormalizingConst xL φ) x)) := by
  rw [powerLawCityMeasure_def, TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae ?_
  have hne : ({xL} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hx) with hlt | hgt
  · have hnle : ¬ xL ≤ x := not_le.mpr hlt
    simp [paretoPDFReal, hnle, show x ∉ Set.Ioi xL from fun hm ↦ hnle hm.le]
  · have hxL_pow : xL ^ (φ - 1) = (xL ^ (1 - φ))⁻¹ := by
      rw [← Real.rpow_neg hxL.le]; congr 1; ring
    simp only [paretoPDFReal, ite_eq_left_iff.mpr fun h ↦ (h hgt.le).elim,
      Set.indicator_of_mem (show x ∈ Set.Ioi xL from hgt), powerLawNormalizingConst_def,
      show -(φ - 1 + 1) = -φ by ring, hxL_pow]
    congr 1; field_simp [(sub_pos.mpr hφ).ne', (Real.rpow_pos_of_pos hxL (1 - φ)).ne']

/-- Under `0 < xL`, `powerLawCityMeasure xL φ` assigns zero mass to `(-∞, 0]`. -/
theorem powerLawCityMeasure_Iic_zero {xL φ : ℝ} (hxL : 0 < xL) :
    powerLawCityMeasure xL φ (Set.Iic 0) = 0 := by
  rw [powerLawCityMeasure_def, paretoMeasure, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun _ hx ↦ paretoPDF_of_lt (lt_of_le_of_lt hx hxL),
    lintegral_zero]

/-- Almost every draw from `powerLawCityMeasure xL φ` (`0 < xL`) is strictly positive. -/
theorem ae_pos_powerLawCityMeasure {xL φ : ℝ} (hxL : 0 < xL) :
    ∀ᵐ x ∂powerLawCityMeasure xL φ, 0 < x := by
  rw [powerLawCityMeasure_def]
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici xL (φ - 1)] with _ hx
  exact lt_of_lt_of_le hxL hx

/-- The log-normal city-size distribution assigns zero mass to `(-∞, 0]` and admits finite
closed-form moments `cityMoment` of all real orders `γ : ℝ`. -/
theorem logNormalMeasure_support_and_cityMoment (m : ℝ) (v : ℝ≥0) (γ : ℝ) :
    TauCeti.Probability.logNormalMeasure m v (Set.Iic 0) = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ γ) (TauCeti.Probability.logNormalMeasure m v) ∧
      cityMoment (TauCeti.Probability.logNormalMeasure m v) γ =
        Real.exp (γ * m + γ ^ 2 * (v : ℝ) / 2) :=
  ⟨TauCeti.Probability.logNormalMeasure_Iic_zero m v,
    TauCeti.Probability.integrable_rpow_logNormalMeasure m v γ,
    by rw [cityMoment_def, TauCeti.Probability.integral_rpow_logNormalMeasure]⟩

/-- Size-bias closure of log-normal city-size laws under `fwdOutsideMeasure` and
`fwdInsideMeasure`. -/
theorem fwdMeasures_logNormalMeasure (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    fwdOutsideMeasure (TauCeti.Probability.logNormalMeasure m v) a =
      TauCeti.Probability.logNormalMeasure (m + a * v) v ∧
    fwdInsideMeasure (TauCeti.Probability.logNormalMeasure m v) b =
      TauCeti.Probability.logNormalMeasure (m + (1 + b) * v) v := by
  rw [fwdOutsideMeasure_def, fwdInsideMeasure_def]
  exact ⟨TauCeti.Probability.powerBias_logNormalMeasure m v a,
    TauCeti.Probability.powerBias_logNormalMeasure m v (1 + b)⟩

/-- Exact moment-finiteness criterion for `powerLawCityMeasure xL φ` (`0 < xL`, `1 < φ`):
`x ↦ x ^ γ` is integrable if and only if `γ - φ < -1`. -/
theorem integrable_rpow_powerLawCityMeasure_iff {xL φ : ℝ} (hxL : 0 < xL) (hφ : 1 < φ) (γ : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ γ) (powerLawCityMeasure xL φ) ↔ γ - φ < -1 := by
  rw [powerLawCityMeasure_def,
    TauCeti.Probability.integrable_rpow_paretoMeasure_iff hxL (sub_pos.mpr hφ) γ]
  constructor <;> intro h <;> linarith

/-- Closed-form raw moment `(φ - 1) * xL ^ γ / (φ - 1 - γ)` of `powerLawCityMeasure xL φ` when
`0 < xL`, `1 < φ`, and `γ - φ < -1`. -/
theorem cityMoment_powerLawCityMeasure {xL φ γ : ℝ} (hxL : 0 < xL) (hφ : 1 < φ)
    (hγ : γ - φ < -1) :
    cityMoment (powerLawCityMeasure xL φ) γ = (φ - 1) * xL ^ γ / (φ - 1 - γ) := by
  rw [cityMoment_def, powerLawCityMeasure_def]
  exact TauCeti.Probability.integral_rpow_paretoMeasure hxL (sub_pos.mpr hφ) (by linarith)

/-- Size-bias closure of `powerLawCityMeasure xL φ` under `fwdOutsideMeasure` and
`fwdInsideMeasure` in the integrable regime. -/
theorem fwdMeasures_powerLawCityMeasure {xL φ a b : ℝ} (hxL : 0 < xL) (hφ : 1 < φ)
    (ha : a - φ < -1) (hb : 1 + b - φ < -1) :
    fwdOutsideMeasure (powerLawCityMeasure xL φ) a = powerLawCityMeasure xL (φ - a) ∧
      fwdInsideMeasure (powerLawCityMeasure xL φ) b = powerLawCityMeasure xL (φ - 1 - b) := by
  rw [fwdOutsideMeasure_def, fwdInsideMeasure_def, powerLawCityMeasure_def,
    TauCeti.Probability.powerBias_paretoMeasure hxL (sub_pos.mpr hφ) (by linarith),
    TauCeti.Probability.powerBias_paretoMeasure hxL (sub_pos.mpr hφ) (by linarith)]
  simp only [powerLawCityMeasure_def]; exact ⟨by ring_nf, by ring_nf⟩

private lemma ae_prod_both_pos {μ : Measure ℝ} [SFinite μ] (hpos : ∀ᵐ x ∂μ, 0 < x) :
    ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, 0 < p.1 ∧ 0 < p.2 :=
  (Measure.ae_prod_iff_ae_ae
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).mpr
    (hpos.mono fun _ hx ↦ hpos.mono fun _ hy ↦ ⟨hx, hy⟩)

private lemma ae_prod_fst_pos {μ : Measure ℝ} [SFinite μ] (hpos : ∀ᵐ x ∂μ, 0 < x) :
    ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, 0 < p.1 := by
  filter_upwards [ae_prod_both_pos hpos] with _ hp using hp.1

private lemma integrable_two_term_rpow_prod_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) {c r₁ s₁ r₂ s₂ : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ ↦ c * (p.1 ^ r₁ * p.2 ^ s₁ + p.1 ^ r₂ * p.2 ^ s₂)) (μ.prod μ) ↔
      Integrable (fun x : ℝ ↦ x ^ r₁) μ ∧ Integrable (fun x : ℝ ↦ x ^ s₁) μ ∧
        Integrable (fun x : ℝ ↦ x ^ r₂) μ ∧ Integrable (fun x : ℝ ↦ x ^ s₂) μ := by
  constructor
  · intro hint
    have hterm : ∀ {u v w z : ℝ},
        Integrable (fun p : ℝ × ℝ ↦ c * (p.1 ^ u * p.2 ^ v + p.1 ^ w * p.2 ^ z)) (μ.prod μ) →
          Integrable (fun p : ℝ × ℝ ↦ p.1 ^ u * p.2 ^ v) (μ.prod μ) := by
      intro u v w z hsum_int
      have hc1 : Integrable (fun p : ℝ × ℝ ↦ c * (p.1 ^ u * p.2 ^ v)) (μ.prod μ) := by
        refine hsum_int.mono' (by fun_prop) ?_
        filter_upwards [ae_prod_both_pos hpos] with p ⟨hp1, hp2⟩
        have h1 : 0 ≤ c * (p.1 ^ u * p.2 ^ v) := by positivity
        have h2 : 0 ≤ c * (p.1 ^ w * p.2 ^ z) := by positivity
        rw [Real.norm_of_nonneg h1, mul_add]; linarith
      exact (hc1.const_mul c⁻¹).congr
        (Filter.Eventually.of_forall fun _ ↦ inv_mul_cancel_left₀ hc.ne' _)
    have hterm1 := hterm hint
    have hterm2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ r₂ * p.2 ^ s₂) (μ.prod μ) :=
      hterm (hint.congr (Filter.Eventually.of_forall fun _ ↦ by ring))
    have extract : ∀ {r s : ℝ}, Integrable (fun p : ℝ × ℝ ↦ p.1 ^ r * p.2 ^ s) (μ.prod μ) →
        Integrable (fun x : ℝ ↦ x ^ r) μ ∧ Integrable (fun x : ℝ ↦ x ^ s) μ := by
      intro r s hrs
      obtain ⟨x₀, hx₀_pos, hx₀_int⟩ := (hpos.and hrs.prod_right_ae).exists
      obtain ⟨y₀, hy₀_pos, hy₀_int⟩ := (hpos.and hrs.prod_left_ae).exists
      have hxr : x₀ ^ r ≠ 0 := (Real.rpow_pos_of_pos hx₀_pos r).ne'
      have hys : y₀ ^ s ≠ 0 := (Real.rpow_pos_of_pos hy₀_pos s).ne'
      exact ⟨(hy₀_int.mul_const (y₀ ^ s)⁻¹).congr
          (Filter.Eventually.of_forall fun _ ↦ mul_inv_cancel_right₀ hys _),
        (hx₀_int.const_mul (x₀ ^ r)⁻¹).congr
          (Filter.Eventually.of_forall fun _ ↦ inv_mul_cancel_left₀ hxr _)⟩
    exact ⟨(extract hterm1).1, (extract hterm1).2, (extract hterm2).1, (extract hterm2).2⟩
  · rintro ⟨hr₁, hs₁, hr₂, hs₂⟩
    exact ((hr₁.mul_prod hs₁).add (hr₂.mul_prod hs₂)).const_mul c

/-- Under `logNormalMeasure m v`, `asymptoticKernel` is integrable on the product space for both
uniform and proportional containment at all exponents `a, b : ℝ`. -/
theorem integrable_asymptoticKernel_logNormalMeasure (m : ℝ) (v : ℝ≥0) (kB lVee pVee a b : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ asymptoticKernel kB (uniformThreshold lVee) a b p.1 p.2)
        ((TauCeti.Probability.logNormalMeasure m v).prod
          (TauCeti.Probability.logNormalMeasure m v)) ∧
      Integrable (fun p : ℝ × ℝ ↦ asymptoticKernel kB (proportionalThreshold pVee) a b p.1 p.2)
        ((TauCeti.Probability.logNormalMeasure m v).prod
          (TauCeti.Probability.logNormalMeasure m v)) := by
  have hm := TauCeti.Probability.integrable_rpow_logNormalMeasure m v
  constructor
  · have heq : (fun p : ℝ × ℝ ↦ asymptoticKernel kB (uniformThreshold lVee) a b p.1 p.2) =
        fun p : ℝ × ℝ ↦ (kB * lVee) * (p.1 ^ b * p.2 ^ a + p.1 ^ (a - 1) * p.2 ^ (1 + b)) := by
      ext p; simp [asymptoticKernel_apply, uniformThreshold_apply]; ring
    rw [heq]
    exact (((hm b).mul_prod (hm a)).add ((hm (a - 1)).mul_prod (hm (1 + b)))).const_mul (kB * lVee)
  · refine (((((hm (1 + b)).mul_prod (hm a)).add
      ((hm a).mul_prod (hm (1 + b)))).const_mul (kB * pVee))).congr ?_
    filter_upwards [ae_prod_fst_pos (TauCeti.Probability.ae_pos_logNormalMeasure m v)] with p hp1
    dsimp only [Pi.add_apply]
    have h1 : p.1 ^ (1 + b) = p.1 * p.1 ^ b := by rw [Real.rpow_add hp1, Real.rpow_one]
    have h2 : p.1 ^ a = p.1 * p.1 ^ (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hp1, Real.rpow_one]
    rw [asymptoticKernel_apply, proportionalThreshold_apply, h1, h2]; ring

/-- Exact `L^1(\beta \otimes \beta)` integrability characterization for `asymptoticKernel` under
uniform containment `uniformThreshold lVee` (`0 < kB`, `0 < lVee`, `0 < xL`, `1 < φ`). -/
theorem integrable_asymptoticKernel_uniformThreshold_powerLaw_iff
    {kB lVee xL φ : ℝ} (hkB : 0 < kB) (hlVee : 0 < lVee) (hxL : 0 < xL) (hφ : 1 < φ)
    (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ asymptoticKernel kB (uniformThreshold lVee) a b p.1 p.2)
        ((powerLawCityMeasure xL φ).prod (powerLawCityMeasure xL φ)) ↔
      1 + b - φ < -1 ∧ a - φ < -1 := by
  have : IsProbabilityMeasure (powerLawCityMeasure xL φ) :=
    isProbabilityMeasure_powerLawCityMeasure hxL hφ
  have heq : (fun p : ℝ × ℝ ↦ asymptoticKernel kB (uniformThreshold lVee) a b p.1 p.2) =
      fun p : ℝ × ℝ ↦ (kB * lVee) * (p.1 ^ b * p.2 ^ a + p.1 ^ (a - 1) * p.2 ^ (1 + b)) := by
    ext p; simp [asymptoticKernel_apply, uniformThreshold_apply]; ring
  rw [heq, integrable_two_term_rpow_prod_iff (ae_pos_powerLawCityMeasure hxL) (mul_pos hkB hlVee)]
  simp only [integrable_rpow_powerLawCityMeasure_iff hxL hφ]
  exact ⟨fun ⟨_, ha, _, hb1⟩ ↦ ⟨hb1, ha⟩, fun ⟨hb1, ha⟩ ↦ ⟨by linarith, ha, by linarith, hb1⟩⟩

/-- Repaired exact `L^1(\beta \otimes \beta)` integrability characterization for `asymptoticKernel`
under proportional containment `proportionalThreshold pVee` (`0 < kB`, `0 < pVee`, `0 < xL`,
`1 < φ`): integrability holds if and only if `1 + b - φ < -1 ∧ a - φ < -1`. -/
theorem integrable_asymptoticKernel_proportionalThreshold_powerLaw_iff
    {kB pVee xL φ : ℝ} (hkB : 0 < kB) (hpVee : 0 < pVee) (hxL : 0 < xL) (hφ : 1 < φ)
    (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ asymptoticKernel kB (proportionalThreshold pVee) a b p.1 p.2)
        ((powerLawCityMeasure xL φ).prod (powerLawCityMeasure xL φ)) ↔
      1 + b - φ < -1 ∧ a - φ < -1 := by
  have : IsProbabilityMeasure (powerLawCityMeasure xL φ) :=
    isProbabilityMeasure_powerLawCityMeasure hxL hφ
  have hcongr :
      Integrable (fun p : ℝ × ℝ ↦ asymptoticKernel kB (proportionalThreshold pVee) a b p.1 p.2)
        ((powerLawCityMeasure xL φ).prod (powerLawCityMeasure xL φ)) ↔
      Integrable (fun p : ℝ × ℝ ↦
        (kB * pVee) * (p.1 ^ (1 + b) * p.2 ^ a + p.1 ^ a * p.2 ^ (1 + b)))
        ((powerLawCityMeasure xL φ).prod (powerLawCityMeasure xL φ)) := by
    refine integrable_congr ?_
    filter_upwards [ae_prod_fst_pos (ae_pos_powerLawCityMeasure hxL)] with p hp1
    have h1 : p.1 ^ (1 + b) = p.1 * p.1 ^ b := by rw [Real.rpow_add hp1, Real.rpow_one]
    have h2 : p.1 ^ a = p.1 * p.1 ^ (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hp1, Real.rpow_one]
    rw [asymptoticKernel_apply, proportionalThreshold_apply, h1, h2]; ring
  rw [hcongr, integrable_two_term_rpow_prod_iff (ae_pos_powerLawCityMeasure hxL)
    (mul_pos hkB hpVee)]
  simp only [integrable_rpow_powerLawCityMeasure_iff hxL hφ]
  tauto

/-- Counterexample witnessing that `asymptoticKernel` is integrable on the product power-law
space under proportional containment at `xL = 1`, `φ = 7 / 2`, `a = 2`, `b = 0`, `kB = 1`,
`pVee = 1 / 2`, while the stricter inequality `1 + a - φ < -1` fails. -/
theorem counterexample_convergenceProperty_P :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 7 / 2 ∧ (0 : ℝ) < 1 / 2 ∧
      Integrable (fun p : ℝ × ℝ ↦ asymptoticKernel 1 (proportionalThreshold (1 / 2)) 2 0 p.1 p.2)
        ((powerLawCityMeasure 1 (7 / 2)).prod (powerLawCityMeasure 1 (7 / 2))) ∧
      ¬ (1 + (2 : ℝ) - 7 / 2 < -1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [integrable_asymptoticKernel_proportionalThreshold_powerLaw_iff
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Exact power-law integrability characterization for all five raw moments (`a`, `1 + b`,
`1 + a + b`, `2 * a`, `2 + 2 * b`) entering the two-mode transmission matrix under proportional
containment (`0 < xL`, `1 < φ`). -/
theorem integrable_wMoments_proportionalThreshold_powerLaw_iff
    {xL φ : ℝ} (hxL : 0 < xL) (hφ : 1 < φ) (a b : ℝ) :
    (Integrable (fun x : ℝ ↦ x ^ a) (powerLawCityMeasure xL φ) ∧
      Integrable (fun x : ℝ ↦ x ^ (1 + b)) (powerLawCityMeasure xL φ) ∧
      Integrable (fun x : ℝ ↦ x ^ (1 + a + b)) (powerLawCityMeasure xL φ) ∧
      Integrable (fun x : ℝ ↦ x ^ (2 * a)) (powerLawCityMeasure xL φ) ∧
      Integrable (fun x : ℝ ↦ x ^ (2 + 2 * b)) (powerLawCityMeasure xL φ)) ↔
      2 + 2 * b - φ < -1 ∧ 2 * a - φ < -1 := by
  simp only [integrable_rpow_powerLawCityMeasure_iff hxL hφ]
  exact ⟨fun ⟨_, _, _, h2a, h2b⟩ ↦ ⟨h2b, h2a⟩,
    fun ⟨h2b, h2a⟩ ↦ ⟨by linarith, by linarith, by linarith, h2a, h2b⟩⟩

/-- Repaired exact power-law integrability characterization for all five raw moments (`a`, `1 + b`,
`a + b`, `2 * a - 1`, `1 + 2 * b`) entering the two-mode transmission matrix under uniform
containment (`0 < xL`, `1 < φ`). -/
theorem integrable_wMoments_uniformThreshold_powerLaw_iff
    {xL φ : ℝ} (hxL : 0 < xL) (hφ : 1 < φ) (a b : ℝ) :
    (Integrable (fun x : ℝ ↦ x ^ a) (powerLawCityMeasure xL φ) ∧
      Integrable (fun x : ℝ ↦ x ^ (1 + b)) (powerLawCityMeasure xL φ) ∧
      Integrable (fun x : ℝ ↦ x ^ (a + b)) (powerLawCityMeasure xL φ) ∧
      Integrable (fun x : ℝ ↦ x ^ (2 * a - 1)) (powerLawCityMeasure xL φ) ∧
      Integrable (fun x : ℝ ↦ x ^ (1 + 2 * b)) (powerLawCityMeasure xL φ)) ↔
      max a (2 * a - 1) - φ < -1 ∧ max (1 + b) (1 + 2 * b) - φ < -1 := by
  simp only [integrable_rpow_powerLawCityMeasure_iff hxL hφ, sub_lt_iff_lt_add, max_lt_iff]
  exact ⟨fun ⟨ha, hb1, _, h2a, h2b⟩ ↦ ⟨⟨ha, h2a⟩, ⟨hb1, h2b⟩⟩,
    fun ⟨⟨ha, h2a⟩, ⟨hb1, h2b⟩⟩ ↦ ⟨ha, hb1, by linarith, h2a, h2b⟩⟩

/-- Counterexample at `xL = 1`, `φ = 3 / 2`, `a = 3 / 5`, `b = -2 / 5` where both inequalities
`1 + 2 * b - φ < -1` and `2 * a - 1 - φ < -1` hold while neither `x ^ a` nor `x ^ (1 + b)` is
integrable under `powerLawCityMeasure xL φ`. -/
theorem counterexample_strU_reg :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 / 2 ∧
      (1 + 2 * (-2 / 5 : ℝ) - 3 / 2 < -1 ∧ 2 * (3 / 5 : ℝ) - 1 - 3 / 2 < -1) ∧
      ¬ Integrable (fun x : ℝ ↦ x ^ (3 / 5 : ℝ)) (powerLawCityMeasure 1 (3 / 2)) ∧
      ¬ Integrable (fun x : ℝ ↦ x ^ (1 + (-2 / 5 : ℝ))) (powerLawCityMeasure 1 (3 / 2)) := by
  rw [integrable_rpow_powerLawCityMeasure_iff (by norm_num) (by norm_num),
    integrable_rpow_powerLawCityMeasure_iff (by norm_num) (by norm_num)]
  norm_num

section EmpiricalDegreeProxies

variable {ι : Type*} [Fintype ι]

/-- Normalized empirical city-size distribution `|ι|⁻¹ • ∑ j, δ_{x_j}` over a finite city set. -/
def empiricalCityMeasure (x : ι → ℝ) : Measure ℝ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ j : ι, Measure.dirac (x j)

lemma empiricalCityMeasure_def (x : ι → ℝ) :
    empiricalCityMeasure x = (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ j : ι, Measure.dirac (x j) := by rfl

/-- Raw moment of the unnormalized empirical measure `∑ j, δ_{x_j}` equals `∑ j, (x j) ^ γ`. -/
theorem cityMoment_sum_dirac (x : ι → ℝ) (γ : ℝ) :
    cityMoment (∑ j : ι, Measure.dirac (x j)) γ = ∑ j : ι, x j ^ γ := by
  rw [cityMoment_def, MeasureTheory.integral_finsetSum_measure
    fun j _ ↦ integrable_dirac (by simp)]
  simp

/-- Raw moment of `empiricalCityMeasure x` equals the sample average `|ι|⁻¹ * ∑ j, (x j) ^ γ`. -/
theorem cityMoment_empiricalCityMeasure (x : ι → ℝ) (γ : ℝ) :
    cityMoment (empiricalCityMeasure x) γ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j ^ γ := by
  rw [empiricalCityMeasure_def, cityMoment_def, MeasureTheory.integral_smul_measure,
    ← cityMoment_def, cityMoment_sum_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Exact relation between transportation-graph and kernel-graph proportional indegree (and
outdegree) proxies when `m i j = mobilityKernel kM a b (x i) (x j)` and `kB = N * kC * kM`. -/
theorem tgIndegreeProxyP_eq_mul_kgIndegreeProxyP [Nonempty ι] (kB kC kM pVee a b : ℝ)
    (x : ι → ℝ) (hkB : kB = (Fintype.card ι : ℝ) * kC * kM) (i : ι) :
    let m : Matrix ι ι ℝ := Matrix.of fun u v ↦ mobilityKernel kM a b (x u) (x v)
    tgIndegreeProxyP kC pVee m i =
      (Fintype.card ι : ℝ) *
        kgIndegreeProxyP kB (Fintype.card ι) pVee a b (empiricalCityMeasure x) x i ∧
    tgIndegreeProxyP kC pVee m i =
      kgIndegreeProxyP kB (Fintype.card ι) pVee a b (∑ j : ι, Measure.dirac (x j)) x i := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [tgIndegreeProxyP_apply, kgIndegreeProxyP_apply, Matrix.of_apply,
    mobilityKernel_apply, cityMoment_empiricalCityMeasure, cityMoment_sum_dirac, hkB,
    Finset.sum_add_distrib]
  have hs1 : (∑ j : ι, kM * x j ^ (1 + b) * x i ^ a) = kM * x i ^ a * ∑ j : ι, x j ^ (1 + b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ j : ι, kM * x i ^ (1 + b) * x j ^ a) = kM * x i ^ (1 + b) * ∑ j : ι, x j ^ a :=
    (Finset.mul_sum _ _ _).symm
  rw [hs1, hs2]; exact ⟨by field_simp [hN], by field_simp [hN]⟩

/-- Exact relation between transportation-graph and kernel-graph proportional outdegree proxies
when `m i j = mobilityKernel kM a b (x i) (x j)` and `kB = N * kC * kM`. -/
theorem tgOutdegreeProxyP_eq_mul_kgOutdegreeProxyP [Nonempty ι] (kB kC kM pVee a b : ℝ)
    (x : ι → ℝ) (hkB : kB = (Fintype.card ι : ℝ) * kC * kM) (i : ι) :
    let m : Matrix ι ι ℝ := Matrix.of fun u v ↦ mobilityKernel kM a b (x u) (x v)
    tgOutdegreeProxyP kC pVee m i =
      (Fintype.card ι : ℝ) *
        kgOutdegreeProxyP kB (Fintype.card ι) pVee a b (empiricalCityMeasure x) x i ∧
    tgOutdegreeProxyP kC pVee m i =
      kgOutdegreeProxyP kB (Fintype.card ι) pVee a b (∑ j : ι, Measure.dirac (x j)) x i := by
  simpa only [tgOutdegreeProxyP_apply, kgOutdegreeProxyP_apply, ← tgIndegreeProxyP_apply,
    ← kgIndegreeProxyP_apply] using
      tgIndegreeProxyP_eq_mul_kgIndegreeProxyP kB kC kM pVee a b x hkB i

/-- Exact relation between transportation-graph and kernel-graph uniform indegree proxies for
positive city sizes `0 < x j` when `m i j = mobilityKernel kM a b (x i) (x j)`. -/
theorem tgIndegreeProxyU_eq_mul_kgIndegreeProxyU [Nonempty ι] (kB kC kM lVee a b : ℝ)
    {x : ι → ℝ} (hx : ∀ j, 0 < x j) (hkB : kB = (Fintype.card ι : ℝ) * kC * kM) (i : ι) :
    let m : Matrix ι ι ℝ := Matrix.of fun u v ↦ mobilityKernel kM a b (x u) (x v)
    tgIndegreeProxyU kC lVee m x i =
      (Fintype.card ι : ℝ) *
        kgIndegreeProxyU kB (Fintype.card ι) lVee a b (empiricalCityMeasure x) x i ∧
    tgIndegreeProxyU kC lVee m x i =
      kgIndegreeProxyU kB (Fintype.card ι) lVee a b (∑ j : ι, Measure.dirac (x j)) x i := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [tgIndegreeProxyU_apply, kgIndegreeProxyU_apply, Matrix.of_apply,
    mobilityKernel_apply, cityMoment_empiricalCityMeasure, cityMoment_sum_dirac, hkB]
  have hsum :
      (∑ j : ι, (kM * x j ^ (1 + b) * x i ^ a + kM * x i ^ (1 + b) * x j ^ a) / x j) =
        kM * x i ^ a * (∑ j : ι, x j ^ b) + kM * x i ^ (1 + b) * (∑ j : ι, x j ^ (a - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj : 0 < x j := hx j
    have h1 : x j ^ (1 + b) = x j * x j ^ b := by rw [Real.rpow_add hxj, Real.rpow_one]
    have h2 : x j ^ a = x j * x j ^ (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hxj, Real.rpow_one]
    rw [h1, h2]; field_simp [hxj.ne']
  rw [hsum]; exact ⟨by field_simp [hN], by field_simp [hN]⟩

/-- Exact relation between transportation-graph and kernel-graph uniform outdegree proxies for
`0 < x i` when `m i j = mobilityKernel kM a b (x i) (x j)` and `kB = N * kC * kM`. -/
theorem tgOutdegreeProxyU_eq_mul_kgOutdegreeProxyU [Nonempty ι] (kB kC kM lVee a b : ℝ)
    (x : ι → ℝ) {i : ι} (hxi : 0 < x i) (hkB : kB = (Fintype.card ι : ℝ) * kC * kM) :
    let m : Matrix ι ι ℝ := Matrix.of fun u v ↦ mobilityKernel kM a b (x u) (x v)
    tgOutdegreeProxyU kC lVee m x i =
      (Fintype.card ι : ℝ) *
        kgOutdegreeProxyU kB (Fintype.card ι) lVee a b (empiricalCityMeasure x) x i ∧
    tgOutdegreeProxyU kC lVee m x i =
      kgOutdegreeProxyU kB (Fintype.card ι) lVee a b (∑ j : ι, Measure.dirac (x j)) x i := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [tgOutdegreeProxyU_apply, kgOutdegreeProxyU_apply, Matrix.of_apply,
    mobilityKernel_apply, cityMoment_empiricalCityMeasure, cityMoment_sum_dirac, hkB]
  have hsum :
      (∑ j : ι, (kM * x j ^ (1 + b) * x i ^ a + kM * x i ^ (1 + b) * x j ^ a) / x i) =
        kM * x i ^ (a - 1) * (∑ j : ι, x j ^ (1 + b)) + kM * x i ^ b * (∑ j : ι, x j ^ a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : x i ^ (1 + b) = x i * x i ^ b := by rw [Real.rpow_add hxi, Real.rpow_one]
    have h2 : x i ^ a = x i * x i ^ (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hxi, Real.rpow_one]
    rw [h1, h2]; field_simp [hxi.ne']
  rw [hsum]; exact ⟨by field_simp [hN], by field_simp [hN]⟩

end EmpiricalDegreeProxies

/-! ### Log-scale OLS parameter calibration and coefficient of determination `R^2` -/

section OLSAndR2

variable {ι : Type*} [Fintype ι]

/-- For exact power-law inbound travel counts `inCount i = c * (x i) ^ a` (`0 < c`, `0 < x i`)
with non-constant `log ∘ x`, `olsSlope (log ∘ x) (log ∘ inCount)` recovers `a`. -/
theorem olsSlope_log_inbound_powerLaw {x inCount : ι → ℝ} {c a : ℝ}
    (hc : 0 < c) (hx : ∀ i, 0 < x i)
    (hvar : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (x i)))
    (hin : ∀ i, inCount i = c * x i ^ a) :
    ProbabilityTheory.olsSlope (fun i ↦ Real.log (x i)) (fun i ↦ Real.log (inCount i)) = a := by
  have hlog : (fun i ↦ Real.log (inCount i)) = fun i ↦ a * Real.log (x i) + Real.log c := by
    ext i
    rw [hin i, Real.log_mul hc.ne' (Real.rpow_pos_of_pos (hx i) a).ne', Real.log_rpow (hx i),
      add_comm]
  rw [hlog, ProbabilityTheory.olsSlope_def, ProbabilityTheory.sampleCovariance_add_const_right,
    ProbabilityTheory.sampleCovariance_const_mul_right, ProbabilityTheory.sampleCovariance_self,
    mul_div_cancel_right₀ a hvar.ne']

/-- For exact power-law outbound travel counts `outCount i = c * (x i) ^ (1 + b)` (`0 < c`,
`0 < x i`) with non-constant `log ∘ x`, `olsSlope (log ∘ x) (log ∘ outCount) - 1` recovers `b`. -/
theorem olsSlope_log_outbound_powerLaw {x outCount : ι → ℝ} {c b : ℝ}
    (hc : 0 < c) (hx : ∀ i, 0 < x i)
    (hvar : 0 < ProbabilityTheory.sampleVariance (fun i ↦ Real.log (x i)))
    (hout : ∀ i, outCount i = c * x i ^ (1 + b)) :
    ProbabilityTheory.olsSlope (fun i ↦ Real.log (x i)) (fun i ↦ Real.log (outCount i)) - 1 =
      b := by
  rw [olsSlope_log_inbound_powerLaw hc hx hvar hout]; ring

/-- Direct identification between `Statistics.varianceAccountedFor yHat y` and
`1 - (∑ i, (y i - yHat i) ^ 2) / (∑ i, (y i - sampleMean y) ^ 2)`. -/
theorem varianceAccountedFor_eq_r2_formula (yHat y : ι → ℝ) :
    Statistics.varianceAccountedFor yHat y =
      1 - (∑ i : ι, (y i - yHat i) ^ 2) / (∑ i : ι, (y i - Statistics.sampleMean y) ^ 2) := by
  rw [Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_symm,
    Statistics.residualSumSquares_def, Statistics.totalSumSquares_def]

/-- Bias-variance decomposition of the residual sum of squares into centered residual variation
plus `|ι|` times the squared sample-mean bias `(sampleMean y - sampleMean yHat) ^ 2`. -/
theorem residualSumSquares_bias_variance_decomp (yHat y : ι → ℝ) :
    Statistics.residualSumSquares yHat y =
      (∑ i : ι, ((y i - Statistics.sampleMean y) - (yHat i - Statistics.sampleMean yHat)) ^ 2) +
        (Fintype.card ι : ℝ) * (Statistics.sampleMean y - Statistics.sampleMean yHat) ^ 2 := by
  rw [Statistics.residualSumSquares_def]
  have hsplit : ∀ i : ι, (yHat i - y i) ^ 2 =
      ((y i - Statistics.sampleMean y) - (yHat i - Statistics.sampleMean yHat)) ^ 2 +
        (Statistics.sampleMean y - Statistics.sampleMean yHat) ^ 2 +
        2 * (Statistics.sampleMean y - Statistics.sampleMean yHat) *
          ((y i - Statistics.sampleMean y) - (yHat i - Statistics.sampleMean yHat)) :=
    fun _ ↦ by ring
  have hzero : (∑ i : ι,
      ((y i - Statistics.sampleMean y) - (yHat i - Statistics.sampleMean yHat))) = 0 := by
    rw [Finset.sum_sub_distrib, Statistics.sum_sub_sampleMean_eq_zero,
      Statistics.sum_sub_sampleMean_eq_zero, sub_self]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- When predictions are generated by simple OLS (`olsFitted x y`) on a non-constant regressor
(`0 < sampleVariance x`), `Statistics.varianceAccountedFor` lies in `[0, 1]`. -/
theorem varianceAccountedFor_olsFitted_mem_Icc {x : ι → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance x) (y : ι → ℝ) :
    0 ≤ Statistics.varianceAccountedFor (ProbabilityTheory.olsFitted x y) y ∧
      Statistics.varianceAccountedFor (ProbabilityTheory.olsFitted x y) y ≤ 1 := by
  rw [← ProbabilityTheory.olsR2_eq_varianceAccountedFor]
  exact ⟨ProbabilityTheory.olsR2_nonneg hx y, ProbabilityTheory.olsR2_le_one x y⟩

/-- Whenever `0 < totalSumSquares y` is strictly smaller than `|ι|` times the squared mean bias,
`Statistics.varianceAccountedFor yHat y` is strictly negative. -/
theorem varianceAccountedFor_neg_of_sq_bias_gt_tss {yHat y : ι → ℝ}
    (htss : 0 < Statistics.totalSumSquares y)
    (hbias : Statistics.totalSumSquares y <
      (Fintype.card ι : ℝ) * (Statistics.sampleMean y - Statistics.sampleMean yHat) ^ 2) :
    Statistics.varianceAccountedFor yHat y < 0 := by
  rw [Statistics.varianceAccountedFor_def, residualSumSquares_bias_variance_decomp]
  have hnn : 0 ≤ ∑ i : ι, ((y i - Statistics.sampleMean y) -
      (yHat i - Statistics.sampleMean yHat)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgt : 1 < ((∑ i : ι, ((y i - Statistics.sampleMean y) -
      (yHat i - Statistics.sampleMean yHat)) ^ 2) +
      (Fintype.card ι : ℝ) * (Statistics.sampleMean y - Statistics.sampleMean yHat) ^ 2) /
      Statistics.totalSumSquares y := (one_lt_div htss).mpr (by linarith)
  linarith

/-- Concrete probability-valued observations and biased predictions on `Fin 2` (`y = ![2/5, 3/5]`,
`yHat = ![4/5, 4/5]`) exhibiting strictly positive sample variance alongside strictly negative
`Statistics.varianceAccountedFor yHat y < 0`. -/
theorem exists_biased_predictor_varianceAccountedFor_neg :
    ∃ y yHat : Fin 2 → ℝ,
      (∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i, yHat i ∈ Set.Ioo (0 : ℝ) 1) ∧
      0 < Statistics.totalSumSquares y ∧
      Statistics.varianceAccountedFor yHat y < 0 := by
  refine ⟨![2 / 5, 3 / 5], ![4 / 5, 4 / 5], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> norm_num
  · intro i; fin_cases i <;> simp <;> norm_num
  · rw [Statistics.totalSumSquares_def, Statistics.sampleMean_def]
    simp [Fin.sum_univ_two]; norm_num
  · rw [Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_def,
      Statistics.totalSumSquares_def, Statistics.sampleMean_def]
    simp [Fin.sum_univ_two]; norm_num

end OLSAndR2

end

end Papers.arxiv_2402_03100
