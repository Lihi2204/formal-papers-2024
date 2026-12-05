module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, S. M. Sunoj, Sabana
   Anwar, "On weighted failure rate, its means and associated quantile version",
   arXiv:2404.06909v1, https://arxiv.org/abs/2404.06909v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06909.Characterizations
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Weibull.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Quantile Versions of Arithmetic, Geometric, and Harmonic Failure Rate Means

Formalization of `arXiv:2404.06909v1` (2024-04-10), Section 4
(`main.tex`, lines 396–463): quantile hazard functions
(`hazardQuantileFun`, `hazardQuantile`), quantile means (`quantileAFR`, `quantileGFR`,
`quantileHFR`), weighted-mean bridges and differential identities, monotonicity transmission (with
`Q(0⁺) > 0` counterexample), Example 4.1 (Pareto-I), and repaired Proposition 4.1 with Weibull
non-vacuity and errata counterexamples.

## Main declarations

- **Definitions and bridges**: `hazardQuantileFun`, `hazardQuantile`, `hazardRate_comp_quantile`,
  `quantileAFR`, `quantileGFR`, `quantileHFR`, `integral_mul_hazardQuantileFun`,
  `Q_eq_integral_quantileDensity`, `quantileAFR_eq_weightedAFR`, `quantileGFR_eq_weightedGFR`,
  `quantileHFR_eq_weightedHFR`, `quantileHFR_le_quantileGFR`, `quantileGFR_le_quantileAFR`,
  `quantileHFR_le_quantileAFR`.
- **Differential identities and monotonicity**: `hasDerivAt_quantileAFR`,
  `deriv_quantileAFR_mul_add`, `quantileAFR_le_hazardQuantileFun_of_monotoneOn`,
  `hazardQuantileFun_le_quantileAFR_of_antitoneOn`, `hasDerivAt_quantileHFR`,
  `quantileHFR_mul_sub_mul_deriv`, `quantileHFR_le_hazardQuantileFun_of_monotoneOn`,
  `hazardQuantileFun_le_quantileHFR_of_antitoneOn`, `monotoneOn_quantileAFR_of_monotoneOn`,
  `antitoneOn_quantileAFR_of_antitoneOn`, `monotoneOn_quantileGFR_of_monotoneOn`,
  `antitoneOn_quantileGFR_of_antitoneOn`, `monotoneOn_quantileHFR_of_monotoneOn`,
  `antitoneOn_quantileHFR_of_antitoneOn`, `paretoMeasure_one_one_quantileAFR_not_antitoneOn`.
- **Example 4.1 (Pareto-I)**: `hasDerivAt_quantile_paretoMeasure`,
  `hazardQuantileFun_paretoMeasure`, `quantileAFR_paretoMeasure`, `quantileGFR_paretoMeasure`,
  `quantileHFR_paretoMeasure`.
- **Proposition 4.1, Weibull witnesses, and errata**: `prop41_i`, `prop41_ii`, `prop41_iii`,
  `weibullMeasure_satisfies_prop41_hyps`, `quantileAFR_weibullMeasure`,
  `quantileGFR_weibullMeasure`, `quantileHFR_weibullMeasure`, `prop41_i_erratum_A_gt_one`,
  `not_exists_quantileGFR_eq_mul_of_exp_le`, `prop41_iii_erratum_copy_paste`,
  `not_exists_quantileHFR_eq_mul_of_two_le`.

## Source correspondence

- `main.tex` (lines 402–448): definitions of $h_q$, $QA$, $QG$, $QH$, differential identities,
  and monotonicity transmission (requiring $Q(0^+) = 0$).
- `main.tex` (lines 450–452): Example 4.1 for the Pareto-I quantile function.
- `main.tex` (lines 453–462): Proposition 4.1.

## Formalization Notes

- In `main.tex` (lines 457–459, Proposition 4.1), (i)–(iii) include an arbitrary constant $A$
  inside $\ln(A/(1-u))$, (ii) omits $b < e$, and (iii) repeats the formula of (ii) with $b$
  instead of $2 - c$ (requiring $0 < c < 2$). For $Q(0^+) = 0$, $A = 1$ is forced in (i)–(iii)
  (`prop41_i_erratum_A_gt_one` uses `(expMeasure 1).map (1 + ·)`), $b < e$ is necessary in (ii),
  and `prop41_iii_erratum_copy_paste` disproves line 459 at $c = 1, b = 2, A = 1, k = 1$ via a
  genuine Weibull quantile function.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2404_06909

/-! ### 1. Analytic helpers on `(0, 1)` -/

section Helpers

private lemma one_sub_pos {u : ℝ} (hu : u < 1) : 0 < 1 - u := sub_pos.mpr hu

private lemma neg_log_one_sub_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < -Real.log (1 - u) :=
  neg_pos.mpr (Real.log_neg (one_sub_pos hu.2) (by linarith [hu.1]))

private lemma hasDerivAt_neg_log_one_sub {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun p : ℝ ↦ -Real.log (1 - p)) (1 - u)⁻¹ u :=
  ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log
    (one_sub_pos hu).ne').neg).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)

private lemma hasDerivAt_log_neg_log_one_sub {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (fun p : ℝ ↦ Real.log (-Real.log (1 - p)))
      ((1 - u) * (-Real.log (1 - u)))⁻¹ u := by
  refine ((hasDerivAt_neg_log_one_sub hu.2).log (neg_log_one_sub_pos hu).ne').congr_deriv ?_
  field_simp [(one_sub_pos hu.2).ne', (neg_log_one_sub_pos hu).ne']

private lemma intervalIntegrable_of_nonneg_hasDerivAt_Ioo {f F : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousOn f (Set.Ioc 0 x)) (hf_nn : ∀ t ∈ Set.Ioc 0 x, 0 ≤ f t)
    (hF_cont : ContinuousOn F (Set.Icc 0 x))
    (hF_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt F (f t) t) : IntervalIntegrable f volume 0 x := by
  let a : ℕ → ℝ := fun n ↦ x / ((n : ℝ) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun _ ↦ div_pos hx (by positivity)
  have ha_lt : ∀ n : ℕ, a n < x := fun n ↦ div_lt_self hx (by linarith)
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfi : ∀ n : ℕ, IntegrableOn f (Set.Ioc (a n) x) volume := fun n ↦
    ((hf_cont.mono (Set.Icc_subset_Ioc_left (ha_pos n))).intervalIntegrable_of_Icc
      (ha_lt n).le).1
  have hbound : ∀ n : ℕ, (∫ t in Set.Ioc (a n) x, ‖f t‖) ≤ F x - F (a n) := fun n ↦ by
    have hnorm : ∫ t in Set.Ioc (a n) x, ‖f t‖ = ∫ t in (a n)..x, f t := by
      rw [intervalIntegral.integral_of_le (ha_lt n).le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        Real.norm_of_nonneg (hf_nn t ⟨(ha_pos n).trans ht.1, ht.2⟩)
    rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (ha_lt n).le
      (hF_cont.mono (Set.Icc_subset_Icc (ha_pos n).le le_rfl))
      (fun t ht ↦ hF_deriv t ⟨(ha_pos n).trans ht.1, ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_lt n).le).mpr (hfi n))]
  have hlim : Tendsto (fun n ↦ F x - F (a n)) atTop (𝓝 (F x - F 0)) :=
    ((continuousOn_const.sub hF_cont) 0 ⟨le_rfl, hx.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
        (Eventually.of_forall fun n ↦ ⟨(ha_pos n).le, (ha_lt n).le⟩))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
    (integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hfi ha_tend
      ((hlim.eventually (eventually_lt_nhds (by linarith : F x - F 0 < F x - F 0 + 1))).mono
        fun n hn ↦ (hbound n).trans hn.le))

private lemma intervalIntegral_pos_Ioo {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf_cont : ContinuousOn f (Set.Ioc 0 u)) (hf_pos : ∀ p ∈ Set.Ioc 0 u, 0 < f p)
    (hf_int : IntervalIntegrable f volume 0 u) : 0 < ∫ p in (0 : ℝ)..u, f p := by
  have ha : 0 < u / 2 := half_pos hu; have hax : u / 2 < u := half_lt_self hu
  have hpos : 0 < ∫ p in (u / 2)..u, f p := intervalIntegral.integral_pos hax
    (hf_cont.mono (Set.Icc_subset_Ioc_left ha))
    (fun p hp ↦ (hf_pos p ⟨ha.trans hp.1, hp.2⟩).le) ⟨u, ⟨hax.le, le_rfl⟩, hf_pos u ⟨hu, le_rfl⟩⟩
  refine hpos.trans_le ?_
  rw [intervalIntegral.integral_of_le hax.le, intervalIntegral.integral_of_le hu.le]
  exact setIntegral_mono_set hf_int.1 ((ae_restrict_iff' measurableSet_Ioc).mpr
    (ae_of_all _ fun p hp ↦ (hf_pos p hp).le))
    (Eventually.of_forall fun p hp ↦ ⟨ha.trans hp.1, hp.2⟩)

private lemma monotoneOn_weightedAFR_of_monotoneOn {w h : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioo 0 1, 0 ≤ w u)
    (hw_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable w volume 0 u)
    (hw_pos : ∀ u ∈ Set.Ioo 0 1, 0 < ∫ p in (0 : ℝ)..u, w p)
    (hwh_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ w p * h p) volume 0 u)
    (hh_mono : MonotoneOn h (Set.Ioo 0 1)) : MonotoneOn (weightedAFR w h) (Set.Ioo 0 1) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl | huv_lt
  · rfl
  · set Wu := ∫ p in (0 : ℝ)..u, w p; set Wv := ∫ p in (0 : ℝ)..v, w p
    set Iu := ∫ p in (0 : ℝ)..u, w p * h p; set Iv := ∫ p in (0 : ℝ)..v, w p * h p
    set Wuv := ∫ p in u..v, w p; set Iuv := ∫ p in u..v, w p * h p
    have hw_uv : IntervalIntegrable w volume u v := (hw_int v hv).mono_set
      (Set.uIcc_subset_uIcc (Set.uIcc_of_le hv.1.le ▸ ⟨hu.1.le, huv⟩) right_mem_uIcc)
    have hwh_uv : IntervalIntegrable (fun p ↦ w p * h p) volume u v := (hwh_int v hv).mono_set
      (Set.uIcc_subset_uIcc (Set.uIcc_of_le hv.1.le ▸ ⟨hu.1.le, huv⟩) right_mem_uIcc)
    have hW_add : Wu + Wuv = Wv :=
      intervalIntegral.integral_add_adjacent_intervals (hw_int u hu) hw_uv
    have hI_add : Iu + Iuv = Iv :=
      intervalIntegral.integral_add_adjacent_intervals (hwh_int u hu) hwh_uv
    have hW_uv_nn : 0 ≤ Wuv := by
      rw [show Wuv = ∫ p in u..v, w p from rfl, intervalIntegral.integral_of_le huv]
      exact setIntegral_nonneg measurableSet_Ioc fun p hp ↦
        hw_nn p ⟨hu.1.trans hp.1, hp.2.trans_lt hv.2⟩
    have h1 : Iu ≤ Wu * h u := by
      dsimp only [Iu, Wu]; rw [← intervalIntegral.integral_mul_const,
        intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
      exact setIntegral_mono_on (hwh_int u hu).1 ((hw_int u hu).mul_const (h u)).1
        measurableSet_Ioc fun p hp ↦ mul_le_mul_of_nonneg_left
          (hh_mono ⟨hp.1, hp.2.trans_lt hu.2⟩ hu hp.2) (hw_nn p ⟨hp.1, hp.2.trans_lt hu.2⟩)
    have h2 : Wuv * h u ≤ Iuv := by
      dsimp only [Wuv, Iuv]; rw [← intervalIntegral.integral_mul_const,
        intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_mono_on (hw_uv.mul_const (h u)).1 hwh_uv.1 measurableSet_Ioc fun p hp ↦
        mul_le_mul_of_nonneg_left (hh_mono hu ⟨hu.1.trans hp.1, hp.2.trans_lt hv.2⟩ hp.1.le)
          (hw_nn p ⟨hu.1.trans hp.1, hp.2.trans_lt hv.2⟩)
    have hcross : Iu * Wuv ≤ Wu * Iuv :=
      (mul_le_mul_of_nonneg_right h1 hW_uv_nn).trans
        (by rw [mul_assoc, mul_comm (h u) Wuv]; exact mul_le_mul_of_nonneg_left h2 (hw_pos u hu).le)
    rw [weightedAFR_def, weightedAFR_def]; change Iu / Wu ≤ Iv / Wv
    refine (div_le_div_iff₀ (hw_pos u hu) (hw_pos v hv)).mpr ?_
    change Iu * Wv ≤ Iv * Wu
    calc Iu * Wv = Iu * Wu + Iu * Wuv := by rw [← hW_add]; ring
      _ ≤ Iu * Wu + Wu * Iuv := by linarith [hcross]
      _ = Iv * Wu := by rw [← hI_add]; ring

private lemma antitoneOn_weightedAFR_of_antitoneOn {w h : ℝ → ℝ}
    (hw_nn : ∀ u ∈ Set.Ioo 0 1, 0 ≤ w u)
    (hw_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable w volume 0 u)
    (hw_pos : ∀ u ∈ Set.Ioo 0 1, 0 < ∫ p in (0 : ℝ)..u, w p)
    (hwh_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ w p * h p) volume 0 u)
    (hh_anti : AntitoneOn h (Set.Ioo 0 1)) : AntitoneOn (weightedAFR w h) (Set.Ioo 0 1) := by
  have hmono := monotoneOn_weightedAFR_of_monotoneOn hw_nn hw_int hw_pos
    (fun u hu ↦ ((hwh_int u hu).const_mul (-1)).congr_ae (ae_of_all _ fun p ↦ by ring))
    hh_anti.neg
  intro u hu v hv huv
  have hm := hmono hu hv huv
  simp only [weightedAFR_def, mul_neg, intervalIntegral.integral_neg, neg_div] at hm
  rw [weightedAFR_def, weightedAFR_def]; linarith

end Helpers

/-! ### 2. Quantile hazard function and quantile weighted means -/

section QuantileHazardAndMeans

/-- Hazard quantile function `((1 - u) * q u)⁻¹` associated with a quantile density `q`. -/
noncomputable def hazardQuantileFun (q : ℝ → ℝ) (u : ℝ) : ℝ := ((1 - u) * q u)⁻¹

/-- Definitional expansion of `hazardQuantileFun`. -/
theorem hazardQuantileFun_def (q : ℝ → ℝ) (u : ℝ) :
    hazardQuantileFun q u = ((1 - u) * q u)⁻¹ := by rfl

/-- Hazard quantile function `((1 - u) * deriv Q u)⁻¹` of a quantile function `Q`. -/
noncomputable def hazardQuantile (Q : ℝ → ℝ) (u : ℝ) : ℝ := ((1 - u) * deriv Q u)⁻¹

/-- Definitional expansion of `hazardQuantile`. -/
theorem hazardQuantile_def (Q : ℝ → ℝ) (u : ℝ) :
    hazardQuantile Q u = ((1 - u) * deriv Q u)⁻¹ := by rfl

/-- If `HasDerivAt Q (q u) u`, then `hazardQuantile Q u = hazardQuantileFun q u`. -/
theorem hazardQuantile_eq_hazardQuantileFun {Q q : ℝ → ℝ} {u : ℝ} (hQ : HasDerivAt Q (q u) u) :
    hazardQuantile Q u = hazardQuantileFun q u := by
  rw [hazardQuantile_def, hazardQuantileFun_def, hQ.deriv]

/-- Link between hazard rate and quantile hazard function for a law with continuous CDF:
`hazardRate μ (μ.quantile u) = hazardQuantile μ.quantile u`. -/
theorem hazardRate_comp_quantile {μ : Measure ℝ} (hF_cont : Continuous (cdf μ)) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) (hF_diff : DifferentiableAt ℝ (cdf μ) (μ.quantile u))
    (hQ_diff : DifferentiableAt ℝ μ.quantile u) :
    hazardRate μ (μ.quantile u) = hazardQuantile μ.quantile u := by
  have hS : 0 < survivalFun μ (μ.quantile u) := by
    rw [survivalFun_def, Measure.cdf_quantile μ hF_cont hu.1 hu.2]; exact one_sub_pos hu.2
  have hprod : deriv (cdf μ) (μ.quantile u) * deriv μ.quantile u = 1 :=
    (hF_diff.hasDerivAt.comp u hQ_diff.hasDerivAt).unique ((hasDerivAt_id u).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun p hp ↦
        Measure.cdf_quantile μ hF_cont hp.1 hp.2))
  have hq_ne : deriv μ.quantile u ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  rw [hazardRate_eq_div_of_hasDerivAt hF_diff.hasDerivAt hS, eq_inv_of_mul_eq_one_left hprod,
    survivalFun_def, Measure.cdf_quantile μ hF_cont hu.1 hu.2, hazardQuantile_def]
  field_simp [hq_ne, (one_sub_pos hu.2).ne']

/-- Variant of `hazardRate_comp_quantile` for `HasDerivAt μ.quantile (q u) u`. -/
theorem hazardRate_comp_quantile_eq_hazardQuantileFun {μ : Measure ℝ} (hF_cont : Continuous (cdf μ))
    {q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hF_diff : DifferentiableAt ℝ (cdf μ) (μ.quantile u))
    (hQ_deriv : HasDerivAt μ.quantile (q u) u) :
    hazardRate μ (μ.quantile u) = hazardQuantileFun q u :=
  (hazardRate_comp_quantile hF_cont hu hF_diff hQ_deriv.differentiableAt).trans
    (hazardQuantile_eq_hazardQuantileFun hQ_deriv)

/-- Quantile arithmetic failure rate mean (QA): `-log (1 - u) / Q u`. -/
noncomputable def quantileAFR (Q : ℝ → ℝ) (u : ℝ) : ℝ := -Real.log (1 - u) / Q u

/-- Definitional expansion of `quantileAFR`. -/
theorem quantileAFR_def (Q : ℝ → ℝ) (u : ℝ) : quantileAFR Q u = -Real.log (1 - u) / Q u := by rfl

/-- Quantile geometric failure rate mean (QG):
`exp (-(∫ p in 0..u, q p * log ((1 - p) * q p)) / Q u)`. -/
noncomputable def quantileGFR (Q q : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(∫ p in (0 : ℝ)..u, q p * Real.log ((1 - p) * q p)) / Q u)

/-- Definitional expansion of `quantileGFR`. -/
theorem quantileGFR_def (Q q : ℝ → ℝ) (u : ℝ) :
    quantileGFR Q q u =
      Real.exp (-(∫ p in (0 : ℝ)..u, q p * Real.log ((1 - p) * q p)) / Q u) := by rfl

/-- Quantile harmonic failure rate mean (QH): `Q u / (∫ p in 0..u, (1 - p) * (q p) ^ 2)`. -/
noncomputable def quantileHFR (Q q : ℝ → ℝ) (u : ℝ) : ℝ :=
  Q u / (∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2)

/-- Definitional expansion of `quantileHFR`. -/
theorem quantileHFR_def (Q q : ℝ → ℝ) (u : ℝ) :
    quantileHFR Q q u = Q u / (∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2) := by rfl

/-- Equivalence `quantileGFR Q q u = exp ((∫ p in 0..u, q p * log (hazardQuantileFun q p)) / Q u)`
for `0 ≤ u`. -/
theorem quantileGFR_eq_exp_integral_log_hazardQuantileFun (Q q : ℝ → ℝ) {u : ℝ} (hu0 : 0 ≤ u) :
    quantileGFR Q q u =
      Real.exp ((∫ p in (0 : ℝ)..u, q p * Real.log (hazardQuantileFun q p)) / Q u) := by
  have hint : -(∫ p in (0 : ℝ)..u, q p * Real.log ((1 - p) * q p)) =
      ∫ p in (0 : ℝ)..u, q p * Real.log (hazardQuantileFun q p) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hu0,
      intervalIntegral.integral_of_le hu0]
    exact setIntegral_congr_fun measurableSet_Ioc fun p _ ↦ by
      rw [hazardQuantileFun_def, Real.log_inv]; ring
  rw [quantileGFR_def, hint]

/-- Log-integral splitting identity for `quantileGFR` when `Q u ≠ 0` and integrability holds. -/
theorem mul_log_quantileGFR_eq_sub {Q q : ℝ → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hQ_ne : Q u ≠ 0)
    (h1 : IntervalIntegrable (fun p ↦ q p * Real.log (1 - p)) volume 0 u)
    (h2 : IntervalIntegrable (fun p ↦ q p * Real.log (q p)) volume 0 u)
    (hu1 : u < 1) (hq_pos : ∀ p ∈ Set.Ioc 0 u, 0 < q p) :
    Q u * Real.log (quantileGFR Q q u) =
      -(∫ p in (0 : ℝ)..u, q p * Real.log (1 - p)) - ∫ p in (0 : ℝ)..u, q p * Real.log (q p) := by
  rw [quantileGFR_def, Real.log_exp, mul_div_cancel₀ _ hQ_ne]
  have hint : ∫ p in (0 : ℝ)..u, q p * Real.log ((1 - p) * q p) =
      (∫ p in (0 : ℝ)..u, q p * Real.log (1 - p)) + ∫ p in (0 : ℝ)..u, q p * Real.log (q p) := by
    rw [← intervalIntegral.integral_add h1 h2, intervalIntegral.integral_of_le hu0,
      intervalIntegral.integral_of_le hu0]
    exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
      rw [Real.log_mul (one_sub_pos (hp.2.trans_lt hu1)).ne' (hq_pos p hp).ne', mul_add]
  rw [hint]; ring

/-- Unconditional form `quantileHFR Q q u = Q u / (∫ p in 0..u, q p / hazardQuantileFun q p)`. -/
theorem quantileHFR_eq_div_integral_div_hazardQuantileFun (Q q : ℝ → ℝ) (u : ℝ) :
    quantileHFR Q q u = Q u / (∫ p in (0 : ℝ)..u, q p / hazardQuantileFun q p) := by
  simp only [quantileHFR_def, hazardQuantileFun_def, div_inv_eq_mul]; congr 2; ext p; ring

/-- Integral identity `∫ p in 0..u, q p * hazardQuantileFun q p = -Real.log (1 - u)` for `0 ≤ u < 1`
when `q p ≠ 0` on `Ioc 0 u`. -/
theorem integral_mul_hazardQuantileFun {q : ℝ → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hq_ne : ∀ p ∈ Set.Ioc 0 u, q p ≠ 0) :
    ∫ p in (0 : ℝ)..u, q p * hazardQuantileFun q p = -Real.log (1 - u) := by
  have hcongr : ∫ p in (0 : ℝ)..u, q p * hazardQuantileFun q p = ∫ p in (0 : ℝ)..u, (1 - p)⁻¹ := by
    rw [intervalIntegral.integral_of_le hu0, intervalIntegral.integral_of_le hu0]
    exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
      rw [hazardQuantileFun_def]; field_simp [hq_ne p hp]
  have hcont : ContinuousOn (fun p : ℝ ↦ (1 - p)⁻¹) (Set.Icc 0 u) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun p hp ↦
      (one_sub_pos (hp.2.trans_lt hu1)).ne'
  have hF_deriv : ∀ p ∈ Set.uIcc 0 u, HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 - p)⁻¹ p :=
    fun p hp ↦ hasDerivAt_neg_log_one_sub ((Set.uIcc_of_le hu0 ▸ hp).2.trans_lt hu1)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont.intervalIntegrable_of_Icc hu0)]
  simp

/-- Integral recovery of `Q u` from `q` when `Tendsto Q (𝓝[>] 0) (𝓝 0)` and `HasDerivAt Q (q p) p`
on `(0, u)`. -/
theorem Q_eq_integral_of_tendsto_nhdsGT_zero {Q q : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hQ_cont : ContinuousOn Q (Set.Ioc 0 u)) (hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 0))
    (hQ_deriv : ∀ p ∈ Set.Ioo 0 u, HasDerivAt Q (q p) p)
    (hq_int : IntervalIntegrable q volume 0 u) : Q u = ∫ p in (0 : ℝ)..u, q p := by
  have hftc : ∀ ε ∈ Set.Ioo 0 u, ∫ p in ε..u, q p = Q u - Q ε := fun ε hε ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
      (hQ_cont.mono (Set.Icc_subset_Ioc_left hε.1))
      (fun t ht ↦ hQ_deriv t ⟨hε.1.trans ht.1, ht.2⟩)
      (hq_int.mono_set (Set.uIcc_subset_uIcc (a₁ := ε) (b₁ := u) (a₂ := 0) (b₂ := u)
        (Set.uIcc_of_le hu.le ▸ ⟨hε.1.le, hε.2.le⟩) right_mem_uIcc))
  have hcont : ContinuousOn (fun ε ↦ (∫ p in (0 : ℝ)..u, q p) - ∫ p in (0 : ℝ)..ε, q p)
      (Set.Icc 0 u) := continuousOn_const.sub (Set.uIcc_of_le hu.le ▸
    intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc)
  have h0 : Tendsto (fun ε ↦ (∫ p in (0 : ℝ)..u, q p) - ∫ p in (0 : ℝ)..ε, q p)
      (𝓝[>] 0) (𝓝 (∫ p in (0 : ℝ)..u, q p)) := by
    have ht := (hcont 0 ⟨le_rfl, hu.le⟩).tendsto
    simp only [intervalIntegral.integral_same, sub_zero] at ht
    exact ht.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hu) Set.Ioo_subset_Icc_self))
  have hlimL : Tendsto (fun ε ↦ ∫ p in ε..u, q p) (𝓝[>] 0) (𝓝 (∫ p in (0 : ℝ)..u, q p)) :=
    h0.congr' (Eventually.mono (Ioo_mem_nhdsGT hu) fun ε hε ↦ by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hq_int.mono_set (Set.uIcc_subset_uIcc (a₁ := (0 : ℝ)) (b₁ := ε) (a₂ := 0) (b₂ := u)
          left_mem_uIcc (Set.uIcc_of_le hu.le ▸ ⟨hε.1.le, hε.2.le⟩)))
        (hq_int.mono_set (Set.uIcc_subset_uIcc (a₁ := ε) (b₁ := u) (a₂ := 0) (b₂ := u)
          (Set.uIcc_of_le hu.le ▸ ⟨hε.1.le, hε.2.le⟩) right_mem_uIcc))])
  exact (tendsto_nhds_unique (hlimL.congr' (Eventually.mono (Ioo_mem_nhdsGT hu) hftc))
    (by simpa using tendsto_const_nhds.sub hQ_lim)).symm

/-- Integral recovery of `Q u` from `q` when `Q 0 = 0`, `ContinuousOn Q (Icc 0 u)`, and
`HasDerivAt Q (q p) p` on `(0, u)`. -/
theorem Q_eq_integral_quantileDensity {Q q : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hQ_cont : ContinuousOn Q (Set.Icc 0 u)) (hQ0 : Q 0 = 0)
    (hQ_deriv : ∀ p ∈ Set.Ioo 0 u, HasDerivAt Q (q p) p)
    (hq_int : IntervalIntegrable q volume 0 u) : Q u = ∫ p in (0 : ℝ)..u, q p := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hQ_cont hQ_deriv hq_int, hQ0,
    sub_zero]

/-- Weighted-mean bridge for `quantileAFR` when `Q u = ∫ p in 0..u, q p`. -/
theorem quantileAFR_eq_weightedAFR {Q q : ℝ → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hQ_int : Q u = ∫ p in (0 : ℝ)..u, q p) (hq_ne : ∀ p ∈ Set.Ioc 0 u, q p ≠ 0) :
    quantileAFR Q u = weightedAFR q (hazardQuantileFun q) u := by
  rw [quantileAFR_def, weightedAFR_def, hQ_int, integral_mul_hazardQuantileFun hu0 hu1 hq_ne]

/-- Weighted-mean bridge for `quantileGFR` when `Q u = ∫ p in 0..u, q p`. -/
theorem quantileGFR_eq_weightedGFR {Q q : ℝ → ℝ} {u : ℝ} (hu0 : 0 ≤ u)
    (hQ_int : Q u = ∫ p in (0 : ℝ)..u, q p) :
    quantileGFR Q q u = weightedGFR q (hazardQuantileFun q) u := by
  rw [quantileGFR_eq_exp_integral_log_hazardQuantileFun Q q hu0, weightedGFR_def, hQ_int]

/-- Weighted-mean bridge for `quantileHFR` when `Q u = ∫ p in 0..u, q p`. -/
theorem quantileHFR_eq_weightedHFR {Q q : ℝ → ℝ} {u : ℝ}
    (hQ_int : Q u = ∫ p in (0 : ℝ)..u, q p) :
    quantileHFR Q q u = weightedHFR q (hazardQuantileFun q) u := by
  rw [quantileHFR_eq_div_integral_div_hazardQuantileFun, weightedHFR_def, hQ_int]

private lemma Q_pos_and_mul_hazardQuantileFun_integrable {Q q : ℝ → ℝ} {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) (hQ_cont : ContinuousOn Q (Set.Icc 0 u)) (hQ0 : Q 0 = 0)
    (hQ_deriv : ∀ p ∈ Set.Ioo 0 u, HasDerivAt Q (q p) p)
    (hq_pos : ∀ p ∈ Set.Ioc 0 u, 0 < q p) :
    0 < Q u ∧ IntervalIntegrable (fun p ↦ q p * hazardQuantileFun q p) volume 0 u := by
  have hQ_pos : 0 < Q u := by
    rw [← hQ0]
    exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 u) hQ_cont
      (fun p hp ↦ (hQ_deriv p (by rwa [interior_Icc] at hp)).hasDerivWithinAt)
      (fun p hp ↦ hq_pos p (Set.Ioo_subset_Ioc_self (by rwa [interior_Icc] at hp)))
      ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩ hu.1
  have hinv_int : IntervalIntegrable (fun p : ℝ ↦ (1 - p)⁻¹) volume 0 u :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun (p : ℝ) (hp : p ∈ Set.Icc 0 u) ↦
      (one_sub_pos (hp.2.trans_lt hu.2)).ne').intervalIntegrable_of_Icc hu.1.le
  refine ⟨hQ_pos, hinv_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (ae_of_all _ fun p hp ↦ ?_))⟩
  rw [Set.uIoc_of_le hu.1.le] at hp; dsimp only
  rw [hazardQuantileFun_def]; field_simp [(hq_pos p hp).ne', (one_sub_pos (hp.2.trans_lt hu.2)).ne']

/-- `quantileHFR ≤ quantileGFR` under `Q 0 = 0` and regularity/integrability assumptions. -/
theorem quantileHFR_le_quantileGFR {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hQ_cont : ContinuousOn Q (Set.Icc 0 u)) (hQ0 : Q 0 = 0)
    (hQ_deriv : ∀ p ∈ Set.Ioo 0 u, HasDerivAt Q (q p) p) (hq_pos : ∀ p ∈ Set.Ioc 0 u, 0 < q p)
    (hq_int : IntervalIntegrable q volume 0 u)
    (hlog_int : IntervalIntegrable (fun p ↦ q p * Real.log (hazardQuantileFun q p)) volume 0 u)
    (hdiv_int : IntervalIntegrable (fun p ↦ q p / hazardQuantileFun q p) volume 0 u) :
    quantileHFR Q q u ≤ quantileGFR Q q u := by
  have hQ_eq := Q_eq_integral_quantileDensity hu.1.le hQ_cont hQ0 hQ_deriv hq_int
  obtain ⟨hQ_pos, _⟩ := Q_pos_and_mul_hazardQuantileFun_integrable hu hQ_cont hQ0 hQ_deriv hq_pos
  rw [quantileHFR_eq_weightedHFR hQ_eq, quantileGFR_eq_weightedGFR hu.1.le hQ_eq]
  exact weightedHFR_le_weightedGFR hu.1 (fun p hp ↦ (hq_pos p hp).le) (hQ_eq ▸ hQ_pos)
    (fun p hp ↦ inv_pos.mpr (mul_pos (one_sub_pos (hp.2.trans_lt hu.2)) (hq_pos p hp)))
    hq_int hlog_int hdiv_int

/-- `quantileGFR ≤ quantileAFR` under `Q 0 = 0` and regularity/integrability assumptions. -/
theorem quantileGFR_le_quantileAFR {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hQ_cont : ContinuousOn Q (Set.Icc 0 u)) (hQ0 : Q 0 = 0)
    (hQ_deriv : ∀ p ∈ Set.Ioo 0 u, HasDerivAt Q (q p) p) (hq_pos : ∀ p ∈ Set.Ioc 0 u, 0 < q p)
    (hq_int : IntervalIntegrable q volume 0 u)
    (hlog_int : IntervalIntegrable (fun p ↦ q p * Real.log (hazardQuantileFun q p)) volume 0 u) :
    quantileGFR Q q u ≤ quantileAFR Q u := by
  have hQ_eq := Q_eq_integral_quantileDensity hu.1.le hQ_cont hQ0 hQ_deriv hq_int
  obtain ⟨hQ_pos, hmul_int⟩ :=
    Q_pos_and_mul_hazardQuantileFun_integrable hu hQ_cont hQ0 hQ_deriv hq_pos
  rw [quantileGFR_eq_weightedGFR hu.1.le hQ_eq,
    quantileAFR_eq_weightedAFR hu.1.le hu.2 hQ_eq (fun p hp ↦ (hq_pos p hp).ne')]
  exact weightedGFR_le_weightedAFR hu.1 (fun p hp ↦ (hq_pos p hp).le) (hQ_eq ▸ hQ_pos)
    (fun p hp ↦ inv_pos.mpr (mul_pos (one_sub_pos (hp.2.trans_lt hu.2)) (hq_pos p hp)))
    hq_int hmul_int hlog_int

/-- `quantileHFR ≤ quantileAFR` under `Q 0 = 0` and regularity/integrability assumptions. -/
theorem quantileHFR_le_quantileAFR {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hQ_cont : ContinuousOn Q (Set.Icc 0 u)) (hQ0 : Q 0 = 0)
    (hQ_deriv : ∀ p ∈ Set.Ioo 0 u, HasDerivAt Q (q p) p) (hq_pos : ∀ p ∈ Set.Ioc 0 u, 0 < q p)
    (hq_int : IntervalIntegrable q volume 0 u)
    (hdiv_int : IntervalIntegrable (fun p ↦ q p / hazardQuantileFun q p) volume 0 u) :
    quantileHFR Q q u ≤ quantileAFR Q u := by
  have hQ_eq := Q_eq_integral_quantileDensity hu.1.le hQ_cont hQ0 hQ_deriv hq_int
  obtain ⟨hQ_pos, hmul_int⟩ :=
    Q_pos_and_mul_hazardQuantileFun_integrable hu hQ_cont hQ0 hQ_deriv hq_pos
  rw [quantileHFR_eq_weightedHFR hQ_eq,
    quantileAFR_eq_weightedAFR hu.1.le hu.2 hQ_eq (fun p hp ↦ (hq_pos p hp).ne')]
  exact weightedHFR_le_weightedAFR hu.1 (fun p hp ↦ (hq_pos p hp).le) (hQ_eq ▸ hQ_pos)
    (fun p hp ↦ inv_pos.mpr (mul_pos (one_sub_pos (hp.2.trans_lt hu.2)) (hq_pos p hp)))
    hq_int hmul_int hdiv_int

end QuantileHazardAndMeans

/-! ### 3. Differential identities, monotonicity transmission, and `Q(0⁺) > 0` counterexample -/

section DifferentialAndMonotonicity

/-- Derivative of `quantileAFR Q` at `u ∈ (0, 1)`. -/
theorem hasDerivAt_quantileAFR {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hQ_deriv : HasDerivAt Q (q u) u) (hQ_ne : Q u ≠ 0) :
    HasDerivAt (quantileAFR Q) (((1 - u)⁻¹ * Q u + Real.log (1 - u) * q u) / (Q u) ^ 2) u := by
  refine ((hasDerivAt_neg_log_one_sub hu.2).div hQ_deriv hQ_ne).congr_deriv ?_; ring

/-- Differential identity for `quantileAFR` (holds without `Q 0 = 0`):
`deriv (quantileAFR Q) u * Q u + quantileAFR Q u * q u = (1 - u)⁻¹`. -/
theorem deriv_quantileAFR_mul_add {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hQ_deriv : HasDerivAt Q (q u) u) (hQ_ne : Q u ≠ 0) :
    deriv (quantileAFR Q) u * Q u + quantileAFR Q u * q u = (1 - u)⁻¹ := by
  rw [(hasDerivAt_quantileAFR hu hQ_deriv hQ_ne).deriv, quantileAFR_def]; field_simp [hQ_ne]; ring

/-- When `quantileAFR Q` is monotone on `(0, 1)`, `quantileAFR Q u ≤ hazardQuantileFun q u`. -/
theorem quantileAFR_le_hazardQuantileFun_of_monotoneOn {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hmono : MonotoneOn (quantileAFR Q) (Set.Ioo 0 1)) (hQ_deriv : HasDerivAt Q (q u) u)
    (hQ_pos : 0 < Q u) (hq_pos : 0 < q u) : quantileAFR Q u ≤ hazardQuantileFun q u := by
  have hd := hasDerivAt_quantileAFR hu hQ_deriv hQ_pos.ne'
  have hderiv_nn : 0 ≤ deriv (quantileAFR Q) u := by
    rw [hd.deriv, ← hd.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hu)]
    exact hmono.derivWithin_nonneg
  have hmul : quantileAFR Q u * q u ≤ (1 - u)⁻¹ := by
    linarith [deriv_quantileAFR_mul_add hu hQ_deriv hQ_pos.ne', mul_nonneg hderiv_nn hQ_pos.le]
  rw [hazardQuantileFun_def, mul_inv_rev, mul_comm (q u)⁻¹]; exact (le_mul_inv_iff₀ hq_pos).mpr hmul

/-- When `quantileAFR Q` is antitone on `(0, 1)`, `hazardQuantileFun q u ≤ quantileAFR Q u`. -/
theorem hazardQuantileFun_le_quantileAFR_of_antitoneOn {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hanti : AntitoneOn (quantileAFR Q) (Set.Ioo 0 1)) (hQ_deriv : HasDerivAt Q (q u) u)
    (hQ_pos : 0 < Q u) (hq_pos : 0 < q u) : hazardQuantileFun q u ≤ quantileAFR Q u := by
  have hd := hasDerivAt_quantileAFR hu hQ_deriv hQ_pos.ne'
  have hderiv_np : deriv (quantileAFR Q) u ≤ 0 := by
    rw [hd.deriv, ← hd.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hu)]
    exact hanti.derivWithin_nonpos
  have hmul : (1 - u)⁻¹ ≤ quantileAFR Q u * q u := by
    linarith [deriv_quantileAFR_mul_add hu hQ_deriv hQ_pos.ne',
      mul_nonpos_of_nonpos_of_nonneg hderiv_np hQ_pos.le]
  rw [hazardQuantileFun_def, mul_inv_rev, mul_comm (q u)⁻¹]; exact (mul_inv_le_iff₀ hq_pos).mpr hmul

/-- Derivative of `quantileHFR Q q` at `u ∈ (0, 1)`. -/
theorem hasDerivAt_quantileHFR {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hQ_deriv : HasDerivAt Q (q u) u) (hq_cont : ContinuousOn q (Set.Ioo 0 1))
    (hI_int : IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u)
    (hI_ne : ∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2 ≠ 0) :
    HasDerivAt (quantileHFR Q q)
      ((q u * (∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2) -
        Q u * ((1 - u) * (q u) ^ 2)) / (∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2) ^ 2) u :=
  have hf_cont : ContinuousOn (fun p ↦ (1 - p) * (q p) ^ 2) (Set.Ioo 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul (hq_cont.pow 2)
  hQ_deriv.div (intervalIntegral.integral_hasDerivAt_right hI_int
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
    ((hf_cont u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2))) hI_ne

/-- Differential identity for `quantileHFR` (holds without `Q 0 = 0`):
`quantileHFR Q q u * q u - Q u * deriv (quantileHFR Q q) u =
(1 - u) * (q u) ^ 2 * (quantileHFR Q q u) ^ 2`. -/
theorem quantileHFR_mul_sub_mul_deriv {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hQ_deriv : HasDerivAt Q (q u) u) (hq_cont : ContinuousOn q (Set.Ioo 0 1))
    (hI_int : IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u)
    (hI_ne : ∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2 ≠ 0) :
    quantileHFR Q q u * q u - Q u * deriv (quantileHFR Q q) u =
      (1 - u) * (q u) ^ 2 * (quantileHFR Q q u) ^ 2 := by
  rw [(hasDerivAt_quantileHFR hu hQ_deriv hq_cont hI_int hI_ne).deriv, quantileHFR_def]
  field_simp [hI_ne]; ring

/-- When `quantileHFR Q q` is monotone on `(0, 1)`, `quantileHFR Q q u ≤ hazardQuantileFun q u`. -/
theorem quantileHFR_le_hazardQuantileFun_of_monotoneOn {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hmono : MonotoneOn (quantileHFR Q q) (Set.Ioo 0 1)) (hQ_deriv : HasDerivAt Q (q u) u)
    (hq_cont : ContinuousOn q (Set.Ioo 0 1))
    (hI_int : IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u)
    (hI_pos : 0 < ∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2) (hQ_pos : 0 < Q u)
    (hq_pos : 0 < q u) : quantileHFR Q q u ≤ hazardQuantileFun q u := by
  have hd := hasDerivAt_quantileHFR hu hQ_deriv hq_cont hI_int hI_pos.ne'
  have hderiv_nn : 0 ≤ deriv (quantileHFR Q q) u := by
    rw [hd.deriv, ← hd.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hu)]
    exact hmono.derivWithin_nonneg
  have hle : (1 - u) * (q u) ^ 2 * (quantileHFR Q q u) ^ 2 ≤ quantileHFR Q q u * q u := by
    linarith [quantileHFR_mul_sub_mul_deriv hu hQ_deriv hq_cont hI_int hI_pos.ne',
      mul_nonneg hQ_pos.le hderiv_nn]
  have hmul : (1 - u) * q u * quantileHFR Q q u ≤ 1 := by
    have hp : 0 < q u * quantileHFR Q q u := mul_pos hq_pos (div_pos hQ_pos hI_pos); nlinarith
  rw [hazardQuantileFun_def, ← one_div, le_div_iff₀ (mul_pos (one_sub_pos hu.2) hq_pos)]; linarith

/-- When `quantileHFR Q q` is antitone on `(0, 1)`, `hazardQuantileFun q u ≤ quantileHFR Q q u`. -/
theorem hazardQuantileFun_le_quantileHFR_of_antitoneOn {Q q : ℝ → ℝ} {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hanti : AntitoneOn (quantileHFR Q q) (Set.Ioo 0 1)) (hQ_deriv : HasDerivAt Q (q u) u)
    (hq_cont : ContinuousOn q (Set.Ioo 0 1))
    (hI_int : IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u)
    (hI_pos : 0 < ∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2) (hQ_pos : 0 < Q u)
    (hq_pos : 0 < q u) : hazardQuantileFun q u ≤ quantileHFR Q q u := by
  have hd := hasDerivAt_quantileHFR hu hQ_deriv hq_cont hI_int hI_pos.ne'
  have hderiv_np : deriv (quantileHFR Q q) u ≤ 0 := by
    rw [hd.deriv, ← hd.hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hu)]
    exact hanti.derivWithin_nonpos
  have hle : quantileHFR Q q u * q u ≤ (1 - u) * (q u) ^ 2 * (quantileHFR Q q u) ^ 2 := by
    linarith [quantileHFR_mul_sub_mul_deriv hu hQ_deriv hq_cont hI_int hI_pos.ne',
      mul_nonpos_of_nonneg_of_nonpos hQ_pos.le hderiv_np]
  have hmul : 1 ≤ (1 - u) * q u * quantileHFR Q q u := by
    have hp : 0 < q u * quantileHFR Q q u := mul_pos hq_pos (div_pos hQ_pos hI_pos); nlinarith
  rw [hazardQuantileFun_def, ← one_div, div_le_iff₀ (mul_pos (one_sub_pos hu.2) hq_pos)]; linarith

private lemma Q_eq_Ioo {Q q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Ico 0 1)) (hQ0 : Q 0 = 0)
    (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u) :
    ∀ u ∈ Set.Ioo 0 1, Q u = ∫ p in (0 : ℝ)..u, q p := fun u hu ↦
  Q_eq_integral_quantileDensity hu.1.le (hQ_cont.mono (Set.Icc_subset_Ico_right hu.2)) hQ0
    (fun p hp ↦ hQ_deriv p ⟨hp.1, hp.2.trans hu.2⟩) (hq_int u hu)

private lemma Q_pos_and_mul_hq_Ioo {Q q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Ico 0 1))
    (hQ0 : Q 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    0 < Q u ∧ IntervalIntegrable (fun p ↦ q p * hazardQuantileFun q p) volume 0 u :=
  Q_pos_and_mul_hazardQuantileFun_integrable hu (hQ_cont.mono (Set.Icc_subset_Ico_right hu.2)) hQ0
    (fun p hp ↦ hQ_deriv p ⟨hp.1, hp.2.trans hu.2⟩)
    (fun p hp ↦ hq_pos p ⟨hp.1, hp.2.trans_lt hu.2⟩)

private lemma quantileHFR_inv_weightedAFR_pos {Q q : ℝ → ℝ}
    (hQ_eq : ∀ u ∈ Set.Ioo 0 1, Q u = ∫ p in (0 : ℝ)..u, q p) (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Q u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hinv_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ q p * (hazardQuantileFun q p)⁻¹) volume 0 u)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < weightedAFR q (fun p ↦ (hazardQuantileFun q p)⁻¹) t :=
  weightedAFR_pos ht.1 (fun p hp ↦ (hq_pos p ⟨hp.1, hp.2.trans_lt ht.2⟩).le)
    (hQ_eq t ht ▸ hQ_pos t ht) (fun p hp ↦ by
      simpa [hazardQuantileFun_def] using
        mul_pos (one_sub_pos (hp.2.trans_lt ht.2)) (hq_pos p ⟨hp.1, hp.2.trans_lt ht.2⟩))
    (hinv_int t ht)

/-- Monotonicity transmission for `quantileAFR` when `Q 0 = 0`. -/
theorem monotoneOn_quantileAFR_of_monotoneOn {Q q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Ico 0 1))
    (hQ0 : Q 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u)
    (hh_mono : MonotoneOn (hazardQuantileFun q) (Set.Ioo 0 1)) :
    MonotoneOn (quantileAFR Q) (Set.Ioo 0 1) :=
  let hQ_eq := Q_eq_Ioo hQ_cont hQ0 hQ_deriv hq_int
  (monotoneOn_weightedAFR_of_monotoneOn (fun u hu ↦ (hq_pos u hu).le) hq_int
    (fun u hu ↦ hQ_eq u hu ▸ (Q_pos_and_mul_hq_Ioo hQ_cont hQ0 hQ_deriv hq_pos hu).1)
    (fun _ hu ↦ (Q_pos_and_mul_hq_Ioo hQ_cont hQ0 hQ_deriv hq_pos hu).2) hh_mono).congr
    fun u hu ↦ (quantileAFR_eq_weightedAFR hu.1.le hu.2 (hQ_eq u hu)
      fun p hp ↦ (hq_pos p ⟨hp.1, hp.2.trans_lt hu.2⟩).ne').symm

/-- Antitonicity transmission for `quantileAFR` when `Q 0 = 0`. -/
theorem antitoneOn_quantileAFR_of_antitoneOn {Q q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Ico 0 1))
    (hQ0 : Q 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u)
    (hh_anti : AntitoneOn (hazardQuantileFun q) (Set.Ioo 0 1)) :
    AntitoneOn (quantileAFR Q) (Set.Ioo 0 1) :=
  let hQ_eq := Q_eq_Ioo hQ_cont hQ0 hQ_deriv hq_int
  (antitoneOn_weightedAFR_of_antitoneOn (fun u hu ↦ (hq_pos u hu).le) hq_int
    (fun u hu ↦ hQ_eq u hu ▸ (Q_pos_and_mul_hq_Ioo hQ_cont hQ0 hQ_deriv hq_pos hu).1)
    (fun _ hu ↦ (Q_pos_and_mul_hq_Ioo hQ_cont hQ0 hQ_deriv hq_pos hu).2) hh_anti).congr
    fun u hu ↦ (quantileAFR_eq_weightedAFR hu.1.le hu.2 (hQ_eq u hu)
      fun p hp ↦ (hq_pos p ⟨hp.1, hp.2.trans_lt hu.2⟩).ne').symm

/-- Monotonicity transmission for `quantileGFR` when `Q 0 = 0`. -/
theorem monotoneOn_quantileGFR_of_monotoneOn {Q q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Ico 0 1))
    (hQ0 : Q 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u)
    (hlog_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ q p * Real.log (hazardQuantileFun q p)) volume 0 u)
    (hh_mono : MonotoneOn (hazardQuantileFun q) (Set.Ioo 0 1)) :
    MonotoneOn (quantileGFR Q q) (Set.Ioo 0 1) := by
  have hQ_eq := Q_eq_Ioo hQ_cont hQ0 hQ_deriv hq_int
  have hwA := monotoneOn_weightedAFR_of_monotoneOn (fun u hu ↦ (hq_pos u hu).le) hq_int
    (fun u hu ↦ hQ_eq u hu ▸ (Q_pos_and_mul_hq_Ioo hQ_cont hQ0 hQ_deriv hq_pos hu).1)
    hlog_int fun a ha b hb hab ↦ Real.log_le_log
      (inv_pos.mpr (mul_pos (one_sub_pos ha.2) (hq_pos a ha))) (hh_mono ha hb hab)
  intro u hu v hv huv; have hle := hwA hu hv huv; rw [weightedAFR_def, weightedAFR_def] at hle
  rw [quantileGFR_eq_weightedGFR hu.1.le (hQ_eq u hu),
    quantileGFR_eq_weightedGFR hv.1.le (hQ_eq v hv), weightedGFR_def, weightedGFR_def]
  exact Real.exp_le_exp.mpr hle

/-- Antitonicity transmission for `quantileGFR` when `Q 0 = 0`. -/
theorem antitoneOn_quantileGFR_of_antitoneOn {Q q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Ico 0 1))
    (hQ0 : Q 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u)
    (hlog_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ q p * Real.log (hazardQuantileFun q p)) volume 0 u)
    (hh_anti : AntitoneOn (hazardQuantileFun q) (Set.Ioo 0 1)) :
    AntitoneOn (quantileGFR Q q) (Set.Ioo 0 1) := by
  have hQ_eq := Q_eq_Ioo hQ_cont hQ0 hQ_deriv hq_int
  have hwA := antitoneOn_weightedAFR_of_antitoneOn (fun u hu ↦ (hq_pos u hu).le) hq_int
    (fun u hu ↦ hQ_eq u hu ▸ (Q_pos_and_mul_hq_Ioo hQ_cont hQ0 hQ_deriv hq_pos hu).1)
    hlog_int fun a ha b hb hab ↦ Real.log_le_log
      (inv_pos.mpr (mul_pos (one_sub_pos hb.2) (hq_pos b hb))) (hh_anti ha hb hab)
  intro u hu v hv huv; have hle := hwA hu hv huv; rw [weightedAFR_def, weightedAFR_def] at hle
  rw [quantileGFR_eq_weightedGFR hu.1.le (hQ_eq u hu),
    quantileGFR_eq_weightedGFR hv.1.le (hQ_eq v hv), weightedGFR_def, weightedGFR_def]
  exact Real.exp_le_exp.mpr hle

/-- Monotonicity transmission for `quantileHFR` when `Q 0 = 0`. -/
theorem monotoneOn_quantileHFR_of_monotoneOn {Q q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Ico 0 1))
    (hQ0 : Q 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u)
    (hH_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u)
    (hh_mono : MonotoneOn (hazardQuantileFun q) (Set.Ioo 0 1)) :
    MonotoneOn (quantileHFR Q q) (Set.Ioo 0 1) := by
  have hQ_eq := Q_eq_Ioo hQ_cont hQ0 hQ_deriv hq_int
  have hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Q u :=
    fun _ hu ↦ (Q_pos_and_mul_hq_Ioo hQ_cont hQ0 hQ_deriv hq_pos hu).1
  have hinv_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ q p * (hazardQuantileFun q p)⁻¹)
      volume 0 u := fun u hu ↦ by
    simpa [hazardQuantileFun_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hH_int u hu
  have hhq_pos : ∀ t ∈ Set.Ioo 0 1, 0 < hazardQuantileFun q t := fun t ht ↦
    inv_pos.mpr (mul_pos (one_sub_pos ht.2) (hq_pos t ht))
  have hwA := antitoneOn_weightedAFR_of_antitoneOn (fun u hu ↦ (hq_pos u hu).le) hq_int
    (fun u hu ↦ hQ_eq u hu ▸ hQ_pos u hu) hinv_int fun a ha b hb hab ↦
      (inv_le_inv₀ (hhq_pos b hb) (hhq_pos a ha)).mpr (hh_mono ha hb hab)
  intro u hu v hv huv
  have hpos_v := quantileHFR_inv_weightedAFR_pos hQ_eq hQ_pos hq_pos hinv_int hv
  have hH_eq : ∀ t ∈ Set.Ioo 0 1,
      quantileHFR Q q t = (weightedAFR q (fun p ↦ (hazardQuantileFun q p)⁻¹) t)⁻¹ := fun t ht ↦ by
    rw [quantileHFR_eq_weightedHFR (hQ_eq t ht), weightedHFR_def, weightedAFR_def, inv_div]
    simp only [div_eq_mul_inv]
  rw [hH_eq u hu, hH_eq v hv]
  exact (inv_le_inv₀ (hpos_v.trans_le (hwA hu hv huv)) hpos_v).mpr (hwA hu hv huv)

/-- Antitonicity transmission for `quantileHFR` when `Q 0 = 0`. -/
theorem antitoneOn_quantileHFR_of_antitoneOn {Q q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Set.Ico 0 1))
    (hQ0 : Q 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u)
    (hH_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u)
    (hh_anti : AntitoneOn (hazardQuantileFun q) (Set.Ioo 0 1)) :
    AntitoneOn (quantileHFR Q q) (Set.Ioo 0 1) := by
  have hQ_eq := Q_eq_Ioo hQ_cont hQ0 hQ_deriv hq_int
  have hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Q u :=
    fun _ hu ↦ (Q_pos_and_mul_hq_Ioo hQ_cont hQ0 hQ_deriv hq_pos hu).1
  have hinv_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ q p * (hazardQuantileFun q p)⁻¹)
      volume 0 u := fun u hu ↦ by
    simpa [hazardQuantileFun_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hH_int u hu
  have hhq_pos : ∀ t ∈ Set.Ioo 0 1, 0 < hazardQuantileFun q t := fun t ht ↦
    inv_pos.mpr (mul_pos (one_sub_pos ht.2) (hq_pos t ht))
  have hwA := monotoneOn_weightedAFR_of_monotoneOn (fun u hu ↦ (hq_pos u hu).le) hq_int
    (fun u hu ↦ hQ_eq u hu ▸ hQ_pos u hu) hinv_int fun a ha b hb hab ↦
      (inv_le_inv₀ (hhq_pos a ha) (hhq_pos b hb)).mpr (hh_anti ha hb hab)
  intro u hu v hv huv
  have hpos_u := quantileHFR_inv_weightedAFR_pos hQ_eq hQ_pos hq_pos hinv_int hu
  have hH_eq : ∀ t ∈ Set.Ioo 0 1,
      quantileHFR Q q t = (weightedAFR q (fun p ↦ (hazardQuantileFun q p)⁻¹) t)⁻¹ := fun t ht ↦ by
    rw [quantileHFR_eq_weightedHFR (hQ_eq t ht), weightedHFR_def, weightedAFR_def, inv_div]
    simp only [div_eq_mul_inv]
  rw [hH_eq u hu, hH_eq v hv]
  exact (inv_le_inv₀ (hpos_u.trans_le (hwA hu hv huv)) hpos_u).mpr (hwA hu hv huv)

/-- Counterexample showing `Q(0⁺) = 0` is essential for monotonicity transmission: for
`paretoMeasure 1 1` (`Q(0⁺) = 1 > 0`), `h_q u = 1 - u` is strictly antitone on `(0, 1)`, yet
`quantileAFR (paretoMeasure 1 1).quantile` strictly increases from `1 / 10` to `1 / 2`. -/
theorem paretoMeasure_one_one_quantileAFR_not_antitoneOn :
    quantileAFR (paretoMeasure (1 : ℝ) 1).quantile (1 / 10) <
        quantileAFR (paretoMeasure (1 : ℝ) 1).quantile (1 / 2) ∧
      ¬ AntitoneOn (quantileAFR (paretoMeasure (1 : ℝ) 1).quantile) (Set.Ioo 0 1) := by
  have hq1 : (paretoMeasure (1 : ℝ) 1).quantile (1 / 10) = (9 / 10 : ℝ)⁻¹ := by
    rw [TauCeti.Probability.quantile_paretoMeasure one_pos one_pos (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have hq2 : (paretoMeasure (1 : ℝ) 1).quantile (1 / 2) = (1 / 2 : ℝ)⁻¹ := by
    rw [TauCeti.Probability.quantile_paretoMeasure one_pos one_pos (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have hval1 : quantileAFR (paretoMeasure (1 : ℝ) 1).quantile (1 / 10) ≤ 1 / 10 := by
    rw [quantileAFR_def, hq1, div_inv_eq_mul, show (1 - 1 / 10 : ℝ) = 9 / 10 by norm_num,
      neg_mul, mul_comm, ← mul_neg, ← Real.log_inv (9 / 10 : ℝ)]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (9 / 10 : ℝ)⁻¹); nlinarith
  have hval2 : 1 / 4 < quantileAFR (paretoMeasure (1 : ℝ) 1).quantile (1 / 2) := by
    rw [quantileAFR_def, hq2, div_inv_eq_mul, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      neg_mul, mul_comm, ← mul_neg, ← Real.log_inv (1 / 2 : ℝ), inv_div, div_one]
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        Real.exp_neg] at h1
      calc Real.exp (1 / 2 : ℝ) = ((Real.exp (1 / 2 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
        _ < (1 / 2 : ℝ)⁻¹ := (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos _)) (by norm_num)).mpr h1
        _ = 2 := by norm_num
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      rw [← Real.log_exp (1 / 2)]; exact Real.log_lt_log (Real.exp_pos _) hexp
    linarith
  have hlt : quantileAFR (paretoMeasure (1 : ℝ) 1).quantile (1 / 10) <
      quantileAFR (paretoMeasure (1 : ℝ) 1).quantile (1 / 2) := by linarith
  exact ⟨hlt, fun hanti ↦ hlt.not_ge (hanti (by norm_num) (by norm_num) (by norm_num))⟩

end DifferentialAndMonotonicity

/-! ### 4. Pareto-I distribution -/

section ParetoExample

/-- Quantile density derivative `(1 - u) ^ (-1 / α - 1)` for `paretoMeasure α α` on `(0, 1)`. -/
theorem hasDerivAt_quantile_paretoMeasure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (paretoMeasure α α).quantile ((1 - u) ^ (-1 / α - 1)) u := by
  have h1 : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hd : HasDerivAt (fun p : ℝ ↦ α * (1 - p) ^ (-1 / α)) ((1 - u) ^ (-1 / α - 1)) u :=
    ((h1.rpow_const (Or.inl (one_sub_pos hu.2).ne')).const_mul α).congr_deriv
      (by field_simp [hα.ne'])
  exact hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun p hp ↦
    TauCeti.Probability.quantile_paretoMeasure hα hα hp)

/-- Hazard quantile function `(1 - u) ^ (1 / α)` of `paretoMeasure α α` on `(0, 1)`. -/
theorem hazardQuantileFun_paretoMeasure {α u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    hazardQuantileFun (fun p ↦ (1 - p) ^ (-1 / α - 1)) u = (1 - u) ^ (1 / α) := by
  have h1u : 0 < 1 - u := one_sub_pos hu.2
  rw [hazardQuantileFun_def]; conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (1 - u)]
  rw [← Real.rpow_add h1u, show (1 + (-1 / α - 1) : ℝ) = -(1 / α) by ring,
    Real.rpow_neg h1u.le, inv_inv]

/-- `hazardQuantile (paretoMeasure α α).quantile u = (1 - u) ^ (1 / α)` on `(0, 1)`. -/
theorem hazardQuantile_paretoMeasure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    hazardQuantile (paretoMeasure α α).quantile u = (1 - u) ^ (1 / α) := by
  rw [hazardQuantile_eq_hazardQuantileFun (q := fun p ↦ (1 - p) ^ (-1 / α - 1))
    (hasDerivAt_quantile_paretoMeasure hα hu), hazardQuantileFun_paretoMeasure hu]

/-- Closed form of `quantileAFR` for `paretoMeasure α α`:
`quantileAFR (paretoMeasure α α).quantile u = -((1 - u) ^ (1 / α) * Real.log (1 - u)) / α`. -/
theorem quantileAFR_paretoMeasure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    quantileAFR (paretoMeasure α α).quantile u = -((1 - u) ^ (1 / α) * Real.log (1 - u)) / α := by
  have h1u : 0 < 1 - u := one_sub_pos hu.2
  rw [quantileAFR_def, TauCeti.Probability.quantile_paretoMeasure hα hα hu,
    show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg h1u.le]
  field_simp [hα.ne', (Real.rpow_pos_of_pos h1u (1 / α)).ne']

/-- Closed form of `quantileGFR` for `paretoMeasure α α`:
`quantileGFR (paretoMeasure α α).quantile q u =
Real.exp (1 - (1 - u) ^ (1 / α)) * (1 - u) ^ (1 / α)`. -/
theorem quantileGFR_paretoMeasure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    quantileGFR (paretoMeasure α α).quantile (fun p ↦ (1 - p) ^ (-1 / α - 1)) u =
      Real.exp (1 - (1 - u) ^ (1 / α)) * (1 - u) ^ (1 / α) := by
  set q : ℝ → ℝ := fun p ↦ (1 - p) ^ (-1 / α - 1)
  set F : ℝ → ℝ := fun p ↦ -(1 - p) ^ (-1 / α) * Real.log (1 - p) - α * (1 - p) ^ (-1 / α)
  have hF_deriv : ∀ p ∈ Set.uIcc 0 u, HasDerivAt F (q p * Real.log ((1 - p) * q p)) p := by
    intro p hp
    have h1p : 0 < 1 - p := one_sub_pos ((Set.uIcc_of_le hu.1.le ▸ hp).2.trans_lt hu.2)
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-1 / α)) ((1 / α) * (1 - p) ^ (-1 / α - 1)) p :=
      (hsub.rpow_const (Or.inl h1p.ne')).congr_deriv (by ring)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - p)⁻¹) p :=
      (hsub.log h1p.ne').congr_deriv (by ring)
    have hsplit : (1 - p) ^ (-1 / α) * (1 - p)⁻¹ = (1 - p) ^ (-1 / α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1p]; ring_nf
    have hF' : HasDerivAt F ((1 / α) * (1 - p) ^ (-1 / α - 1) * (-Real.log (1 - p))) p := by
      refine ((hrpow.neg.mul hlog).sub (hrpow.const_mul α)).congr_deriv ?_
      dsimp only [Pi.neg_apply]
      have hneg : -(1 - p) ^ (-1 / α) * -(1 - p)⁻¹ = (1 - p) ^ (-1 / α - 1) := by
        rw [neg_mul_neg, hsplit]
      rw [hneg]; field_simp [hα.ne']; ring
    refine hF'.congr_deriv ?_
    have hpq : (1 - p) * q p = (1 - p) ^ (-1 / α) := by
      dsimp only [q]; conv_lhs => arg 1; rw [← Real.rpow_one (1 - p)]
      rw [← Real.rpow_add h1p]; ring_nf
    rw [hpq, Real.log_rpow h1p]; dsimp only [q]; ring
  have hcongr : ContinuousOn (fun p ↦ q p * Real.log ((1 - p) * q p)) (Set.Icc 0 u) :=
    ContinuousOn.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun p hp ↦
      Or.inl (one_sub_pos ((Set.mem_Icc.mp hp).2.trans_lt hu.2)).ne')
      (((continuousOn_const.sub continuousOn_id).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun p hp ↦
          Or.inl (one_sub_pos ((Set.mem_Icc.mp hp).2.trans_lt hu.2)).ne')).log fun p hp ↦
        (mul_pos (one_sub_pos ((Set.mem_Icc.mp hp).2.trans_lt hu.2))
          (Real.rpow_pos_of_pos (one_sub_pos ((Set.mem_Icc.mp hp).2.trans_lt hu.2)) _)).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcongr.intervalIntegrable_of_Icc hu.1.le)
  have h1u : 0 < 1 - u := one_sub_pos hu.2
  rw [quantileGFR_def, hint, show F 0 = -α by simp [F],
    TauCeti.Probability.quantile_paretoMeasure hα hα hu]
  have harg : -(F u - -α) / (α * (1 - u) ^ (-1 / α)) =
      (1 - (1 - u) ^ (1 / α)) + (1 / α) * Real.log (1 - u) := by
    dsimp only [F]; rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg h1u.le]
    field_simp [hα.ne', (Real.rpow_pos_of_pos h1u (1 / α)).ne']; ring
  rw [harg, Real.exp_add, mul_comm (1 / α), Real.exp_mul, Real.exp_log h1u]

private lemma one_sub_rpow_two_div_ne_zero {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    (1 - u) ^ (2 / α) - 1 ≠ 0 :=
  sub_ne_zero.mpr (Real.rpow_lt_one (one_sub_pos hu.2).le (by linarith [hu.1])
    (div_pos two_pos hα)).ne

/-- Closed form of `quantileHFR` for `paretoMeasure α α`:
`quantileHFR (paretoMeasure α α).quantile q u =
-(2 * (1 - u) ^ (1 / α)) / ((1 - u) ^ (2 / α) - 1)`. -/
theorem quantileHFR_paretoMeasure {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    quantileHFR (paretoMeasure α α).quantile (fun p ↦ (1 - p) ^ (-1 / α - 1)) u =
      -(2 * (1 - u) ^ (1 / α)) / ((1 - u) ^ (2 / α) - 1) := by
  set G : ℝ → ℝ := fun p ↦ (α / 2) * (1 - p) ^ (-2 / α)
  have hG_deriv : ∀ p ∈ Set.uIcc 0 u, HasDerivAt G ((1 - p) * ((1 - p) ^ (-1 / α - 1)) ^ 2) p :=
    fun p hp ↦ by
      have h1p : 0 < 1 - p := one_sub_pos ((Set.uIcc_of_le hu.1.le ▸ hp).2.trans_lt hu.2)
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
      refine ((hsub.rpow_const (Or.inl h1p.ne')).const_mul (α / 2)).congr_deriv ?_
      rw [← Real.rpow_natCast ((1 - p) ^ (-1 / α - 1)) 2, ← Real.rpow_mul h1p.le]
      conv_rhs => arg 1; rw [← Real.rpow_one (1 - p)]
      rw [← Real.rpow_add h1p, show (-2 / α - 1 : ℝ) = 1 + (-1 / α - 1) * (2 : ℕ) by norm_num; ring]
      field_simp [hα.ne']
  have hcont : ContinuousOn (fun p ↦ (1 - p) * ((1 - p) ^ (-1 / α - 1)) ^ 2) (Set.Icc 0 u) :=
    (continuousOn_const.sub continuousOn_id).mul
      (((continuousOn_const.sub continuousOn_id).rpow_const fun p hp ↦
        Or.inl (one_sub_pos ((Set.mem_Icc.mp hp).2.trans_lt hu.2)).ne').pow 2)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (hcont.intervalIntegrable_of_Icc hu.1.le)
  have h1u : 0 < 1 - u := one_sub_pos hu.2
  rw [quantileHFR_def, hint, show G 0 = α / 2 by simp [G],
    TauCeti.Probability.quantile_paretoMeasure hα hα hu]
  dsimp only [G]
  have h2a : (1 - u) ^ (-2 / α) = (1 - u) ^ (-(1 / α)) * (1 - u) ^ (-(1 / α)) := by
    rw [← Real.rpow_add h1u]; ring_nf
  have hp2 : (1 - u) ^ (2 / α) = ((1 - u) ^ (1 / α)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1u.le]; ring_nf
  have hd_ne : ((1 - u) ^ α⁻¹) ^ 2 - 1 ≠ 0 := by
    simpa only [one_div, hp2] using one_sub_rpow_two_div_ne_zero hα hu
  have hd_ne' : 1 - ((1 - u) ^ α⁻¹) ^ 2 ≠ 0 := fun h ↦ hd_ne (by linarith)
  rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg h1u.le, h2a, Real.rpow_neg h1u.le, hp2]
  simp only [one_div] at *
  field_simp [hα.ne', (Real.rpow_pos_of_pos h1u α⁻¹).ne', hd_ne, hd_ne']; ring

end ParetoExample

/-! ### 5. Proportionality characterizations, Weibull witnesses, and source discrepancies -/

section Proposition41

private lemma ode_quantile_power_solution {Q q : ℝ → ℝ} {k r : ℝ} (hk : 0 < k)
    (hQ_cont : ContinuousOn Q (Set.Ico 0 1)) (hQ0 : Q 0 = 0)
    (hQ_diff : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u) (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Q u)
    (heq : ∀ u ∈ Set.Ioo 0 1, (1 - u) * q u = k⁻¹ * Q u ^ r) :
    0 < 1 - r ∧ ∀ u ∈ Set.Ioo 0 1,
      Q u = ((1 - r) / k) ^ (1 / (1 - r)) * (-Real.log (1 - u)) ^ (1 / (1 - r)) := by
  set β : ℝ := 1 - r
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    have ht := (hQ_cont 0 ⟨le_rfl, zero_lt_one⟩).tendsto; rw [hQ0] at ht
    exact ht.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Ico_self))
  have h1u_lim : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
  by_cases hβ0 : β = 0
  · exfalso
    have hr1 : r = 1 := by linarith [show β = 1 - r from rfl]
    set g : ℝ → ℝ := fun u ↦ Real.log (Q u) + k⁻¹ * Real.log (1 - u)
    have hg_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt g 0 u := fun u hu ↦ by
      have h1 : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hsub : k * (1 - u) * q u = Q u := by
        have h := heq u hu; rw [hr1, Real.rpow_one] at h; field_simp [hk.ne'] at h; linarith
      refine (((hQ_diff u hu).log (hQ_pos u hu).ne').add
        ((h1.log (one_sub_pos hu.2).ne').const_mul k⁻¹)).congr_deriv ?_
      field_simp [(hQ_pos u hu).ne', hk.ne', (one_sub_pos hu.2).ne']; linarith [hsub]
    obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg_deriv u hu).deriv)
    have hrhs_lim : Tendsto (fun u ↦ Real.exp C * (1 - u) ^ (-k⁻¹)) (𝓝[>] 0) (𝓝 (Real.exp C)) := by
      simpa using tendsto_const_nhds.mul (h1u_lim.rpow_const (Or.inl one_ne_zero))
    have hev : Q =ᶠ[𝓝[>] 0] fun u ↦ Real.exp C * (1 - u) ^ (-k⁻¹) :=
      Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ by
        refine Real.log_injOn_pos (hQ_pos u hu)
          (mul_pos (Real.exp_pos C) (Real.rpow_pos_of_pos (one_sub_pos hu.2) _)) ?_
        rw [Real.log_mul (Real.exp_pos C).ne' (Real.rpow_pos_of_pos (one_sub_pos hu.2) _).ne',
          Real.log_exp, Real.log_rpow (one_sub_pos hu.2)]
        linarith [show Real.log (Q u) + k⁻¹ * Real.log (1 - u) = C from hC u hu]
    exact (Real.exp_pos C).ne' (tendsto_nhds_unique (hQ_lim.congr' hev) hrhs_lim).symm
  · set g : ℝ → ℝ := fun u ↦ Q u ^ β / β + k⁻¹ * Real.log (1 - u)
    have hg_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt g 0 u := fun u hu ↦ by
      have h1 : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hsub : k * (1 - u) * q u = Q u ^ r := by
        have h := heq u hu; field_simp [hk.ne'] at h; linarith
      have hp : Q u ^ (β - 1) = (Q u ^ r)⁻¹ := by
        rw [show β - 1 = -r by dsimp only [β]; ring, Real.rpow_neg (hQ_pos u hu).le]
      refine ((((hQ_diff u hu).rpow_const (Or.inl (hQ_pos u hu).ne')).div_const β).add
        ((h1.log (one_sub_pos hu.2).ne').const_mul k⁻¹)).congr_deriv ?_
      rw [hp]; field_simp [hβ0, hk.ne', (one_sub_pos hu.2).ne',
        (Real.rpow_pos_of_pos (hQ_pos u hu) r).ne']
      linarith [hsub]
    obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg_deriv u hu).deriv)
    rcases lt_or_gt_of_ne hβ0 with hβ_neg | hβ_pos
    · exfalso
      have hpow_lim : Tendsto (fun u ↦ Q u ^ β) (𝓝[>] 0) atTop :=
        (tendsto_rpow_neg_nhdsGT_zero hβ_neg).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQ_lim
            (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hu ↦ hQ_pos _ hu))
      have hrhs_lim : Tendsto (fun u ↦ β * C - (β / k) * Real.log (1 - u))
          (𝓝[>] 0) (𝓝 (β * C)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (h1u_lim.log one_ne_zero))
      have hev : (fun u ↦ Q u ^ β) =ᶠ[𝓝[>] 0] fun u ↦ β * C - (β / k) * Real.log (1 - u) :=
        Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ by
          have hCu : Q u ^ β / β + k⁻¹ * Real.log (1 - u) = C := hC u hu
          have h1 : Q u ^ β / β = C - k⁻¹ * Real.log (1 - u) := by linarith
          calc Q u ^ β = β * (Q u ^ β / β) := (mul_div_cancel₀ _ hβ_neg.ne).symm
            _ = β * (C - k⁻¹ * Real.log (1 - u)) := by rw [h1]
            _ = β * C - (β / k) * Real.log (1 - u) := by ring
      exact not_tendsto_nhds_of_tendsto_atTop (hpow_lim.congr' hev) (β * C) hrhs_lim
    · refine ⟨hβ_pos, fun u hu ↦ ?_⟩
      have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hβ_pos.ne'] using
          ((hQ_lim.rpow_const (Or.inr hβ_pos.le)).div_const β).add
            (tendsto_const_nhds.mul (h1u_lim.log one_ne_zero))
      have hC0 : C = 0 := tendsto_nhds_unique ((tendsto_const_nhds (x := C)).congr'
        (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ (hC t ht).symm)) hg_lim
      have hCu : Q u ^ β / β + k⁻¹ * Real.log (1 - u) = 0 := by simpa [hC0] using hC u hu
      have hQβ : Q u ^ β = (β / k) * (-Real.log (1 - u)) := by
        have h1 : Q u ^ β / β = k⁻¹ * (-Real.log (1 - u)) := by linarith
        calc Q u ^ β = β * (Q u ^ β / β) := (mul_div_cancel₀ _ hβ_pos.ne').symm
          _ = β * (k⁻¹ * (-Real.log (1 - u))) := by rw [h1]
          _ = (β / k) * (-Real.log (1 - u)) := by ring
      calc Q u = (Q u ^ β) ^ (1 / β) := by
            rw [← Real.rpow_mul (hQ_pos u hu).le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
        _ = (β / k) ^ (1 / β) * (-Real.log (1 - u)) ^ (1 / β) := by
            rw [hQβ, Real.mul_rpow (div_pos hβ_pos hk).le (neg_log_one_sub_pos hu).le]

private lemma quantile_density_of_weibull_form {Q q : ℝ → ℝ} {k r : ℝ} (hk : 0 < k) (hβ : 0 < 1 - r)
    (hQ_diff : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hQ_eq : ∀ u ∈ Set.Ioo 0 1,
      Q u = ((1 - r) / k) ^ (1 / (1 - r)) * (-Real.log (1 - u)) ^ (1 / (1 - r))) :
    ∀ u ∈ Set.Ioo 0 1, (1 - u) * q u = k⁻¹ * Q u ^ r := fun u hu ↦ by
  set β : ℝ := 1 - r; set s : ℝ := (β / k) ^ (1 / β)
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos hβ hk) _
  have hlog := neg_log_one_sub_pos hu
  have hsol_deriv : HasDerivAt (fun p ↦ s * (-Real.log (1 - p)) ^ (1 / β))
      (s * (1 / β) * (-Real.log (1 - u)) ^ (1 / β - 1) * (1 - u)⁻¹) u :=
    (((hasDerivAt_neg_log_one_sub hu.2).rpow_const (Or.inl hlog.ne')).const_mul s).congr_deriv
      (by ring)
  have hq_eq : q u = s * (1 / β) * (-Real.log (1 - u)) ^ (1 / β - 1) * (1 - u)⁻¹ :=
    (hQ_diff u hu).unique (hsol_deriv.congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) hQ_eq))
  have hs_pow : s ^ r = s * s ^ (-β) := by
    rw [show r = 1 - β by dsimp only [β]; ring, Real.rpow_sub hs, Real.rpow_one,
      Real.rpow_neg hs.le, div_eq_mul_inv]
  have hsβ : s ^ β = β / k := by
    dsimp only [s]
    rw [← Real.rpow_mul (div_pos hβ hk).le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  rw [hq_eq, hQ_eq u hu, Real.mul_rpow hs.le (Real.rpow_pos_of_pos hlog _).le,
    ← Real.rpow_mul hlog.le, show (1 / β * r : ℝ) = 1 / β - 1 by
      rw [show r = 1 - β by dsimp only [β]; ring]; field_simp [hβ.ne'],
    hs_pow, Real.rpow_neg hs.le, hsβ]
  field_simp [hβ.ne', hk.ne', (one_sub_pos hu.2).ne']

/-- Proportionality characterization for `quantileAFR` (with `A = 1`, forced by the ODE): for
`a > 0`, `quantileAFR Q u = a * hazardQuantileFun q u` on `(0, 1)` iff
`Q u = (1 / (a * k)) ^ a * (-Real.log (1 - u)) ^ a` for some `k > 0`. -/
theorem prop41_i {Q q : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hQ_diff : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u) (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Q u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u) :
    (∀ u ∈ Set.Ioo 0 1, quantileAFR Q u = a * hazardQuantileFun q u) ↔
      ∃ k > 0, ∀ u ∈ Set.Ioo 0 1, Q u = (1 / (a * k)) ^ a * (-Real.log (1 - u)) ^ a := by
  constructor
  · intro hA
    set g : ℝ → ℝ := fun p ↦ Real.log (Q p) - a * Real.log (-Real.log (1 - p))
    have hg_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt g 0 u := fun u hu ↦ by
      have hAu := hA u hu; rw [quantileAFR_def, hazardQuantileFun_def] at hAu
      have h2 := (div_eq_iff (hQ_pos u hu).ne').mp hAu
      field_simp [(one_sub_pos hu.2).ne', (hq_pos u hu).ne'] at h2
      have h3 : q u * ((1 - u) * -Real.log (1 - u)) = a * Q u := by linarith
      have hlog0 : Real.log (1 - u) ≠ 0 := neg_ne_zero.mp (neg_log_one_sub_pos hu).ne'
      refine (((hQ_diff u hu).log (hQ_pos u hu).ne').sub
        ((hasDerivAt_log_neg_log_one_sub hu).const_mul a)).congr_deriv ?_
      field_simp [(hQ_pos u hu).ne', (one_sub_pos hu.2).ne', (neg_log_one_sub_pos hu).ne', hlog0]
      linarith [h3]
    obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg_deriv u hu).deriv)
    refine ⟨1 / (a * (Real.exp C) ^ (1 / a)),
      div_pos one_pos (mul_pos ha (Real.rpow_pos_of_pos (Real.exp_pos C) _)), fun u hu ↦ ?_⟩
    have hpow : (1 / (a * (1 / (a * (Real.exp C) ^ (1 / a))))) ^ a = Real.exp C := by
      rw [show a * (1 / (a * (Real.exp C) ^ (1 / a))) = ((Real.exp C) ^ (1 / a))⁻¹ by
            field_simp [ha.ne', (Real.rpow_pos_of_pos (Real.exp_pos C) (1 / a)).ne'],
          one_div, inv_inv, ← Real.rpow_mul (Real.exp_pos C).le, one_div_mul_cancel ha.ne',
          Real.rpow_one]
    rw [hpow]
    refine Real.log_injOn_pos (hQ_pos u hu)
      (mul_pos (Real.exp_pos C) (Real.rpow_pos_of_pos (neg_log_one_sub_pos hu) a)) ?_
    rw [Real.log_mul (Real.exp_pos C).ne' (Real.rpow_pos_of_pos (neg_log_one_sub_pos hu) a).ne',
      Real.log_exp, Real.log_rpow (neg_log_one_sub_pos hu)]; linarith [hC u hu]
  · rintro ⟨k, hk, hQ_eq⟩ u hu
    set s : ℝ := (1 / (a * k)) ^ a
    have hs : 0 < s := Real.rpow_pos_of_pos (div_pos one_pos (mul_pos ha hk)) a
    have hsol_deriv : HasDerivAt (fun p ↦ s * (-Real.log (1 - p)) ^ a)
        (s * a * (-Real.log (1 - u)) ^ (a - 1) * (1 - u)⁻¹) u :=
      (((hasDerivAt_neg_log_one_sub hu.2).rpow_const
        (Or.inl (neg_log_one_sub_pos hu).ne')).const_mul s).congr_deriv (by ring)
    have hq_eq : q u = s * a * (-Real.log (1 - u)) ^ (a - 1) * (1 - u)⁻¹ :=
      (hQ_diff u hu).unique (hsol_deriv.congr_of_eventuallyEq
        (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) hQ_eq))
    have hlog := neg_log_one_sub_pos hu
    have hlog0 : Real.log (1 - u) ≠ 0 := neg_ne_zero.mp hlog.ne'
    have hsplit : (-Real.log (1 - u)) ^ a = -Real.log (1 - u) * (-Real.log (1 - u)) ^ (a - 1) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (-Real.log (1 - u))]
      rw [← Real.rpow_add hlog]; ring_nf
    rw [quantileAFR_def, hazardQuantileFun_def, hQ_eq u hu, hq_eq, hsplit]
    field_simp [hs.ne', ha.ne', (one_sub_pos hu.2).ne', hlog.ne', hlog0,
      (Real.rpow_pos_of_pos hlog (a - 1)).ne']

/-- Proportionality characterization for `quantileGFR`: under `Q 0 = 0` and
regularity/integrability, `quantileGFR Q q u = b * hazardQuantileFun q u` on `(0, 1)` iff
`b < Real.exp 1` and
`Q u = (Real.log (Real.exp 1 / b) / k)^{1 / log(e/b)} * (-Real.log (1 - u))^{1 / log(e/b)}`
for some `k > 0`. -/
theorem prop41_ii {Q q : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hQ_cont : ContinuousOn Q (Set.Ico 0 1)) (hQ0 : Q 0 = 0)
    (hQ_diff : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u) (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Q u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u) (hq_diff : DifferentiableOn ℝ q (Set.Ioo 0 1))
    (hlog_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ q p * Real.log ((1 - p) * q p)) volume 0 u) :
    (∀ u ∈ Set.Ioo 0 1, quantileGFR Q q u = b * hazardQuantileFun q u) ↔
      b < Real.exp 1 ∧ ∃ k > 0, ∀ u ∈ Set.Ioo 0 1,
        Q u = (Real.log (Real.exp 1 / b) / k) ^ (1 / Real.log (Real.exp 1 / b)) *
          (-Real.log (1 - u)) ^ (1 / Real.log (Real.exp 1 / b)) := by
  have hlog_eq : Real.log (Real.exp 1 / b) = 1 - Real.log b := by
    rw [Real.log_div (Real.exp_pos 1).ne' hb.ne', Real.log_exp]
  constructor
  · intro hG
    set Φ : ℝ → ℝ := fun p ↦ (1 - p) * q p
    have hΦ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Φ u := fun u hu ↦ mul_pos (one_sub_pos hu.2) (hq_pos u hu)
    have hΦ_diff : DifferentiableOn ℝ Φ (Set.Ioo 0 1) :=
      ((differentiable_const (1 : ℝ)).sub differentiable_id).differentiableOn.mul hq_diff
    have hΦ_cont : ContinuousOn (fun p ↦ q p * Real.log (Φ p)) (Set.Ioo 0 1) :=
      hq_diff.continuousOn.mul (hΦ_diff.continuousOn.log fun p hp ↦ (hΦ_pos p hp).ne')
    set g₁ : ℝ → ℝ := fun p ↦ Real.log (Φ p) - Real.log b * Real.log (Q p)
    have hg₁_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt g₁ 0 u := fun u hu ↦ by
      have hEq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          ∫ p in (0 : ℝ)..t, q p * Real.log (Φ p) = Q t * (Real.log (Φ t) - Real.log b) :=
        fun t ht ↦ by
          have hGt := congrArg Real.log (hG t ht)
          rw [quantileGFR_def, Real.log_exp, hazardQuantileFun_def,
            Real.log_mul hb.ne' (inv_pos.mpr (hΦ_pos t ht)).ne', Real.log_inv] at hGt
          have hdiv := (div_eq_iff (hQ_pos t ht).ne').mp hGt; linarith
      have hdL : HasDerivAt (fun t ↦ ∫ p in (0 : ℝ)..t, q p * Real.log (Φ p))
          (q u * Real.log (Φ u)) u :=
        intervalIntegral.integral_hasDerivAt_right (hlog_int u hu)
          (hΦ_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
          ((hΦ_cont u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2))
      have hΦu := ((hΦ_diff u hu).differentiableAt (Ioo_mem_nhds hu.1 hu.2)).hasDerivAt
      have heq := hdL.unique (((hQ_diff u hu).mul ((hΦu.log (hΦ_pos u hu).ne').sub_const
        (Real.log b))).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) hEq))
      have hcross : Q u * deriv Φ u = Φ u * Real.log b * q u := by
        field_simp [(hΦ_pos u hu).ne'] at heq; linarith
      refine ((hΦu.log (hΦ_pos u hu).ne').sub
        (((hQ_diff u hu).log (hQ_pos u hu).ne').const_mul (Real.log b))).congr_deriv ?_
      field_simp [(hΦ_pos u hu).ne', (hQ_pos u hu).ne']; linarith [hcross]
    obtain ⟨C₁, hC₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hg₁_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg₁_deriv u hu).deriv)
    have heqΦ : ∀ u ∈ Set.Ioo 0 1, (1 - u) * q u = (Real.exp (-C₁))⁻¹ * Q u ^ Real.log b :=
      fun u hu ↦ Real.log_injOn_pos (hΦ_pos u hu) (mul_pos (inv_pos.mpr (Real.exp_pos (-C₁)))
        (Real.rpow_pos_of_pos (hQ_pos u hu) _)) (by
          rw [Real.log_mul (inv_pos.mpr (Real.exp_pos (-C₁))).ne'
            (Real.rpow_pos_of_pos (hQ_pos u hu) _).ne', Real.log_inv, Real.log_exp,
            Real.log_rpow (hQ_pos u hu)]; linarith [hC₁ u hu])
    obtain ⟨hβ_pos, hQ_sol⟩ := ode_quantile_power_solution (Real.exp_pos (-C₁)) hQ_cont hQ0
      hQ_diff hQ_pos heqΦ
    rw [← hlog_eq] at hβ_pos hQ_sol
    exact ⟨(one_lt_div hb).mp ((Real.log_pos_iff (div_pos (Real.exp_pos 1) hb).le).mp hβ_pos),
      Real.exp (-C₁), Real.exp_pos (-C₁), hQ_sol⟩
  · rintro ⟨hb_lt, k, hk, hQ_eq⟩ u hu
    have hβ_pos : 0 < 1 - Real.log b := by
      rw [← hlog_eq]; exact Real.log_pos ((one_lt_div hb).mpr hb_lt)
    rw [hlog_eq] at hQ_eq
    have heqΦ := quantile_density_of_weibull_form hk hβ_pos hQ_diff hQ_eq
    set F : ℝ → ℝ := fun p ↦ (-Real.log k) * Q p + Real.log b * (Q p * Real.log (Q p) - Q p)
    have hF_cont : ContinuousOn F (Set.Icc 0 u) :=
      (continuousOn_const.mul (hQ_cont.mono (Set.Icc_subset_Ico_right hu.2))).add
        (continuousOn_const.mul ((Real.continuous_mul_log.comp_continuousOn
          (hQ_cont.mono (Set.Icc_subset_Ico_right hu.2))).sub
            (hQ_cont.mono (Set.Icc_subset_Ico_right hu.2))))
    have hF_deriv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt F (q t * Real.log ((1 - t) * q t)) t :=
      fun t ht ↦ by
        have ht01 : t ∈ Set.Ioo 0 1 := ⟨ht.1, ht.2.trans hu.2⟩
        have hQt_d := hQ_diff t ht01; have hQt_p := hQ_pos t ht01
        have hQlog : HasDerivAt (fun p ↦ Q p * Real.log (Q p) - Q p) (q t * Real.log (Q t)) t :=
          ((hQt_d.mul (hQt_d.log hQt_p.ne')).sub hQt_d).congr_deriv
            (by field_simp [hQt_p.ne']; ring)
        refine ((hQt_d.const_mul (-Real.log k)).add (hQlog.const_mul (Real.log b))).congr_deriv ?_
        rw [heqΦ t ht01, Real.log_mul (inv_pos.mpr hk).ne' (Real.rpow_pos_of_pos hQt_p _).ne',
          Real.log_inv, Real.log_rpow hQt_p]; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le hF_cont hF_deriv
      (hlog_int u hu)
    rw [quantileGFR_def, hint, show F 0 = 0 by simp [F, hQ0], sub_zero, hazardQuantileFun_def,
      heqΦ u hu]
    have harg : -F u / Q u = Real.log (b * (k⁻¹ * Q u ^ Real.log b)⁻¹) := by
      dsimp only [F]
      rw [Real.log_mul hb.ne' (inv_pos.mpr (mul_pos (inv_pos.mpr hk)
        (Real.rpow_pos_of_pos (hQ_pos u hu) _))).ne', Real.log_inv,
        Real.log_mul (inv_pos.mpr hk).ne' (Real.rpow_pos_of_pos (hQ_pos u hu) _).ne',
        Real.log_inv, Real.log_rpow (hQ_pos u hu)]
      field_simp [(hQ_pos u hu).ne']; ring
    rw [harg, Real.exp_log (mul_pos hb (inv_pos.mpr (mul_pos (inv_pos.mpr hk)
      (Real.rpow_pos_of_pos (hQ_pos u hu) _))))]

/-- Proportionality characterization for `quantileHFR`: under `Q 0 = 0` and
regularity/integrability, `quantileHFR Q q u = c * hazardQuantileFun q u` on `(0, 1)` iff
`c < 2` and `Q u = ((2 - c) / k) ^ (1 / (2 - c)) * (-Real.log (1 - u)) ^ (1 / (2 - c))` for some
`k > 0`. -/
theorem prop41_iii {Q q : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hQ_cont : ContinuousOn Q (Set.Ico 0 1)) (hQ0 : Q 0 = 0)
    (hQ_diff : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u) (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Q u)
    (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u) (hq_diff : DifferentiableOn ℝ q (Set.Ioo 0 1))
    (hH_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u) :
    (∀ u ∈ Set.Ioo 0 1, quantileHFR Q q u = c * hazardQuantileFun q u) ↔
      c < 2 ∧ ∃ k > 0, ∀ u ∈ Set.Ioo 0 1,
        Q u = ((2 - c) / k) ^ (1 / (2 - c)) * (-Real.log (1 - u)) ^ (1 / (2 - c)) := by
  constructor
  · intro hH
    set Φ : ℝ → ℝ := fun p ↦ (1 - p) * q p
    have hΦ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Φ u := fun u hu ↦ mul_pos (one_sub_pos hu.2) (hq_pos u hu)
    have hΦ_diff : DifferentiableOn ℝ Φ (Set.Ioo 0 1) :=
      ((differentiable_const (1 : ℝ)).sub differentiable_id).differentiableOn.mul hq_diff
    have hI_cont : ContinuousOn (fun p ↦ (1 - p) * (q p) ^ 2) (Set.Ioo 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul (hq_diff.continuousOn.pow 2)
    have hI_pos : ∀ u ∈ Set.Ioo 0 1, 0 < ∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2 := fun u hu ↦
      intervalIntegral_pos_Ioo hu.1 (hI_cont.mono fun p hp ↦ ⟨hp.1, hp.2.trans_lt hu.2⟩)
        (fun p hp ↦ mul_pos (one_sub_pos (hp.2.trans_lt hu.2))
          (sq_pos_of_pos (hq_pos p ⟨hp.1, hp.2.trans_lt hu.2⟩))) (hH_int u hu)
    set g₁ : ℝ → ℝ := fun p ↦ Real.log (Φ p) - (c - 1) * Real.log (Q p)
    have hg₁_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt g₁ 0 u := fun u hu ↦ by
      have hEq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          ∫ p in (0 : ℝ)..t, (1 - p) * (q p) ^ 2 = Q t * Φ t / c := fun t ht ↦ by
        have hHt := hH t ht; rw [quantileHFR_def, hazardQuantileFun_def] at hHt
        have h1 := (div_eq_iff (hI_pos t ht).ne').mp hHt
        have h2 : (∫ p in (0 : ℝ)..t, (1 - p) * (q p) ^ 2) * c = Q t * Φ t := by
          have hne : (1 - t) * q t ≠ 0 := (mul_pos (one_sub_pos ht.2) (hq_pos t ht)).ne'
          have h1' : Q t * ((1 - t) * q t) = c * ∫ p in (0 : ℝ)..t, (1 - p) * (q p) ^ 2 := by
            rw [h1, mul_right_comm, mul_assoc c, inv_mul_cancel₀ hne, mul_one]
          dsimp only [Φ]; linarith
        exact (eq_div_iff hc.ne').mpr h2
      have hdL : HasDerivAt (fun t ↦ ∫ p in (0 : ℝ)..t, (1 - p) * (q p) ^ 2)
          ((1 - u) * (q u) ^ 2) u :=
        intervalIntegral.integral_hasDerivAt_right (hH_int u hu)
          (hI_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
          ((hI_cont u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2))
      have hΦu := ((hΦ_diff u hu).differentiableAt (Ioo_mem_nhds hu.1 hu.2)).hasDerivAt
      have heq := hdL.unique ((((hQ_diff u hu).mul hΦu).div_const c).congr_of_eventuallyEq
        (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) hEq))
      have hcross : c * Φ u * q u = Φ u * q u + Q u * deriv Φ u := by
        have hmain := (eq_div_iff hc.ne').mp heq; dsimp only [Φ] at hmain ⊢; linarith
      refine ((hΦu.log (hΦ_pos u hu).ne').sub
        (((hQ_diff u hu).log (hQ_pos u hu).ne').const_mul (c - 1))).congr_deriv ?_
      rw [hΦu.deriv]; field_simp [(hΦ_pos u hu).ne', (hQ_pos u hu).ne']; linarith
    obtain ⟨C₁, hC₁⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hg₁_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg₁_deriv u hu).deriv)
    have heqΦ : ∀ u ∈ Set.Ioo 0 1, (1 - u) * q u = (Real.exp (-C₁))⁻¹ * Q u ^ (c - 1) :=
      fun u hu ↦ Real.log_injOn_pos (hΦ_pos u hu) (mul_pos (inv_pos.mpr (Real.exp_pos (-C₁)))
        (Real.rpow_pos_of_pos (hQ_pos u hu) _)) (by
          rw [Real.log_mul (inv_pos.mpr (Real.exp_pos (-C₁))).ne'
            (Real.rpow_pos_of_pos (hQ_pos u hu) _).ne', Real.log_inv, Real.log_exp,
            Real.log_rpow (hQ_pos u hu)]; linarith [hC₁ u hu])
    obtain ⟨hβ_pos, hQ_sol⟩ := ode_quantile_power_solution (Real.exp_pos (-C₁)) hQ_cont hQ0
      hQ_diff hQ_pos heqΦ
    rw [show 1 - (c - 1) = 2 - c by ring] at hβ_pos hQ_sol
    exact ⟨by linarith, Real.exp (-C₁), Real.exp_pos (-C₁), hQ_sol⟩
  · rintro ⟨hc2, k, hk, hQ_eq⟩ u hu
    have heqΦ := quantile_density_of_weibull_form hk (by linarith : 0 < 1 - (c - 1)) hQ_diff
      fun t ht ↦ by rw [show (1 - (c - 1) : ℝ) = 2 - c by ring]; exact hQ_eq t ht
    set G : ℝ → ℝ := fun p ↦ (k * c)⁻¹ * Q p ^ c
    have hG_cont : ContinuousOn G (Set.Icc 0 u) :=
      continuousOn_const.mul ((hQ_cont.mono (Set.Icc_subset_Ico_right hu.2)).rpow_const
        fun _ _ ↦ Or.inr hc.le)
    have hG_deriv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt G ((1 - t) * (q t) ^ 2) t := fun t ht ↦ by
      have ht01 : t ∈ Set.Ioo 0 1 := ⟨ht.1, ht.2.trans hu.2⟩
      refine (((hQ_diff t ht01).rpow_const (Or.inl (hQ_pos t ht01).ne')).const_mul
        (k * c)⁻¹).congr_deriv ?_
      calc (k * c)⁻¹ * (q t * c * Q t ^ (c - 1)) = (k⁻¹ * Q t ^ (c - 1)) * q t := by
            field_simp [hk.ne', hc.ne']
        _ = ((1 - t) * q t) * q t := by rw [← heqΦ t ht01]
        _ = (1 - t) * q t ^ 2 := by ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le hG_cont hG_deriv
      (hH_int u hu)
    rw [quantileHFR_def, hint, show G 0 = 0 by simp [G, hQ0, Real.zero_rpow hc.ne'], sub_zero,
      hazardQuantileFun_def, heqΦ u hu]
    dsimp only [G]
    have hQu : Q u ^ c = Q u * Q u ^ (c - 1) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (Q u)]
      rw [← Real.rpow_add (hQ_pos u hu), add_sub_cancel]
    rw [hQu]; field_simp [hk.ne', hc.ne', (hQ_pos u hu).ne',
      (Real.rpow_pos_of_pos (hQ_pos u hu) (c - 1)).ne']

/-- Regularity and integrability verification for `weibullMeasure β s` (`0 < β`, `0 < s`):
quantiles and quantile densities satisfy continuity, positivity, differentiability, and
log-integrability for all `β > 0`, plus `(1 - p) * q(p) ^ 2` integrability when `β < 2`. -/
theorem weibullMeasure_satisfies_prop41_hyps {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    let Q := (TauCeti.Probability.weibullMeasure β s).quantile
    let q : ℝ → ℝ := fun u ↦ (s / β) * (1 - u)⁻¹ * (-Real.log (1 - u)) ^ (1 / β - 1)
    ContinuousOn Q (Set.Ico 0 1) ∧ Q 0 = 0 ∧
      (∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u) ∧ (∀ u ∈ Set.Ioo 0 1, 0 < Q u) ∧
      (∀ u ∈ Set.Ioo 0 1, 0 < q u) ∧ DifferentiableOn ℝ q (Set.Ioo 0 1) ∧
      (∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u) ∧
      (∀ u ∈ Set.Ioo 0 1,
        IntervalIntegrable (fun p ↦ q p * Real.log ((1 - p) * q p)) volume 0 u) ∧
      (β < 2 → ∀ u ∈ Set.Ioo 0 1,
        IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u) := by
  intro Q q
  have hQ0 : Q 0 = 0 := Measure.quantile_of_nonpos _ le_rfl
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 0) :=
    EReal.tendsto_coe.mp (TauCeti.Probability.tendsto_quantile_weibullMeasure_nhdsGT_zero hβ hs)
  have hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Q u := fun u hu ↦ by
    dsimp only [Q]; rw [TauCeti.Probability.quantile_weibullMeasure hβ hs hu]
    exact mul_pos hs (Real.rpow_pos_of_pos (neg_log_one_sub_pos hu) _)
  have hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u := fun u hu ↦ mul_pos
    (mul_pos (div_pos hs hβ) (inv_pos.mpr (one_sub_pos hu.2)))
    (Real.rpow_pos_of_pos (neg_log_one_sub_pos hu) _)
  have hQ_diff : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u := fun u hu ↦ by
    have hd : HasDerivAt (fun p ↦ s * (-Real.log (1 - p)) ^ (1 / β)) (q u) u :=
      (((hasDerivAt_neg_log_one_sub hu.2).rpow_const
        (Or.inl (neg_log_one_sub_pos hu).ne')).const_mul s).congr_deriv (by dsimp only [q]; ring)
    exact hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun p hp ↦
      TauCeti.Probability.quantile_weibullMeasure hβ hs hp)
  have hQ_cont : ContinuousOn Q (Set.Ico 0 1) := fun _ hp ↦ hp.1.eq_or_lt.elim
    (fun h0 ↦ h0 ▸ (continuousWithinAt_Ioi_iff_Ici.mp
      (by rw [ContinuousWithinAt, hQ0]; exact hQ_lim)).mono Set.Ico_subset_Ici_self)
    (fun hp0 ↦ (hQ_diff _ ⟨hp0, hp.2⟩).continuousAt.continuousWithinAt)
  have hq_diff : DifferentiableOn ℝ q (Set.Ioo 0 1) := fun u hu ↦
    ((((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).inv
      (one_sub_pos hu.2).ne').const_mul (s / β) |>.mul
        ((hasDerivAt_neg_log_one_sub hu.2).rpow_const
          (Or.inl (neg_log_one_sub_pos hu).ne')).differentiableAt).differentiableWithinAt
  have hq_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable q volume 0 u := fun u hu ↦
    intervalIntegrable_of_nonneg_hasDerivAt_Ioo hu.1
      (hq_diff.continuousOn.mono fun p hp ↦ ⟨hp.1, hp.2.trans_lt hu.2⟩)
      (fun p hp ↦ (hq_pos p ⟨hp.1, hp.2.trans_lt hu.2⟩).le)
      (hQ_cont.mono (Set.Icc_subset_Ico_right hu.2)) fun p hp ↦ hQ_diff p ⟨hp.1, hp.2.trans hu.2⟩
  have hQ_eq : ∀ u ∈ Set.Ioo 0 1, Q u = ((1 - (1 - β)) / (β / s ^ β)) ^ (1 / (1 - (1 - β))) *
      (-Real.log (1 - u)) ^ (1 / (1 - (1 - β))) := fun u hu ↦ by
    dsimp only [Q]; rw [TauCeti.Probability.quantile_weibullMeasure hβ hs hu,
      show (1 - (1 - β) : ℝ) = β by ring, show β / (β / s ^ β) = s ^ β by field_simp [hβ.ne'],
      ← Real.rpow_mul hs.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  have heqΦ : ∀ u ∈ Set.Ioo 0 1, (1 - u) * q u = (β / s ^ β)⁻¹ * Q u ^ (1 - β) :=
    quantile_density_of_weibull_form (div_pos hβ (Real.rpow_pos_of_pos hs β))
      (by ring_nf; exact hβ) hQ_diff hQ_eq
  have hlog_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ q p * Real.log ((1 - p) * q p)) volume 0 u := fun u hu ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hQ_lim (Iio_mem_nhds one_pos))
    let m : ℝ := min (u / 2) (δ / 2)
    have hm_pos : 0 < m := lt_min (half_pos hu.1) (half_pos hδ_pos)
    have hm_lt : m < u := (min_le_left _ _).trans_lt (half_lt_self hu.1)
    have hQ_le : ∀ p ∈ Set.Ioc 0 m, Q p ≤ 1 := by
      intro p hp; refine (hδ ⟨?_, hp.1⟩).le
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp.1]
      exact hp.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    have hmul_log_int_m : IntervalIntegrable (fun p ↦ -(q p * Real.log (Q p))) volume 0 m := by
      refine intervalIntegrable_of_nonneg_hasDerivAt_Ioo hm_pos
        (((hq_diff.continuousOn.mono fun (p : ℝ) (hp : p ∈ Set.Ioc 0 m) ↦
            ⟨hp.1, hp.2.trans_lt (hm_lt.trans hu.2)⟩).mul
          ((hQ_cont.mono fun (p : ℝ) (hp : p ∈ Set.Ioc 0 m) ↦
            ⟨hp.1.le, hp.2.trans_lt (hm_lt.trans hu.2)⟩).log fun (p : ℝ) (hp : p ∈ Set.Ioc 0 m) ↦
            (hQ_pos p ⟨hp.1, hp.2.trans_lt (hm_lt.trans hu.2)⟩).ne')).neg)
        (fun p hp ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (hq_pos p ⟨hp.1, hp.2.trans_lt (hm_lt.trans hu.2)⟩).le
          (Real.log_nonpos (hQ_pos p ⟨hp.1, hp.2.trans_lt (hm_lt.trans hu.2)⟩).le (hQ_le p hp))))
        (((Real.continuous_mul_log.comp_continuousOn
          (hQ_cont.mono (Set.Icc_subset_Ico_right (hm_lt.trans hu.2)))).sub
            (hQ_cont.mono (Set.Icc_subset_Ico_right (hm_lt.trans hu.2)))).neg)
        fun p hp ↦ by
          have hp01 : p ∈ Set.Ioo 0 1 := ⟨hp.1, hp.2.trans (hm_lt.trans hu.2)⟩
          exact ((((hQ_diff p hp01).mul ((hQ_diff p hp01).log (hQ_pos p hp01).ne')).sub
            (hQ_diff p hp01)).neg).congr_deriv (by field_simp [(hQ_pos p hp01).ne']; ring)
    have hmul_log_int : IntervalIntegrable (fun p ↦ q p * Real.log (Q p)) volume 0 u := by
      have hcont_mu : ContinuousOn (fun p ↦ q p * Real.log (Q p)) (Set.Icc m u) :=
        (hq_diff.continuousOn.mono fun (p : ℝ) (hp : p ∈ Set.Icc m u) ↦
            ⟨hm_pos.trans_le hp.1, hp.2.trans_lt hu.2⟩).mul
          ((hQ_cont.mono fun (p : ℝ) (hp : p ∈ Set.Icc m u) ↦
            ⟨(hm_pos.trans_le hp.1).le, hp.2.trans_lt hu.2⟩).log
            fun (p : ℝ) (hp : p ∈ Set.Icc m u) ↦
              (hQ_pos p ⟨hm_pos.trans_le hp.1, hp.2.trans_lt hu.2⟩).ne')
      exact (hmul_log_int_m.neg.congr_ae (ae_of_all _ fun p ↦ by simp)).trans
        (hcont_mu.intervalIntegrable_of_Icc hm_lt.le)
    refine (((hq_int u hu).const_mul (Real.log (β / s ^ β)⁻¹)).add
      (hmul_log_int.const_mul (1 - β))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun p hp ↦ ?_))
    have hp01 : p ∈ Set.Ioo 0 1 := ⟨(Set.uIoc_of_le hu.1.le ▸ hp).1,
      (Set.uIoc_of_le hu.1.le ▸ hp).2.trans_lt hu.2⟩
    dsimp only; rw [heqΦ p hp01, Real.log_mul (inv_pos.mpr (div_pos hβ
      (Real.rpow_pos_of_pos hs β))).ne' (Real.rpow_pos_of_pos (hQ_pos p hp01) _).ne',
      Real.log_rpow (hQ_pos p hp01)]; ring
  refine ⟨hQ_cont, hQ0, hQ_diff, hQ_pos, hq_pos, hq_diff, hq_int, hlog_int, fun hβ2 u hu ↦ ?_⟩
  have h2β : 0 < 2 - β := sub_pos.mpr hβ2
  refine intervalIntegrable_of_nonneg_hasDerivAt_Ioo hu.1
    ((continuousOn_const.sub continuousOn_id).mul
      ((hq_diff.continuousOn.mono fun (p : ℝ) (hp : p ∈ Set.Ioc 0 u) ↦
        ⟨hp.1, hp.2.trans_lt hu.2⟩).pow 2))
    (fun p hp ↦ mul_nonneg (one_sub_pos (hp.2.trans_lt hu.2)).le (sq_nonneg _))
    (continuousOn_const.mul ((hQ_cont.mono (Set.Icc_subset_Ico_right hu.2)).rpow_const
      fun _ _ ↦ Or.inr h2β.le))
    fun p hp ↦ by
      have hp01 : p ∈ Set.Ioo 0 1 := ⟨hp.1, hp.2.trans hu.2⟩
      refine (((hQ_diff p hp01).rpow_const (Or.inl (hQ_pos p hp01).ne')).const_mul
        ((β / s ^ β) * (2 - β))⁻¹).congr_deriv ?_
      rw [show 2 - β - 1 = 1 - β by ring]
      calc ((β / s ^ β) * (2 - β))⁻¹ * (q p * (2 - β) * Q p ^ (1 - β))
          = ((β / s ^ β)⁻¹ * Q p ^ (1 - β)) * q p := by
            field_simp [hβ.ne', (Real.rpow_pos_of_pos hs β).ne', h2β.ne']
        _ = ((1 - p) * q p) * q p := by rw [← heqΦ p hp01]
        _ = (1 - p) * q p ^ 2 := by ring

/-- `weibullMeasure β s` satisfies `quantileAFR = (1 / β) * hazardQuantileFun q` on `(0, 1)`. -/
theorem quantileAFR_weibullMeasure {β s u : ℝ} (hβ : 0 < β) (hs : 0 < s) (hu : u ∈ Set.Ioo 0 1) :
    let q : ℝ → ℝ := fun p ↦ (s / β) * (1 - p)⁻¹ * (-Real.log (1 - p)) ^ (1 / β - 1)
    quantileAFR (TauCeti.Probability.weibullMeasure β s).quantile u =
      (1 / β) * hazardQuantileFun q u := by
  have hyps := weibullMeasure_satisfies_prop41_hyps hβ hs
  refine (prop41_i (one_div_pos.mpr hβ) hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1).mpr
    ⟨β / s ^ β, div_pos hβ (Real.rpow_pos_of_pos hs β), fun t ht ↦ ?_⟩ u hu
  rw [TauCeti.Probability.quantile_weibullMeasure hβ hs ht,
    show 1 / (1 / β * (β / s ^ β)) = s ^ β by field_simp [hβ.ne'],
    ← Real.rpow_mul hs.le, mul_one_div_cancel hβ.ne', Real.rpow_one]

/-- `weibullMeasure β s` satisfies `quantileGFR = exp (1 - β) * hazardQuantileFun q` on `(0, 1)`. -/
theorem quantileGFR_weibullMeasure {β s u : ℝ} (hβ : 0 < β) (hs : 0 < s) (hu : u ∈ Set.Ioo 0 1) :
    let q : ℝ → ℝ := fun p ↦ (s / β) * (1 - p)⁻¹ * (-Real.log (1 - p)) ^ (1 / β - 1)
    quantileGFR (TauCeti.Probability.weibullMeasure β s).quantile q u =
      Real.exp (1 - β) * hazardQuantileFun q u := by
  have hyps := weibullMeasure_satisfies_prop41_hyps hβ hs
  refine (prop41_ii (Real.exp_pos _) hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    hyps.2.2.2.2.2.1 hyps.2.2.2.2.2.2.2.1).mpr ?_ u hu
  have hlog : Real.log (Real.exp 1 / Real.exp (1 - β)) = β := by
    rw [← Real.exp_sub, Real.log_exp]; ring
  refine ⟨Real.exp_lt_exp.mpr (by linarith), β / s ^ β, div_pos hβ (Real.rpow_pos_of_pos hs β),
    fun t ht ↦ ?_⟩
  rw [hlog, TauCeti.Probability.quantile_weibullMeasure hβ hs ht,
    show β / (β / s ^ β) = s ^ β by field_simp [hβ.ne'],
    ← Real.rpow_mul hs.le, mul_one_div_cancel hβ.ne', Real.rpow_one]

/-- For `0 < β < 2`, `weibullMeasure β s` satisfies
`quantileHFR = (2 - β) * hazardQuantileFun q` on `(0, 1)`. -/
theorem quantileHFR_weibullMeasure {β s u : ℝ} (hβ : 0 < β) (hβ2 : β < 2) (hs : 0 < s)
    (hu : u ∈ Set.Ioo 0 1) :
    let q : ℝ → ℝ := fun p ↦ (s / β) * (1 - p)⁻¹ * (-Real.log (1 - p)) ^ (1 / β - 1)
    quantileHFR (TauCeti.Probability.weibullMeasure β s).quantile q u =
      (2 - β) * hazardQuantileFun q u := by
  have hyps := weibullMeasure_satisfies_prop41_hyps hβ hs
  refine (prop41_iii (sub_pos.mpr hβ2) hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    hyps.2.2.2.2.2.1 (hyps.2.2.2.2.2.2.2.2 hβ2)).mpr
    ⟨by linarith, β / s ^ β, div_pos hβ (Real.rpow_pos_of_pos hs β), fun t ht ↦ ?_⟩ u hu
  rw [show (2 - (2 - β) : ℝ) = β by ring, TauCeti.Probability.quantile_weibullMeasure hβ hs ht,
    show β / (β / s ^ β) = s ^ β by field_simp [hβ.ne'],
    ← Real.rpow_mul hs.le, mul_one_div_cancel hβ.ne', Real.rpow_one]

/-- Counterexample with `A = Real.exp 1`, `a = 1`, `k = 1`: `1 - Real.log (1 - u)` is the quantile
function of `(expMeasure 1).map (1 + ·)` with quantile density `(1 - u)⁻¹`, yet
`quantileAFR μ.quantile (1 / 2) ≠ 1 * hazardQuantileFun q (1 / 2)`. -/
theorem prop41_i_erratum_A_gt_one :
    let μ := (expMeasure (1 : ℝ)).map (fun x ↦ 1 + x); let q : ℝ → ℝ := fun u ↦ (1 - u)⁻¹
    (∀ u ∈ Set.Ioo 0 1, μ.quantile u = Real.log (Real.exp 1 / (1 - u))) ∧
      (∀ u ∈ Set.Ioo 0 1, HasDerivAt μ.quantile (q u) u) ∧
      quantileAFR μ.quantile (1 / 2) ≠ 1 * hazardQuantileFun q (1 / 2) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hQ_eq : ∀ u ∈ Set.Ioo 0 1, ((expMeasure (1 : ℝ)).map (fun x ↦ 1 + x)).quantile u =
      Real.log (Real.exp 1 / (1 - u)) := fun u hu ↦ by
    rw [Measure.quantile_map_of_monotone (g := fun x : ℝ ↦ 1 + x) (fun _ _ h ↦ by linarith)
      (continuous_const.add continuous_id) hu.1 hu.2,
      TauCeti.Probability.quantile_expMeasure one_pos hu, div_one,
      Real.log_div (Real.exp_pos 1).ne' (one_sub_pos hu.2).ne', Real.log_exp]; ring
  have hQ_deriv : ∀ u ∈ Set.Ioo 0 1,
      HasDerivAt ((expMeasure (1 : ℝ)).map (fun x ↦ 1 + x)).quantile (1 - u)⁻¹ u := fun u hu ↦
    (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_neg_log_one_sub hu.2)).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun p hp ↦ by
        rw [hQ_eq p hp, Real.log_div (Real.exp_pos 1).ne' (one_sub_pos hp.2).ne', Real.log_exp]
        dsimp only [Pi.add_apply]; ring)
  refine ⟨hQ_eq, hQ_deriv, ?_⟩; have h12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  rw [quantileAFR_def, hazardQuantileFun_def, hQ_eq (1 / 2) h12,
    show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, div_inv_eq_mul,
    Real.log_inv (2 : ℝ), Real.log_mul (Real.exp_pos 1).ne' two_ne_zero, Real.log_exp, neg_neg]
  norm_num; intro heq; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith [(div_eq_one_iff_eq (by linarith : 1 + Real.log 2 ≠ 0)).mp heq]

/-- Necessary upper bound `b < Real.exp 1` for geometric quantile proportionality: no admissible
`(Q, q)` satisfies `quantileGFR Q q u = b * hazardQuantileFun q u` on `(0, 1)` when `e ≤ b`. -/
theorem not_exists_quantileGFR_eq_mul_of_exp_le {b : ℝ} (hb : Real.exp 1 ≤ b) :
    ¬ ∃ Q q : ℝ → ℝ, ContinuousOn Q (Set.Ico 0 1) ∧ Q 0 = 0 ∧
      (∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u) ∧ (∀ u ∈ Set.Ioo 0 1, 0 < Q u) ∧
      (∀ u ∈ Set.Ioo 0 1, 0 < q u) ∧ DifferentiableOn ℝ q (Set.Ioo 0 1) ∧
      (∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ q p * Real.log ((1 - p) * q p)) volume 0 u) ∧
      (∀ u ∈ Set.Ioo 0 1, quantileGFR Q q u = b * hazardQuantileFun q u) := by
  rintro ⟨Q, q, hQ_cont, hQ0, hQ_diff, hQ_pos, hq_pos, hq_diff, hlog_int, hG⟩
  linarith [((prop41_ii ((Real.exp_pos 1).trans_le hb) hQ_cont hQ0 hQ_diff hQ_pos hq_pos
    hq_diff hlog_int).mp hG).1]

/-- Counterexample with `b = 2, k = 1, A = 1`: the resulting quantile function is that of
`weibullMeasure (Real.log (Real.exp 1 / 2)) s` (`s = β ^ (1 / β)`), which fails
`quantileHFR μ.quantile q u = 1 * hazardQuantileFun q u` on `(0, 1)` since `2 - β = 1 + log 2 ≠ 1`.
-/
theorem prop41_iii_erratum_copy_paste :
    let β : ℝ := Real.log (Real.exp 1 / 2); let s : ℝ := β ^ (1 / β)
    let μ := TauCeti.Probability.weibullMeasure β s
    let q : ℝ → ℝ := fun u ↦ (s / β) * (1 - u)⁻¹ * (-Real.log (1 - u)) ^ (1 / β - 1)
    0 < β ∧ (∀ u ∈ Set.Ioo 0 1, μ.quantile u =
      (Real.log (Real.exp 1 / 2) / 1) ^ (1 / Real.log (Real.exp 1 / 2)) *
        (-Real.log (1 - u)) ^ (1 / Real.log (Real.exp 1 / 2))) ∧
      ∀ u ∈ Set.Ioo 0 1, quantileHFR μ.quantile q u ≠ 1 * hazardQuantileFun q u := by
  intro β s μ q; have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hβ_pos : 0 < β := Real.log_pos ((one_lt_div two_pos).mpr hexp2)
  have hβ2 : β < 2 := by
    dsimp only [β]; rw [Real.log_div (Real.exp_pos 1).ne' two_ne_zero, Real.log_exp]
    linarith [Real.log_pos one_lt_two]
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hβ_pos _
  refine ⟨hβ_pos, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · simpa [μ, s, β, div_one] using TauCeti.Probability.quantile_weibullMeasure hβ_pos hs_pos hu
  · dsimp only [μ]; rw [quantileHFR_weibullMeasure hβ_pos hβ2 hs_pos hu]
    have hq_pos : 0 < hazardQuantileFun q u := inv_pos.mpr (mul_pos (one_sub_pos hu.2) (mul_pos
      (mul_pos (div_pos hs_pos hβ_pos) (inv_pos.mpr (one_sub_pos hu.2)))
      (Real.rpow_pos_of_pos (neg_log_one_sub_pos hu) _)))
    have h2β_ne : 2 - β ≠ 1 := by
      dsimp only [β]; rw [Real.log_div (Real.exp_pos 1).ne' two_ne_zero, Real.log_exp]
      linarith [Real.log_pos one_lt_two]
    intro heq; exact h2β_ne (mul_right_cancel₀ hq_pos.ne' (by simpa [q] using heq))

/-- Necessary upper bound `c < 2` for harmonic quantile proportionality: no admissible `(Q, q)`
satisfies `quantileHFR Q q u = c * hazardQuantileFun q u` on `(0, 1)` when `2 ≤ c`. -/
theorem not_exists_quantileHFR_eq_mul_of_two_le {c : ℝ} (hc : 2 ≤ c) :
    ¬ ∃ Q q : ℝ → ℝ, ContinuousOn Q (Set.Ico 0 1) ∧ Q 0 = 0 ∧
      (∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u) ∧ (∀ u ∈ Set.Ioo 0 1, 0 < Q u) ∧
      (∀ u ∈ Set.Ioo 0 1, 0 < q u) ∧ DifferentiableOn ℝ q (Set.Ioo 0 1) ∧
      (∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u) ∧
      (∀ u ∈ Set.Ioo 0 1, quantileHFR Q q u = c * hazardQuantileFun q u) := by
  rintro ⟨Q, q, hQ_cont, hQ0, hQ_diff, hQ_pos, hq_pos, hq_diff, hH_int, hH⟩
  linarith [((prop41_iii (by linarith : 0 < c) hQ_cont hQ0 hQ_diff hQ_pos hq_pos hq_diff
    hH_int).mp hH).1]

end Proposition41

end Papers.arxiv_2404_06909
