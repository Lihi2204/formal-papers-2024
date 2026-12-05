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

public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import Papers.arxiv_2404_06909.QuantileMeans

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Weibull.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Quantile Transformations, Characterizations, and Proportional Hazards Models

Formalization of `arXiv:2404.06909v1` (2024-04-10), Section 4 (`main.tex:464–522`): quantile aging
means under
monotone transformations, four-way exponential and Weibull characterizations, distribution vs.
quantile scaling under proportional hazards models (`HasProportionalHazards`), non-commutativity
examples, and errata counterexamples.

## Main declarations

- **Monotone transformations**: `quantile_map_eq`, `hasDerivAt_quantile_map`, `quantileAFR_map`,
  `quantileGFR_map`, `quantileGFR_map_deriv`, `quantileHFR_map`, `quantileHFR_map_deriv`,
  `quantile_map_sq_expMeasure`, `quantileAFR_map_sq_expMeasure`,
  `quantileMeans_map_const_mul_expMeasure`, `thm41_ii_erratum_missing_log`.
- **Exponential and Weibull characterizations**: `eq_expMeasure_iff_quantileAFR_eq_const`,
  `tfae_expMeasure_of_quantileMeans`, `eq_expMeasure_iff_quantileGFR_eq_const`,
  `eq_expMeasure_iff_quantileHFR_eq_const`, `expMeasure_satisfies_thm42_hyps`,
  `shifted_expMeasure_quantileGFR_eq_one_ne`, `eq_weibullMeasure_one_iff_quantileAFR`,
  `weibullMeasure_one_quantile_pos`.
- **Proportional hazards models (PHM)**: `hazardRate_of_hasProportionalHazards`,
  `weightedAFR_hazardRate_of_hasProportionalHazards`,
  `weightedGFR_hazardRate_of_hasProportionalHazards`,
  `weightedHFR_hazardRate_of_hasProportionalHazards`, `quantile_of_hasProportionalHazards`,
  `hasDerivAt_quantile_of_hasProportionalHazards`, `quantileAFR_of_hasProportionalHazards`,
  `quantileGFR_of_hasProportionalHazards_line511`, `quantileGFR_of_hasProportionalHazards_repaired`,
  `quantileGFR_of_hasProportionalHazards`, `quantileHFR_of_hasProportionalHazards_repaired`,
  `quantileHFR_of_hasProportionalHazards`, `hasProportionalHazards_weibullMeasure`,
  `remark41_phm_noncommutativity`, `phm_quantileGFR_line516_erratum`,
  `phm_quantileHFR_line520_erratum`.

## Source correspondence

- `main.tex` (lines 464–522): Theorem 4.1 (`quantileAFR_map`,
  `quantileGFR_map`, `quantileHFR_map`), Theorem 4.2 (`tfae_expMeasure_of_quantileMeans`),
  Remark 4.1 (`remark41_phm_noncommutativity`, using Weibull shape `1 / 2 < 2` so `quantileHFR` is
  finite), Theorem 4.3 (`eq_weibullMeasure_one_iff_quantileAFR`), and proportional hazards model
  quantile comparisons (`main.tex:488–522`).

## Formalization Notes

- In `main.tex` (line 473, Theorem 4.1(ii)), `ln` is omitted inside the integrand
  (`thm41_ii_erratum_missing_log`; repaired in `quantileGFR_map`).
- In `main.tex` (line 478, Theorem 4.2), the `Q(0⁺) = 0` boundary condition is omitted;
  `shifted_expMeasure_quantileGFR_eq_one_ne` witnesses `(expMeasure 1).map (1 + ·)` with
  `quantileGFR = 1` and `Q 0 = 1`.
- In `main.tex` (lines 516 and 520, PHM formulas), line 516 prints `1 / Q_X(u)` and an extra
  `θ⁻¹ (1 - p)^{1 - θ}` integrand factor (`phm_quantileGFR_line516_erratum`), while line 520 prints
  `θ⁻¹` instead of `θ ^ (-2)` and evaluates `q_X` at `u` instead of `p`
  (`phm_quantileHFR_line520_erratum`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2404_06909

/-! ### 1. Analytic helpers -/

section Helpers

private lemma one_sub_pos {u : ℝ} (hu : u < 1) : 0 < 1 - u := sub_pos.mpr hu

private lemma neg_log_one_sub_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < -Real.log (1 - u) :=
  neg_pos.mpr (Real.log_neg (one_sub_pos hu.2) (by linarith [hu.1]))

private lemma hasDerivAt_neg_log_one_sub {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun p : ℝ ↦ -Real.log (1 - p)) (1 - u)⁻¹ u :=
  ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log
    (one_sub_pos hu).ne').neg).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)

private lemma integral_inv_one_sub {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    ∫ p in (0 : ℝ)..u, (1 - p)⁻¹ = -Real.log (1 - u) := by
  have hcont : ContinuousOn (fun p : ℝ ↦ (1 - p)⁻¹) (Set.Icc 0 u) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun p hp ↦ (one_sub_pos (hp.2.trans_lt hu.2)).ne'
  have hd : ∀ p ∈ Set.uIcc 0 u, HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 - p)⁻¹ p :=
    fun p hp ↦ hasDerivAt_neg_log_one_sub ((Set.uIcc_of_le hu.1.le ▸ hp).2.trans_lt hu.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hu.1.le)]
  simp

private lemma integral_pos_Ioo {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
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

private lemma phm_param_mem_Ioo {θ u : ℝ} (hθ : 0 < θ) (hu : u ∈ Set.Ioo 0 1) :
    1 - (1 - u) ^ (1 / θ) ∈ Set.Ioo 0 1 :=
  ⟨sub_pos.mpr (Real.rpow_lt_one (one_sub_pos hu.2).le (by linarith [hu.1]) (one_div_pos.mpr hθ)),
   sub_lt_self 1 (Real.rpow_pos_of_pos (one_sub_pos hu.2) (1 / θ))⟩

private lemma hasDerivAt_phm_param {θ p : ℝ} (hp : p < 1) :
    HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) ^ (1 / θ)) (θ⁻¹ * (1 - p) ^ (1 / θ - 1)) p := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
  refine ((hasDerivAt_const p (1 : ℝ)).sub
    (h1.rpow_const (Or.inl (one_sub_pos hp).ne'))).congr_deriv ?_
  simp only [one_div]; ring

private lemma phm_subst {θ u : ℝ} (hθ : 0 < θ) (hu : u ∈ Set.Ioo 0 1) (g : ℝ → ℝ) :
    ∫ p in (0 : ℝ)..u, θ⁻¹ * (1 - p) ^ (1 / θ - 1) * g (1 - (1 - p) ^ (1 / θ)) =
      ∫ s in (0 : ℝ)..(1 - (1 - u) ^ (1 / θ)), g s := by
  set f : ℝ → ℝ := fun p ↦ 1 - (1 - p) ^ (1 / θ)
  set f' : ℝ → ℝ := fun p ↦ θ⁻¹ * (1 - p) ^ (1 / θ - 1)
  have hf_cont : ContinuousOn f (Set.uIcc 0 u) :=
    continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr (one_div_pos.mpr hθ).le)
  have hff' : ∀ p ∈ Set.Ioo (min 0 u) (max 0 u), HasDerivAt f (f' p) p := fun p hp ↦ by
    rw [min_eq_left hu.1.le, max_eq_right hu.1.le] at hp
    exact hasDerivAt_phm_param (hp.2.trans hu.2)
  have hf'_nn : ∀ p ∈ Set.Ioo (min 0 u) (max 0 u), 0 ≤ f' p := fun p hp ↦ by
    rw [min_eq_left hu.1.le, max_eq_right hu.1.le] at hp
    exact mul_nonneg (inv_pos.mpr hθ).le (Real.rpow_nonneg (one_sub_pos (hp.2.trans hu.2)).le _)
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := u) (g := g)
    hf_cont hff' hf'_nn
  rw [show f 0 = 0 by simp [f]] at hcov
  refine Eq.trans ?_ hcov
  refine intervalIntegral.integral_congr fun p _ ↦ ?_; dsimp only [Function.comp_apply, f, f']; ring

private lemma rpow_one_sub_mul_self {a θ : ℝ} (ha : 0 < a) : a * a ^ (1 / θ - 1) = a ^ (1 / θ) := by
  conv_lhs => arg 1; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha]; ring_nf

private lemma quantile_eq_of_Ioo {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.quantile u = ν.quantile u) :
    μ = ν := by
  rw [← Measure.map_quantile_volume_Ioo μ, ← Measure.map_quantile_volume_Ioo ν]
  exact Measure.map_congr ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ h))

private lemma exp_quantile_ode_unique {Q q : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hQ_cont : ContinuousOn Q (Set.Ico 0 1)) (hQ0 : Q 0 = 0)
    (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt Q (q u) u)
    (hq_eq : ∀ u ∈ Set.Ioo 0 1, (1 - u) * q u = c⁻¹) :
    ∀ u ∈ Set.Ioo 0 1, Q u = -Real.log (1 - u) / c := by
  set g : ℝ → ℝ := fun u ↦ Q u - -Real.log (1 - u) / c
  have hg_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt g 0 u := fun u hu ↦ by
    refine ((hQ_deriv u hu).sub ((hasDerivAt_neg_log_one_sub hu.2).div_const c)).congr_deriv ?_
    have h1 := hq_eq u hu
    have hq : q u = (1 - u)⁻¹ / c := by
      field_simp [(one_sub_pos hu.2).ne', hc.ne'] at h1 ⊢; linarith
    rw [hq]; ring
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hg_deriv u hu).deriv)
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    have ht := (hQ_cont 0 ⟨le_rfl, zero_lt_one⟩).tendsto; rw [hQ0] at ht
    exact ht.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Ico_self))
  have hlog_lim : Tendsto (fun u : ℝ ↦ -Real.log (1 - u) / c) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    simpa using ((ht.log one_ne_zero).neg.div_const c).mono_left nhdsWithin_le_nhds
  have hC0 : C = 0 := tendsto_nhds_unique ((tendsto_const_nhds (x := C)).congr'
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ (hC t ht).symm))
    (by simpa using hQ_lim.sub hlog_lim)
  intro u hu; linarith [show Q u - -Real.log (1 - u) / c = 0 by simpa [hC0] using hC u hu]

end Helpers

/-! ### 2. Quantile aging means under monotone transformations -/

section QuantileTransformations

/-- Quantile function of a monotone continuous pushforward:
`(μ.map T).quantile u = T (μ.quantile u)` for `u ∈ (0, 1)`. -/
theorem quantile_map_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ} {T : ℝ → ℝ}
    {u : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (hT : MonotoneOn T s)
    (hTc : ContinuousOn T s) (hu : u ∈ Set.Ioo 0 1) :
    (μ.map T).quantile u = T (μ.quantile u) :=
  Measure.quantile_map_of_monotoneOn hs hμs hT hTc hu.1 hu.2

/-- Chain rule for the quantile density of `(μ.map T).quantile` on `(0, 1)`. -/
theorem hasDerivAt_quantile_map {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    {T T' q : ℝ → ℝ} {p : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hT : MonotoneOn T s) (hTc : ContinuousOn T s) (hp : p ∈ Set.Ioo 0 1)
    (hq : HasDerivAt μ.quantile (q p) p)
    (hTd : HasDerivAt T (T' (μ.quantile p)) (μ.quantile p)) :
    HasDerivAt (μ.map T).quantile (T' (μ.quantile p) * q p) p :=
  (hTd.comp p hq).congr_of_eventuallyEq
    (Eventually.mono (Ioo_mem_nhds hp.1 hp.2) fun _ hr ↦ quantile_map_eq hs hμs hT hTc hr)

private lemma ae_deriv_quantile_map {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    {T T' q : ℝ → ℝ} {u : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hT : MonotoneOn T s) (hTc : ContinuousOn T s) (hu : u ∈ Set.Ioo 0 1)
    (hq : ∀ p ∈ Set.Ioo 0 u, HasDerivAt μ.quantile (q p) p)
    (hTd : ∀ p ∈ Set.Ioo 0 u, HasDerivAt T (T' (μ.quantile p)) (μ.quantile p)) :
    ∀ᵐ p ∂volume, p ∈ Set.uIoc 0 u → deriv (μ.map T).quantile p = T' (μ.quantile p) * q p := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with p hpu hp
  have hp' := Set.uIoc_of_le hu.1.le ▸ hp
  have hp_mem : p ∈ Set.Ioo 0 u := ⟨hp'.1, lt_of_le_of_ne hp'.2 hpu⟩
  exact (hasDerivAt_quantile_map hs hμs hT hTc ⟨hp_mem.1, hp_mem.2.trans hu.2⟩
    (hq p hp_mem) (hTd p hp_mem)).deriv

/-- Quantile arithmetic mean under a monotone continuous pushforward:
`quantileAFR (μ.map T).quantile u = -Real.log (1 - u) / T (μ.quantile u)`. -/
theorem quantileAFR_map {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ} {T : ℝ → ℝ}
    {u : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (hT : MonotoneOn T s)
    (hTc : ContinuousOn T s) (hu : u ∈ Set.Ioo 0 1) :
    quantileAFR (μ.map T).quantile u = -Real.log (1 - u) / T (μ.quantile u) := by
  rw [quantileAFR_def, quantile_map_eq hs hμs hT hTc hu]

/-- Quantile geometric mean of a monotone transformation with transformed quantile density
`p ↦ T' (μ.quantile p) * q p`. -/
theorem quantileGFR_map {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ} {T T' q : ℝ → ℝ}
    {u : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (hT : MonotoneOn T s)
    (hTc : ContinuousOn T s) (hu : u ∈ Set.Ioo 0 1) :
    quantileGFR (μ.map T).quantile (fun p ↦ T' (μ.quantile p) * q p) u =
      Real.exp (-(∫ p in (0 : ℝ)..u,
        (T' (μ.quantile p) * q p) * Real.log ((1 - p) * (T' (μ.quantile p) * q p))) /
          T (μ.quantile u)) := by
  rw [quantileGFR_def, quantile_map_eq hs hμs hT hTc hu]

/-- Derivative form of `quantileGFR_map` using `deriv (μ.map T).quantile`. -/
theorem quantileGFR_map_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    {T T' q : ℝ → ℝ} {u : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hT : MonotoneOn T s) (hTc : ContinuousOn T s) (hu : u ∈ Set.Ioo 0 1)
    (hq : ∀ p ∈ Set.Ioo 0 u, HasDerivAt μ.quantile (q p) p)
    (hTd : ∀ p ∈ Set.Ioo 0 u, HasDerivAt T (T' (μ.quantile p)) (μ.quantile p)) :
    quantileGFR (μ.map T).quantile (deriv (μ.map T).quantile) u =
      Real.exp (-(∫ p in (0 : ℝ)..u,
        (T' (μ.quantile p) * q p) * Real.log ((1 - p) * (T' (μ.quantile p) * q p))) /
          T (μ.quantile u)) := by
  rw [quantileGFR_def, quantile_map_eq hs hμs hT hTc hu]; congr 3
  exact intervalIntegral.integral_congr_ae
    ((ae_deriv_quantile_map hs hμs hT hTc hu hq hTd).mono fun p hp hmem ↦ by rw [hp hmem])

/-- Quantile harmonic mean of a monotone transformation with transformed quantile density
`p ↦ T' (μ.quantile p) * q p`. -/
theorem quantileHFR_map {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ} {T T' q : ℝ → ℝ}
    {u : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (hT : MonotoneOn T s)
    (hTc : ContinuousOn T s) (hu : u ∈ Set.Ioo 0 1) :
    quantileHFR (μ.map T).quantile (fun p ↦ T' (μ.quantile p) * q p) u =
      T (μ.quantile u) / (∫ p in (0 : ℝ)..u, (1 - p) * (T' (μ.quantile p) * q p) ^ 2) := by
  rw [quantileHFR_def, quantile_map_eq hs hμs hT hTc hu]

/-- Derivative form of `quantileHFR_map` using `deriv (μ.map T).quantile`. -/
theorem quantileHFR_map_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    {T T' q : ℝ → ℝ} {u : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s)
    (hT : MonotoneOn T s) (hTc : ContinuousOn T s) (hu : u ∈ Set.Ioo 0 1)
    (hq : ∀ p ∈ Set.Ioo 0 u, HasDerivAt μ.quantile (q p) p)
    (hTd : ∀ p ∈ Set.Ioo 0 u, HasDerivAt T (T' (μ.quantile p)) (μ.quantile p)) :
    quantileHFR (μ.map T).quantile (deriv (μ.map T).quantile) u =
      T (μ.quantile u) / (∫ p in (0 : ℝ)..u, (1 - p) * (T' (μ.quantile p) * q p) ^ 2) := by
  rw [quantileHFR_def, quantile_map_eq hs hμs hT hTc hu]; congr 1
  exact intervalIntegral.integral_congr_ae
    ((ae_deriv_quantile_map hs hμs hT hTc hu hq hTd).mono fun p hp hmem ↦ by rw [hp hmem])

/-- Squaring `expMeasure 1` yields quantile `(-Real.log (1 - u)) ^ 2` on `(0, 1)`. -/
theorem quantile_map_sq_expMeasure {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    ((expMeasure (1 : ℝ)).map (fun x ↦ x ^ 2)).quantile u = (-Real.log (1 - u)) ^ 2 := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hae : ∀ᵐ x ∂expMeasure (1 : ℝ), x ∈ Set.Ici (0 : ℝ) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
  rw [quantile_map_eq Set.ordConnected_Ici hae (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 2)
    (continuous_pow 2).continuousOn hu, TauCeti.Probability.quantile_expMeasure one_pos hu, div_one]

/-- `quantileAFR` of the square of an `expMeasure 1` random variable is `(-Real.log (1 - u))⁻¹`. -/
theorem quantileAFR_map_sq_expMeasure {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    quantileAFR ((expMeasure (1 : ℝ)).map (fun x ↦ x ^ 2)).quantile u = (-Real.log (1 - u))⁻¹ := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hae : ∀ᵐ x ∂expMeasure (1 : ℝ), x ∈ Set.Ici (0 : ℝ) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
  rw [quantileAFR_map Set.ordConnected_Ici hae (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 2)
    (continuous_pow 2).continuousOn hu, TauCeti.Probability.quantile_expMeasure one_pos hu,
    div_one, sq, div_mul_eq_div_div, div_self (neg_log_one_sub_pos hu).ne', one_div]

/-- Scaling `expMeasure 1` by `c > 0` makes all three transformed quantile means equal to `c⁻¹`.
-/
theorem quantileMeans_map_const_mul_expMeasure {c u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo 0 1) :
    let ν := (expMeasure (1 : ℝ)).map (fun x ↦ c * x)
    let q_ν : ℝ → ℝ := fun p ↦ c * (1 - p)⁻¹
    quantileAFR ν.quantile u = c⁻¹ ∧ quantileGFR ν.quantile q_ν u = c⁻¹ ∧
      quantileHFR ν.quantile q_ν u = c⁻¹ := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  intro ν q_ν
  have hQ : (expMeasure (1 : ℝ)).quantile u = -Real.log (1 - u) := by
    rw [TauCeti.Probability.quantile_expMeasure one_pos hu, div_one]
  have hlog0 : Real.log (1 - u) ≠ 0 := neg_ne_zero.mp (neg_log_one_sub_pos hu).ne'
  have hT : MonotoneOn (fun x ↦ c * x) Set.univ :=
    fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le
  have hTc : ContinuousOn (fun x ↦ c * x) Set.univ :=
    (continuous_const.mul continuous_id).continuousOn
  refine ⟨?_, ?_, ?_⟩
  · rw [quantileAFR_map Set.ordConnected_univ (ae_of_all _ Set.mem_univ) hT hTc hu, hQ]
    field_simp [hc.ne', hlog0]
  · rw [quantileGFR_map (T := fun x ↦ c * x) (T' := fun _ ↦ c) (q := fun p ↦ (1 - p)⁻¹)
      Set.ordConnected_univ (ae_of_all _ Set.mem_univ) hT hTc hu, hQ]
    have hcongr : ∫ p in (0 : ℝ)..u, (c * (1 - p)⁻¹) * Real.log ((1 - p) * (c * (1 - p)⁻¹)) =
        (c * Real.log c) * (-Real.log (1 - u)) := by
      rw [← integral_inv_one_sub hu, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
        rw [show (1 - p) * (c * (1 - p)⁻¹) = c by
          field_simp [(one_sub_pos (hp.2.trans_lt hu.2)).ne']]; ring
    rw [hcongr, show -(c * Real.log c * -Real.log (1 - u)) / (c * -Real.log (1 - u)) =
      Real.log c⁻¹ by rw [Real.log_inv]; field_simp [hc.ne', hlog0],
      Real.exp_log (inv_pos.mpr hc)]
  · rw [quantileHFR_map (T := fun x ↦ c * x) (T' := fun _ ↦ c) (q := fun p ↦ (1 - p)⁻¹)
      Set.ordConnected_univ (ae_of_all _ Set.mem_univ) hT hTc hu, hQ]
    have hcongr : ∫ p in (0 : ℝ)..u, (1 - p) * (c * (1 - p)⁻¹) ^ 2 =
        c ^ 2 * (-Real.log (1 - u)) := by
      rw [← integral_inv_one_sub hu, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
        field_simp [(one_sub_pos (hp.2.trans_lt hu.2)).ne']
    rw [hcongr]; field_simp [hc.ne', hlog0]

/-- Counterexample on `μ = expMeasure 1` with `T = id` (`T' = 1`, `q p = (1 - p)⁻¹`) at
`u = 1 / 2`: `quantileGFR (μ.map id).quantile q (1 / 2) = 1`, while omitting `Real.log` from the
integrand yields a quantity strictly greater than `1`. -/
theorem thm41_ii_erratum_missing_log :
    let μ := expMeasure (1 : ℝ)
    let q : ℝ → ℝ := fun p ↦ (1 - p)⁻¹
    let printed := Real.exp (-(∫ p in (0 : ℝ)..(1 / 2 : ℝ),
      (1 * q p) * (Real.log (1 - p) * (1 * q p))) / μ.quantile (1 / 2))
    quantileGFR (μ.map id).quantile (fun p ↦ 1 * q p) (1 / 2) = 1 ∧ 1 < printed ∧
      printed ≠ quantileGFR (μ.map id).quantile (fun p ↦ 1 * q p) (1 / 2) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  intro μ q printed
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hactual : quantileGFR (μ.map id).quantile (fun p ↦ 1 * q p) (1 / 2) = 1 := by
    rw [quantileGFR_map (T := id) (T' := fun _ ↦ 1) (q := q) Set.ordConnected_univ
      (ae_of_all _ Set.mem_univ) (fun _ _ _ _ h ↦ h) continuousOn_id h12]
    have hzero : ∫ p in (0 : ℝ)..(1 / 2 : ℝ), (1 * q p) * Real.log ((1 - p) * (1 * q p)) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
          dsimp only [q]
          rw [one_mul, mul_inv_cancel₀ (one_sub_pos (hp.2.trans_lt (by norm_num))).ne',
            Real.log_one, mul_zero]]
    rw [hzero, neg_zero, zero_div, Real.exp_zero]
  have hpos_int : 0 < -(∫ p in (0 : ℝ)..(1 / 2 : ℝ),
      (1 * q p) * (Real.log (1 - p) * (1 * q p))) := by
    set f : ℝ → ℝ := fun p ↦ -((1 * q p) * (Real.log (1 - p) * (1 * q p)))
    have h1sub : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2), 1 - p ≠ 0 := fun p hp ↦ by linarith [hp.2]
    have hq_cont : ContinuousOn q (Set.Icc 0 (1 / 2)) :=
      (continuousOn_const.sub continuousOn_id).inv₀ h1sub
    have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) :=
      ((continuousOn_const.mul hq_cont).mul (((continuousOn_const.sub continuousOn_id).log
        h1sub).mul (continuousOn_const.mul hq_cont))).neg
    have hf_nn : ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 ≤ f p := fun p hp ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_one (inv_nonneg.mpr (by linarith [hp.2])))
        (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith [hp.2]) (by linarith [hp.1]))
          (mul_nonneg zero_le_one (inv_nonneg.mpr (by linarith [hp.2])))))
    have hf_pt : 0 < f (1 / 4) := by
      have hq_pos : 0 < q (1 / 4) := by dsimp [q]; norm_num
      dsimp only [f]; rw [neg_pos]
      exact mul_neg_of_pos_of_neg (mul_pos one_pos hq_pos)
        (mul_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) (mul_pos one_pos hq_pos))
    simpa only [f, intervalIntegral.integral_neg] using
      intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2) hf_cont hf_nn
        ⟨1 / 4, ⟨by norm_num, by norm_num⟩, hf_pt⟩
  have hQ_pos : 0 < μ.quantile (1 / 2) := by
    dsimp only [μ]; rw [TauCeti.Probability.quantile_expMeasure one_pos h12, div_one]
    exact neg_log_one_sub_pos h12
  have hlt : 1 < printed := by
    dsimp only [printed]; rw [Real.one_lt_exp_iff]; exact div_pos hpos_int hQ_pos
  exact ⟨hactual, hlt, by rw [hactual]; exact hlt.ne'⟩

end QuantileTransformations

/-! ### 3. Four-way characterization of the exponential distribution -/

section ExponentialQuantileCharacterization

/-- Hypothesis-minimal exponential characterization via `quantileAFR`: a probability measure
equals `expMeasure c` (`c > 0`) iff `quantileAFR μ.quantile u = c` on `(0, 1)`. -/
theorem eq_expMeasure_iff_quantileAFR_eq_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) :
    μ = expMeasure c ↔ ∀ u ∈ Set.Ioo 0 1, quantileAFR μ.quantile u = c := by
  let _ := isProbabilityMeasure_expMeasure hc
  constructor
  · rintro rfl u hu
    rw [quantileAFR_def, TauCeti.Probability.quantile_expMeasure hc hu]
    field_simp [hc.ne', neg_ne_zero.mp (neg_log_one_sub_pos hu).ne']
  · intro hA
    refine quantile_eq_of_Ioo fun u hu ↦ ?_
    have hAu := hA u hu; rw [quantileAFR_def] at hAu
    have hQ_ne : μ.quantile u ≠ 0 := fun hz ↦ by rw [hz, div_zero] at hAu; exact hc.ne' hAu.symm
    rw [show μ.quantile u = -Real.log (1 - u) / c from
      (eq_div_iff hc.ne').mpr (by linarith [(div_eq_iff hQ_ne).mp hAu]),
      TauCeti.Probability.quantile_expMeasure hc hu]

/-- Four-way `List.TFAE` exponential characterization via `quantileAFR`, `quantileGFR`, and
`quantileHFR` under standing quantile regularity hypotheses. -/
theorem tfae_expMeasure_of_quantileMeans {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c) (hQ_cont : ContinuousOn μ.quantile (Set.Ico 0 1))
    (hQ0 : μ.quantile 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt μ.quantile (q u) u)
    (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < μ.quantile u) (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_diff : DifferentiableOn ℝ q (Set.Ioo 0 1))
    (hlog_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ q p * Real.log ((1 - p) * q p)) volume 0 u)
    (hH_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u) :
    List.TFAE [μ = expMeasure c,
      ∀ u ∈ Set.Ioo 0 1, quantileAFR μ.quantile u = c,
      ∀ u ∈ Set.Ioo 0 1, quantileGFR μ.quantile q u = c,
      ∀ u ∈ Set.Ioo 0 1, quantileHFR μ.quantile q u = c] := by
  let _ := isProbabilityMeasure_expMeasure hc
  have hq_of_eq : μ = expMeasure c → ∀ u ∈ Set.Ioo 0 1, (1 - u) * q u = c⁻¹ := by
    rintro rfl u hu
    have hderiv : HasDerivAt (fun p ↦ -Real.log (1 - p) / c) (c⁻¹ * (1 - u)⁻¹) u := by
      simpa only [mul_comm, div_eq_mul_inv] using (hasDerivAt_neg_log_one_sub hu.2).div_const c
    have hq_eq : q u = c⁻¹ * (1 - u)⁻¹ := (hQ_deriv u hu).unique (hderiv.congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun _ hp ↦
        TauCeti.Probability.quantile_expMeasure hc hp))
    rw [hq_eq]; field_simp [(one_sub_pos hu.2).ne', hc.ne']
  have hQ_int : μ = expMeasure c → ∀ u ∈ Set.Ioo 0 1, μ.quantile u = ∫ p in (0 : ℝ)..u, q p :=
    fun hμ u hu ↦ by
      have hcont : ContinuousOn (fun p : ℝ ↦ c⁻¹ * (1 - p)⁻¹) (Set.Icc 0 u) :=
        continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun p hp ↦
          (one_sub_pos (hp.2.trans_lt hu.2)).ne')
      exact Q_eq_integral_quantileDensity hu.1.le (hQ_cont.mono (Set.Icc_subset_Ico_right hu.2))
        hQ0 (fun p hp ↦ hQ_deriv p ⟨hp.1, hp.2.trans hu.2⟩)
        ((hcont.intervalIntegrable_of_Icc hu.1.le).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun p hp ↦ by
            have hp' : p ∈ Set.Ioo 0 1 :=
              ⟨(Set.uIoc_of_le hu.1.le ▸ hp).1, (Set.uIoc_of_le hu.1.le ▸ hp).2.trans_lt hu.2⟩
            have h1 := hq_of_eq hμ p hp'
            field_simp [(one_sub_pos hp'.2).ne', hc.ne'] at h1 ⊢; linarith)))
  have h_of_eq : (∀ u ∈ Set.Ioo 0 1, (1 - u) * q u = c⁻¹) → μ = expMeasure c := fun hΦ ↦
    quantile_eq_of_Ioo fun u hu ↦ by
      rw [exp_quantile_ode_unique hc hQ_cont hQ0 hQ_deriv hΦ u hu,
        TauCeti.Probability.quantile_expMeasure hc hu]
  have h13 : μ = expMeasure c → ∀ u ∈ Set.Ioo 0 1, quantileGFR μ.quantile q u = c := by
    intro hμ u hu
    have hcongr : ∫ p in (0 : ℝ)..u, q p * Real.log ((1 - p) * q p) =
        (-Real.log c) * μ.quantile u := by
      rw [hQ_int hμ u hu, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
        rw [hq_of_eq hμ p ⟨hp.1, hp.2.trans_lt hu.2⟩, Real.log_inv]; ring
    rw [quantileGFR_def, hcongr, show -(-Real.log c * μ.quantile u) / μ.quantile u = Real.log c by
      field_simp [(hQ_pos u hu).ne'], Real.exp_log hc]
  have h31 : (∀ u ∈ Set.Ioo 0 1, quantileGFR μ.quantile q u = c) → μ = expMeasure c := fun hG ↦ by
    set Φ : ℝ → ℝ := fun p ↦ (1 - p) * q p
    have hΦ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < Φ u := fun u hu ↦ mul_pos (one_sub_pos hu.2) (hq_pos u hu)
    have hΦ_cont : ContinuousOn (fun p ↦ q p * Real.log (Φ p)) (Set.Ioo 0 1) :=
      hq_diff.continuousOn.mul ((((continuousOn_const.sub continuousOn_id).mul
        hq_diff.continuousOn).log fun p hp ↦ (hΦ_pos p hp).ne'))
    refine h_of_eq fun u hu ↦ ?_
    have hEq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∫ p in (0 : ℝ)..t, q p * Real.log (Φ p) = -(Real.log c * μ.quantile t) := fun t ht ↦ by
      have hGt := congrArg Real.log (hG t ht); rw [quantileGFR_def, Real.log_exp] at hGt
      linarith [(div_eq_iff (hQ_pos t ht).ne').mp hGt]
    have hdL := intervalIntegral.integral_hasDerivAt_right (hlog_int u hu)
      (hΦ_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      ((hΦ_cont u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2))
    have heq := hdL.unique (((hQ_deriv u hu).const_mul (Real.log c)).neg.congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) hEq))
    exact Real.log_injOn_pos (hΦ_pos u hu) (inv_pos.mpr hc)
      (by rw [Real.log_inv]; exact mul_left_cancel₀ (hq_pos u hu).ne' (by linarith))
  have h14 : μ = expMeasure c → ∀ u ∈ Set.Ioo 0 1, quantileHFR μ.quantile q u = c := by
    intro hμ u hu
    have hcongr : ∫ p in (0 : ℝ)..u, (1 - p) * (q p) ^ 2 = c⁻¹ * μ.quantile u := by
      rw [hQ_int hμ u hu, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
        rw [sq, ← mul_assoc, hq_of_eq hμ p ⟨hp.1, hp.2.trans_lt hu.2⟩]
    rw [quantileHFR_def, hcongr]; field_simp [hc.ne', (hQ_pos u hu).ne']
  have h41 : (∀ u ∈ Set.Ioo 0 1, quantileHFR μ.quantile q u = c) → μ = expMeasure c := fun hH ↦ by
    have hI_cont : ContinuousOn (fun p ↦ (1 - p) * (q p) ^ 2) (Set.Ioo 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul (hq_diff.continuousOn.pow 2)
    refine h_of_eq fun u hu ↦ ?_
    have hI_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ∫ p in (0 : ℝ)..t, (1 - p) * (q p) ^ 2 :=
      fun t ht ↦ integral_pos_Ioo ht.1 (hI_cont.mono fun p hp ↦ ⟨hp.1, hp.2.trans_lt ht.2⟩)
        (fun p hp ↦ mul_pos (one_sub_pos (hp.2.trans_lt ht.2))
          (sq_pos_of_pos (hq_pos p ⟨hp.1, hp.2.trans_lt ht.2⟩))) (hH_int t ht)
    have hEq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∫ p in (0 : ℝ)..t, (1 - p) * (q p) ^ 2 = μ.quantile t / c := fun t ht ↦ by
      have hHt := hH t ht; rw [quantileHFR_def] at hHt
      exact (eq_div_iff hc.ne').mpr (by linarith [(div_eq_iff (hI_pos t ht).ne').mp hHt])
    have hdL := intervalIntegral.integral_hasDerivAt_right (hH_int u hu)
      (hI_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      ((hI_cont u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2))
    have heq := hdL.unique (((hQ_deriv u hu).div_const c).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) hEq))
    exact mul_right_cancel₀ (hq_pos u hu).ne' (by rw [div_eq_mul_inv] at heq; linarith)
  tfae_have 1 ↔ 2 := eq_expMeasure_iff_quantileAFR_eq_const hc
  tfae_have 1 ↔ 3 := ⟨h13, h31⟩
  tfae_have 1 ↔ 4 := ⟨h14, h41⟩
  tfae_finish

/-- Exponential characterization via constant `quantileGFR`: `μ = expMeasure c` iff
`quantileGFR μ.quantile q u = c` on `(0, 1)` under standing quantile regularity hypotheses. -/
theorem eq_expMeasure_iff_quantileGFR_eq_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hQ_cont : ContinuousOn μ.quantile (Set.Ico 0 1))
    (hQ0 : μ.quantile 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt μ.quantile (q u) u)
    (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < μ.quantile u) (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_diff : DifferentiableOn ℝ q (Set.Ioo 0 1))
    (hlog_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ q p * Real.log ((1 - p) * q p)) volume 0 u)
    (hH_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u) :
    μ = expMeasure c ↔ ∀ u ∈ Set.Ioo 0 1, quantileGFR μ.quantile q u = c :=
  (tfae_expMeasure_of_quantileMeans hc hQ_cont hQ0 hQ_deriv hQ_pos hq_pos hq_diff hlog_int
    hH_int).out 1 3

/-- Exponential characterization via constant `quantileHFR`: `μ = expMeasure c` iff
`quantileHFR μ.quantile q u = c` on `(0, 1)` under standing quantile regularity hypotheses. -/
theorem eq_expMeasure_iff_quantileHFR_eq_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hQ_cont : ContinuousOn μ.quantile (Set.Ico 0 1))
    (hQ0 : μ.quantile 0 = 0) (hQ_deriv : ∀ u ∈ Set.Ioo 0 1, HasDerivAt μ.quantile (q u) u)
    (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < μ.quantile u) (hq_pos : ∀ u ∈ Set.Ioo 0 1, 0 < q u)
    (hq_diff : DifferentiableOn ℝ q (Set.Ioo 0 1))
    (hlog_int : ∀ u ∈ Set.Ioo 0 1,
      IntervalIntegrable (fun p ↦ q p * Real.log ((1 - p) * q p)) volume 0 u)
    (hH_int : ∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u) :
    μ = expMeasure c ↔ ∀ u ∈ Set.Ioo 0 1, quantileHFR μ.quantile q u = c :=
  (tfae_expMeasure_of_quantileMeans hc hQ_cont hQ0 hQ_deriv hQ_pos hq_pos hq_diff hlog_int
    hH_int).out 1 4

/-- `expMeasure c` (`0 < c`) with `q u = c⁻¹ * (1 - u)⁻¹` satisfies all standing quantile
regularity and integrability hypotheses for constant quantile-mean characterizations. -/
theorem expMeasure_satisfies_thm42_hyps {c : ℝ} (hc : 0 < c) :
    let μ := expMeasure c
    let q : ℝ → ℝ := fun u ↦ c⁻¹ * (1 - u)⁻¹
    IsProbabilityMeasure μ ∧ ContinuousOn μ.quantile (Set.Ico 0 1) ∧ μ.quantile 0 = 0 ∧
      (∀ u ∈ Set.Ioo 0 1, HasDerivAt μ.quantile (q u) u) ∧
      (∀ u ∈ Set.Ioo 0 1, 0 < μ.quantile u) ∧ (∀ u ∈ Set.Ioo 0 1, 0 < q u) ∧
      DifferentiableOn ℝ q (Set.Ioo 0 1) ∧
      (∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ q p * Real.log ((1 - p) * q p)) volume 0 u) ∧
      (∀ u ∈ Set.Ioo 0 1, IntervalIntegrable (fun p ↦ (1 - p) * (q p) ^ 2) volume 0 u) := by
  intro μ q
  have hμw : μ = TauCeti.Probability.weibullMeasure 1 c⁻¹ := by
    rw [TauCeti.Probability.weibullMeasure_one_eq_expMeasure, inv_inv]
  have hyps := weibullMeasure_satisfies_prop41_hyps one_pos (inv_pos.mpr hc)
  rw [← hμw, show (fun u : ℝ ↦ (c⁻¹ / 1) * (1 - u)⁻¹ * (-Real.log (1 - u)) ^ ((1 : ℝ) / 1 - 1)) =
    q by ext u; simp [q]] at hyps
  exact ⟨isProbabilityMeasure_expMeasure hc, hyps.1, hyps.2.1, hyps.2.2.1, hyps.2.2.2.1,
    hyps.2.2.2.2.1, hyps.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.1, hyps.2.2.2.2.2.2.2.2 (by norm_num)⟩

private lemma expMeasure_quantileGFR_eq {c u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo 0 1) :
    quantileGFR (expMeasure c).quantile (fun p ↦ c⁻¹ * (1 - p)⁻¹) u = c := by
  have h := expMeasure_satisfies_thm42_hyps hc; let _ := h.1
  exact ((eq_expMeasure_iff_quantileGFR_eq_const hc h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2).mp rfl) u hu

private lemma expMeasure_quantileHFR_eq {c u : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo 0 1) :
    quantileHFR (expMeasure c).quantile (fun p ↦ c⁻¹ * (1 - p)⁻¹) u = c := by
  have h := expMeasure_satisfies_thm42_hyps hc; let _ := h.1
  exact ((eq_expMeasure_iff_quantileHFR_eq_const hc h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2).mp rfl) u hu

/-- Sharpness of `Q 0 = 0` at `c = 1`: the shifted exponential law `(expMeasure 1).map (1 + ·)`
has `quantileGFR = 1` everywhere on `(0, 1)`, yet does not equal `expMeasure 1`. -/
theorem shifted_expMeasure_quantileGFR_eq_one_ne :
    let μ := (expMeasure (1 : ℝ)).map (fun x ↦ 1 + x)
    let q : ℝ → ℝ := fun u ↦ (1 - u)⁻¹
    IsProbabilityMeasure μ ∧ (∀ u ∈ Set.Ioo 0 1, μ.quantile u = 1 - Real.log (1 - u)) ∧
      (∀ u ∈ Set.Ioo 0 1, quantileGFR μ.quantile q u = 1) ∧ μ ≠ expMeasure 1 := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  intro μ q
  have hQ : ∀ u ∈ Set.Ioo 0 1, μ.quantile u = 1 - Real.log (1 - u) := fun u hu ↦ by
    dsimp only [μ]
    rw [Measure.quantile_map_of_monotone (g := fun x : ℝ ↦ 1 + x) (fun _ _ h ↦ by linarith)
      (continuous_const.add continuous_id) hu.1 hu.2,
      TauCeti.Probability.quantile_expMeasure one_pos hu, div_one]; ring
  refine ⟨(Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance, hQ, fun u hu ↦ ?_,
    fun hμ ↦ ?_⟩
  · have hzero : ∫ p in (0 : ℝ)..u, q p * Real.log ((1 - p) * q p) = 0 := by
      rw [intervalIntegral.integral_of_le hu.1.le,
        setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by
          dsimp only [q]
          rw [mul_inv_cancel₀ (one_sub_pos (hp.2.trans_lt hu.2)).ne', Real.log_one, mul_zero]]
    rw [quantileGFR_def, hzero, neg_zero, zero_div, Real.exp_zero]
  · have h12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    have hq1 := hQ (1 / 2) h12
    rw [hμ, TauCeti.Probability.quantile_expMeasure one_pos h12, div_one] at hq1; linarith

end ExponentialQuantileCharacterization

/-! ### 4. Weibull characterization via quantile arithmetic failure rate -/

section WeibullQuantileCharacterization

/-- For `C > 0` and any probability law with strictly positive quantile function on `(0, 1)`,
`quantileAFR μ.quantile u = (μ.quantile u) ^ (C - 1)` on `(0, 1)` if and only if
`μ = TauCeti.Probability.weibullMeasure C 1`. -/
theorem eq_weibullMeasure_one_iff_quantileAFR {μ : Measure ℝ} [IsProbabilityMeasure μ] {C : ℝ}
    (hC : 0 < C) (hQ_pos : ∀ u ∈ Set.Ioo 0 1, 0 < μ.quantile u) :
    (∀ u ∈ Set.Ioo 0 1, quantileAFR μ.quantile u = (μ.quantile u) ^ (C - 1)) ↔
      μ = TauCeti.Probability.weibullMeasure C 1 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hC one_pos
  constructor
  · intro hA
    refine quantile_eq_of_Ioo fun u hu ↦ ?_
    have hAu := hA u hu; rw [quantileAFR_def] at hAu; have hQp := hQ_pos u hu
    have hpow : (μ.quantile u) ^ C = -Real.log (1 - u) := by
      calc (μ.quantile u) ^ C = (μ.quantile u) ^ (C - 1) * μ.quantile u := by
            conv_rhs => arg 2; rw [← Real.rpow_one (μ.quantile u)]
            rw [← Real.rpow_add hQp]; ring_nf
        _ = -Real.log (1 - u) := ((div_eq_iff hQp.ne').mp hAu).symm
    calc μ.quantile u = ((μ.quantile u) ^ C) ^ (1 / C) := by
          rw [← Real.rpow_mul hQp.le, mul_one_div_cancel hC.ne', Real.rpow_one]
      _ = (-Real.log (1 - u)) ^ (1 / C) := by rw [hpow]
      _ = (TauCeti.Probability.weibullMeasure C 1).quantile u := by
          rw [TauCeti.Probability.quantile_weibullMeasure hC one_pos hu, one_mul]
  · rintro rfl u hu
    rw [quantileAFR_def, TauCeti.Probability.quantile_weibullMeasure hC one_pos hu, one_mul]
    have hlog := neg_log_one_sub_pos hu
    have hpow : ((-Real.log (1 - u)) ^ (1 / C)) ^ (C - 1) * (-Real.log (1 - u)) ^ (1 / C) =
        -Real.log (1 - u) := by
      rw [← Real.rpow_mul hlog.le, ← Real.rpow_add hlog,
        show 1 / C * (C - 1) + 1 / C = 1 by field_simp [hC.ne']; ring, Real.rpow_one]
    exact (div_eq_iff (Real.rpow_pos_of_pos hlog _).ne').mpr hpow.symm

/-- `TauCeti.Probability.weibullMeasure C 1` (`0 < C`) has strictly positive quantiles on
`(0, 1)`. -/
theorem weibullMeasure_one_quantile_pos {C : ℝ} (hC : 0 < C) :
    ∀ u ∈ Set.Ioo 0 1, 0 < (TauCeti.Probability.weibullMeasure C 1).quantile u := fun u hu ↦ by
  rw [TauCeti.Probability.quantile_weibullMeasure hC one_pos hu, one_mul]
  exact Real.rpow_pos_of_pos (neg_log_one_sub_pos hu) _

end WeibullQuantileCharacterization

/-! ### 5. Proportional hazards models (PHM) and non-commutativity -/

section ProportionalHazardsModel

/-- Distribution-function hazard scaling under PHM: `HasProportionalHazards ν μ θ` gives
`hazardRate ν x = θ * hazardRate μ x` wherever `0 < survivalFun μ x` and `cdf μ` is
differentiable at `x`. -/
theorem hazardRate_of_hasProportionalHazards {ν μ : Measure ℝ} {θ x : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hS : 0 < survivalFun μ x)
    (hF : DifferentiableAt ℝ (cdf μ) x) : hazardRate ν x = θ * hazardRate μ x := by
  have hd : DifferentiableWithinAt ℝ (cumHazardFun μ) (Set.Ici x) x :=
    (hasDerivWithinAt_cumHazardFun_Ici hF.hasDerivAt.hasDerivWithinAt hS).differentiableWithinAt
  rw [hazardRate_def, hazardRate_def,
    derivWithin_congr (fun t _ ↦ hPH.cumHazardFun_eq t) (hPH.cumHazardFun_eq x)]
  exact derivWithin_const_mul θ hd

/-- Distribution-function `weightedAFR` scales by `θ` under `HasProportionalHazards ν μ θ`. -/
theorem weightedAFR_hazardRate_of_hasProportionalHazards {ν μ : Measure ℝ} {w : ℝ → ℝ} {θ x : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hx : 0 ≤ x)
    (hS : ∀ u ∈ Set.Ioc 0 x, 0 < survivalFun μ u)
    (hF : ∀ u ∈ Set.Ioc 0 x, DifferentiableAt ℝ (cdf μ) u) :
    weightedAFR w (hazardRate ν) x = θ * weightedAFR w (hazardRate μ) x := by
  rw [weightedAFR_def, weightedAFR_def, ← mul_div_assoc]; congr 1
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hx]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
    rw [hazardRate_of_hasProportionalHazards hPH (hS u hu) (hF u hu)]; ring

/-- Distribution-function `weightedGFR` scales by `θ` under `HasProportionalHazards ν μ θ`. -/
theorem weightedGFR_hazardRate_of_hasProportionalHazards {ν μ : Measure ℝ} {w : ℝ → ℝ} {θ x : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hx : 0 ≤ x)
    (hS : ∀ u ∈ Set.Ioc 0 x, 0 < survivalFun μ u)
    (hF : ∀ u ∈ Set.Ioc 0 x, DifferentiableAt ℝ (cdf μ) u)
    (hh_pos : ∀ u ∈ Set.Ioc 0 x, 0 < hazardRate μ u) (hw_int : IntervalIntegrable w volume 0 x)
    (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (hazardRate μ u)) volume 0 x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) :
    weightedGFR w (hazardRate ν) x = θ * weightedGFR w (hazardRate μ) x := by
  have hsplit : ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate ν u) =
      Real.log θ * (∫ u in (0 : ℝ)..x, w u) +
        ∫ u in (0 : ℝ)..x, w u * Real.log (hazardRate μ u) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hw_int.const_mul (Real.log θ)) hwlog_int,
      intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [hazardRate_of_hasProportionalHazards hPH (hS u hu) (hF u hu),
        Real.log_mul hPH.pos.ne' (hh_pos u hu).ne']; ring
  rw [weightedGFR_def, weightedGFR_def, hsplit, add_div,
    mul_div_cancel_right₀ _ hw_pos.ne', Real.exp_add, Real.exp_log hPH.pos]

/-- Distribution-function `weightedHFR` scales by `θ` under `HasProportionalHazards ν μ θ`. -/
theorem weightedHFR_hazardRate_of_hasProportionalHazards {ν μ : Measure ℝ} {w : ℝ → ℝ} {θ x : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hx : 0 ≤ x)
    (hS : ∀ u ∈ Set.Ioc 0 x, 0 < survivalFun μ u)
    (hF : ∀ u ∈ Set.Ioc 0 x, DifferentiableAt ℝ (cdf μ) u) :
    weightedHFR w (hazardRate ν) x = θ * weightedHFR w (hazardRate μ) x := by
  have hcongr : ∫ u in (0 : ℝ)..x, w u / hazardRate ν u =
      θ⁻¹ * ∫ u in (0 : ℝ)..x, w u / hazardRate μ u := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_of_le hx]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [hazardRate_of_hasProportionalHazards hPH (hS u hu) (hF u hu)]; field_simp [hPH.pos.ne']
  rw [weightedHFR_def, weightedHFR_def, hcongr, div_mul_eq_div_div, div_inv_eq_mul,
    mul_comm _ θ, mul_div_assoc]

/-- Quantile transformation under PHM: `HasProportionalHazards ν μ θ` gives
`ν.quantile u = μ.quantile (1 - (1 - u) ^ (1 / θ))` for all `u ∈ (0, 1)`. -/
theorem quantile_of_hasProportionalHazards {ν μ : Measure ℝ} {θ u : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hu : u ∈ Set.Ioo 0 1) :
    ν.quantile u = μ.quantile (1 - (1 - u) ^ (1 / θ)) := by
  refine Measure.quantile_eq_of_le_cdf_iff ν μ fun x ↦ ?_
  have hS_nn : 0 ≤ survivalFun μ x := survivalFun_nonneg μ x
  have hpow_iff : survivalFun μ x ^ θ ≤ 1 - u ↔ survivalFun μ x ≤ (1 - u) ^ (1 / θ) :=
    ⟨fun h ↦ by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn θ) h (one_div_pos.mpr hPH.pos).le
      rwa [← Real.rpow_mul hS_nn, mul_one_div_cancel hPH.pos.ne', Real.rpow_one] at h1,
     fun h ↦ by
      have h1 := Real.rpow_le_rpow hS_nn h hPH.pos.le
      rwa [← Real.rpow_mul (one_sub_pos hu.2).le, one_div_mul_cancel hPH.pos.ne',
        Real.rpow_one] at h1⟩
  calc u ≤ cdf ν x ↔ survivalFun ν x ≤ 1 - u := by
        rw [survivalFun_def]; constructor <;> intro h <;> linarith
    _ ↔ survivalFun μ x ^ θ ≤ 1 - u := by rw [hPH.survivalFun_eq x]
    _ ↔ survivalFun μ x ≤ (1 - u) ^ (1 / θ) := hpow_iff
    _ ↔ 1 - (1 - u) ^ (1 / θ) ≤ cdf μ x := by
        rw [survivalFun_def]; constructor <;> intro h <;> linarith

/-- Chain rule for the quantile density of `ν` under `HasProportionalHazards ν μ θ` at
`u ∈ (0, 1)`. -/
theorem hasDerivAt_quantile_of_hasProportionalHazards {ν μ : Measure ℝ} {q_X : ℝ → ℝ} {θ u : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hu : u ∈ Set.Ioo 0 1)
    (hq : HasDerivAt μ.quantile (q_X (1 - (1 - u) ^ (1 / θ))) (1 - (1 - u) ^ (1 / θ))) :
    HasDerivAt ν.quantile (θ⁻¹ * q_X (1 - (1 - u) ^ (1 / θ)) * (1 - u) ^ (1 / θ - 1)) u :=
  ((hq.comp u (hasDerivAt_phm_param hu.2)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.mono (Ioo_mem_nhds hu.1 hu.2) fun _ hp ↦ quantile_of_hasProportionalHazards hPH hp)

/-- Quantile arithmetic mean under PHM:
`quantileAFR ν.quantile u = θ * quantileAFR μ.quantile (1 - (1 - u) ^ (1 / θ))`. -/
theorem quantileAFR_of_hasProportionalHazards {ν μ : Measure ℝ} {θ u : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hu : u ∈ Set.Ioo 0 1) :
    quantileAFR ν.quantile u = θ * quantileAFR μ.quantile (1 - (1 - u) ^ (1 / θ)) := by
  rw [quantileAFR_def, quantileAFR_def, quantile_of_hasProportionalHazards hPH hu,
    sub_sub_cancel, Real.log_rpow (one_sub_pos hu.2)]
  field_simp [hPH.pos.ne']

/-- Integral representation of `quantileGFR ν.quantile q_Y u` under PHM. -/
theorem quantileGFR_of_hasProportionalHazards_line511 {ν μ : Measure ℝ} {q_X : ℝ → ℝ} {θ u : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hu : u ∈ Set.Ioo 0 1) :
    let q_Y : ℝ → ℝ := fun p ↦ θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1)
    quantileGFR ν.quantile q_Y u =
      Real.exp (-(∫ p in (0 : ℝ)..u,
        θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1) *
          Real.log (θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ))) /
        μ.quantile (1 - (1 - u) ^ (1 / θ))) := by
  intro q_Y; rw [quantileGFR_def, quantile_of_hasProportionalHazards hPH hu]; congr 3
  rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
    dsimp only [q_Y]
    rw [show (1 - p) * (θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1)) =
      θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * ((1 - p) * (1 - p) ^ (1 / θ - 1)) by ring,
      rpow_one_sub_mul_self (one_sub_pos (hp.2.trans_lt hu.2))]

/-- Change-of-variables integral representation of `quantileGFR` under PHM via
`s = 1 - (1 - p) ^ (1 / θ)` with denominator `μ.quantile (1 - (1 - u) ^ (1 / θ))`. -/
theorem quantileGFR_of_hasProportionalHazards_repaired {ν μ : Measure ℝ} {q_X : ℝ → ℝ}
    {θ u : ℝ} (hPH : HasProportionalHazards ν μ θ) (hu : u ∈ Set.Ioo 0 1) :
    let q_Y : ℝ → ℝ := fun p ↦ θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1)
    quantileGFR ν.quantile q_Y u =
      Real.exp (-(∫ s in (0 : ℝ)..(1 - (1 - u) ^ (1 / θ)),
        q_X s * Real.log ((1 - s) / θ * q_X s)) / μ.quantile (1 - (1 - u) ^ (1 / θ))) := by
  intro q_Y; rw [quantileGFR_of_hasProportionalHazards_line511 hPH hu]; congr 3
  set g : ℝ → ℝ := fun s ↦ q_X s * Real.log ((1 - s) / θ * q_X s)
  rw [show (∫ p in (0 : ℝ)..u, θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1) *
      Real.log (θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ))) =
    ∫ p in (0 : ℝ)..u, θ⁻¹ * (1 - p) ^ (1 / θ - 1) * g (1 - (1 - p) ^ (1 / θ)) from
      intervalIntegral.integral_congr fun p _ ↦ by dsimp [g]; rw [sub_sub_cancel]; ring_nf]
  exact phm_subst hPH.pos hu g

/-- Simplified PHM relation for `quantileGFR`:
`quantileGFR ν.quantile q_Y u = θ * quantileGFR μ.quantile q_X (1 - (1 - u) ^ (1 / θ))` under
regularity and integrability of `q_X` and `q_X * log ((1 - ·) * q_X)`. -/
theorem quantileGFR_of_hasProportionalHazards {ν μ : Measure ℝ} {q_X : ℝ → ℝ} {θ u : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hu : u ∈ Set.Ioo 0 1)
    (hQ_cont : ContinuousOn μ.quantile (Set.Ico 0 1)) (hQ0 : μ.quantile 0 = 0)
    (hQ_deriv : ∀ s ∈ Set.Ioo 0 1, HasDerivAt μ.quantile (q_X s) s)
    (hq_int : IntervalIntegrable q_X volume 0 (1 - (1 - u) ^ (1 / θ)))
    (hlog_int : IntervalIntegrable (fun s ↦ q_X s * Real.log ((1 - s) * q_X s)) volume 0
      (1 - (1 - u) ^ (1 / θ)))
    (hQ_ne : μ.quantile (1 - (1 - u) ^ (1 / θ)) ≠ 0) :
    let q_Y : ℝ → ℝ := fun p ↦ θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1)
    quantileGFR ν.quantile q_Y u = θ * quantileGFR μ.quantile q_X (1 - (1 - u) ^ (1 / θ)) := by
  intro q_Y; set s_u : ℝ := 1 - (1 - u) ^ (1 / θ)
  have hs_mem : s_u ∈ Set.Ioo 0 1 := phm_param_mem_Ioo hPH.pos hu
  have hQ_eq : μ.quantile s_u = ∫ s in (0 : ℝ)..s_u, q_X s :=
    Q_eq_integral_quantileDensity hs_mem.1.le (hQ_cont.mono (Set.Icc_subset_Ico_right hs_mem.2))
      hQ0 (fun s hs ↦ hQ_deriv s ⟨hs.1, hs.2.trans hs_mem.2⟩) hq_int
  have hsplit : ∫ s in (0 : ℝ)..s_u, q_X s * Real.log ((1 - s) / θ * q_X s) =
      (-Real.log θ) * μ.quantile s_u + ∫ s in (0 : ℝ)..s_u, q_X s * Real.log ((1 - s) * q_X s) := by
    rw [hQ_eq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hq_int.const_mul (-Real.log θ)) hlog_int,
      intervalIntegral.integral_of_le hs_mem.1.le, intervalIntegral.integral_of_le hs_mem.1.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      by_cases hq0 : q_X s = 0
      · simp [hq0]
      · rw [show (1 - s) / θ * q_X s = θ⁻¹ * ((1 - s) * q_X s) by ring, Real.log_mul
          (inv_ne_zero hPH.pos.ne') (mul_ne_zero (one_sub_pos (hs.2.trans_lt hs_mem.2)).ne' hq0),
          Real.log_inv]; ring
  rw [quantileGFR_of_hasProportionalHazards_repaired hPH hu, hsplit, neg_add, add_div,
    show -(-Real.log θ * μ.quantile s_u) / μ.quantile s_u = Real.log θ by field_simp [hQ_ne],
    Real.exp_add, Real.exp_log hPH.pos, quantileGFR_def]

/-- Integral representation of `quantileHFR ν.quantile q_Y u` under PHM with weight factor
`θ ^ (-2 : ℝ) * (1 - p) ^ (2 / θ - 1)` and integrand `(q_X (1 - (1 - p) ^ (1 / θ))) ^ 2`. -/
theorem quantileHFR_of_hasProportionalHazards_repaired {ν μ : Measure ℝ} {q_X : ℝ → ℝ}
    {θ u : ℝ} (hPH : HasProportionalHazards ν μ θ) (hu : u ∈ Set.Ioo 0 1) :
    let q_Y : ℝ → ℝ := fun p ↦ θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1)
    quantileHFR ν.quantile q_Y u = μ.quantile (1 - (1 - u) ^ (1 / θ)) /
      (∫ p in (0 : ℝ)..u,
        θ ^ (-2 : ℝ) * (1 - p) ^ (2 / θ - 1) * (q_X (1 - (1 - p) ^ (1 / θ))) ^ 2) := by
  intro q_Y; rw [quantileHFR_def, quantile_of_hasProportionalHazards hPH hu]; congr 1
  rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
    have h1p : 0 < 1 - p := one_sub_pos (hp.2.trans_lt hu.2); dsimp only [q_Y]
    have hpow : (1 - p) * ((1 - p) ^ (1 / θ - 1)) ^ 2 = (1 - p) ^ (2 / θ - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1p.le]
      conv_lhs => arg 1; rw [← Real.rpow_one (1 - p)]
      rw [← Real.rpow_add h1p]; ring_nf
    rw [show (1 - p) * (θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1)) ^ 2 =
      (θ⁻¹) ^ 2 * ((1 - p) * ((1 - p) ^ (1 / θ - 1)) ^ 2) * (q_X (1 - (1 - p) ^ (1 / θ))) ^ 2 by
      ring, hpow, show (θ⁻¹) ^ 2 = θ ^ (-2 : ℝ) by norm_num]

/-- Simplified PHM relation for `quantileHFR`:
`quantileHFR ν.quantile q_Y u = θ * quantileHFR μ.quantile q_X (1 - (1 - u) ^ (1 / θ))`. -/
theorem quantileHFR_of_hasProportionalHazards {ν μ : Measure ℝ} {q_X : ℝ → ℝ} {θ u : ℝ}
    (hPH : HasProportionalHazards ν μ θ) (hu : u ∈ Set.Ioo 0 1) :
    let q_Y : ℝ → ℝ := fun p ↦ θ⁻¹ * q_X (1 - (1 - p) ^ (1 / θ)) * (1 - p) ^ (1 / θ - 1)
    quantileHFR ν.quantile q_Y u = θ * quantileHFR μ.quantile q_X (1 - (1 - u) ^ (1 / θ)) := by
  intro q_Y; rw [quantileHFR_of_hasProportionalHazards_repaired hPH hu]
  set g : ℝ → ℝ := fun s ↦ (1 - s) * (q_X s) ^ 2
  have hden : ∫ p in (0 : ℝ)..u,
        θ ^ (-2 : ℝ) * (1 - p) ^ (2 / θ - 1) * (q_X (1 - (1 - p) ^ (1 / θ))) ^ 2 =
      θ⁻¹ * ∫ s in (0 : ℝ)..(1 - (1 - u) ^ (1 / θ)), g s := by
    rw [← phm_subst hPH.pos hu g, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
      have h1p : 0 < 1 - p := one_sub_pos (hp.2.trans_lt hu.2); dsimp only [g]
      rw [sub_sub_cancel, show θ ^ (-2 : ℝ) = θ⁻¹ * θ⁻¹ by norm_num; ring,
        show (1 - p) ^ (2 / θ - 1) = (1 - p) ^ (1 / θ) * (1 - p) ^ (1 / θ - 1) by
          rw [← Real.rpow_add h1p]; ring_nf]; ring
  rw [hden, quantileHFR_def, div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ θ, mul_div_assoc]

/-- Any two Weibull laws with equal shape `β > 0` satisfy `HasProportionalHazards` with
multiplier `(s₁ / s₂) ^ β`. -/
theorem hasProportionalHazards_weibullMeasure {β s₁ s₂ : ℝ} (hβ : 0 < β) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) :
    HasProportionalHazards (TauCeti.Probability.weibullMeasure β s₂)
      (TauCeti.Probability.weibullMeasure β s₁) ((s₁ / s₂) ^ β) := by
  rw [hasProportionalHazards_iff]
  refine ⟨Real.rpow_pos_of_pos (div_pos hs₁ hs₂) β, fun t ↦ ?_⟩
  rw [survivalFun_def, survivalFun_def, TauCeti.Probability.cdf_weibullMeasure_eq hβ hs₂,
    TauCeti.Probability.cdf_weibullMeasure_eq hβ hs₁]
  split_ifs with ht
  · simp
  · simp only [sub_sub_cancel]; rw [← Real.exp_mul]; congr 1
    rw [neg_mul, neg_inj, ← Real.mul_rpow (div_pos (lt_of_not_ge ht) hs₁).le
      (div_pos hs₁ hs₂).le, div_mul_div_cancel₀ hs₁.ne']

/-- Non-commutativity witness for PHM: for `μ = weibullMeasure (1 / 2) 1` and
`ν = weibullMeasure (1 / 2) (1 / 4)` (`θ = 2`, `β = 1 / 2 < 2`), `HasProportionalHazards ν μ 2`
holds, yet all three quantile means fail to commute with `2`-scaling at `u = 1 - Real.exp (-1)`. -/
theorem remark41_phm_noncommutativity :
    let β : ℝ := 1 / 2
    let μ := TauCeti.Probability.weibullMeasure β 1
    let ν := TauCeti.Probability.weibullMeasure β (1 / 4)
    let q_X : ℝ → ℝ := fun p ↦ (1 / β) * (1 - p)⁻¹ * (-Real.log (1 - p)) ^ (1 / β - 1)
    let q_Y : ℝ → ℝ := fun p ↦ ((1 / 4) / β) * (1 - p)⁻¹ * (-Real.log (1 - p)) ^ (1 / β - 1)
    let u : ℝ := 1 - Real.exp (-1)
    HasProportionalHazards ν μ 2 ∧
      quantileAFR ν.quantile u ≠ 2 * quantileAFR μ.quantile u ∧
      quantileGFR ν.quantile q_Y u ≠ 2 * quantileGFR μ.quantile q_X u ∧
      quantileHFR ν.quantile q_Y u ≠ 2 * quantileHFR μ.quantile q_X u := by
  intro β μ ν q_X q_Y u
  have hβ : 0 < β := by norm_num
  have hβ2 : β < 2 := by norm_num
  have hPH : HasProportionalHazards ν μ 2 := by
    rw [show (2 : ℝ) = ((1 : ℝ) / (1 / 4)) ^ β by
      dsimp only [β]
      rw [one_div_div, ← Real.sqrt_eq_rpow, div_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq zero_le_two]]
    exact hasProportionalHazards_weibullMeasure hβ one_pos (by norm_num)
  have hu : u ∈ Set.Ioo 0 1 :=
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)), sub_lt_self 1 (Real.exp_pos _)⟩
  have hlog : -Real.log (1 - u) = 1 := by
    rw [show 1 - u = Real.exp (-1) by dsimp [u]; ring, Real.log_exp]; norm_num
  have hhq_X : hazardQuantileFun q_X u = 1 / 2 := by
    rw [hazardQuantileFun_def]; dsimp only [q_X]
    rw [show (1 - u) * (1 / β * (1 - u)⁻¹ * (-Real.log (1 - u)) ^ (1 / β - 1)) =
      1 / β * (-Real.log (1 - u)) ^ (1 / β - 1) by field_simp [(one_sub_pos hu.2).ne'],
      hlog, Real.one_rpow]; norm_num [β]
  have hhq_Y : hazardQuantileFun q_Y u = 2 := by
    rw [hazardQuantileFun_def]; dsimp only [q_Y]
    rw [show (1 - u) * (1 / 4 / β * (1 - u)⁻¹ * (-Real.log (1 - u)) ^ (1 / β - 1)) =
      1 / 4 / β * (-Real.log (1 - u)) ^ (1 / β - 1) by field_simp [(one_sub_pos hu.2).ne'],
      hlog, Real.one_rpow]; norm_num [β]
  have hAFR_X : quantileAFR μ.quantile u = 1 := by
    rw [quantileAFR_def, TauCeti.Probability.quantile_weibullMeasure hβ one_pos hu, hlog,
      Real.one_rpow, mul_one, div_one]
  have hAFR_Y : quantileAFR ν.quantile u = 4 := by
    rw [quantileAFR_def, TauCeti.Probability.quantile_weibullMeasure hβ (by norm_num) hu, hlog,
      Real.one_rpow, mul_one]; norm_num
  have hGFR_X := by simpa only [q_X, div_one, hhq_X] using quantileGFR_weibullMeasure hβ one_pos hu
  have hGFR_Y := by
    simpa only [q_Y, hhq_Y] using quantileGFR_weibullMeasure hβ (by norm_num : (0 : ℝ) < 1 / 4) hu
  have hHFR_X := by
    simpa only [q_X, div_one, hhq_X] using quantileHFR_weibullMeasure hβ hβ2 one_pos hu
  have hHFR_Y := by
    simpa only [q_Y, hhq_Y] using
      quantileHFR_weibullMeasure hβ hβ2 (by norm_num : (0 : ℝ) < 1 / 4) hu
  refine ⟨hPH, by rw [hAFR_X, hAFR_Y]; norm_num, fun h ↦ ?_, by rw [hHFR_X, hHFR_Y]; norm_num [β]⟩
  rw [hGFR_X, hGFR_Y, show 2 * (Real.exp (1 - β) * (1 / 2)) = Real.exp (1 - β) by ring] at h
  linarith [Real.exp_pos (1 - β)]

/-- Counterexample on `μ = expMeasure 1`, `ν = expMeasure 2` (`θ = 2`), `u = 1 / 2`: evaluating
`quantileGFR` with denominator `μ.quantile u` and integrand factor `θ⁻¹ * (1 - p) ^ (1 - θ)`
gives `Real.exp ((Real.sqrt 2 - 1) / 2)`, strictly less than `quantileGFR ν.quantile q_Y u = 2`. -/
theorem phm_quantileGFR_line516_erratum :
    let μ := expMeasure (1 : ℝ)
    let ν := expMeasure (2 : ℝ)
    let q_X : ℝ → ℝ := fun p ↦ (1 - p)⁻¹
    let q_Y : ℝ → ℝ := fun p ↦ 2⁻¹ * (1 - p)⁻¹
    let u : ℝ := 1 / 2
    let θ : ℝ := 2
    let printed := Real.exp (-(1 / μ.quantile u) *
      ∫ p in (0 : ℝ)..(1 - (1 - u) ^ (1 / θ)),
        (1 / θ) * q_X p * (1 - p) ^ (1 - θ) * Real.log ((1 - p) * (1 / θ) * q_X p))
    HasProportionalHazards ν μ θ ∧ quantileGFR ν.quantile q_Y u = 2 ∧
      printed < quantileGFR ν.quantile q_Y u ∧ printed ≠ quantileGFR ν.quantile q_Y u := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  intro μ ν q_X q_Y u θ printed
  have hu : u ∈ Set.Ioo 0 1 := by norm_num [u]
  set s_u : ℝ := 1 - (1 - u) ^ (1 / θ)
  have hs_mem : s_u ∈ Set.Ioo 0 1 := phm_param_mem_Ioo two_pos hu
  have hPH : HasProportionalHazards ν μ θ := by
    simpa [ν, μ, θ] using hasProportionalHazards_expMeasure one_pos two_pos
  have hactual : quantileGFR ν.quantile q_Y u = 2 := expMeasure_quantileGFR_eq two_pos hu
  have hderiv : ∀ p ∈ Set.uIcc 0 s_u, HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 - p) ^ (-2 : ℝ)) p :=
    fun p hp ↦ by
      have hp1 : 0 < 1 - p := one_sub_pos ((Set.uIcc_of_le hs_mem.1.le ▸ hp).2.trans_lt hs_mem.2)
      refine (((hasDerivAt_id p).const_sub (1 : ℝ)).inv hp1.ne').congr_deriv ?_
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hp1.le, Real.rpow_natCast]
      simp only [id_eq]; ring
  have hcont : ContinuousOn (fun p : ℝ ↦ (1 - p) ^ (-2 : ℝ)) (Set.Icc 0 s_u) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun p hp ↦
      Or.inl (one_sub_pos (hp.2.trans_lt hs_mem.2)).ne'
  have hint_pow : ∫ p in (0 : ℝ)..s_u, (1 - p) ^ (-2 : ℝ) = Real.sqrt 2 - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc
        hs_mem.1.le), show s_u = 1 - (2 : ℝ)⁻¹ ^ (1 / 2 : ℝ) by norm_num [s_u, u, θ],
      sub_sub_cancel, sub_zero, inv_one, ← Real.sqrt_eq_rpow, Real.sqrt_inv, inv_inv]
  have hint : ∫ p in (0 : ℝ)..s_u, (1 / θ) * q_X p * (1 - p) ^ (1 - θ) *
      Real.log ((1 - p) * (1 / θ) * q_X p) = -(Real.log 2 / 2) * (Real.sqrt 2 - 1) := by
    rw [← hint_pow, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hs_mem.1.le, intervalIntegral.integral_of_le hs_mem.1.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ by
      have h1p : 0 < 1 - p := one_sub_pos (hp.2.trans_lt hs_mem.2)
      dsimp only [q_X, θ]
      rw [show (1 - p) * (1 / 2 : ℝ) * (1 - p)⁻¹ = (2 : ℝ)⁻¹ by field_simp [h1p.ne'],
        Real.log_inv, show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
        show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h1p.le, Real.rpow_natCast, ← inv_pow]
      ring
  have hprint_eq : printed = Real.exp ((Real.sqrt 2 - 1) / 2) := by
    have hQ : μ.quantile u = Real.log 2 := by
      dsimp only [μ, u]; rw [TauCeti.Probability.quantile_expMeasure one_pos hu, div_one,
        show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    dsimp only [printed]
    change Real.exp (-(1 / μ.quantile u) * ∫ p in (0 : ℝ)..s_u,
      (1 / θ) * q_X p * (1 - p) ^ (1 - θ) * Real.log ((1 - p) * (1 / θ) * q_X p)) = _
    rw [hQ, hint]; congr 1; field_simp [(Real.log_pos one_lt_two).ne']
  have hlt : printed < quantileGFR ν.quantile q_Y u := by
    rw [hactual, hprint_eq]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp : Real.exp ((Real.sqrt 2 - 1) / 2) < Real.exp (Real.log 2) :=
      Real.exp_lt_exp.mpr (by linarith [Real.log_two_gt_d9])
    rwa [Real.exp_log two_pos] at hexp
  exact ⟨hPH, hactual, hlt, hlt.ne⟩

/-- Counterexample on `μ = expMeasure 1`, `ν = expMeasure 2` (`θ = 2`), `u = 1 / 2`: replacing
`θ ^ (-2 : ℝ)` by `θ⁻¹` and `q_X (1 - (1 - p) ^ (1 / θ))` by `q_X s_u` evaluates to
`Real.log 2`, strictly less than `quantileHFR ν.quantile q_Y u = 2`. -/
theorem phm_quantileHFR_line520_erratum :
    let μ := expMeasure (1 : ℝ)
    let ν := expMeasure (2 : ℝ)
    let q_X : ℝ → ℝ := fun p ↦ (1 - p)⁻¹
    let q_Y : ℝ → ℝ := fun p ↦ 2⁻¹ * (1 - p)⁻¹
    let u : ℝ := 1 / 2
    let θ : ℝ := 2
    let s_u : ℝ := 1 - (1 - u) ^ (1 / θ)
    let printed := ((1 / μ.quantile s_u) *
      ∫ p in (0 : ℝ)..u, (1 / θ) * (1 - p) ^ (2 / θ - 1) * (q_X s_u) ^ 2)⁻¹
    HasProportionalHazards ν μ θ ∧ quantileHFR ν.quantile q_Y u = 2 ∧
      printed = Real.log 2 ∧ printed < quantileHFR ν.quantile q_Y u ∧
      printed ≠ quantileHFR ν.quantile q_Y u := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  intro μ ν q_X q_Y u θ s_u printed
  have hu : u ∈ Set.Ioo 0 1 := by norm_num [u]
  have hs_mem : s_u ∈ Set.Ioo 0 1 := phm_param_mem_Ioo two_pos hu
  have hPH : HasProportionalHazards ν μ θ := by
    simpa [ν, μ, θ] using hasProportionalHazards_expMeasure one_pos two_pos
  have hactual : quantileHFR ν.quantile q_Y u = 2 := expMeasure_quantileHFR_eq two_pos hu
  have hQ_su : μ.quantile s_u = Real.log 2 / 2 := by
    dsimp only [μ, s_u, u, θ]
    rw [TauCeti.Probability.quantile_expMeasure one_pos hs_mem, div_one, sub_sub_cancel,
      Real.log_rpow (by norm_num), show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hint : ∫ p in (0 : ℝ)..u, (1 / θ) * (1 - p) ^ (2 / θ - 1) * (q_X s_u) ^ 2 = 1 / 2 := by
    have hsq : (q_X s_u) ^ 2 = 2 := by
      dsimp only [q_X, s_u, u, θ]
      rw [sub_sub_cancel, inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [show (∫ p in (0 : ℝ)..u, (1 / θ) * (1 - p) ^ (2 / θ - 1) * (q_X s_u) ^ 2) =
      ∫ _ in (0 : ℝ)..u, (1 : ℝ) from intervalIntegral.integral_congr fun _ _ ↦ by
        rw [hsq]; norm_num [θ], intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hprint_eq : printed = Real.log 2 := by
    dsimp only [printed]; rw [hQ_su, hint]; field_simp [(Real.log_pos one_lt_two).ne']
  have hlt : printed < quantileHFR ν.quantile q_Y u := by
    rw [hprint_eq, hactual]; linarith [Real.log_two_lt_d9]
  exact ⟨hPH, hactual, hprint_eq, hlt, hlt.ne⟩

end ProportionalHazardsModel

end Papers.arxiv_2404_06909
