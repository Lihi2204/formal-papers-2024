module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2405_11084.DirichletCoeffs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2405_11084.ConditionalZetaBounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Contour-Shift Identity and Zero-Sum Bounds for Twisted von Mangoldt Sums

This module provides the rectangular contour-shift residue identity and conditional Riemann
Hypothesis bounds on `-(ζ'/ζ)(-i y)` and on the shifted zero sum
`∑_{|γ + y| < T'} x^{ρ + i y} / (ρ + i y)` used in the Perron-formula proof of the twisted
von Mangoldt asymptotic in W. D. Banks, *Shifting the ordinates of zeros of the Riemann zeta
function* (`arXiv:2405.11084v2`, Section 2).

## Main declarations

* `Papers.arxiv_2405_11084.exists_norm_logDeriv_neg_mul_I_le`
* `Papers.arxiv_2405_11084.exists_shifted_zero_sum_le`
* `Papers.arxiv_2405_11084.twisted_contour_shift_identity`
* `Papers.arxiv_2405_11084.half_lt_log_two`

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Section 2):
  contour-shift evaluation underlying the twisted von Mangoldt sum asymptotic.

## Formalization Notes

None.
-/


@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2405_11084

private lemma meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

private lemma meromorphicAt_logDeriv_riemannZeta_sub (y : ℝ) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ logDeriv riemannZeta (z - (y : ℂ) * I)) s := by
  have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - (y : ℂ) * I) s :=
    analyticAt_id.sub analyticAt_const
  by_cases h1 : s - (y : ℂ) * I = 1
  · have hgerm : (fun z : ℂ ↦ logDeriv riemannZeta (z - (y : ℂ) * I)) =ᶠ[𝓝[≠] s]
        fun z : ℂ ↦ -(z - ((1 : ℂ) + (y : ℂ) * I))⁻¹ +
          logDeriv riemannZeta₁ (z - (y : ℂ) * I) := by
      have hne0 : ∀ᶠ w in 𝓝[≠] (1 : ℂ), riemannZeta₁ w ≠ 0 :=
        riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds
      have ht : Tendsto (fun z : ℂ ↦ z - (y : ℂ) * I) (𝓝[≠] s) (𝓝[≠] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h : Tendsto (fun z : ℂ ↦ z - (y : ℂ) * I) (𝓝[≠] s) (𝓝 (s - (y : ℂ) * I)) :=
            hsub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rwa [h1] at h
        · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ s) hEq
          rw [Set.mem_singleton_iff] at hEq; exact hz (by linear_combination hEq - h1)
      filter_upwards [self_mem_nhdsWithin, ht.eventually hne0] with z (hz : z ≠ s) hζ₁
      have hne1 : z - (y : ℂ) * I ≠ 1 := fun h0 ↦ hz (by linear_combination h0 - h1)
      have hsub1 : (z - (y : ℂ) * I) - 1 ≠ 0 := sub_ne_zero.mpr hne1
      have hsub1' : z - ((1 : ℂ) + (y : ℂ) * I) = (z - (y : ℂ) * I) - 1 := by ring
      rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hne1,
        riemannZeta_eq_inv_sub_mul hne1, hsub1']
      field_simp [hsub1, hζ₁]
    have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) (s - (y : ℂ) * I) :=
      AnalyticAt.logDeriv
        (RiemannZeta.analyticAt_riemannZeta₁ _) (by rw [h1, riemannZeta₁_one]; exact one_ne_zero)
    exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).neg.add
      (AnalyticAt.comp (g := logDeriv riemannZeta₁) (f := fun z ↦ z - (y : ℂ) * I)
        hlog1 hsub).meromorphicAt).congr hgerm.symm
  · by_cases hζ : riemannZeta (s - (y : ℂ) * I) = 0
    · have hord : meromorphicOrderAt riemannZeta (s - (y : ℂ) * I) =
          ((RiemannZeta.zetaZeroOrder (s - (y : ℂ) * I) : ℤ) : WithTop ℤ) := by
        have hgerm : riemannZeta =ᶠ[𝓝[≠] (s - (y : ℂ) * I)]
            (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
          filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds h1)] with z hz
          exact riemannZeta_eq_inv_sub_mul hz
        have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) (s - (y : ℂ) * I) :=
          (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h1)
        rw [meromorphicOrderAt_congr hgerm,
          meromorphicOrderAt_mul hinv_an.meromorphicAt
            (RiemannZeta.analyticAt_riemannZeta₁ _).meromorphicAt,
          hinv_an.meromorphicOrderAt_eq,
          hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr h1)),
          RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
        simp
      obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
        TauCeti.Contour.logDeriv_eventuallyEq_principalPart
          (meromorphicAt_riemannZeta (s - (y : ℂ) * I)) hord
      have ht : Tendsto (fun z : ℂ ↦ z - (y : ℂ) * I) (𝓝[≠] s) (𝓝[≠] (s - (y : ℂ) * I)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hsub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ s) hEq
        rw [Set.mem_singleton_iff] at hEq; exact hz (by linear_combination hEq)
      have hgerm' : (fun z : ℂ ↦ logDeriv riemannZeta (z - (y : ℂ) * I)) =ᶠ[𝓝[≠] s]
          fun z : ℂ ↦ (RiemannZeta.zetaZeroOrder (s - (y : ℂ) * I) : ℂ) * (z - s)⁻¹ +
            logDeriv g (z - (y : ℂ) * I) := by
        filter_upwards [ht.eventually hgerm] with z hgz
        have hsub_eq : (z - (y : ℂ) * I) - (s - (y : ℂ) * I) = z - s := by ring
        simpa only [Int.cast_natCast, hsub_eq] using hgz
      have hlogg := AnalyticAt.logDeriv hg_an hg_ne
      exact ((analyticAt_const.meromorphicAt.mul
        (analyticAt_id.sub analyticAt_const).meromorphicAt.inv).add
        (AnalyticAt.comp (g := logDeriv g) (f := fun z ↦ z - (y : ℂ) * I)
          hlogg hsub).meromorphicAt).congr hgerm'.symm
    · have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) (s - (y : ℂ) * I) :=
        AnalyticAt.logDeriv (analyticOn_riemannZeta _ h1) hζ
      exact (AnalyticAt.comp (g := logDeriv riemannZeta) (f := fun z ↦ z - (y : ℂ) * I)
        hlog_an hsub).meromorphicAt

private lemma meromorphicAt_twistedIntegrand {x : ℝ} (hx : 0 < x) (y : ℝ) (s : ℂ) :
    MeromorphicAt
      (fun z : ℂ ↦ -logDeriv riemannZeta (z - (y : ℂ) * I) * (x : ℂ) ^ z / z) s := by
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s
  exact ((meromorphicAt_logDeriv_riemannZeta_sub y s).neg.mul hpow.meromorphicAt).div
    analyticAt_id.meromorphicAt

private lemma residue_twistedIntegrand_zero {x : ℝ} (hx : 0 < x) (y : ℝ) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ -logDeriv riemannZeta (z - (y : ℂ) * I) * (x : ℂ) ^ z / z) 0 =
      -logDeriv riemannZeta (-(y : ℂ) * I) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_twistedIntegrand hx y 0) ?_
  have hy1 : (0 : ℂ) - (y : ℂ) * I ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hζ0 : riemannZeta ((0 : ℂ) - (y : ℂ) * I) ≠ 0 :=
    RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by simp) (by simp)
  have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) ((0 : ℂ) - (y : ℂ) * I) :=
    AnalyticAt.logDeriv (analyticOn_riemannZeta _ hy1) hζ0
  have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - (y : ℂ) * I) 0 :=
    analyticAt_id.sub analyticAt_const
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) 0 :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 0
  have hcont : ContinuousAt
      (fun z : ℂ ↦ -logDeriv riemannZeta (z - (y : ℂ) * I) * (x : ℂ) ^ z) 0 :=
    ((AnalyticAt.comp (g := logDeriv riemannZeta) (f := fun z ↦ z - (y : ℂ) * I)
      hlog_an hsub_an).neg.mul hpow_an).continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta (z - (y : ℂ) * I) * (x : ℂ) ^ z)
      (𝓝[≠] 0) (𝓝 (-logDeriv riemannZeta (-(y : ℂ) * I))) := by
    have h : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta (z - (y : ℂ) * I) * (x : ℂ) ^ z)
        (𝓝[≠] 0) (𝓝 (-logDeriv riemannZeta ((0 : ℂ) - (y : ℂ) * I) * (x : ℂ) ^ (0 : ℂ))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_sub, neg_mul, Complex.cpow_zero, mul_one] using h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero]; field_simp [hz]

private lemma residue_twistedIntegrand_pole {x : ℝ} (hx : 0 < x) (y : ℝ) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ -logDeriv riemannZeta (z - (y : ℂ) * I) * (x : ℂ) ^ z / z)
        ((1 : ℂ) + (y : ℂ) * I) =
      (x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) := by
  set s₁ : ℂ := (1 : ℂ) + (y : ℂ) * I
  have hs₁0 : s₁ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s₁] at this
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_twistedIntegrand hx y s₁) ?_
  have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 :=
    AnalyticAt.logDeriv
      (RiemannZeta.analyticAt_riemannZeta₁ 1) (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - (y : ℂ) * I) s₁ :=
    analyticAt_id.sub analyticAt_const
  have hsub_eq1 : s₁ - (y : ℂ) * I = 1 := by simp [s₁]
  have hlog1_comp : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv riemannZeta₁ (z - (y : ℂ) * I)) s₁ := by
    rw [← hsub_eq1] at hlog1
    exact AnalyticAt.comp (g := logDeriv riemannZeta₁) (f := fun z ↦ z - (y : ℂ) * I)
      hlog1 hsub_an
  have hg_cont : ContinuousAt
      (fun z : ℂ ↦ (1 - (z - s₁) * logDeriv riemannZeta₁ (z - (y : ℂ) * I)) *
        ((x : ℂ) ^ z / z)) s₁ := by
    have h1 : ContinuousAt
        (fun z : ℂ ↦ 1 - (z - s₁) * logDeriv riemannZeta₁ (z - (y : ℂ) * I)) s₁ :=
      continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hlog1_comp.continuousAt)
    have h2 : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ z / z) s₁ :=
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div
        continuousAt_id hs₁0
    exact h1.mul h2
  have hlim : Tendsto
      (fun z : ℂ ↦ (1 - (z - s₁) * logDeriv riemannZeta₁ (z - (y : ℂ) * I)) *
        ((x : ℂ) ^ z / z))
      (𝓝[≠] s₁) (𝓝 ((x : ℂ) ^ s₁ / s₁)) := by
    have h : Tendsto
        (fun z : ℂ ↦ (1 - (z - s₁) * logDeriv riemannZeta₁ (z - (y : ℂ) * I)) *
          ((x : ℂ) ^ z / z))
        (𝓝[≠] s₁)
        (𝓝 ((1 - (s₁ - s₁) * logDeriv riemannZeta₁ (s₁ - (y : ℂ) * I)) *
          ((x : ℂ) ^ s₁ / s₁))) :=
      hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, zero_mul, sub_zero, one_mul] using h
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ w in 𝓝[≠] (1 : ℂ), riemannZeta₁ w ≠ 0 :=
    riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds
  have ht : Tendsto (fun z : ℂ ↦ z - (y : ℂ) * I) (𝓝[≠] s₁) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun z : ℂ ↦ z - (y : ℂ) * I) (𝓝[≠] s₁) (𝓝 (s₁ - (y : ℂ) * I)) :=
        hsub_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hsub_eq1] at h
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ s₁) hEq
      rw [Set.mem_singleton_iff] at hEq; exact hz (by linear_combination hEq - hsub_eq1)
  filter_upwards [self_mem_nhdsWithin, ht.eventually hne0] with z (hz : z ≠ s₁) hζ₁
  have hsub_s₁ : z - s₁ ≠ 0 := sub_ne_zero.mpr hz
  have hsub1 : (z - (y : ℂ) * I) ≠ 1 := fun hEq ↦
    hz (by linear_combination hEq - hsub_eq1)
  have hlog_eq : logDeriv riemannZeta (z - (y : ℂ) * I) =
      -(z - s₁)⁻¹ + logDeriv riemannZeta₁ (z - (y : ℂ) * I) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hsub1,
      riemannZeta_eq_inv_sub_mul hsub1,
      show (z - (y : ℂ) * I) - 1 = z - s₁ by simp [s₁]; ring]
    field_simp [hsub_s₁, hζ₁]
  rw [hlog_eq]; field_simp [hsub_s₁]; ring

private lemma residue_twistedIntegrand_zero_point {x : ℝ} (hx : 0 < x) {y : ℝ} {ρ : ℂ}
    (hρ1 : ρ ≠ 1) (hs0 : ρ + (y : ℂ) * I ≠ 0) :
    TauCeti.Contour.residue
        (fun z : ℂ ↦ -logDeriv riemannZeta (z - (y : ℂ) * I) * (x : ℂ) ^ z / z)
        (ρ + (y : ℂ) * I) =
      -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (y : ℂ) * I) / (ρ + (y : ℂ) * I) := by
  set sρ : ℂ := ρ + (y : ℂ) * I
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_twistedIntegrand hx y sρ) ?_
  have hord : meromorphicOrderAt riemannZeta ρ =
      ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hinv_an.meromorphicAt
        (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt,
      hinv_an.meromorphicOrderAt_eq,
      hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1)),
      RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]
    simp
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta ρ) hord
  have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - (y : ℂ) * I) sρ :=
    analyticAt_id.sub analyticAt_const
  have hsub_eqρ : sρ - (y : ℂ) * I = ρ := by simp [sρ]
  have hlogg_an : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv g (z - (y : ℂ) * I)) sρ := by
    have h := AnalyticAt.logDeriv hg_an hg_ne
    rw [← hsub_eqρ] at h
    exact AnalyticAt.comp (g := logDeriv g) (f := fun z ↦ z - (y : ℂ) * I) h hsub_an
  have hf_cont : ContinuousAt
      (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) +
        (z - sρ) * logDeriv g (z - (y : ℂ) * I))) * ((x : ℂ) ^ z / z)) sρ := by
    have h1 : ContinuousAt (fun z : ℂ ↦ -((RiemannZeta.zetaZeroOrder ρ : ℂ) +
        (z - sρ) * logDeriv g (z - (y : ℂ) * I))) sρ :=
      (continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).mul hlogg_an.continuousAt)).neg
    have h2 : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ z / z) sρ :=
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div continuousAt_id hs0
    exact h1.mul h2
  have hlim : Tendsto
      (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) +
        (z - sρ) * logDeriv g (z - (y : ℂ) * I))) * ((x : ℂ) ^ z / z))
      (𝓝[≠] sρ) (𝓝 (-(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ sρ / sρ)) := by
    have h : Tendsto
        (fun z : ℂ ↦ (-((RiemannZeta.zetaZeroOrder ρ : ℂ) +
          (z - sρ) * logDeriv g (z - (y : ℂ) * I))) * ((x : ℂ) ^ z / z))
        (𝓝[≠] sρ)
        (𝓝 ((-((RiemannZeta.zetaZeroOrder ρ : ℂ) +
          (sρ - sρ) * logDeriv g (sρ - (y : ℂ) * I))) * ((x : ℂ) ^ sρ / sρ))) :=
      hf_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : (-((RiemannZeta.zetaZeroOrder ρ : ℂ) +
        (sρ - sρ) * logDeriv g (sρ - (y : ℂ) * I))) * ((x : ℂ) ^ sρ / sρ) =
        -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ sρ / sρ := by ring
    rwa [hval] at h
  refine hlim.congr' ?_
  have ht : Tendsto (fun z : ℂ ↦ z - (y : ℂ) * I) (𝓝[≠] sρ) (𝓝[≠] ρ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun z : ℂ ↦ z - (y : ℂ) * I) (𝓝[≠] sρ) (𝓝 (sρ - (y : ℂ) * I)) :=
        hsub_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hsub_eqρ] at h
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ sρ) hEq
      rw [Set.mem_singleton_iff] at hEq; exact hz (by linear_combination hEq - hsub_eqρ)
  filter_upwards [self_mem_nhdsWithin, ht.eventually hgerm] with z (hz : z ≠ sρ) hgz
  have hsub_sρ : z - sρ ≠ 0 := sub_ne_zero.mpr hz
  have hgz' : logDeriv riemannZeta (z - (y : ℂ) * I) =
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (z - sρ)⁻¹ + logDeriv g (z - (y : ℂ) * I) := by
    have hsub_eq : (z - (y : ℂ) * I) - ρ = z - sρ := by simp [sρ]; ring
    simpa only [Int.cast_natCast, hsub_eq] using hgz
  rw [hgz']; field_simp [hsub_sρ]

lemma exists_norm_logDeriv_neg_mul_I_le (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ y : ℝ, ‖logDeriv riemannZeta (-(y : ℂ) * I)‖ ≤ C * Real.log (|y| + 2) := by
  obtain ⟨C₁, hC₁, hpf⟩ := logDeriv_riemannZeta_local_partial_fraction
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hcont : ContinuousOn (fun y : ℝ ↦ logDeriv riemannZeta (-(y : ℂ) * I))
      (Set.Icc (-10) 10) := by
    intro y _
    have hy1 : -(y : ℂ) * I ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this
    have hζ0 : riemannZeta (-(y : ℂ) * I) ≠ 0 :=
      RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by simp) (by simp)
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) (-(y : ℂ) * I) :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta _ hy1) hζ0
    have harg : ContinuousAt (fun t : ℝ ↦ -(t : ℂ) * I) y :=
      (Complex.continuous_ofReal.neg.mul continuous_const).continuousAt
    exact (ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun t : ℝ ↦ -(t : ℂ) * I)
      hlog_an.continuousAt harg).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-10 : ℝ)) (b := 10)).exists_bound_of_continuousOn hcont
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max 1 M₀ / Real.log 2 + C₁ + 2 * C₂ + 1, by positivity, fun y ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (|y| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])
  by_cases hy10 : |y| ≤ 10
  · have h1 : (1 : ℝ) ≤ Real.log (|y| + 2) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    have hpos_log : 0 ≤ Real.log (|y| + 2) := by linarith
    calc ‖logDeriv riemannZeta (-(y : ℂ) * I)‖ ≤ M₀ := hM₀ y (abs_le.mp hy10)
      _ ≤ max 1 M₀ := le_max_right _ _
      _ = max 1 M₀ * 1 := (mul_one _).symm
      _ ≤ max 1 M₀ * (Real.log (|y| + 2) / Real.log 2) := by gcongr
      _ = (max 1 M₀ / Real.log 2) * Real.log (|y| + 2) := by ring
      _ ≤ (max 1 M₀ / Real.log 2 + C₁ + 2 * C₂ + 1) * Real.log (|y| + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos_log
  · push Not at hy10
    have hζ0 : riemannZeta ((0 : ℂ) + ((-y : ℝ) : ℂ) * I) ≠ 0 :=
      RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by simp) (by simp)
    have h1 := hpf 0 (-y) (by norm_num) (by norm_num) (by rw [abs_neg]; exact hy10.le) hζ0
    set S_box := (RiemannZeta.zetaZerosInBox 0 (|-y| + 1)).filter (fun ρ ↦ |ρ.im - (-y)| < 1)
    set S_ball := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + ((-y : ℝ) : ℂ) * I) 4
    have hsub : S_box ⊆ S_ball := by
      intro ρ hρ
      obtain ⟨hbox, hlt⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hζρ, h0, h1', _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hbox
      have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
      refine RiemannZeta.mem_zetaZerosInClosedBall.mpr
        ⟨?_, (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζρ⟩
      rw [mem_closedBall, dist_eq_norm]
      have hre : |(ρ - ((2 : ℂ) + ((-y : ℝ) : ℂ) * I)).re| ≤ 2 := by
        simp only [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        rw [abs_le]; constructor <;> linarith
      have him : |(ρ - ((2 : ℂ) + ((-y : ℝ) : ℂ) * I)).im| ≤ 1 := by simpa using hlt.le
      linarith [Complex.norm_le_abs_re_add_abs_im (ρ - ((2 : ℂ) + ((-y : ℝ) : ℂ) * I))]
    have hsum_bd :
        ‖∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) /
          (((0 : ℂ) + ((-y : ℝ) : ℂ) * I) - ρ)‖ ≤ 2 * C₂ * Real.log (|y| + 2) := by
      calc _ ≤ ∑ ρ ∈ S_box, ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) /
              (((0 : ℂ) + ((-y : ℝ) : ℂ) * I) - ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_box, 2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            obtain ⟨hbox, _⟩ := Finset.mem_filter.mp hρ
            obtain ⟨hζρ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hbox
            have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
            have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
              rintro ⟨n, rfl⟩
              have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
              have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              have := (RiemannZeta.mem_zetaZerosInBox.mp hbox).2.1
              linarith
            have hre_half : ρ.re = 1 / 2 := hRH ρ hζρ htriv hρ1
            have hdist : (1 / 2 : ℝ) ≤ ‖((0 : ℂ) + ((-y : ℝ) : ℂ) * I) - ρ‖ := by
              have h := Complex.abs_re_le_norm (((0 : ℂ) + ((-y : ℝ) : ℂ) * I) - ρ)
              simpa [hre_half] using h
            rw [norm_div, Complex.norm_natCast]
            calc (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖((0 : ℂ) + ((-y : ℝ) : ℂ) * I) - ρ‖
                ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 / 2) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
              _ = 2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by ring
        _ = 2 * ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = 2 * ((∑ ρ ∈ S_box, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ 2 * ((∑ ρ ∈ S_ball, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by gcongr
        _ ≤ 2 * (C₂ * Real.log (|-y| + 2)) := by gcongr; exact hcnt (-y)
        _ = 2 * C₂ * Real.log (|y| + 2) := by rw [abs_neg]; ring
    have heq_arg : ((0 : ℂ) + ((-y : ℝ) : ℂ) * I) = -(y : ℂ) * I := by push_cast; ring
    have htri := norm_add_le
      (logDeriv riemannZeta (-(y : ℂ) * I) -
        ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) /
          (((0 : ℂ) + ((-y : ℝ) : ℂ) * I) - ρ))
      (∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) /
        (((0 : ℂ) + ((-y : ℝ) : ℂ) * I) - ρ))
    rw [sub_add_cancel] at htri
    have h1' : ‖logDeriv riemannZeta (-(y : ℂ) * I) -
        ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) /
          (((0 : ℂ) + ((-y : ℝ) : ℂ) * I) - ρ)‖ ≤ C₁ * Real.log |y| := by
      simp only [ofReal_zero] at h1; rw [heq_arg, abs_neg] at h1; rw [heq_arg]; exact h1
    have hlog_le : Real.log |y| ≤ Real.log (|y| + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hpos_log : 0 ≤ Real.log (|y| + 2) := by linarith
    have hmax_nn : 0 ≤ max 1 M₀ / Real.log 2 := by positivity
    calc ‖logDeriv riemannZeta (-(y : ℂ) * I)‖
        ≤ C₁ * Real.log |y| + 2 * C₂ * Real.log (|y| + 2) := by linarith
      _ ≤ C₁ * Real.log (|y| + 2) + 2 * C₂ * Real.log (|y| + 2) := by gcongr
      _ = (C₁ + 2 * C₂) * Real.log (|y| + 2) := by ring
      _ ≤ (max 1 M₀ / Real.log 2 + C₁ + 2 * C₂ + 1) * Real.log (|y| + 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos_log

lemma exists_shifted_zero_sum_le (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ (x T' y : ℝ), 2 ≤ x → y ≠ 0 → |y| ≤ T' →
      ‖∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (T' + |y| + 1)).filter (fun ρ ↦ |ρ.im + y| < T'),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (y : ℂ) * I) /
            (ρ + (y : ℂ) * I)‖ ≤
        C * (x ^ (1 / 2 : ℝ) * (Real.log (T' + |y| + 3)) ^ 2) := by
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 * C₂ + 6 * C₂ / Real.log 2 + 1, by positivity, fun x T' y hx2 hy hyT' ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hT'_pos : 0 < T' := by linarith
  set Z_box := (RiemannZeta.zetaZerosInBox 0 (T' + |y| + 1)).filter (fun ρ ↦ |ρ.im + y| < T')
  have hre_half : ∀ ρ ∈ Z_box, ρ.re = 1 / 2 := by
    intro ρ hρ
    obtain ⟨hζρ, h0, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1
    have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
    have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact hRH ρ hζρ htriv hρ1
  have hstep1 :
      ‖∑ ρ ∈ Z_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (y : ℂ) * I) /
        (ρ + (y : ℂ) * I)‖ ≤
      x ^ (1 / 2 : ℝ) * ∑ ρ ∈ Z_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_div, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (ρ + (y : ℂ) * I).re = 1 / 2 := by simp [hre_half ρ hρ]
    rw [hre]; exact (by ring : (RiemannZeta.zetaZeroOrder ρ : ℝ) * x ^ (1 / 2 : ℝ) *
      ‖ρ + (y : ℂ) * I‖⁻¹ = x ^ (1 / 2 : ℝ) * ((RiemannZeta.zetaZeroOrder ρ : ℝ) /
      ‖ρ + (y : ℂ) * I‖)).le
  set K : ℕ := ⌊T'⌋₊
  let shell : ℕ → Finset ℂ := fun k ↦
    Z_box.filter (fun ρ ↦ (k : ℝ) ≤ |ρ.im + y| ∧ |ρ.im + y| < (k : ℝ) + 1)
  have hcov : Z_box ⊆ (Finset.Icc 0 K).biUnion shell := by
    intro ρ hρ
    have hlt := (Finset.mem_filter.mp hρ).2
    set k : ℕ := ⌊|ρ.im + y|⌋₊
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono hlt.le⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hρ, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hdisj : (Finset.Icc 0 K : Set ℕ).PairwiseDisjoint shell := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ hρi hρj
    have hi := (Finset.mem_filter.mp hρi).2
    have hj := (Finset.mem_filter.mp hρj).2
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      linarith
  have hshell_cnt : ∀ k ∈ Finset.Icc 0 K,
      ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        2 * C₂ * Real.log (T' + |y| + 3) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ T' :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le hT'_pos.le)
    set B₁ := RiemannZeta.zetaZerosInClosedBall
      ((2 : ℂ) + ((-y + (k : ℝ) + 1 / 2 : ℝ) : ℂ) * I) 4
    set B₂ := RiemannZeta.zetaZerosInClosedBall
      ((2 : ℂ) + ((-y - (k : ℝ) - 1 / 2 : ℝ) : ℂ) * I) 4
    have hsub : shell k ⊆ B₁ ∪ B₂ := by
      intro ρ hρ
      obtain ⟨hZ, hk_ge, hlt⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hζρ, h0, h1, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hZ).1
      have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζρ
      have hζ₁ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζρ
      have hre_abs : |ρ.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      rw [Finset.mem_union]
      rcases le_or_gt 0 (ρ.im + y) with hnn | hneg
      · left
        refine RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, hζ₁⟩
        rw [mem_closedBall, dist_eq_norm]
        rw [abs_of_nonneg hnn] at hk_ge hlt
        have him : |(ρ - ((2 : ℂ) + ((-y + (k : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero]
          rw [abs_le]; constructor <;> linarith
        have hre' : |(ρ - ((2 : ℂ) + ((-y + (k : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re| ≤ 2 := by
          simpa [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero] using hre_abs
        linarith [Complex.norm_le_abs_re_add_abs_im
          (ρ - ((2 : ℂ) + ((-y + (k : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]
      · right
        refine RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨?_, hζ₁⟩
        rw [mem_closedBall, dist_eq_norm]
        rw [abs_of_neg hneg] at hk_ge hlt
        have him : |(ρ - ((2 : ℂ) + ((-y - (k : ℝ) - 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 := by
          simp only [sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero]
          rw [abs_le]; constructor <;> linarith
        have hre' : |(ρ - ((2 : ℂ) + ((-y - (k : ℝ) - 1 / 2 : ℝ) : ℂ) * I)).re| ≤ 2 := by
          simpa [sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero] using hre_abs
        linarith [Complex.norm_le_abs_re_add_abs_im
          (ρ - ((2 : ℂ) + ((-y - (k : ℝ) - 1 / 2 : ℝ) : ℂ) * I))]
    have hlog_b1 : Real.log (|-y + (k : ℝ) + 1 / 2| + 2) ≤ Real.log (T' + |y| + 3) := by
      refine Real.log_le_log (by positivity) ?_
      have : |-y + (k : ℝ) + 1 / 2| ≤ |y| + (k : ℝ) + 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y, Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hlog_b2 : Real.log (|-y - (k : ℝ) - 1 / 2| + 2) ≤ Real.log (T' + |y| + 3) := by
      refine Real.log_le_log (by positivity) ?_
      have : |-y - (k : ℝ) - 1 / 2| ≤ |y| + (k : ℝ) + 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y, Nat.cast_nonneg (α := ℝ) k]
      linarith
    calc ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ)
        ≤ ∑ ρ ∈ B₁ ∪ B₂, (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (∑ ρ ∈ B₁, (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
            (∑ ρ ∈ B₂, (RiemannZeta.zetaZeroOrder ρ : ℝ)) := by
          have h := Finset.sum_union_inter (s₁ := B₁) (s₂ := B₂)
            (f := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ))
          have hnn : 0 ≤ ∑ ρ ∈ B₁ ∩ B₂, (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          linarith
      _ = ((∑ ρ ∈ B₁, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) +
            ((∑ ρ ∈ B₂, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ C₂ * Real.log (|-y + (k : ℝ) + 1 / 2| + 2) +
            C₂ * Real.log (|-y - (k : ℝ) - 1 / 2| + 2) := add_le_add (hcnt _) (hcnt _)
      _ ≤ C₂ * Real.log (T' + |y| + 3) + C₂ * Real.log (T' + |y| + 3) := by gcongr
      _ = 2 * C₂ * Real.log (T' + |y| + 3) := by ring
  have hlogT'_ge : Real.log 2 ≤ Real.log (T' + |y| + 3) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (T' + |y| + 3) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogT'_ge
  have hpos_log : 0 ≤ Real.log (T' + |y| + 3) := by linarith
  have h0_bd : ∑ ρ ∈ shell 0, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ ≤
      (4 * C₂ / Real.log 2) * (Real.log (T' + |y| + 3)) ^ 2 := by
    have h1 : ∑ ρ ∈ shell 0, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ ≤
        2 * ∑ ρ ∈ shell 0, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      have hZ := (Finset.mem_filter.mp hρ).1
      have hdist : (1 / 2 : ℝ) ≤ ‖ρ + (y : ℂ) * I‖ := by
        have h := Complex.abs_re_le_norm (ρ + (y : ℂ) * I)
        simpa [hre_half ρ hZ] using h
      calc (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖
          ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) / (1 / 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
        _ = 2 * (RiemannZeta.zetaZeroOrder ρ : ℝ) := by ring
    have hcnt0 := hshell_cnt 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
    calc ∑ ρ ∈ shell 0, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖
        ≤ 2 * (2 * C₂ * Real.log (T' + |y| + 3)) := by linarith
      _ = 4 * C₂ * Real.log (T' + |y| + 3) * 1 := by ring
      _ ≤ 4 * C₂ * Real.log (T' + |y| + 3) * ((1 / Real.log 2) * Real.log (T' + |y| + 3)) := by
          gcongr
      _ = (4 * C₂ / Real.log 2) * (Real.log (T' + |y| + 3)) ^ 2 := by ring
  have hharm : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        have hih := ih hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by
          rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
          have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
          rw [inv_div] at h1
          have heq : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          linarith
        linarith
  have hhi_bd : ∑ k ∈ Finset.Icc 1 K,
      ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ ≤
      (4 * C₂ + 2 * C₂ / Real.log 2) * (Real.log (T' + |y| + 3)) ^ 2 := by
    rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
    · rw [hK0]; simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]; positivity
    have hk_bd : ∀ k ∈ Finset.Icc 1 K,
        ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ ≤
          (2 * C₂ * Real.log (T' + |y| + 3)) * ((1 : ℝ) / (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      calc ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖
          ≤ ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / (k : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have hk_ge := (Finset.mem_filter.mp hρ).2.1
            have hnorm_ge : (k : ℝ) ≤ ‖ρ + (y : ℂ) * I‖ := by
              have h := Complex.abs_im_le_norm (ρ + (y : ℂ) * I)
              have him : (ρ + (y : ℂ) * I).im = ρ.im + y := by simp
              rw [him] at h
              exact hk_ge.trans h
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos hnorm_ge
        _ = (1 / (k : ℝ)) * ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (1 / (k : ℝ)) * (2 * C₂ * Real.log (T' + |y| + 3)) := by
            gcongr
            exact hshell_cnt k (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hk).2⟩)
        _ = (2 * C₂ * Real.log (T' + |y| + 3)) * ((1 : ℝ) / (k : ℝ)) := by ring
    have hlogK : 1 + Real.log (K : ℝ) ≤ (2 + 1 / Real.log 2) * Real.log (T' + |y| + 3) := by
      have hK_le : (K : ℝ) ≤ T' + |y| + 3 :=
        (Nat.floor_le hT'_pos.le).trans (by linarith [abs_nonneg y])
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hK_pos) hK_le
      linarith
    calc ∑ k ∈ Finset.Icc 1 K,
            ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖
        ≤ ∑ k ∈ Finset.Icc 1 K,
            (2 * C₂ * Real.log (T' + |y| + 3)) * ((1 : ℝ) / (k : ℝ)) := Finset.sum_le_sum hk_bd
      _ = (2 * C₂ * Real.log (T' + |y| + 3)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C₂ * Real.log (T' + |y| + 3)) * (1 + Real.log (K : ℝ)) := by
            gcongr; exact hharm K hK_pos
      _ ≤ (2 * C₂ * Real.log (T' + |y| + 3)) *
            ((2 + 1 / Real.log 2) * Real.log (T' + |y| + 3)) := by gcongr
      _ = (4 * C₂ + 2 * C₂ / Real.log 2) * (Real.log (T' + |y| + 3)) ^ 2 := by ring
  have htot_sum : ∑ ρ ∈ Z_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ ≤
      (4 * C₂ + 6 * C₂ / Real.log 2 + 1) * (Real.log (T' + |y| + 3)) ^ 2 := by
    have hsplit : Finset.Icc 0 K = insert 0 (Finset.Icc 1 K) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hpart : ∑ ρ ∈ Z_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ ≤
        ∑ k ∈ Finset.Icc 0 K,
          ∑ ρ ∈ shell k, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans_eq
        (Finset.sum_biUnion hdisj)
    rw [hsplit, Finset.sum_insert (by simp)] at hpart
    have hsq_nn : 0 ≤ (Real.log (T' + |y| + 3)) ^ 2 := sq_nonneg _
    calc ∑ ρ ∈ Z_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖
        ≤ (4 * C₂ / Real.log 2 + (4 * C₂ + 2 * C₂ / Real.log 2)) *
            (Real.log (T' + |y| + 3)) ^ 2 := by
          have hsum_le := hpart.trans (add_le_add h0_bd hhi_bd)
          linarith
      _ ≤ (4 * C₂ + 6 * C₂ / Real.log 2 + 1) * (Real.log (T' + |y| + 3)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by ring_nf; linarith) hsq_nn
  calc ‖∑ ρ ∈ Z_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (y : ℂ) * I) /
          (ρ + (y : ℂ) * I)‖
      ≤ x ^ (1 / 2 : ℝ) * ∑ ρ ∈ Z_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ + (y : ℂ) * I‖ :=
        hstep1
    _ ≤ x ^ (1 / 2 : ℝ) *
          ((4 * C₂ + 6 * C₂ / Real.log 2 + 1) * (Real.log (T' + |y| + 3)) ^ 2) := by
        gcongr
    _ = (4 * C₂ + 6 * C₂ / Real.log 2 + 1) *
          (x ^ (1 / 2 : ℝ) * (Real.log (T' + |y| + 3)) ^ 2) := by ring

/-- Rectangular contour-shift identity on `[-1 / 2, c] × [-T', T']` for
`-logDeriv riemannZeta (s - y * I) * x ^ s / s`. -/
lemma twisted_contour_shift_identity {x T' y : ℝ} (hx2 : 2 ≤ x) (hyT' : |y| + 12 ≤ T')
    (hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T' - y ∧ ρ.im ≠ -T' - y) :
    let c : ℝ := 1 + 1 / Real.log x
    let F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta (s - (y : ℂ) * I) * (x : ℂ) ^ s / s
    let Z_box := (RiemannZeta.zetaZerosInBox 0 (T' + |y| + 1)).filter (fun ρ ↦ |ρ.im + y| < T')
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v in (-T')..T', F ((c : ℂ) + (v : ℂ) * I) =
      (-logDeriv riemannZeta (-(y : ℂ) * I) +
        (x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) -
        ∑ ρ ∈ Z_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
          (x : ℂ) ^ (ρ + (y : ℂ) * I) / (ρ + (y : ℂ) * I)) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)) -
         (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
         I * ∫ v in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) := by
  intro c F Z_box
  have hx_pos : 0 < x := by linarith
  have hT'_pos : 0 < T' := by linarith [abs_nonneg y]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le (Real.log_le_log (by norm_num) hx2)
  have hc_gt1 : 1 < c := by dsimp [c]; linarith [div_pos one_pos hlogx_pos]
  set z_bl : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  set U : Set ℂ := Set.Ioo (-1 : ℝ) (c + 1) ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith),
      Set.uIcc_of_le (by simp only [z_bl, w_tr, add_im, ofReal_im, mul_im, I_re, mul_zero,
        ofReal_re, I_im, mul_one, zero_add]; linarith)] at hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at hs
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  set Z_all : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (T' + |y| + 1)
  set S_all : Finset ℂ :=
    insert 0 (insert ((1 : ℂ) + (y : ℂ) * I) (Z_all.image fun ρ ↦ ρ + (y : ℂ) * I))
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := by
    intro s hs
    obtain ⟨hsU, hsS⟩ := hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦ hsS (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))
    have hs1 : s - (y : ℂ) * I ≠ 1 := fun h ↦ hsS (Finset.mem_coe.mpr (by
      have heq : s = (1 : ℂ) + (y : ℂ) * I := by linear_combination h
      rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hζs : riemannZeta (s - (y : ℂ) * I) ≠ 0 := by
      intro h0; apply hsS
      refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨s - (y : ℂ) * I, ?_, by ring⟩)))
      rw [RiemannZeta.mem_zetaZerosInBox]
      have hre1 : (s - (y : ℂ) * I).re ≤ 1 := by
        by_contra hgt; push Not at hgt; exact riemannZeta_ne_zero_of_one_le_re hgt.le h0
      have hre0 : 0 ≤ (s - (y : ℂ) * I).re := by
        by_contra hlt; push Not at hlt
        exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
          (by simp; linarith [hsU.1.1]) hlt.le h0
      have him : |(s - (y : ℂ) * I).im| ≤ T' + |y| + 1 := by
        simp only [sub_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one]
        rw [abs_le]; constructor <;> linarith [hsU.2.1, hsU.2.2, neg_abs_le y, le_abs_self y]
      exact ⟨h0, hre0, hre1, him⟩
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) (s - (y : ℂ) * I) :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta _ hs1) hζs
    have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - (y : ℂ) * I) s :=
      analyticAt_id.sub analyticAt_const
    have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).differentiableAt
    exact (((AnalyticAt.comp (g := logDeriv riemannZeta) (f := fun z ↦ z - (y : ℂ) * I)
      hlog_an hsub_an).differentiableAt.neg.mul hpow_diff).div
      differentiableAt_id hs0).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr,
      Set.uIcc_of_le (by simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith),
      Set.uIcc_of_le (by simp only [z_bl, w_tr, add_im, ofReal_im, mul_im, I_re, mul_zero,
        ofReal_re, I_im, mul_one, zero_add]; linarith)] at hs
    simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at hs
    simp only [S_all, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe] at hmem
    rcases hmem with rfl | rfl | ⟨ρ, hρ, rfl⟩
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, zero_re, zero_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, one_im, mul_im, zero_add] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [neg_abs_le y, le_abs_self y]
    · obtain ⟨hζρ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      have him_ne := hno_zero ρ hζρ
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact him_ne.2 (by linarith)
      · exact him_ne.1 (by linarith)
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (fun s _ _ ↦ meromorphicAt_twistedIntegrand hx_pos y s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  set Z_term : ℂ := ∑ ρ ∈ Z_box,
    (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ + (y : ℂ) * I) / (ρ + (y : ℂ) * I)
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s =
      -logDeriv riemannZeta (-(y : ℂ) * I) +
        (x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) - Z_term := by
    have h0_not : (0 : ℂ) ∉
        insert ((1 : ℂ) + (y : ℂ) * I) (Z_all.image fun ρ ↦ ρ + (y : ℂ) * I) := by
      simp only [Finset.mem_insert, Finset.mem_image]
      rintro (h | ⟨ρ, hρ, h⟩)
      · have := congrArg Complex.re h; simp at this
      · obtain ⟨hgt0, _⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have := congrArg Complex.re h; simp at this; linarith
    have h1_not : ((1 : ℂ) + (y : ℂ) * I) ∉ Z_all.image fun ρ ↦ ρ + (y : ℂ) * I := by
      simp only [Finset.mem_image]
      rintro ⟨ρ, hρ, h⟩
      have hζ := (RiemannZeta.mem_zetaZerosInBox.mp hρ).1
      have hρ1 : ρ = 1 := by linear_combination h
      rw [hρ1] at hζ; exact riemannZeta_ne_zero_of_one_le_re le_rfl hζ
    dsimp [S_all]
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm]
        simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, zero_re, Set.mem_Ioo, zero_im, add_im,
          mul_im, zero_add]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, hT'_pos⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4
        ((1 : ℂ) + (y : ℂ) * I) = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm]
        simp only [z_bl, w_tr, add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, Set.mem_Ioo, add_im, one_im, mul_im, zero_add]
        exact ⟨⟨by norm_num, by linarith⟩,
          abs_lt.mp (by linarith [abs_nonneg y])⟩)
    rw [hw0, hw1, one_mul, one_mul, residue_twistedIntegrand_zero hx_pos y,
      residue_twistedIntegrand_pole hx_pos y,
      Finset.sum_image (fun a _ b _ h ↦ by linear_combination h)]
    have hsum_zeros : ∑ ρ ∈ Z_all,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (ρ + (y : ℂ) * I) *
          TauCeti.Contour.residue F (ρ + (y : ℂ) * I) = -Z_term := by
      rw [← Finset.sum_filter_add_sum_filter_not Z_all (fun ρ ↦ |ρ.im + y| < T')]
      have h1 : ∑ ρ ∈ Z_all.filter (fun ρ ↦ |ρ.im + y| < T'),
          TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (ρ + (y : ℂ) * I) *
            TauCeti.Contour.residue F (ρ + (y : ℂ) * I) = -Z_term := by
        dsimp [Z_term, Z_box]; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hZ, him_lt⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hZ
        have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4
            (ρ + (y : ℂ) * I) = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
            rw [Complex.mem_reProdIm]
            simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
              I_im, mul_one, sub_self, add_zero, Set.mem_Ioo, add_im, mul_im, zero_add]
            exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩)
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
        have hs0 : ρ + (y : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        rw [hwρ, one_mul, residue_twistedIntegrand_zero_point hx_pos hρ1 hs0]; ring
      have h2 : ∑ ρ ∈ Z_all.filter (fun ρ ↦ ¬ |ρ.im + y| < T'),
          TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (ρ + (y : ℂ) * I) *
            TauCeti.Contour.residue F (ρ + (y : ℂ) * I) = 0 := by
        refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        obtain ⟨hρ_all, hnot⟩ := Finset.mem_filter.mp hρ
        push Not at hnot
        have hζρ : riemannZeta ρ = 0 := (RiemannZeta.mem_zetaZerosInBox.mp hρ_all).1
        have hnotRect : ρ + (y : ℂ) * I ∉ Complex.Rectangle z_bl w_tr := by
          intro hmem
          rw [Complex.Rectangle, Complex.mem_reProdIm,
            Set.uIcc_of_le (by simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith),
            Set.uIcc_of_le (by simp only [z_bl, w_tr, add_im, ofReal_im, mul_im, I_re, mul_zero,
              ofReal_re, I_im, mul_one, zero_add]; linarith)] at hmem
          simp only [z_bl, w_tr, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
            mul_one, zero_add, add_zero, Set.mem_Icc] at hmem
          have habs_le : |ρ.im + y| ≤ T' := abs_le.mpr hmem.2
          have habs_eq : |ρ.im + y| = T' := le_antisymm habs_le hnot
          rcases abs_cases (ρ.im + y) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hno_zero ρ hζρ).1 (by linarith)
          · exact (hno_zero ρ hζρ).2 (by linarith)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
      rw [h1, h2, add_zero]
    rw [hsum_zeros]; ring
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add] at hrect_int
  rw [hrect_int, hsum_res] at hres
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hI_right : I * (∫ v in (-T')..T', F ((c : ℂ) + (v : ℂ) * I)) =
      2 * (π : ℂ) * I * (-logDeriv riemannZeta (-(y : ℂ) * I) +
        (x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) - Z_term) +
      ((∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)) -
       (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
       I * ∫ v in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) := by
    have hres' :
        (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)) +
        I * (∫ v in (-T')..T', F ((c : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) =
        2 * (π : ℂ) * I * (-logDeriv riemannZeta (-(y : ℂ) * I) +
          (x : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) - Z_term) := by
      simpa only [smul_eq_mul, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat] using hres
    linear_combination hres'
  have hmul := congrArg (fun w ↦ (2 * (π : ℂ) * I)⁻¹ * w) hI_right
  have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * ∫ v in (-T')..T', F ((c : ℂ) + (v : ℂ) * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v in (-T')..T', F ((c : ℂ) + (v : ℂ) * I) := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  exact hmul

lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]


end Papers.arxiv_2405_11084
