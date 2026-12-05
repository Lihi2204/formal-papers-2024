module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v1), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Within-Host Microbial Growth Model with Random Infectivity

This module formalizes the general within-host growth model and one-dimensional monotone
pushforward density theory from Section 5 (`sec:GrowthModel`, "A model for microbial infection
with random infectivity") of Francisco J. Perez-Reche, *Impact of heterogeneity on infection
probability: Insights from single-hit dose-response models* (`arXiv:2404.00822v1`), proved
entirely under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.00822».withinHostMicrobePop`,
  `Papers.«arxiv-2404.00822».withinHostReproRatio`,
  `Papers.«arxiv-2404.00822».withinHostMicrobePop_ode`,
  `Papers.«arxiv-2404.00822».eq_withinHostMicrobePop_of_ode`,
  `Papers.«arxiv-2404.00822».withinHostMicrobePop_reproRatio_trichotomy`: minimal within-host
  birth-death differential equation `dN/dt = (β - δ) N`, its unique exponential solution, and the
  reproductive threshold trichotomy (`R = β / δ > 1`, `R < 1`, `R = 1`).
* `Papers.«arxiv-2404.00822».growthInfectivityOfMeasure`,
  `Papers.«arxiv-2404.00822».growthInfectivityOfDensity`,
  `Papers.«arxiv-2404.00822».growthInfectivityOfMeasure_withDensity_ofReal`,
  `Papers.«arxiv-2404.00822».betweenHostInfectivityMeasure`,
  `Papers.«arxiv-2404.00822».integral_betweenHostInfectivityMeasure`,
  `Papers.«arxiv-2404.00822».integral_betweenHostInfectivityMeasure_withDensity_ofReal`,
  `Papers.«arxiv-2404.00822».betweenHostInfectivityMeasure_withDensity_Ioi_eq`,
  `Papers.«arxiv-2404.00822».betweenHostInfectivityMeasure_withDensity_Ioi_eq_of_strictMonoOn`,
  `Papers.«arxiv-2404.00822».betweenHostInfectivityMeasure_withDensity_Ioi_eq_of_monotone`,
  `Papers.«arxiv-2404.00822».hasPDF_withinHostGrowth_of_hasDerivAt_neg_Ioi`,
  `Papers.«arxiv-2404.00822».hasPDF_withinHostGrowth_of_hasDerivAt_pos_Ioi`,
  `Papers.«arxiv-2404.00822».hasPDF_withinHostGrowth_of_monotone_Ioi`,
  `Papers.«arxiv-2404.00822».pdf_withinHostGrowth_ae_eq_of_hasDerivAt_neg_Ioi`,
  `Papers.«arxiv-2404.00822».pdf_withinHostGrowth_ae_eq_of_hasDerivAt_pos_Ioi`,
  `Papers.«arxiv-2404.00822».pdf_withinHostGrowth_ae_eq_of_monotone_Ioi`,
  `Papers.«arxiv-2404.00822».map_gammaMeasure_Ioo_eq_withDensity_of_hasDerivAt_neg_Ioi`,
  `Papers.«arxiv-2404.00822».map_gammaMeasure_Ioo_eq_withDensity_of_hasDerivAt_pos_Ioi`: general
  within-host infectivity `x_h = P(R_{i,h} > 1)`, multi-parameter host pushforward expectation
  identities, and 1D monotone pushforward density formulas on `(0, ∞) → (0, 1)` for both
  strictly decreasing (`f' < 0`) and strictly increasing (`f' > 0`) response maps.

## Source correspondence

* Section 5 (`\label{sec:GrowthModel}`, general formulation), Eqs. `eq:xh_f`, `eq:rhox_general`,
  and `eq:rhox_general_1D` of `arXiv:2404.00822v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00822

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

/-! ### 1. Within-host birth-death ODE and reproductive threshold -/

/-- Exponential microbial population trajectory `N(t) = N₀ * exp ((β - δ) * t)` solving the
linear within-host birth-death differential equation `dN/dt = (β - δ) N` with `N(0) = N₀`. -/
@[expose] def withinHostMicrobePop (N₀ β δ t : ℝ) : ℝ :=
  N₀ * Real.exp ((β - δ) * t)

/-- Unfolding lemma for `withinHostMicrobePop`. -/
theorem withinHostMicrobePop_def (N₀ β δ t : ℝ) :
    withinHostMicrobePop N₀ β δ t = N₀ * Real.exp ((β - δ) * t) :=
  rfl

/-- At initial time `t = 0`, the within-host microbial population equals `N₀`. -/
@[simp, grind =]
theorem withinHostMicrobePop_zero (N₀ β δ : ℝ) :
    withinHostMicrobePop N₀ β δ 0 = N₀ := by
  simp [withinHostMicrobePop]

/-- When the initial inoculum `N₀` is positive, the within-host microbial population remains
strictly positive for all `t : ℝ`. -/
theorem withinHostMicrobePop_pos {N₀ : ℝ} (hN₀ : 0 < N₀) (β δ t : ℝ) :
    0 < withinHostMicrobePop N₀ β δ t :=
  mul_pos hN₀ (Real.exp_pos _)

/-- Within-host basic reproductive ratio `R = β / δ` for infection rate `β` and death rate
`δ`. -/
@[expose] def withinHostReproRatio (β δ : ℝ) : ℝ :=
  β / δ

/-- Unfolding lemma for `withinHostReproRatio`. -/
theorem withinHostReproRatio_def (β δ : ℝ) :
    withinHostReproRatio β δ = β / δ :=
  rfl

/-- For positive death rate `δ > 0`, `withinHostReproRatio β δ > 1` iff `δ < β`. -/
theorem one_lt_withinHostReproRatio_iff {β δ : ℝ} (hδ : 0 < δ) :
    1 < withinHostReproRatio β δ ↔ δ < β := by
  rw [withinHostReproRatio_def, one_lt_div hδ]

/-- For positive death rate `δ > 0`, `withinHostReproRatio β δ < 1` iff `β < δ`. -/
theorem withinHostReproRatio_lt_one_iff {β δ : ℝ} (hδ : 0 < δ) :
    withinHostReproRatio β δ < 1 ↔ β < δ := by
  rw [withinHostReproRatio_def, div_lt_one hδ]

/-- For nonzero death rate `δ ≠ 0`, `withinHostReproRatio β δ = 1` iff `β = δ`. -/
theorem withinHostReproRatio_eq_one_iff {β δ : ℝ} (hδ : δ ≠ 0) :
    withinHostReproRatio β δ = 1 ↔ β = δ := by
  rw [withinHostReproRatio_def, div_eq_one_iff_eq hδ]

/-- The trajectory `withinHostMicrobePop N₀ β δ` satisfies the linear within-host birth-death
ODE `dN/dt = (β - δ) N` at every `t : ℝ`. -/
theorem withinHostMicrobePop_ode (N₀ β δ t : ℝ) :
    HasDerivAt (withinHostMicrobePop N₀ β δ)
      ((β - δ) * withinHostMicrobePop N₀ β δ t) t := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp ((β - δ) * u))
      (Real.exp ((β - δ) * t) * (β - δ)) t :=
    (Real.hasDerivAt_exp ((β - δ) * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (β - δ))
  exact (hexp.const_mul N₀).congr_deriv (by rw [withinHostMicrobePop_def]; ring)

/-- Uniqueness for the linear within-host birth-death initial-value problem: any everywhere
differentiable trajectory `N : ℝ → ℝ` satisfying `N 0 = N₀` and `dN/dt = (β - δ) N` coincides
with `withinHostMicrobePop N₀ β δ` everywhere. -/
theorem eq_withinHostMicrobePop_of_ode {N : ℝ → ℝ} {N₀ β δ : ℝ} (h0 : N 0 = N₀)
    (hderiv : ∀ t : ℝ, HasDerivAt N ((β - δ) * N t) t) (t : ℝ) :
    N t = withinHostMicrobePop N₀ β δ t := by
  let g : ℝ → ℝ := fun u ↦ N u * Real.exp (-((β - δ) * u))
  have hg : ∀ u : ℝ, HasDerivAt g 0 u := by
    intro u
    have hneg : HasDerivAt (fun s : ℝ ↦ -((β - δ) * s)) (-(β - δ)) u :=
      (((hasDerivAt_id u).const_mul (β - δ)).neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-((β - δ) * s)))
        (Real.exp (-((β - δ) * u)) * (-(β - δ))) u :=
      hneg.exp
    exact ((hderiv u).mul hexp).congr_deriv (by ring)
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hg u).differentiableAt) (fun u ↦ (hg u).deriv) t 0
  calc
    N t = g t * Real.exp ((β - δ) * t) := by
      dsimp [g]
      rw [Real.exp_neg, inv_mul_cancel_right₀ (Real.exp_ne_zero _)]
    _ = g 0 * Real.exp ((β - δ) * t) := by rw [hg_const]
    _ = withinHostMicrobePop N₀ β δ t := by simp [g, h0, withinHostMicrobePop]

/-- Supercritical regime (`R > 1`): when `N₀ > 0`, `δ > 0`, and `withinHostReproRatio β δ > 1`,
the within-host microbial population grows exponentially to `+∞` as `t → +∞`. -/
theorem tendsto_withinHostMicrobePop_atTop_of_one_lt_reproRatio {N₀ β δ : ℝ}
    (hN₀ : 0 < N₀) (hδ : 0 < δ) (hR : 1 < withinHostReproRatio β δ) :
    Tendsto (withinHostMicrobePop N₀ β δ) atTop atTop := by
  have hdiff : 0 < β - δ := sub_pos.mpr ((one_lt_withinHostReproRatio_iff hδ).mp hR)
  have hlin : Tendsto (fun t : ℝ ↦ (β - δ) * t) atTop atTop :=
    tendsto_id.const_mul_atTop hdiff
  exact (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop hN₀

/-- Subcritical regime (`R < 1`): when `δ > 0` and `withinHostReproRatio β δ < 1`,
the within-host microbial population decays exponentially to `0` as `t → +∞`. -/
theorem tendsto_withinHostMicrobePop_nhds_zero_of_reproRatio_lt_one {β δ : ℝ}
    (hδ : 0 < δ) (hR : withinHostReproRatio β δ < 1) (N₀ : ℝ) :
    Tendsto (withinHostMicrobePop N₀ β δ) atTop (𝓝 0) := by
  have hdiff : β - δ < 0 := sub_neg.mpr ((withinHostReproRatio_lt_one_iff hδ).mp hR)
  have hlin : Tendsto (fun t : ℝ ↦ (β - δ) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hdiff
  have hmul : Tendsto (fun t : ℝ ↦ N₀ * Real.exp ((β - δ) * t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := N₀)).mul (Real.tendsto_exp_atBot.comp hlin)
  rw [show withinHostMicrobePop N₀ β δ = fun t ↦ N₀ * Real.exp ((β - δ) * t) from
    funext (withinHostMicrobePop_def N₀ β δ)]
  exact hmul

/-- Critical threshold (`R = 1`): when `δ ≠ 0` and `withinHostReproRatio β δ = 1`, the
within-host microbial population remains constant at `N₀`. -/
theorem withinHostMicrobePop_eq_of_reproRatio_eq_one {β δ : ℝ} (hδ : δ ≠ 0)
    (hR : withinHostReproRatio β δ = 1) (N₀ t : ℝ) :
    withinHostMicrobePop N₀ β δ t = N₀ := by
  have hEq : β = δ := (withinHostReproRatio_eq_one_iff hδ).mp hR
  simp [withinHostMicrobePop, hEq]

/-- Complete reproductive-threshold trichotomy for any solution `N : ℝ → ℝ` to the within-host
birth-death ODE `dN/dt = (β - δ) N` with `N(0) = N₀ > 0` and `δ > 0`:
1. If `R > 1`, `N(t) → +∞` as `t → +∞` (infection establishes);
2. If `R < 1`, `N(t) → 0` as `t → +∞` (microbial population dies out);
3. If `R = 1`, `N(t) = N₀` for all `t`. -/
theorem withinHostMicrobePop_reproRatio_trichotomy {N : ℝ → ℝ} {N₀ β δ : ℝ}
    (hN₀ : 0 < N₀) (hδ : 0 < δ) (h0 : N 0 = N₀)
    (hderiv : ∀ t : ℝ, HasDerivAt N ((β - δ) * N t) t) :
    (1 < withinHostReproRatio β δ → Tendsto N atTop atTop) ∧
      (withinHostReproRatio β δ < 1 → Tendsto N atTop (𝓝 0)) ∧
      (withinHostReproRatio β δ = 1 → ∀ t : ℝ, N t = N₀) := by
  have hEq : N = withinHostMicrobePop N₀ β δ :=
    funext (eq_withinHostMicrobePop_of_ode h0 hderiv)
  rw [hEq]
  exact ⟨tendsto_withinHostMicrobePop_atTop_of_one_lt_reproRatio hN₀ hδ,
    fun hR ↦ tendsto_withinHostMicrobePop_nhds_zero_of_reproRatio_lt_one hδ hR N₀,
    fun hR t ↦ withinHostMicrobePop_eq_of_reproRatio_eq_one hδ.ne' hR N₀ t⟩

/-! ### 2. General random-infectivity within-host growth model -/

/-- Host-level microbial infectivity induced by a within-host reproductive-ratio distribution
`ν : Measure ℝ`, defined as the upper-tail probability `ν.real (Set.Ioi 1)` that `R > 1`. -/
@[expose] def growthInfectivityOfMeasure (ν : Measure ℝ) : ℝ :=
  ν.real (Set.Ioi 1)

/-- Unfolding lemma for `growthInfectivityOfMeasure`. -/
theorem growthInfectivityOfMeasure_def (ν : Measure ℝ) :
    growthInfectivityOfMeasure ν = ν.real (Set.Ioi 1) :=
  rfl

/-- `growthInfectivityOfMeasure` is always nonnegative. -/
theorem growthInfectivityOfMeasure_nonneg (ν : Measure ℝ) :
    0 ≤ growthInfectivityOfMeasure ν :=
  measureReal_nonneg

/-- For any probability measure `ν`, `growthInfectivityOfMeasure ν ≤ 1`. -/
theorem growthInfectivityOfMeasure_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    growthInfectivityOfMeasure ν ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- For any probability measure `ν`, `growthInfectivityOfMeasure ν` lies in `[0, 1]`. -/
theorem growthInfectivityOfMeasure_mem_Icc (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    growthInfectivityOfMeasure ν ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨growthInfectivityOfMeasure_nonneg ν, growthInfectivityOfMeasure_le_one ν⟩

/-- Host-level microbial infectivity induced by a real-valued reproductive-ratio density
`ρ : ℝ → ℝ`, given by `∫ R in Set.Ioi 1, ρ R`. -/
@[expose] def growthInfectivityOfDensity (ρ : ℝ → ℝ) : ℝ :=
  ∫ R in Set.Ioi (1 : ℝ), ρ R

/-- Unfolding lemma for `growthInfectivityOfDensity`. -/
theorem growthInfectivityOfDensity_def (ρ : ℝ → ℝ) :
    growthInfectivityOfDensity ρ = ∫ R in Set.Ioi (1 : ℝ), ρ R :=
  rfl

/-- Bridge between measure-based and density-based within-host infectivity: if `ρ` is nonnegative
and integrable on `(1, ∞)`, then `growthInfectivityOfMeasure` of the `withDensity` measure equals
`growthInfectivityOfDensity ρ`. -/
theorem growthInfectivityOfMeasure_withDensity_ofReal {ρ : ℝ → ℝ}
    (hnn : ∀ R > (1 : ℝ), 0 ≤ ρ R) (hint : IntegrableOn ρ (Set.Ioi 1)) :
    growthInfectivityOfMeasure (volume.withDensity fun R ↦ ENNReal.ofReal (ρ R)) =
      growthInfectivityOfDensity ρ := by
  rw [growthInfectivityOfMeasure_def, growthInfectivityOfDensity_def, measureReal_def,
    withDensity_apply _ measurableSet_Ioi,
    ← integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)) hint.aestronglyMeasurable]

/-- Half-line version of `growthInfectivityOfMeasure_withDensity_ofReal` for densities defined
on `(0, ∞)`. -/
theorem growthInfectivityOfMeasure_withDensity_Ioi_ofReal {ρ : ℝ → ℝ}
    (hnn : ∀ R > (1 : ℝ), 0 ≤ ρ R) (hint : IntegrableOn ρ (Set.Ioi 1)) :
    growthInfectivityOfMeasure
        ((volume.restrict (Set.Ioi 0)).withDensity fun R ↦ ENNReal.ofReal (ρ R)) =
      growthInfectivityOfDensity ρ := by
  rw [growthInfectivityOfMeasure_def, growthInfectivityOfDensity_def]
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi zero_le_one
  have hae : 0 ≤ᵐ[(volume.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Ioi 1)] ρ := by
    rw [Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr hsub]
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)
  have hint' : IntegrableOn ρ (Set.Ioi 1) (volume.restrict (Set.Ioi 0)) := by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr hsub]
    exact hint
  rw [measureReal_def, withDensity_apply _ measurableSet_Ioi,
    ← integral_eq_lintegral_of_nonneg_ae hae hint'.aestronglyMeasurable,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr hsub]

/-- Between-host infectivity distribution induced by a host-parameter distribution
`μ_ξ : Measure Ξ` on a measurable parameter space `Ξ` and host-parameter-to-infectivity map
`f : Ξ → ℝ`. -/
@[expose] def betweenHostInfectivityMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (μ_ξ : Measure Ξ) (f : Ξ → ℝ) : Measure ℝ :=
  μ_ξ.map f

/-- Unfolding lemma for `betweenHostInfectivityMeasure`. -/
theorem betweenHostInfectivityMeasure_def {Ξ : Type*} [MeasurableSpace Ξ]
    (μ_ξ : Measure Ξ) (f : Ξ → ℝ) :
    betweenHostInfectivityMeasure μ_ξ f = μ_ξ.map f :=
  rfl

/-- If `μ_ξ` is a probability measure on `Ξ` and `f` is `μ_ξ`-a.e. measurable, then
`betweenHostInfectivityMeasure μ_ξ f` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_betweenHostInfectivityMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (μ_ξ : Measure Ξ) (f : Ξ → ℝ) [IsProbabilityMeasure μ_ξ] (hf : AEMeasurable f μ_ξ) :
    IsProbabilityMeasure (betweenHostInfectivityMeasure μ_ξ f) := by
  rw [betweenHostInfectivityMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hf).mpr ‹_›

/-- Multi-parameter pushforward expectation identity: integrating a test function `φ` against
`betweenHostInfectivityMeasure μ_ξ f` equals integrating `φ ∘ f` against the host-parameter
measure `μ_ξ`. -/
theorem integral_betweenHostInfectivityMeasure {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ_ξ : Measure Ξ} {f : Ξ → ℝ}
    (hf : AEMeasurable f μ_ξ) {φ : ℝ → E}
    (hφ : AEStronglyMeasurable φ (betweenHostInfectivityMeasure μ_ξ f)) :
    ∫ x, φ x ∂betweenHostInfectivityMeasure μ_ξ f = ∫ ξ, φ (f ξ) ∂μ_ξ := by
  rw [betweenHostInfectivityMeasure_def]
  exact integral_map hf hφ

/-- Multi-parameter joint-density pushforward expectation identity: when the host-parameter vector
has density `ρ_ξ : Ξ → ℝ` with respect to a reference measure `ν`, integrating `φ : ℝ → ℝ`
against `betweenHostInfectivityMeasure (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ρ_ξ ξ))) f`
equals `∫ ξ, ρ_ξ ξ * φ (f ξ) ∂ν`. -/
theorem integral_betweenHostInfectivityMeasure_withDensity_ofReal {Ξ : Type*}
    [MeasurableSpace Ξ] {ν : Measure Ξ} {ρ_ξ : Ξ → ℝ} {f : Ξ → ℝ} {φ : ℝ → ℝ}
    (hρ_meas : AEMeasurable ρ_ξ ν) (hρ_nn : 0 ≤ᵐ[ν] ρ_ξ)
    (hf : AEMeasurable f (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ρ_ξ ξ))))
    (hφ : AEStronglyMeasurable φ
      (betweenHostInfectivityMeasure (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ρ_ξ ξ))) f)) :
    ∫ x, φ x ∂betweenHostInfectivityMeasure
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ρ_ξ ξ))) f =
      ∫ ξ, ρ_ξ ξ * φ (f ξ) ∂ν := by
  rw [integral_betweenHostInfectivityMeasure hf hφ,
    integral_withDensity_eq_integral_toReal_smul₀ hρ_meas.ennreal_ofReal
      (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hρ_nn.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hξ, smul_eq_mul]

section OneDimPushforward

private lemma logitRatio_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < x / (1 - x) :=
  div_pos hx.1 (sub_pos.mpr hx.2)

private lemma invLogitRatio_mem_Ioo_of_pos {y : ℝ} (hy : 0 < y) :
    y / (1 + y) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hy (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma invLogitRatio_logitRatio {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (x / (1 - x)) / (1 + x / (1 - x)) = x := by
  have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  field_simp
  ring

private lemma logitRatio_invLogitRatio {y : ℝ} (hy : 0 < y) :
    (y / (1 + y)) / (1 - y / (1 + y)) = y := by
  have h1 : 1 + y ≠ 0 := by linarith
  field_simp
  ring

private lemma strictMonoOn_logitRatio :
    StrictMonoOn (fun x : ℝ ↦ x / (1 - x)) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
  nlinarith

private lemma hasDerivAt_invLogitRatio {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ u / (1 + u)) ((1 + y)⁻¹ ^ 2) y := by
  have h1 : 1 + y ≠ 0 := by linarith
  have hd : HasDerivAt (fun u : ℝ ↦ u / (1 + u))
      ((1 * (1 + y) - y * 1) / (1 + y) ^ 2) y :=
    (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) h1
  refine hd.congr_deriv ?_
  rw [inv_pow]
  ring

private lemma hasDerivAt_logitRatio {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ u / (1 - u)) ((1 - x)⁻¹ ^ 2) x := by
  have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hd : HasDerivAt (fun u : ℝ ↦ u / (1 - u))
      ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
    (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) h1
  refine hd.congr_deriv ?_
  rw [inv_pow]
  ring

private lemma image_invLogitRatio_Ioi :
    (fun y : ℝ ↦ y / (1 + y)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ invLogitRatio_mem_Ioo_of_pos hy, fun hx ↦ ?_⟩
  exact ⟨x / (1 - x), logitRatio_pos_of_mem_Ioo hx, invLogitRatio_logitRatio hx⟩

private lemma mapsTo_Ioo_of_strictAntiOn {f : ℝ → ℝ} (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    {lam : ℝ} (hlam : 0 < lam) : f lam ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have hlam1 : (0 : ℝ) < lam + 1 := by linarith
    have hle : 0 ≤ f (lam + 1) := by
      refine le_of_tendsto_of_tendsto hf_top tendsto_const_nhds ?_
      filter_upwards [eventually_ge_atTop (lam + 1)] with t ht
      exact hf_anti.antitoneOn hlam1 (hlam1.trans_le ht) ht
    exact hle.trans_lt (hf_anti hlam hlam1 (lt_add_one lam))
  · have hlam2 : 0 < lam / 2 := half_pos hlam
    have hle : f (lam / 2) ≤ 1 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hf_zero ?_
      filter_upwards [Ioo_mem_nhdsGT hlam2] with t ht
      exact hf_anti.antitoneOn ht.1 hlam2 ht.2.le
    exact (hf_anti hlam2 hlam (half_lt_self hlam)).trans_le hle

/-- Image of `(0, ∞)` under a continuous strictly antitone map `f` with `f(0⁺) = 1` and
`f(+∞) = 0` is the open unit interval `(0, 1)`. -/
theorem image_Ioi_of_strictAntiOn_Ioo {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_anti : StrictAntiOn f (Set.Ioi 0)) (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hf_top : Tendsto f atTop (𝓝 0)) :
    f '' Set.Ioi 0 = Set.Ioo 0 1 := by
  have hne : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  refine Subset.antisymm (fun _ ⟨lam, hlam, hEq⟩ ↦ ?_) ?_
  · rw [← hEq]
    exact mapsTo_Ioo_of_strictAntiOn hf_anti hf_zero hf_top hlam
  · exact isPreconnected_Ioi.intermediate_value_Ioo (l₁ := atTop) (l₂ := 𝓝[>] 0)
      (le_principal_iff.mpr (eventually_gt_atTop 0)) inf_le_right hf_cont hf_top hf_zero

private lemma logitComp_properties {f f' : ℝ → ℝ}
    (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam) :
    let g : ℝ → ℝ := fun lam ↦ f lam / (1 - f lam)
    ContinuousOn g (Set.Ioi 0) ∧ StrictAntiOn g (Set.Ioi 0) ∧
      Tendsto g (𝓝[>] 0) atTop ∧ Tendsto g atTop (𝓝 0) := by
  intro g
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    fun lam hlam ↦ (hf_deriv lam hlam).continuousAt.continuousWithinAt
  have hf_Ioo : ∀ lam ∈ Set.Ioi (0 : ℝ), f lam ∈ Set.Ioo (0 : ℝ) 1 :=
    fun lam hlam ↦ mapsTo_Ioo_of_strictAntiOn hf_anti hf_zero hf_top hlam
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    hf_cont.div (continuousOn_const.sub hf_cont) fun lam hlam ↦
      (sub_pos.mpr (hf_Ioo lam hlam).2).ne'
  have hg_anti : StrictAntiOn g (Set.Ioi 0) :=
    fun lam₁ h₁ lam₂ h₂ hlt ↦
      strictMonoOn_logitRatio (hf_Ioo lam₂ h₂) (hf_Ioo lam₁ h₁) (hf_anti h₁ h₂ hlt)
  have hg_zero : Tendsto g (𝓝[>] 0) atTop := by
    have hden : Tendsto (fun lam : ℝ ↦ 1 - f lam) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf_zero
      · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
        exact sub_pos.mpr (hf_Ioo lam hlam).2
    simpa [g, div_eq_mul_inv] using
      hf_zero.pos_mul_atTop zero_lt_one hden.inv_tendsto_nhdsGT_zero
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hden : Tendsto (fun lam : ℝ ↦ 1 - f lam) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf_top
    have hdiv : Tendsto (fun lam : ℝ ↦ f lam / (1 - f lam)) atTop (𝓝 (0 / 1)) :=
      hf_top.div hden one_ne_zero
    simpa [g] using hdiv
  exact ⟨hg_cont, hg_anti, hg_zero, hg_top⟩

/-- Left-inverse identity for `Function.invFunOn f (Set.Ioi 0)` when `f` is strictly antitone on
`(0, ∞)` with `f(0⁺) = 1` and `f(+∞) = 0`. -/
theorem invFunOn_Ioo_left {f : ℝ → ℝ} (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    {lam : ℝ} (hlam : 0 < lam) :
    f lam ∈ Set.Ioo (0 : ℝ) 1 ∧ Function.invFunOn f (Set.Ioi 0) (f lam) = lam :=
  ⟨mapsTo_Ioo_of_strictAntiOn hf_anti hf_zero hf_top hlam,
    hf_anti.injOn.leftInvOn_invFunOn hlam⟩

/-- Right-inverse identity for `Function.invFunOn f (Set.Ioi 0)` when `f` is continuous and
strictly antitone on `(0, ∞)` with `f(0⁺) = 1` and `f(+∞) = 0`. -/
theorem invFunOn_Ioo_right {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_anti : StrictAntiOn f (Set.Ioi 0)) (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hf_top : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Function.invFunOn f (Set.Ioi 0) x ∧ f (Function.invFunOn f (Set.Ioi 0) x) = x :=
  Function.invFunOn_pos (show x ∈ f '' Set.Ioi 0 by
    rw [image_Ioi_of_strictAntiOn_Ioo hf_cont hf_anti hf_zero hf_top]
    exact hx)

private lemma invFunOn_Ioo_eq_invFunOn_logit {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let g : ℝ → ℝ := fun lam ↦ f lam / (1 - f lam)
    Function.invFunOn f (Set.Ioi 0) x =
      Function.invFunOn g (Set.Ioi 0) (x / (1 - x)) := by
  intro g
  obtain ⟨hlam, hflam⟩ := invFunOn_Ioo_right hf_cont hf_anti hf_zero hf_top hx
  have hg_inj : InjOn g (Set.Ioi 0) := by
    intro lam₁ h₁ lam₂ h₂ hEq
    have hf₁ := mapsTo_Ioo_of_strictAntiOn hf_anti hf_zero hf_top h₁
    have hf₂ := mapsTo_Ioo_of_strictAntiOn hf_anti hf_zero hf_top h₂
    have hinv : f lam₁ = f lam₂ := by
      calc
        f lam₁ = g lam₁ / (1 + g lam₁) := (invLogitRatio_logitRatio hf₁).symm
        _ = g lam₂ / (1 + g lam₂) := by rw [hEq]
        _ = f lam₂ := invLogitRatio_logitRatio hf₂
    exact hf_anti.injOn h₁ h₂ hinv
  have hglam : g (Function.invFunOn f (Set.Ioi 0) x) = x / (1 - x) := by
    dsimp [g]
    rw [hflam]
  rw [← hglam]
  exact (hg_inj.leftInvOn_invFunOn hlam).symm

/-- Inverse-function derivative for `Function.invFunOn f (Set.Ioi 0)` on `(0, 1)`. -/
theorem hasDerivAt_invFunOn_Ioo {f f' : ℝ → ℝ}
    (hf_anti : StrictAntiOn f (Set.Ioi 0)) (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hf_top : Tendsto f atTop (𝓝 0)) (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_neg : ∀ lam > (0 : ℝ), f' lam < 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (Function.invFunOn f (Set.Ioi 0))
      (f' (Function.invFunOn f (Set.Ioi 0) x))⁻¹ x := by
  let g : ℝ → ℝ := fun lam ↦ f lam / (1 - f lam)
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    fun lam hlam ↦ (hf_deriv lam hlam).continuousAt.continuousWithinAt
  obtain ⟨hg_cont, hg_anti, hg_zero, hg_top⟩ :=
    logitComp_properties hf_anti hf_zero hf_top hf_deriv
  obtain ⟨hlam, hflam⟩ := invFunOn_Ioo_right hf_cont hf_anti hf_zero hf_top hx
  let lam : ℝ := Function.invFunOn f (Set.Ioi 0) x
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hg_deriv_lam : HasDerivAt g (f' lam / (1 - x) ^ 2) lam := by
    have hd := (hf_deriv lam hlam).div ((hf_deriv lam hlam).const_sub 1)
      (by rw [hflam]; exact h1x)
    refine hd.congr_deriv ?_
    rw [hflam]
    ring
  have hg_eq : Function.invFunOn g (Set.Ioi 0) (x / (1 - x)) = lam :=
    (invFunOn_Ioo_eq_invFunOn_logit hf_cont hf_anti hf_zero hf_top hx).symm
  have hg_deriv_inv : HasDerivAt g (f' lam / (1 - x) ^ 2)
      (Function.invFunOn g (Set.Ioi 0) (x / (1 - x))) := by
    simpa only [hg_eq] using hg_deriv_lam
  have hg'_ne : f' lam / (1 - x) ^ 2 ≠ 0 :=
    div_ne_zero (hf'_neg lam hlam).ne (pow_ne_zero 2 h1x)
  have hh_deriv : HasDerivAt (Function.invFunOn g (Set.Ioi 0))
      ((f' lam / (1 - x) ^ 2)⁻¹) (x / (1 - x)) :=
    hasDerivAt_invFunOn_of_strictAntiOn_Ioi hg_cont hg_anti hg_zero hg_top
      (logitRatio_pos_of_mem_Ioo hx) hg_deriv_inv hg'_ne
  have hcomp : HasDerivAt (fun u : ℝ ↦ Function.invFunOn g (Set.Ioi 0) (u / (1 - u)))
      ((f' lam / (1 - x) ^ 2)⁻¹ * (1 - x)⁻¹ ^ 2) x := by
    simpa only [Function.comp_def] using hh_deriv.comp x (hasDerivAt_logitRatio hx)
  have hderiv_eq : (f' lam / (1 - x) ^ 2)⁻¹ * (1 - x)⁻¹ ^ 2 = (f' lam)⁻¹ := by
    have hf'0 : f' lam ≠ 0 := (hf'_neg lam hlam).ne
    field_simp
  rw [hderiv_eq] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
  exact invFunOn_Ioo_eq_invFunOn_logit hf_cont hf_anti hf_zero hf_top hu

/-- One-dimensional monotone change-of-variables density formula: if `ξ` has nonnegative density
`ρ_ξ` on `(0, ∞)` and `f : (0, ∞) → (0, 1)` is strictly antitone with negative derivative `f'` on
`(0, ∞)` and endpoint limits `f(0⁺) = 1`, `f(+∞) = 0`, then the between-host infectivity measure
`(μ_ξ).map f` has Lebesgue density `x ↦ ρ_ξ (f⁻¹ x) * |deriv f⁻¹ x|` on `(0, 1)` (and `0` outside
`(0, 1)`). -/
theorem betweenHostInfectivityMeasure_withDensity_Ioi_eq {ρ_ξ f f' : ℝ → ℝ}
    (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_neg : ∀ lam > (0 : ℝ), f' lam < 0) :
    betweenHostInfectivityMeasure
        ((volume.restrict (Set.Ioi 0)).withDensity (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) f =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) := by
  let g : ℝ → ℝ := fun lam ↦ f lam / (1 - f lam)
  let h : ℝ → ℝ := Function.invFunOn g (Set.Ioi 0)
  let ψ : ℝ → ℝ := fun y ↦ y / (1 + y)
  let fInv : ℝ → ℝ := Function.invFunOn f (Set.Ioi 0)
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    fun lam hlam ↦ (hf_deriv lam hlam).continuousAt.continuousWithinAt
  obtain ⟨hg_cont, hg_anti, hg_zero, hg_top⟩ :=
    logitComp_properties hf_anti hf_zero hf_top hf_deriv
  have hg_meas : Measurable g := hf_meas.div (measurable_const.sub hf_meas)
  have hg_inv : ∀ lam > (0 : ℝ), 0 < g lam ∧ h (g lam) = lam :=
    fun lam hlam ↦ invFunOn_strictAntiOn_Ioi_left hg_anti hg_top hlam
  have hh_inv : ∀ y > (0 : ℝ), 0 < h y ∧ g (h y) = y :=
    fun y hy ↦ invFunOn_strictAntiOn_Ioi_right hg_cont hg_anti hg_zero hg_top hy
  have hh_eq_fInv : ∀ y > (0 : ℝ), h y = fInv (ψ y) := by
    intro y hy
    have hψ : ψ y ∈ Set.Ioo (0 : ℝ) 1 := invLogitRatio_mem_Ioo_of_pos hy
    have h1 := invFunOn_Ioo_eq_invFunOn_logit hf_cont hf_anti hf_zero hf_top hψ
    dsimp only at h1
    rw [logitRatio_invLogitRatio hy] at h1
    exact h1.symm
  let h' : ℝ → ℝ := fun y ↦ (f' (h y))⁻¹ * (1 + y)⁻¹ ^ 2
  have hh_deriv : ∀ y > (0 : ℝ), HasDerivAt h (h' y) y := by
    intro y hy
    have hhy : 0 < h y := (hh_inv y hy).1
    have hψ : ψ y ∈ Set.Ioo (0 : ℝ) 1 := invLogitRatio_mem_Ioo_of_pos hy
    have hf_hy : f (h y) = ψ y := by
      rw [hh_eq_fInv y hy]
      exact (invFunOn_Ioo_right hf_cont hf_anti hf_zero hf_top hψ).2
    have h1f : 1 - f (h y) = (1 + y)⁻¹ := by
      rw [hf_hy]
      dsimp only [ψ]
      have h1y : 1 + y ≠ 0 := by linarith
      field_simp
      ring
    have hg_deriv : HasDerivAt g (f' (h y) * (1 + y) ^ 2) (h y) := by
      have hd := (hf_deriv (h y) hhy).div ((hf_deriv (h y) hhy).const_sub 1)
        (by rw [h1f]; exact inv_ne_zero (by linarith))
      refine hd.congr_deriv ?_
      have h1y : 1 + y ≠ 0 := by linarith
      rw [h1f, hf_hy]
      dsimp only [ψ]
      field_simp
      ring
    have hg'_ne : f' (h y) * (1 + y) ^ 2 ≠ 0 :=
      mul_ne_zero (hf'_neg (h y) hhy).ne (pow_ne_zero 2 (by linarith))
    have hinv := hasDerivAt_invFunOn_of_strictAntiOn_Ioi hg_cont hg_anti hg_zero hg_top
      hy hg_deriv hg'_ne
    refine hinv.congr_deriv ?_
    rw [mul_inv, ← inv_pow]
  have hh'_nonpos : ∀ y > (0 : ℝ), h' y ≤ 0 := by
    intro y hy
    have hhy : 0 < h y := (hh_inv y hy).1
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (hf'_neg (h y) hhy).le)
      (by positivity)
  let μ_ξ : Measure ℝ :=
    (volume.restrict (Set.Ioi 0)).withDensity (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))
  have hg_map : μ_ξ.map g =
      volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then ρ_ξ (h y) * (-h' y) else 0)) :=
    map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonpos_Ioi
      hg_meas hg_inv hh_inv hh_deriv hh'_nonpos
  have hg_map_Ioi : μ_ξ.map g =
      (volume.restrict (Set.Ioi 0)).withDensity
        (fun y ↦ ENNReal.ofReal (ρ_ξ (h y) * (-h' y))) := by
    rw [hg_map, ← withDensity_indicator measurableSet_Ioi]
    congr 1
    funext y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem hy, ite_eq_left hy]
    · rw [Set.indicator_of_notMem hy, ite_eq_right hy, ENNReal.ofReal_zero]
  have hae_comp : (fun lam ↦ ψ (g lam)) =ᵐ[μ_ξ] f := by
    have hae_pos : ∀ᵐ lam ∂μ_ξ, lam ∈ Set.Ioi (0 : ℝ) :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae_pos] with lam hlam
    exact invLogitRatio_logitRatio (mapsTo_Ioo_of_strictAntiOn hf_anti hf_zero hf_top hlam)
  have hmap_comp : betweenHostInfectivityMeasure μ_ξ f = (μ_ξ.map g).map ψ := by
    rw [betweenHostInfectivityMeasure_def, ← Measure.map_congr hae_comp,
      Measure.map_map (by fun_prop) hg_meas]
    rfl
  let F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ρ_ξ (fInv x) * (-(f' (fInv x))⁻¹))
  have hψ_deriv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt ψ ((1 + y)⁻¹ ^ 2) (Set.Ioi 0) y :=
    fun y hy ↦ (hasDerivAt_invLogitRatio hy).hasDerivWithinAt
  have hψ_inj : InjOn ψ (Set.Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    calc
      y₁ = ψ y₁ / (1 - ψ y₁) := (logitRatio_invLogitRatio hy₁).symm
      _ = ψ y₂ / (1 - ψ y₂) := by rw [hEq]
      _ = y₂ := logitRatio_invLogitRatio hy₂
  have hweight : (fun y ↦ ENNReal.ofReal (ρ_ξ (h y) * (-h' y))) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun y ↦ ENNReal.ofReal |(1 + y)⁻¹ ^ 2| * F (ψ y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hhy : 0 < h y := (hh_inv y hy).1
    have h1y_sq : 0 ≤ (1 + y)⁻¹ ^ 2 := by positivity
    have hf'_nonneg : 0 ≤ -(f' (h y))⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr (hf'_neg (h y) hhy).le)
    have hprod_nn : 0 ≤ ρ_ξ (h y) * (-(f' (h y))⁻¹) :=
      mul_nonneg (hρ_nn (h y) hhy) hf'_nonneg
    dsimp only [F]
    rw [abs_of_nonneg h1y_sq, ← hh_eq_fInv y hy, ← ENNReal.ofReal_mul h1y_sq]
    congr 1
    dsimp only [h']
    ring
  rw [hmap_comp, hg_map_Ioi, withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hψ_deriv hψ_inj,
    image_invLogitRatio_Ioi, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    have hderiv_x := (hasDerivAt_invFunOn_Ioo hf_anti hf_zero hf_top hf_deriv hf'_neg hx).deriv
    have hlam_pos : 0 < fInv x :=
      (invFunOn_Ioo_right hf_cont hf_anti hf_zero hf_top hx).1
    have hneg_pos : 0 < -(f' (fInv x))⁻¹ :=
      neg_pos.mpr (inv_lt_zero.mpr (hf'_neg (fInv x) hlam_pos))
    have habs : |deriv fInv x| = -(f' (fInv x))⁻¹ := by
      rw [hderiv_x, ← abs_neg, abs_of_pos hneg_pos]
    rw [habs]
  · rw [Set.indicator_of_notMem hx, ite_eq_right hx, ENNReal.ofReal_zero]

private lemma aemeasurable_pushforward_density {ρ_ξ f f' : ℝ → ℝ}
    (hρ_meas : Measurable ρ_ξ)
    (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_neg : ∀ lam > (0 : ℝ), f' lam < 0) :
    AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
      ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
        |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) volume := by
  have hderiv_meas : Measurable (fun x : ℝ ↦
      if x ∈ Set.Ioo (0 : ℝ) 1 then deriv (Function.invFunOn f (Set.Ioi 0)) x else 0) := by
    rw [show (fun x : ℝ ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then
        deriv (Function.invFunOn f (Set.Ioi 0)) x else 0) =
        (Set.Ioo (0 : ℝ) 1).piecewise (deriv (Function.invFunOn f (Set.Ioi 0))) fun _ ↦ 0 by
      ext x
      simp [Set.piecewise]]
    exact (measurable_deriv _).piecewise measurableSet_Ioo measurable_const
  have hinv_cont : ContinuousOn (Function.invFunOn f (Set.Ioi 0)) (Set.Ioo 0 1) :=
    fun x hx ↦ (hasDerivAt_invFunOn_Ioo hf_anti hf_zero hf_top hf_deriv hf'_neg
      hx).continuousAt.continuousWithinAt
  have hinv_meas : Measurable (fun x : ℝ ↦
      if x ∈ Set.Ioo (0 : ℝ) 1 then Function.invFunOn f (Set.Ioi 0) x else 0) := by
    rw [show (fun x : ℝ ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then
        Function.invFunOn f (Set.Ioi 0) x else 0) =
        (Set.Ioo (0 : ℝ) 1).piecewise (Function.invFunOn f (Set.Ioi 0)) fun _ ↦ 0 by
      ext x
      simp [Set.piecewise]]
    exact hinv_cont.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hfull : Measurable (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
      ρ_ξ (if x ∈ Set.Ioo (0 : ℝ) 1 then Function.invFunOn f (Set.Ioi 0) x else 0) *
        |if x ∈ Set.Ioo (0 : ℝ) 1 then
          deriv (Function.invFunOn f (Set.Ioi 0)) x else 0| else 0)) :=
    (Measurable.ite measurableSet_Ioo
      ((hρ_meas.comp hinv_meas).mul (continuous_abs.measurable.comp hderiv_meas))
      measurable_const).ennreal_ofReal
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (if x ∈ Set.Ioo (0 : ℝ) 1 then Function.invFunOn f (Set.Ioi 0) x else 0) *
          |if x ∈ Set.Ioo (0 : ℝ) 1 then
            deriv (Function.invFunOn f (Set.Ioi 0)) x else 0| else 0)) =
      (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) from
    funext fun x ↦ by by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx]] at hfull
  exact hfull.aemeasurable

/-- Existence of a Lebesgue probability density (`HasPDF`) for `f ∘ ξ` when `ξ` has density
`ρ_ξ` on `(0, ∞)` and `f : (0, ∞) → (0, 1)` is strictly antitone with negative derivative, bridged
through `HasLaw.hasPDF_comp_of_hasDerivAt_nonpos_Ioi`. -/
theorem hasPDF_withinHostGrowth_of_hasDerivAt_neg_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {ρ_ξ f f' : ℝ → ℝ}
    (hξ : HasLaw ξ ((volume.restrict (Set.Ioi 0)).withDensity
      (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) P)
    (hρ_meas : Measurable ρ_ξ) (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_neg : ∀ lam > (0 : ℝ), f' lam < 0) :
    HasPDF (fun ω ↦ f (ξ ω)) P volume := by
  let g : ℝ → ℝ := fun lam ↦ f lam / (1 - f lam)
  let h : ℝ → ℝ := Function.invFunOn g (Set.Ioi 0)
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    fun lam hlam ↦ (hf_deriv lam hlam).continuousAt.continuousWithinAt
  obtain ⟨hg_cont, hg_anti, hg_zero, hg_top⟩ :=
    logitComp_properties hf_anti hf_zero hf_top hf_deriv
  have hg_meas : Measurable g := hf_meas.div (measurable_const.sub hf_meas)
  have hg_inv : ∀ lam > (0 : ℝ), 0 < g lam ∧ h (g lam) = lam :=
    fun lam hlam ↦ invFunOn_strictAntiOn_Ioi_left hg_anti hg_top hlam
  have hh_inv : ∀ y > (0 : ℝ), 0 < h y ∧ g (h y) = y :=
    fun y hy ↦ invFunOn_strictAntiOn_Ioi_right hg_cont hg_anti hg_zero hg_top hy
  let h' : ℝ → ℝ := fun y ↦ (f' (h y))⁻¹ * (1 + y)⁻¹ ^ 2
  have hh_deriv : ∀ y > (0 : ℝ), HasDerivAt h (h' y) y := by
    intro y hy
    have hhy : 0 < h y := (hh_inv y hy).1
    have hψ : y / (1 + y) ∈ Set.Ioo (0 : ℝ) 1 := invLogitRatio_mem_Ioo_of_pos hy
    have h_eq : h y = Function.invFunOn f (Set.Ioi 0) (y / (1 + y)) := by
      have h1 := invFunOn_Ioo_eq_invFunOn_logit hf_cont hf_anti hf_zero hf_top hψ
      dsimp only at h1
      rw [logitRatio_invLogitRatio hy] at h1
      exact h1.symm
    have hf_hy : f (h y) = y / (1 + y) := by
      rw [h_eq]
      exact (invFunOn_Ioo_right hf_cont hf_anti hf_zero hf_top hψ).2
    have h1f : 1 - f (h y) = (1 + y)⁻¹ := by
      rw [hf_hy]
      have h1y : 1 + y ≠ 0 := by linarith
      field_simp
      ring
    have hg_deriv : HasDerivAt g (f' (h y) * (1 + y) ^ 2) (h y) := by
      have hd := (hf_deriv (h y) hhy).div ((hf_deriv (h y) hhy).const_sub 1)
        (by rw [h1f]; exact inv_ne_zero (by linarith))
      refine hd.congr_deriv ?_
      have h1y : 1 + y ≠ 0 := by linarith
      rw [h1f, hf_hy]
      field_simp
      ring
    have hinv := hasDerivAt_invFunOn_of_strictAntiOn_Ioi hg_cont hg_anti hg_zero hg_top
      hy hg_deriv (mul_ne_zero (hf'_neg (h y) hhy).ne (pow_ne_zero 2 (by linarith)))
    refine hinv.congr_deriv ?_
    rw [mul_inv, ← inv_pow]
  have hlaw_f : HasLaw (fun ω ↦ f (ξ ω)) (volume.withDensity (fun x ↦ ENNReal.ofReal
      (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0))) P := by
    have hmap : P.map (fun ω ↦ f (ξ ω)) =
        betweenHostInfectivityMeasure
          ((volume.restrict (Set.Ioi 0)).withDensity (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) f := by
      rw [betweenHostInfectivityMeasure_def, ← hξ.map_eq,
        AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hξ.aemeasurable]
      rfl
    rw [betweenHostInfectivityMeasure_withDensity_Ioi_eq hρ_nn hf_meas hf_anti hf_zero hf_top
      hf_deriv hf'_neg] at hmap
    exact ⟨hf_meas.comp_aemeasurable hξ.aemeasurable, hmap⟩
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_pushforward_density hρ_meas hf_anti hf_zero hf_top hf_deriv hf'_neg) hlaw_f

/-- Almost-everywhere Lebesgue PDF formula for `f ∘ ξ` when `ξ` has density `ρ_ξ` on `(0, ∞)` and
`f : (0, ∞) → (0, 1)` is strictly antitone with negative derivative. -/
theorem pdf_withinHostGrowth_ae_eq_of_hasDerivAt_neg_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {ρ_ξ f f' : ℝ → ℝ}
    (hξ : HasLaw ξ ((volume.restrict (Set.Ioi 0)).withDensity
      (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) P)
    (hρ_meas : Measurable ρ_ξ) (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_neg : ∀ lam > (0 : ℝ), f' lam < 0) :
    pdf (fun ω ↦ f (ξ ω)) P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal
      (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0) := by
  have hpdf := hasPDF_withinHostGrowth_of_hasDerivAt_neg_Ioi hξ hρ_meas hρ_nn hf_meas
    hf_anti hf_zero hf_top hf_deriv hf'_neg
  have hmap : P.map (fun ω ↦ f (ξ ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) := by
    rw [← betweenHostInfectivityMeasure_withDensity_Ioi_eq hρ_nn hf_meas hf_anti hf_zero
      hf_top hf_deriv hf'_neg, betweenHostInfectivityMeasure_def, ← hξ.map_eq,
      AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hξ.aemeasurable]
    rfl
  exact (pdf.eq_of_map_eq_withDensity' _
    (aemeasurable_pushforward_density hρ_meas hf_anti hf_zero hf_top hf_deriv hf'_neg)).mp hmap

/-- Gamma-measure specialization of the 1D monotone pushforward density formula onto `(0, 1)`,
bridging directly to `ProbabilityTheory.map_gammaMeasure_eq_withDensity_of_hasDerivAt_nonpos_Ioi`
and `TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi`. -/
theorem map_gammaMeasure_Ioo_eq_withDensity_of_hasDerivAt_neg_Ioi {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) {f f' : ℝ → ℝ} (hf_meas : Measurable f) (hf_anti : StrictAntiOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_neg : ∀ lam > (0 : ℝ), f' lam < 0) :
    (gammaMeasure a r).map f =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        gammaPDFReal a r (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) := by
  have hgamma : gammaMeasure a r = (volume.restrict (Set.Ioi 0)).withDensity
      (fun lam ↦ ENNReal.ofReal (gammaPDFReal a r lam)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r]
    rfl
  rw [hgamma]
  exact betweenHostInfectivityMeasure_withDensity_Ioi_eq
    (fun lam _ ↦ gammaPDFReal_nonneg ha hr lam) hf_meas hf_anti hf_zero hf_top hf_deriv hf'_neg

private lemma one_sub_strictAntiOn_and_tendsto {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 1)) :
    StrictAntiOn (fun lam ↦ 1 - f lam) (Set.Ioi 0) ∧
      Tendsto (fun lam ↦ 1 - f lam) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun lam ↦ 1 - f lam) atTop (𝓝 0) :=
  ⟨fun _ h₁ _ h₂ hlt ↦ sub_lt_sub_left (hf_mono h₁ h₂ hlt) 1,
    by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf_zero,
    by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf_top⟩

private lemma invFunOn_Ioo_eq_of_strictMonoOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Function.invFunOn f (Set.Ioi 0) x =
      Function.invFunOn (fun lam ↦ 1 - f lam) (Set.Ioi 0) (1 - x) := by
  let fTil : ℝ → ℝ := fun lam ↦ 1 - f lam
  have hfTil_cont : ContinuousOn fTil (Set.Ioi 0) := continuousOn_const.sub hf_cont
  obtain ⟨hfTil_anti, hfTil_zero, hfTil_top⟩ :=
    one_sub_strictAntiOn_and_tendsto hf_mono hf_zero hf_top
  have hx1 : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
  obtain ⟨hlam, hfTillam⟩ := invFunOn_Ioo_right hfTil_cont hfTil_anti hfTil_zero hfTil_top hx1
  have hflam : f (Function.invFunOn fTil (Set.Ioi 0) (1 - x)) = x := by
    dsimp only [fTil] at hfTillam
    linarith
  calc
    Function.invFunOn f (Set.Ioi 0) x =
        Function.invFunOn f (Set.Ioi 0) (f (Function.invFunOn fTil (Set.Ioi 0) (1 - x))) := by
      rw [hflam]
    _ = Function.invFunOn fTil (Set.Ioi 0) (1 - x) :=
      hf_mono.injOn.leftInvOn_invFunOn hlam

/-- Inverse-function derivative for `Function.invFunOn f (Set.Ioi 0)` on `(0, 1)` when `f` is
strictly increasing on `(0, ∞)` with positive derivative `f'` and limits `f(0⁺) = 0`,
`f(+∞) = 1`. -/
theorem hasDerivAt_invFunOn_Ioo_of_strictMonoOn {f f' : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hf_top : Tendsto f atTop (𝓝 1)) (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_pos : ∀ lam > (0 : ℝ), 0 < f' lam) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (Function.invFunOn f (Set.Ioi 0))
      (f' (Function.invFunOn f (Set.Ioi 0) x))⁻¹ x := by
  let fTil : ℝ → ℝ := fun lam ↦ 1 - f lam
  let fTil' : ℝ → ℝ := fun lam ↦ -f' lam
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    fun lam hlam ↦ (hf_deriv lam hlam).continuousAt.continuousWithinAt
  obtain ⟨hfTil_anti, hfTil_zero, hfTil_top⟩ :=
    one_sub_strictAntiOn_and_tendsto hf_mono hf_zero hf_top
  have hfTil_deriv : ∀ lam > (0 : ℝ), HasDerivAt fTil (fTil' lam) lam :=
    fun lam hlam ↦ by simpa [fTil, fTil'] using (hf_deriv lam hlam).const_sub 1
  have hfTil'_neg : ∀ lam > (0 : ℝ), fTil' lam < 0 :=
    fun lam hlam ↦ neg_lt_zero.mpr (hf'_pos lam hlam)
  have hx1 : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
  have hdTil := hasDerivAt_invFunOn_Ioo hfTil_anti hfTil_zero hfTil_top hfTil_deriv hfTil'_neg hx1
  have hsub_deriv : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hcomp : HasDerivAt (fun u : ℝ ↦ Function.invFunOn fTil (Set.Ioi 0) (1 - u))
      ((fTil' (Function.invFunOn fTil (Set.Ioi 0) (1 - x)))⁻¹ * (-1)) x := by
    simpa only [Function.comp_def] using hdTil.comp x hsub_deriv
  have heq_x := invFunOn_Ioo_eq_of_strictMonoOn hf_cont hf_mono hf_zero hf_top hx
  have hderiv_eq : (fTil' (Function.invFunOn fTil (Set.Ioi 0) (1 - x)))⁻¹ * (-1) =
      (f' (Function.invFunOn f (Set.Ioi 0) x))⁻¹ := by
    dsimp only [fTil']
    rw [← heq_x, inv_neg, neg_mul_neg, mul_one]
  rw [hderiv_eq] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
  exact invFunOn_Ioo_eq_of_strictMonoOn hf_cont hf_mono hf_zero hf_top hu

/-- One-dimensional monotone change-of-variables density formula for strictly increasing maps:
if `ξ` has nonnegative density `ρ_ξ` on `(0, ∞)` and `f : (0, ∞) → (0, 1)` is strictly increasing
with positive derivative `f'` on `(0, ∞)` and endpoint limits `f(0⁺) = 0`, `f(+∞) = 1`, then the
between-host infectivity measure `(μ_ξ).map f` has Lebesgue density
`x ↦ ρ_ξ (f⁻¹ x) * |deriv f⁻¹ x|` on `(0, 1)` (and `0` outside `(0, 1)`). -/
theorem betweenHostInfectivityMeasure_withDensity_Ioi_eq_of_strictMonoOn {ρ_ξ f f' : ℝ → ℝ}
    (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 1))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_pos : ∀ lam > (0 : ℝ), 0 < f' lam) :
    betweenHostInfectivityMeasure
        ((volume.restrict (Set.Ioi 0)).withDensity (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) f =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) := by
  let fTil : ℝ → ℝ := fun lam ↦ 1 - f lam
  let fTil' : ℝ → ℝ := fun lam ↦ -f' lam
  let τ : ℝ → ℝ := fun y ↦ 1 - y
  let fInv : ℝ → ℝ := Function.invFunOn f (Set.Ioi 0)
  let fTilInv : ℝ → ℝ := Function.invFunOn fTil (Set.Ioi 0)
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    fun lam hlam ↦ (hf_deriv lam hlam).continuousAt.continuousWithinAt
  have hfTil_meas : Measurable fTil := measurable_const.sub hf_meas
  obtain ⟨hfTil_anti, hfTil_zero, hfTil_top⟩ :=
    one_sub_strictAntiOn_and_tendsto hf_mono hf_zero hf_top
  have hfTil_deriv : ∀ lam > (0 : ℝ), HasDerivAt fTil (fTil' lam) lam :=
    fun lam hlam ↦ by simpa [fTil, fTil'] using (hf_deriv lam hlam).const_sub 1
  have hfTil'_neg : ∀ lam > (0 : ℝ), fTil' lam < 0 :=
    fun lam hlam ↦ neg_lt_zero.mpr (hf'_pos lam hlam)
  let μ_ξ : Measure ℝ :=
    (volume.restrict (Set.Ioi 0)).withDensity (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))
  have hcomp_f : f = τ ∘ fTil := by
    funext lam
    simp [τ, fTil]
  have hmap_τ : betweenHostInfectivityMeasure μ_ξ f =
      (betweenHostInfectivityMeasure μ_ξ fTil).map τ := by
    rw [betweenHostInfectivityMeasure_def, betweenHostInfectivityMeasure_def, hcomp_f,
      Measure.map_map (by fun_prop) hfTil_meas]
  have hfTil_map := betweenHostInfectivityMeasure_withDensity_Ioi_eq
    hρ_nn hfTil_meas hfTil_anti hfTil_zero hfTil_top hfTil_deriv hfTil'_neg
  have hfTil_Ioo : betweenHostInfectivityMeasure μ_ξ fTil =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun y ↦ ENNReal.ofReal (ρ_ξ (fTilInv y) * |deriv fTilInv y|)) := by
    rw [hfTil_map, ← withDensity_indicator measurableSet_Ioo]
    congr 1
    funext y
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, ite_eq_left hy]
    · rw [Set.indicator_of_notMem hy, ite_eq_right hy, ENNReal.ofReal_zero]
  let F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ρ_ξ (fInv x) * |deriv fInv x|)
  have hτ_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt τ (-1) (Set.Ioo (0 : ℝ) 1) y := fun y _ ↦
    (by simpa [τ] using (hasDerivAt_id y).const_sub 1 : HasDerivAt τ (-1) y).hasDerivWithinAt
  have hτ_inj : InjOn τ (Set.Ioo (0 : ℝ) 1) := by
    intro y₁ _ y₂ _ hEq
    dsimp only [τ] at hEq
    linarith
  have hτ_image : τ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨1 - x, ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩, ?_⟩⟩
    · rw [← hyx]
      exact ⟨sub_pos.mpr hy.2, sub_lt_self 1 hy.1⟩
    · dsimp only [τ]
      ring
  have hweight : (fun y ↦ ENNReal.ofReal (ρ_ξ (fTilInv y) * |deriv fTilInv y|))
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun y ↦ ENNReal.ofReal |(-1 : ℝ)| * F (τ y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hτy : τ y ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hy.2, sub_lt_self 1 hy.1⟩
    have hinv_eq : fInv (τ y) = fTilInv y := by
      have h1 := invFunOn_Ioo_eq_of_strictMonoOn hf_cont hf_mono hf_zero hf_top hτy
      dsimp only [fInv, fTilInv, fTil, τ] at h1 ⊢
      rwa [show 1 - (1 - y) = y by ring] at h1
    have hd1 := (hasDerivAt_invFunOn_Ioo_of_strictMonoOn
      hf_mono hf_zero hf_top hf_deriv hf'_pos hτy).deriv
    have hd2 := (hasDerivAt_invFunOn_Ioo
      hfTil_anti hfTil_zero hfTil_top hfTil_deriv hfTil'_neg hy).deriv
    have habs_eq : |deriv fInv (τ y)| = |deriv fTilInv y| := by
      dsimp only [fInv, fTilInv]
      rw [hd1, hd2, show Function.invFunOn f (Set.Ioi 0) (τ y) = fInv (τ y) from rfl,
        show Function.invFunOn fTil (Set.Ioi 0) y = fTilInv y from rfl, hinv_eq]
      dsimp only [fTil']
      rw [inv_neg, abs_neg]
    have habs1 : |(-1 : ℝ)| = 1 := by norm_num
    dsimp only [F]
    rw [habs1, ENNReal.ofReal_one, one_mul, hinv_eq, habs_eq]
  rw [hmap_τ, hfTil_Ioo, withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioo hτ_deriv hτ_inj,
    hτ_image, ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, ite_eq_left hx]
  · rw [Set.indicator_of_notMem hx, ite_eq_right hx, ENNReal.ofReal_zero]

private lemma aemeasurable_pushforward_density_of_strictMonoOn {ρ_ξ f f' : ℝ → ℝ}
    (hρ_meas : Measurable ρ_ξ)
    (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 1))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_pos : ∀ lam > (0 : ℝ), 0 < f' lam) :
    AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
      ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
        |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) volume := by
  have hderiv_meas : Measurable (fun x : ℝ ↦
      if x ∈ Set.Ioo (0 : ℝ) 1 then deriv (Function.invFunOn f (Set.Ioi 0)) x else 0) := by
    rw [show (fun x : ℝ ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then
        deriv (Function.invFunOn f (Set.Ioi 0)) x else 0) =
        (Set.Ioo (0 : ℝ) 1).piecewise (deriv (Function.invFunOn f (Set.Ioi 0))) fun _ ↦ 0 by
      ext x
      simp [Set.piecewise]]
    exact (measurable_deriv _).piecewise measurableSet_Ioo measurable_const
  have hinv_cont : ContinuousOn (Function.invFunOn f (Set.Ioi 0)) (Set.Ioo 0 1) :=
    fun x hx ↦ (hasDerivAt_invFunOn_Ioo_of_strictMonoOn hf_mono hf_zero hf_top hf_deriv hf'_pos
      hx).continuousAt.continuousWithinAt
  have hinv_meas : Measurable (fun x : ℝ ↦
      if x ∈ Set.Ioo (0 : ℝ) 1 then Function.invFunOn f (Set.Ioi 0) x else 0) := by
    rw [show (fun x : ℝ ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then
        Function.invFunOn f (Set.Ioi 0) x else 0) =
        (Set.Ioo (0 : ℝ) 1).piecewise (Function.invFunOn f (Set.Ioi 0)) fun _ ↦ 0 by
      ext x
      simp [Set.piecewise]]
    exact hinv_cont.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hfull : Measurable (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
      ρ_ξ (if x ∈ Set.Ioo (0 : ℝ) 1 then Function.invFunOn f (Set.Ioi 0) x else 0) *
        |if x ∈ Set.Ioo (0 : ℝ) 1 then
          deriv (Function.invFunOn f (Set.Ioi 0)) x else 0| else 0)) :=
    (Measurable.ite measurableSet_Ioo
      ((hρ_meas.comp hinv_meas).mul (continuous_abs.measurable.comp hderiv_meas))
      measurable_const).ennreal_ofReal
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (if x ∈ Set.Ioo (0 : ℝ) 1 then Function.invFunOn f (Set.Ioi 0) x else 0) *
          |if x ∈ Set.Ioo (0 : ℝ) 1 then
            deriv (Function.invFunOn f (Set.Ioi 0)) x else 0| else 0)) =
      (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) from
    funext fun x ↦ by by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx]] at hfull
  exact hfull.aemeasurable

/-- Existence of a Lebesgue probability density (`HasPDF`) for `f ∘ ξ` when `ξ` has density
`ρ_ξ` on `(0, ∞)` and `f : (0, ∞) → (0, 1)` is strictly increasing with positive derivative. -/
theorem hasPDF_withinHostGrowth_of_hasDerivAt_pos_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {ρ_ξ f f' : ℝ → ℝ}
    (hξ : HasLaw ξ ((volume.restrict (Set.Ioi 0)).withDensity
      (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) P)
    (hρ_meas : Measurable ρ_ξ) (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 1))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_pos : ∀ lam > (0 : ℝ), 0 < f' lam) :
    HasPDF (fun ω ↦ f (ξ ω)) P volume := by
  have hlaw_f : HasLaw (fun ω ↦ f (ξ ω)) (volume.withDensity (fun x ↦ ENNReal.ofReal
      (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0))) P := by
    have hmap : P.map (fun ω ↦ f (ξ ω)) =
        betweenHostInfectivityMeasure
          ((volume.restrict (Set.Ioi 0)).withDensity (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) f := by
      rw [betweenHostInfectivityMeasure_def, ← hξ.map_eq,
        AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hξ.aemeasurable]
      rfl
    rw [betweenHostInfectivityMeasure_withDensity_Ioi_eq_of_strictMonoOn hρ_nn hf_meas hf_mono
      hf_zero hf_top hf_deriv hf'_pos] at hmap
    exact ⟨hf_meas.comp_aemeasurable hξ.aemeasurable, hmap⟩
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_pushforward_density_of_strictMonoOn hρ_meas hf_mono hf_zero hf_top hf_deriv
      hf'_pos) hlaw_f

/-- Almost-everywhere Lebesgue PDF formula for `f ∘ ξ` when `ξ` has density `ρ_ξ` on `(0, ∞)` and
`f : (0, ∞) → (0, 1)` is strictly increasing with positive derivative. -/
theorem pdf_withinHostGrowth_ae_eq_of_hasDerivAt_pos_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {ρ_ξ f f' : ℝ → ℝ}
    (hξ : HasLaw ξ ((volume.restrict (Set.Ioi 0)).withDensity
      (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) P)
    (hρ_meas : Measurable ρ_ξ) (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 1))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_pos : ∀ lam > (0 : ℝ), 0 < f' lam) :
    pdf (fun ω ↦ f (ξ ω)) P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal
      (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0) := by
  have _hpdf := hasPDF_withinHostGrowth_of_hasDerivAt_pos_Ioi hξ hρ_meas hρ_nn hf_meas
    hf_mono hf_zero hf_top hf_deriv hf'_pos
  have hmap : P.map (fun ω ↦ f (ξ ω)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) := by
    rw [← betweenHostInfectivityMeasure_withDensity_Ioi_eq_of_strictMonoOn hρ_nn hf_meas hf_mono
      hf_zero hf_top hf_deriv hf'_pos, betweenHostInfectivityMeasure_def, ← hξ.map_eq,
      AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hξ.aemeasurable]
    rfl
  exact (pdf.eq_of_map_eq_withDensity' _
    (aemeasurable_pushforward_density_of_strictMonoOn hρ_meas hf_mono hf_zero hf_top hf_deriv
      hf'_pos)).mp hmap

/-- Gamma-measure specialization of the 1D monotone pushforward density formula onto `(0, 1)` for
strictly increasing response maps with positive derivative. -/
theorem map_gammaMeasure_Ioo_eq_withDensity_of_hasDerivAt_pos_Ioi {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) {f f' : ℝ → ℝ} (hf_meas : Measurable f) (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) (hf_top : Tendsto f atTop (𝓝 1))
    (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hf'_pos : ∀ lam > (0 : ℝ), 0 < f' lam) :
    (gammaMeasure a r).map f =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        gammaPDFReal a r (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) := by
  have hgamma : gammaMeasure a r = (volume.restrict (Set.Ioi 0)).withDensity
      (fun lam ↦ ENNReal.ofReal (gammaPDFReal a r lam)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r]
    rfl
  rw [hgamma]
  exact betweenHostInfectivityMeasure_withDensity_Ioi_eq_of_strictMonoOn
    (fun lam _ ↦ gammaPDFReal_nonneg ha hr lam) hf_meas hf_mono hf_zero hf_top hf_deriv hf'_pos

/-- Sign-unified 1D monotone change-of-variables density formula covering both strictly decreasing
(`f' < 0`, `f(0⁺) = 1`, `f(+∞) = 0`) and strictly increasing (`f' > 0`, `f(0⁺) = 0`, `f(+∞) = 1`)
bijections `f : (0, ∞) → (0, 1)`. -/
theorem betweenHostInfectivityMeasure_withDensity_Ioi_eq_of_monotone {ρ_ξ f f' : ℝ → ℝ}
    (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hmono :
      (StrictAntiOn f (Set.Ioi 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 1) ∧
        Tendsto f atTop (𝓝 0) ∧ ∀ lam > (0 : ℝ), f' lam < 0) ∨
      (StrictMonoOn f (Set.Ioi 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧
        Tendsto f atTop (𝓝 1) ∧ ∀ lam > (0 : ℝ), 0 < f' lam)) :
    betweenHostInfectivityMeasure
        ((volume.restrict (Set.Ioi 0)).withDensity (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) f =
      volume.withDensity (fun x ↦ ENNReal.ofReal (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0)) := by
  rcases hmono with ⟨hanti, h0, htop, hneg⟩ | ⟨hinc, h0, htop, hpos⟩
  · exact betweenHostInfectivityMeasure_withDensity_Ioi_eq hρ_nn hf_meas hanti h0 htop hf_deriv hneg
  · exact betweenHostInfectivityMeasure_withDensity_Ioi_eq_of_strictMonoOn hρ_nn hf_meas hinc h0
      htop hf_deriv hpos

/-- Sign-unified `HasPDF` theorem for 1D strictly decreasing or strictly increasing response
bijections `f : (0, ∞) → (0, 1)`. -/
theorem hasPDF_withinHostGrowth_of_monotone_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {ρ_ξ f f' : ℝ → ℝ}
    (hξ : HasLaw ξ ((volume.restrict (Set.Ioi 0)).withDensity
      (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) P)
    (hρ_meas : Measurable ρ_ξ) (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hmono :
      (StrictAntiOn f (Set.Ioi 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 1) ∧
        Tendsto f atTop (𝓝 0) ∧ ∀ lam > (0 : ℝ), f' lam < 0) ∨
      (StrictMonoOn f (Set.Ioi 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧
        Tendsto f atTop (𝓝 1) ∧ ∀ lam > (0 : ℝ), 0 < f' lam)) :
    HasPDF (fun ω ↦ f (ξ ω)) P volume := by
  rcases hmono with ⟨hanti, h0, htop, hneg⟩ | ⟨hinc, h0, htop, hpos⟩
  · exact hasPDF_withinHostGrowth_of_hasDerivAt_neg_Ioi hξ hρ_meas hρ_nn hf_meas hanti h0 htop
      hf_deriv hneg
  · exact hasPDF_withinHostGrowth_of_hasDerivAt_pos_Ioi hξ hρ_meas hρ_nn hf_meas hinc h0 htop
      hf_deriv hpos

/-- Sign-unified almost-everywhere Lebesgue PDF formula `ρ_ξ (f⁻¹ x) * |deriv f⁻¹ x|` on `(0, 1)`
covering both strictly decreasing (`f' < 0`) and strictly increasing (`f' > 0`) response maps
`f : (0, ∞) → (0, 1)`. -/
theorem pdf_withinHostGrowth_ae_eq_of_monotone_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} {ρ_ξ f f' : ℝ → ℝ}
    (hξ : HasLaw ξ ((volume.restrict (Set.Ioi 0)).withDensity
      (fun lam ↦ ENNReal.ofReal (ρ_ξ lam))) P)
    (hρ_meas : Measurable ρ_ξ) (hρ_nn : ∀ lam > (0 : ℝ), 0 ≤ ρ_ξ lam)
    (hf_meas : Measurable f) (hf_deriv : ∀ lam > (0 : ℝ), HasDerivAt f (f' lam) lam)
    (hmono :
      (StrictAntiOn f (Set.Ioi 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 1) ∧
        Tendsto f atTop (𝓝 0) ∧ ∀ lam > (0 : ℝ), f' lam < 0) ∨
      (StrictMonoOn f (Set.Ioi 0) ∧ Tendsto f (𝓝[>] 0) (𝓝 0) ∧
        Tendsto f atTop (𝓝 1) ∧ ∀ lam > (0 : ℝ), 0 < f' lam)) :
    pdf (fun ω ↦ f (ξ ω)) P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal
      (if x ∈ Set.Ioo (0 : ℝ) 1 then
        ρ_ξ (Function.invFunOn f (Set.Ioi 0) x) *
          |deriv (Function.invFunOn f (Set.Ioi 0)) x| else 0) := by
  rcases hmono with ⟨hanti, h0, htop, hneg⟩ | ⟨hinc, h0, htop, hpos⟩
  · exact pdf_withinHostGrowth_ae_eq_of_hasDerivAt_neg_Ioi hξ hρ_meas hρ_nn hf_meas hanti h0 htop
      hf_deriv hneg
  · exact pdf_withinHostGrowth_ae_eq_of_hasDerivAt_pos_Ioi hξ hρ_meas hρ_nn hf_meas hinc h0 htop
      hf_deriv hpos

end OneDimPushforward

end Papers.arxiv_2404_00822
