module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "An Optimal Selection
   Problem Associated with the Poisson Process", arXiv:2406.15616,
   https://arxiv.org/abs/2406.15616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Acceptance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inhomogeneous Poisson Arrivals and the Poisson Process of Successes

This module formalizes Section 5 ("The Inhomogeneous Case") and Subsection 5.1 ("The Case of the
Poisson Process of Successes") of Zakaria Derbazi, *An Optimal Selection Problem Associated with
the Poisson Process* (`arXiv:2406.15616v1`, `CZ_20240918v1.tex` lines 331–425), covering the
cumulative arrival intensity, the time-change reduction to a homogeneous Poisson random measure,
independent thinning to the Poisson process of successes, the optimal threshold for selecting the
last `l`-th success, the continuous-time Bruss optimal winning probability, and the scaling-limit
example for the Karamata–Stirling success profile under power-law arrival intensities.

## Main declarations

* `Papers.arxiv_2406_15616.cumIntensity`, `Papers.arxiv_2406_15616.arrivalTimeDist`,
  `Papers.arxiv_2406_15616.one_sub_arrivalTimeDist_mul`,
  `Papers.arxiv_2406_15616.inhomogeneous_optimal_threshold_iff`.
* `Papers.arxiv_2406_15616.arrivalTimeChangeNNReal`,
  `Papers.arxiv_2406_15616.isPoissonRandomMeasure_map_timeChange`,
  `Papers.arxiv_2406_15616.intensity_map_arrivalTimeChangeNNReal_Ioc`,
  `Papers.arxiv_2406_15616.isPoissonRandomMeasure_arrivalTimeChange`.
* `Papers.arxiv_2406_15616.successIntensity`,
  `Papers.arxiv_2406_15616.isPoissonRandomMeasure_thinning_ofReal`,
  `Papers.arxiv_2406_15616.isPoissonRandomMeasure_thinning_inhomogeneous`.
* `Papers.arxiv_2406_15616.expectedSuccesses`,
  `Papers.arxiv_2406_15616.intervalSuccesses`,
  `Papers.arxiv_2406_15616.hasDerivAt_expectedSuccesses_of_mem_Ioo`,
  `Papers.arxiv_2406_15616.intervalSuccesses_eq_sub`,
  `Papers.arxiv_2406_15616.lastLthSuccessThreshold`,
  `Papers.arxiv_2406_15616.lastLthSuccessThreshold_eq_zero_of_lt`,
  `Papers.arxiv_2406_15616.lastLthSuccessThreshold_mem_Icc`,
  `Papers.arxiv_2406_15616.intervalSuccesses_lastLthSuccessThreshold`.
* `Papers.arxiv_2406_15616.poissonWinProb`,
  `Papers.arxiv_2406_15616.poissonWinProb_eq_poissonMeasure_real`,
  `Papers.arxiv_2406_15616.poissonWinProb_le_self`,
  `Papers.arxiv_2406_15616.poissonWinProb_lt_self`.
* `Papers.arxiv_2406_15616.karamataStirlingScalingLimit`,
  `Papers.arxiv_2406_15616.tendsto_karamataStirling_scaling`,
  `Papers.arxiv_2406_15616.powerArrivalIntensity`,
  `Papers.arxiv_2406_15616.powerSuccessIntensity`,
  `Papers.arxiv_2406_15616.intervalSuccesses_power_zero`,
  `Papers.arxiv_2406_15616.lastLthSuccessThreshold_power_zero`,
  `Papers.arxiv_2406_15616.poissonWinProb_power_zero`,
  `Papers.arxiv_2406_15616.intervalSuccesses_power_ne_zero`,
  `Papers.arxiv_2406_15616.lastLthSuccessThreshold_power_ne_zero`,
  `Papers.arxiv_2406_15616.poissonWinProb_power_ne_zero_at_threshold`.

## Source correspondence

* `CZ_20240918v1.tex` (`arXiv:2406.15616v1`, lines 331–425):
  - `\eqref{number.arrivals}`: `cumIntensity`.
  - `\eqref{arrival.time.dist}` & `\eqref{zabczyk.inequality2}`: `arrivalTimeDist`,
    `one_sub_arrivalTimeDist_mul`, `inhomogeneous_optimal_threshold_iff`,
    `intensity_map_arrivalTimeChangeNNReal_Ioc`, `isPoissonRandomMeasure_arrivalTimeChange`.
  - `\eqref{success.intensity}`: `successIntensity`, `hasDerivAt_expectedSuccesses_of_mem_Ioo`,
    `isPoissonRandomMeasure_thinning_inhomogeneous`.
  - `\eqref{stopping.rule.ell}`: `expectedSuccesses`, `intervalSuccesses`,
    `lastLthSuccessThreshold`, `lastLthSuccessThreshold_eq_zero_of_lt`,
    `intervalSuccesses_lastLthSuccessThreshold`.
  - `\eqref{mutation.rate}`: `karamataStirlingScalingLimit`, `tendsto_karamataStirling_scaling`.
  - `\eqref{intensity.M}` & `\eqref{poisson.prob}`: `intervalSuccesses_power_zero`,
    `lastLthSuccessThreshold_power_zero`, `poissonWinProb_power_zero`,
    `intervalSuccesses_power_ne_zero`, `lastLthSuccessThreshold_power_ne_zero`,
    `poissonWinProb_power_ne_zero_at_threshold`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_15616

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### Cumulative Arrival Intensity and Time-Change Distribution -/

/-- Cumulative arrival intensity `∫ u in 0..s, lam u` of an inhomogeneous Poisson process. -/
@[expose] def cumIntensity (lam : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, lam u

/-- At time `0`, the cumulative arrival intensity vanishes. -/
@[simp]
theorem cumIntensity_zero (lam : ℝ → ℝ) : cumIntensity lam 0 = 0 := by
  simp [cumIntensity]

/-- Increment of cumulative arrival intensity over `t₀..t₁`. -/
theorem cumIntensity_sub {lam : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h₁ : IntervalIntegrable lam volume 0 t₁) (h₀ : IntervalIntegrable lam volume 0 t₀) :
    cumIntensity lam t₁ - cumIntensity lam t₀ = ∫ u in t₀..t₁, lam u :=
  (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h₀ (h₀.symm.trans h₁))).symm

/-- On `[0, 1]`, a nonnegative integrable intensity produces a monotone cumulative intensity. -/
theorem monotoneOn_cumIntensity {lam : ℝ → ℝ} (hint : IntervalIntegrable lam volume 0 1)
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam u) :
    MonotoneOn (cumIntensity lam) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha0 : IntervalIntegrable lam volume 0 a := hint.mono_set (by
    rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right ha.2)
  have hb0 : IntervalIntegrable lam volume 0 b := hint.mono_set (by
    rw [Set.uIcc_of_le hb.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hb.2)
  have hsub := cumIntensity_sub hb0 ha0
  have hint_ab : 0 ≤ ∫ u in a..b, lam u := by
    apply intervalIntegral.integral_nonneg hab
    intro u hu
    exact hnonneg u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  linarith

/-- On `[0, 1]`, a continuous strictly positive intensity yields a strictly increasing cumulative
intensity. -/
theorem strictMonoOn_cumIntensity {lam : ℝ → ℝ} (hcont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < lam u) :
    StrictMonoOn (cumIntensity lam) (Set.Icc (0 : ℝ) 1) := by
  have hint : IntervalIntegrable lam volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le zero_le_one]
  intro a ha b hb hab
  have ha0 : IntervalIntegrable lam volume 0 a := hint.mono_set (by
    rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right ha.2)
  have hb0 : IntervalIntegrable lam volume 0 b := hint.mono_set (by
    rw [Set.uIcc_of_le hb.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hb.2)
  have hsub := cumIntensity_sub hb0 ha0
  have hcont_ab : ContinuousOn lam (Set.Icc a b) :=
    hcont.mono (Set.Icc_subset_Icc ha.1 hb.2)
  have hpos_ab : 0 < ∫ u in a..b, lam u :=
    intervalIntegral.integral_pos hab hcont_ab
      (fun u hu ↦ (hpos u ⟨ha.1.trans hu.1.le, hu.2.trans hb.2⟩).le)
      ⟨a, ⟨le_rfl, hab.le⟩, hpos a ha⟩
  linarith

/-- Total cumulative arrival intensity on `[0, 1]` is strictly positive for a continuous positive
intensity. -/
theorem cumIntensity_one_pos {lam : ℝ → ℝ} (hcont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < lam u) :
    0 < cumIntensity lam 1 := by
  have hlt := strictMonoOn_cumIntensity hcont hpos ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_lt_one
  simpa using hlt

/-- Cumulative arrival intensity is continuous on `[0, 1]` whenever `lam` is integrable there. -/
theorem continuousOn_cumIntensity {lam : ℝ → ℝ} (hint : IntervalIntegrable lam volume 0 1) :
    ContinuousOn (cumIntensity lam) (Set.Icc (0 : ℝ) 1) := by
  have hint' : IntegrableOn lam (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint
  have hcont := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint'
  rw [Set.uIcc_of_le zero_le_one] at hcont
  exact hcont

/-- Normalized cumulative arrival distribution `cumIntensity lam s / cumIntensity lam 1` used to
time-change an inhomogeneous Poisson process on `[0, 1]` to a homogeneous one. -/
@[expose] def arrivalTimeDist (lam : ℝ → ℝ) (s : ℝ) : ℝ :=
  cumIntensity lam s / cumIntensity lam 1

/-- At `s = 0`, the time-change distribution evaluates to `0`. -/
@[simp]
theorem arrivalTimeDist_zero (lam : ℝ → ℝ) : arrivalTimeDist lam 0 = 0 := by
  simp [arrivalTimeDist]

/-- At `s = 1`, the time-change distribution evaluates to `1` when total intensity is nonzero. -/
theorem arrivalTimeDist_one {lam : ℝ → ℝ} (h1 : cumIntensity lam 1 ≠ 0) :
    arrivalTimeDist lam 1 = 1 :=
  div_self h1

/-- Continuity of `arrivalTimeDist lam` on `[0, 1]`. -/
theorem continuousOn_arrivalTimeDist {lam : ℝ → ℝ} (hint : IntervalIntegrable lam volume 0 1) :
    ContinuousOn (arrivalTimeDist lam) (Set.Icc (0 : ℝ) 1) :=
  (continuousOn_cumIntensity hint).div_const _

/-- Strict monotonicity of `arrivalTimeDist lam` on `[0, 1]` for a continuous positive intensity. -/
theorem strictMonoOn_arrivalTimeDist {lam : ℝ → ℝ}
    (hcont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < lam u) :
    StrictMonoOn (arrivalTimeDist lam) (Set.Icc (0 : ℝ) 1) := by
  have h1 := cumIntensity_one_pos hcont hpos
  intro a ha b hb hab
  exact div_lt_div_of_pos_right (strictMonoOn_cumIntensity hcont hpos ha hb hab) h1

/-- Values of `arrivalTimeDist lam` on `[0, 1]` lie in `[0, 1]` for a nonnegative intensity with
positive total mass. -/
theorem arrivalTimeDist_mem_Icc {lam : ℝ → ℝ} (hint : IntervalIntegrable lam volume 0 1)
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam u) (h1 : 0 < cumIntensity lam 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    arrivalTimeDist lam s ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := monotoneOn_cumIntensity hint hnonneg
  have h0s : 0 ≤ cumIntensity lam s := by
    simpa using hmono ⟨le_rfl, zero_le_one⟩ hs hs.1
  have hs1 : cumIntensity lam s ≤ cumIntensity lam 1 :=
    hmono hs ⟨zero_le_one, le_rfl⟩ hs.2
  exact ⟨div_nonneg h0s h1.le, (div_le_one h1).mpr hs1⟩

/-- Algebraic identity relating `(1 - F(t)) * Λ(1)` to `Λ(1) - Λ(t)`. -/
theorem one_sub_arrivalTimeDist_mul {lam : ℝ → ℝ} (h1 : cumIntensity lam 1 ≠ 0) (t : ℝ) :
    (1 - arrivalTimeDist lam t) * cumIntensity lam 1 = cumIntensity lam 1 - cumIntensity lam t := by
  dsimp [arrivalTimeDist]
  rw [sub_mul, one_mul, div_mul_cancel₀ _ h1]

/-- Equivalence between the time-changed stopping inequality `(1 - F(t)) * Λ(1) ≤ γ` and the
inhomogeneous stopping inequality `Λ(1) - Λ(t) ≤ γ`. -/
theorem inhomogeneous_optimal_threshold_iff {lam : ℝ → ℝ} (h1 : cumIntensity lam 1 ≠ 0)
    (t γ : ℝ) :
    (1 - arrivalTimeDist lam t) * cumIntensity lam 1 ≤ γ ↔
      cumIntensity lam 1 - cumIntensity lam t ≤ γ := by
  rw [one_sub_arrivalTimeDist_mul h1]

/-- Nonnegative time-change map on `ℝ≥0` equal to `arrivalTimeDist lam s` on `[0, 1]` and `2`
above `1`. -/
@[expose] def arrivalTimeChangeNNReal (lam : ℝ → ℝ) (s : ℝ≥0) : ℝ≥0 :=
  if (s : ℝ) ≤ 1 then Real.toNNReal (arrivalTimeDist lam (s : ℝ)) else 2

/-- For a continuous positive intensity on `[0, 1]`, `arrivalTimeChangeNNReal lam` is measurable on
`ℝ≥0`. -/
theorem measurable_arrivalTimeChangeNNReal {lam : ℝ → ℝ}
    (hcont : ContinuousOn lam (Set.Icc (0 : ℝ) 1)) :
    Measurable (arrivalTimeChangeNNReal lam) := by
  have hint : IntervalIntegrable lam volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le zero_le_one]
  have hcont_dist : ContinuousOn (arrivalTimeDist lam) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_arrivalTimeDist hint
  have hcont_clamp :
      Continuous (fun s : ℝ≥0 ↦ Real.toNNReal (arrivalTimeDist lam (min (s : ℝ) 1))) :=
    continuous_real_toNNReal.comp
      (hcont_dist.comp_continuous (NNReal.continuous_coe.min continuous_const) fun s ↦
        ⟨le_min s.coe_nonneg zero_le_one, min_le_right _ _⟩)
  have hset : MeasurableSet {s : ℝ≥0 | (s : ℝ) ≤ 1} :=
    measurableSet_le NNReal.continuous_coe.measurable measurable_const
  have heq : arrivalTimeChangeNNReal lam = fun s : ℝ≥0 ↦
      if (s : ℝ) ≤ 1 then Real.toNNReal (arrivalTimeDist lam (min (s : ℝ) 1)) else 2 := by
    ext s
    simp only [arrivalTimeChangeNNReal]
    split_ifs with h
    · rw [min_eq_left h]
    · rfl
  rw [heq]
  exact Measurable.ite hset hcont_clamp.measurable measurable_const

/-- Pushing forward a Poisson random measure on `ℝ≥0` by a measurable map `F : ℝ≥0 → ℝ≥0` yields
a Poisson random measure with pushed-forward intensity `Λ.map F`. -/
theorem isPoissonRandomMeasure_map_timeChange {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {Λ : Measure ℝ≥0} (hN : IsPoissonRandomMeasure P N Λ)
    {F : ℝ≥0 → ℝ≥0} (hF : Measurable F) :
    IsPoissonRandomMeasure P (fun ω ↦ (N ω).map F) (Λ.map F) :=
  hN.map hF

/-- Under the time change `arrivalTimeChangeNNReal lam`, the pushed-forward intensity of `(0, u]`
for `u ∈ [0, 1]` equals `Λ(1) * u`, matching a homogeneous Poisson process of rate `Λ(1)`. -/
theorem intensity_map_arrivalTimeChangeNNReal_Ioc {lam : ℝ → ℝ}
    (hmeas : Measurable lam)
    (hcont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < lam u)
    {u : ℝ≥0} (hu : (u : ℝ) ≤ 1) :
    ((nnvolume.restrict (Set.Iic (1 : ℝ≥0))).withDensity
        (fun x : ℝ≥0 ↦ ENNReal.ofReal (lam (x : ℝ)))).map
      (arrivalTimeChangeNNReal lam) (Set.Ioc 0 u) =
      ENNReal.ofReal (cumIntensity lam 1 * (u : ℝ)) := by
  have hint : IntervalIntegrable lam volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le zero_le_one]
  have h1pos : 0 < cumIntensity lam 1 := cumIntensity_one_pos hcont hpos
  have hFmeas := measurable_arrivalTimeChangeNNReal hcont
  have hstrict := strictMonoOn_arrivalTimeDist hcont hpos
  have hcontF := continuousOn_arrivalTimeDist hint
  have hivt : (u : ℝ) ∈ arrivalTimeDist lam '' Set.Icc (0 : ℝ) 1 := by
    refine intermediate_value_Icc zero_le_one hcontF ?_
    rw [arrivalTimeDist_zero, arrivalTimeDist_one h1pos.ne']
    exact ⟨u.coe_nonneg, hu⟩
  obtain ⟨s, hs, hFs⟩ := hivt
  let sNN : ℝ≥0 := ⟨s, hs.1⟩
  have hpre : arrivalTimeChangeNNReal lam ⁻¹' Set.Ioc 0 u = Set.Ioc 0 sNN := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, arrivalTimeChangeNNReal, sNN]
    by_cases hx1 : (x : ℝ) ≤ 1
    · have hxIcc : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨x.coe_nonneg, hx1⟩
      have hFx_nonneg : 0 ≤ arrivalTimeDist lam (x : ℝ) :=
        (arrivalTimeDist_mem_Icc hint (fun z hz ↦ (hpos z hz).le) h1pos hxIcc).1
      simp only [hx1, ↓reduceIte, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ hFx_nonneg, NNReal.coe_zero, ← hFs]
      constructor
      · rintro ⟨h0, hle⟩
        refine ⟨?_, ?_⟩
        · by_contra hx0
          have hx0' : (x : ℝ) = 0 := le_antisymm (not_lt.mp hx0) x.coe_nonneg
          rw [hx0', arrivalTimeDist_zero] at h0
          exact lt_irrefl 0 h0
        · by_contra hxs
          have hlt := hstrict hs hxIcc (not_le.mp hxs)
          linarith
      · rintro ⟨hx0, hxs⟩
        refine ⟨?_, hstrict.monotoneOn hxIcc hs hxs⟩
        have hlt := hstrict ⟨le_rfl, zero_le_one⟩ hxIcc hx0
        simpa using hlt
    · simp only [hx1, ↓reduceIte, ← NNReal.coe_le_coe, NNReal.coe_ofNat]
      constructor
      · rintro ⟨_, hle⟩
        linarith [show (u : ℝ) ≤ 1 from hu]
      · rintro ⟨_, hxs⟩
        have hxs' : (x : ℝ) ≤ s := by exact_mod_cast hxs
        linarith [hs.2, show (1 : ℝ) < (x : ℝ) from not_le.mp hx1]
  have hdens_meas : Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (lam (x : ℝ))) :=
    ENNReal.measurable_ofReal.comp (hmeas.comp NNReal.continuous_coe.measurable)
  rw [Measure.map_apply hFmeas measurableSet_Ioc, hpre,
    MeasureTheory.withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc (0 : ℝ≥0) sNN ∩ Set.Iic (1 : ℝ≥0) = Set.Ioc 0 sNN :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr
      (Subtype.mk_le_mk.mpr hs.2)))
  rw [hinter]
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hlin : ∫⁻ x in Set.Ioc (0 : ℝ≥0) sNN, ENNReal.ofReal (lam (x : ℝ)) ∂nnvolume =
      ∫⁻ y in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (lam y) ∂volume := by
    have hpre_coe : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) s = Set.Ioc (0 : ℝ≥0) sNN := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_lt_coe.mp h1, NNReal.coe_le_coe.mp h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_lt_coe.mpr h1, NNReal.coe_le_coe.mpr h2⟩⟩
    rw [← hpre_coe]
    change ∫⁻ x in ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) s, (ENNReal.ofReal ∘ lam) (x : ℝ) ∂nnvolume =
      ∫⁻ y in Set.Ioc (0 : ℝ) s, (ENNReal.ofReal ∘ lam) y ∂volume
    rw [← setLIntegral_map measurableSet_Ioc
      (ENNReal.measurable_ofReal.comp hmeas) hemb.measurable, map_coe_nnvolume,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun _ (h : _ ∈ Set.Ioc 0 s) ↦ h.1.le]
  rw [hlin]
  have hint_s : IntegrableOn lam (Set.Ioc (0 : ℝ) s) := by
    have hs0 : IntervalIntegrable lam volume 0 s := hint.mono_set (by
      rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right hs.2)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp hs0
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
      (hpos y ⟨hy.1.le, hy.2.trans hs.2⟩).le),
    ← intervalIntegral.integral_of_le hs.1]
  have hcum_s : ∫ y in (0 : ℝ)..s, lam y = cumIntensity lam 1 * (u : ℝ) := by
    have hdiv : cumIntensity lam s / cumIntensity lam 1 = (u : ℝ) := hFs
    dsimp [cumIntensity] at hdiv
    exact ((div_eq_iff h1pos.ne').mp hdiv).trans (mul_comm _ _)
  rw [hcum_s]

/-- Complete time-change reduction: pushing forward an inhomogeneous Poisson random measure on
`[0, 1]` with continuous positive intensity `lam` via `arrivalTimeChangeNNReal lam` yields a
Poisson random measure whose intensity on `(0, u]` for `u ∈ [0, 1]` equals `Λ(1) * u`. -/
theorem isPoissonRandomMeasure_arrivalTimeChange {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ≥0} {lam : ℝ → ℝ}
    (hmeas : Measurable lam)
    (hcont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < lam u)
    (hN : IsPoissonRandomMeasure P N
      ((nnvolume.restrict (Set.Iic (1 : ℝ≥0))).withDensity
        (fun x : ℝ≥0 ↦ ENNReal.ofReal (lam (x : ℝ))))) :
    IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (arrivalTimeChangeNNReal lam))
      (((nnvolume.restrict (Set.Iic (1 : ℝ≥0))).withDensity
          (fun x : ℝ≥0 ↦ ENNReal.ofReal (lam (x : ℝ)))).map
        (arrivalTimeChangeNNReal lam)) ∧
      ∀ {u : ℝ≥0}, (u : ℝ) ≤ 1 →
        (((nnvolume.restrict (Set.Iic (1 : ℝ≥0))).withDensity
            (fun x : ℝ≥0 ↦ ENNReal.ofReal (lam (x : ℝ)))).map
          (arrivalTimeChangeNNReal lam)) (Set.Ioc 0 u) =
          ENNReal.ofReal (cumIntensity lam 1 * (u : ℝ)) :=
  ⟨isPoissonRandomMeasure_map_timeChange hN (measurable_arrivalTimeChangeNNReal hcont),
    fun hu ↦ intensity_map_arrivalTimeChangeNNReal_Ioc hmeas hcont hpos hu⟩

/-! ### Subsection 5.1: The Poisson Process of Successes -/

/-- Instantaneous success intensity `p(t) * lam(t)` of the thinned Poisson process of successes. -/
@[expose] def successIntensity (p lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t * lam t

/-- Pointwise evaluation of `successIntensity`. -/
@[simp]
theorem successIntensity_apply (p lam : ℝ → ℝ) (t : ℝ) :
    successIntensity p lam t = p t * lam t :=
  rfl

/-- Independent thinning of a marked Poisson random measure on `X × ℝ≥0` with intensity
`Λ.prod nnvolume` by accepting marks `u ≤ ENNReal.ofReal (p x)`. -/
theorem isPoissonRandomMeasure_thinning_ofReal {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {Λ : Measure X} {M : Ω → Measure (X × ℝ≥0)}
    (hM : IsPoissonRandomMeasure P M (Λ.prod nnvolume))
    {p : X → ℝ} (hp : Measurable p) :
    IsPoissonRandomMeasure P
      (fun ω ↦ ((M ω).restrict {q | (q.2 : ℝ≥0∞) ≤ ENNReal.ofReal (p q.1)}).map Prod.fst)
      (Λ.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
  hM.acceptance_le (ENNReal.measurable_ofReal.comp hp)

/-- Thinning an inhomogeneous Poisson arrival process with density `lam` by retention probability
`p` produces a Poisson random measure of successes with intensity density
`ENNReal.ofReal (successIntensity p lam x)`. -/
theorem isPoissonRandomMeasure_thinning_inhomogeneous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℝ≥0 × ℝ≥0)} {p lam : ℝ → ℝ}
    (hp : Measurable p)
    (hlam : Measurable lam) (hlam_nonneg : ∀ t, 0 ≤ lam t)
    (hM : IsPoissonRandomMeasure P M
      ((nnvolume.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (lam (x : ℝ))).prod nnvolume)) :
    IsPoissonRandomMeasure P
      (fun ω ↦ ((M ω).restrict {q | (q.2 : ℝ≥0∞) ≤ ENNReal.ofReal (p (q.1 : ℝ))}).map Prod.fst)
      (nnvolume.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (successIntensity p lam (x : ℝ))) := by
  have hp' : Measurable (fun x : ℝ≥0 ↦ p (x : ℝ)) := hp.comp NNReal.continuous_coe.measurable
  have hlam_dens : Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (lam (x : ℝ))) :=
    ENNReal.measurable_ofReal.comp (hlam.comp NNReal.continuous_coe.measurable)
  have hp_dens : Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (p (x : ℝ))) :=
    ENNReal.measurable_ofReal.comp hp'
  have hthin := isPoissonRandomMeasure_thinning_ofReal hM hp'
  have hdens_eq :
      (nnvolume.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (lam (x : ℝ))).withDensity
        (fun x : ℝ≥0 ↦ ENNReal.ofReal (p (x : ℝ))) =
      nnvolume.withDensity fun x : ℝ≥0 ↦ ENNReal.ofReal (successIntensity p lam (x : ℝ)) := by
    rw [← MeasureTheory.withDensity_mul nnvolume hlam_dens hp_dens]
    congr 1
    ext x
    simp only [Pi.mul_apply, successIntensity_apply]
    rw [← ENNReal.ofReal_mul (hlam_nonneg (x : ℝ)), mul_comm]
  rwa [hdens_eq] at hthin

/-- Expected number of successes `m(t) = ∫ u in 0..t, successIntensity p lam u` up to time `t`. -/
@[expose] def expectedSuccesses (p lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, successIntensity p lam u

/-- Expected number of successes `M(t₀, t₁) = ∫ u in t₀..t₁, successIntensity p lam u` in the
time interval `[t₀, t₁]`. -/
@[expose] def intervalSuccesses (p lam : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ u in t₀..t₁, successIntensity p lam u

/-- At any interior point `t ∈ (0, 1)` where `successIntensity p lam` is continuous on `[0, 1]`,
the derivative of `expectedSuccesses p lam` is `successIntensity p lam t`. -/
theorem hasDerivAt_expectedSuccesses_of_mem_Ioo {p lam : ℝ → ℝ}
    (hcont : ContinuousOn (successIntensity p lam) (Set.Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (expectedSuccesses p lam) (successIntensity p lam t) t := by
  have h01 : IntervalIntegrable (successIntensity p lam) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le zero_le_one]
  have hint : IntervalIntegrable (successIntensity p lam) volume 0 t := h01.mono_set (by
    rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right ht.2.le)
  have hmeas : StronglyMeasurableAtFilter (successIntensity p lam) (𝓝 t) volume :=
    ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds ht,
      (hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- Difference formula `M(t₀, t₁) = m(t₁) - m(t₀)` for expected successes on `[t₀, t₁]`. -/
theorem intervalSuccesses_eq_sub {p lam : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h₁ : IntervalIntegrable (successIntensity p lam) volume 0 t₁)
    (h₀ : IntervalIntegrable (successIntensity p lam) volume 0 t₀) :
    intervalSuccesses p lam t₀ t₁ = expectedSuccesses p lam t₁ - expectedSuccesses p lam t₀ :=
  eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h₀ (h₀.symm.trans h₁))

/-- Optimal stopping threshold `t⋆ = max 0 (sSup {t ∈ [0, 1] | l ≤ M(t, 1)})` for selecting the
last `l`-th success in continuous time. -/
@[expose] def lastLthSuccessThreshold (p lam : ℝ → ℝ) (l : ℝ) : ℝ :=
  max 0 (sSup {t ∈ Set.Icc (0 : ℝ) 1 | l ≤ intervalSuccesses p lam t 1})

/-- Continuity of `t ↦ intervalSuccesses p lam t 1` on `[0, 1]` when `successIntensity p lam` is
continuous on `[0, 1]`. -/
theorem continuousOn_intervalSuccesses_right {p lam : ℝ → ℝ}
    (hcont : ContinuousOn (successIntensity p lam) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t ↦ intervalSuccesses p lam t 1) (Set.Icc (0 : ℝ) 1) := by
  have hint : IntervalIntegrable (successIntensity p lam) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le zero_le_one]
  have hint' : IntegrableOn (successIntensity p lam) (Set.uIcc 0 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hint
  have hprim : ContinuousOn (expectedSuccesses p lam) (Set.Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint'
    rw [Set.uIcc_of_le zero_le_one] at h
    exact h
  refine ((continuousOn_const (c := expectedSuccesses p lam 1)).sub hprim).congr fun t ht ↦ ?_
  have ht0 : IntervalIntegrable (successIntensity p lam) volume 0 t := hint.mono_set (by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right ht.2)
  exact intervalSuccesses_eq_sub hint ht0

/-- Antitonicity of `t ↦ intervalSuccesses p lam t 1` on `[0, 1]` for a continuous nonnegative
success intensity. -/
theorem antitoneOn_intervalSuccesses_right {p lam : ℝ → ℝ}
    (hcont : ContinuousOn (successIntensity p lam) (Set.Icc (0 : ℝ) 1))
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ successIntensity p lam u) :
    AntitoneOn (fun t ↦ intervalSuccesses p lam t 1) (Set.Icc (0 : ℝ) 1) := by
  have hint : IntervalIntegrable (successIntensity p lam) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le zero_le_one]
  intro a ha b hb hab
  have ha0 : IntervalIntegrable (successIntensity p lam) volume 0 a := hint.mono_set (by
    rw [Set.uIcc_of_le ha.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right ha.2)
  have hb0 : IntervalIntegrable (successIntensity p lam) volume 0 b := hint.mono_set (by
    rw [Set.uIcc_of_le hb.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right hb.2)
  have hab_int : 0 ≤ ∫ u in a..b, successIntensity p lam u := by
    apply intervalIntegral.integral_nonneg hab
    intro u hu
    exact hnonneg u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals ha0 (ha0.symm.trans hb0)
  dsimp only
  rw [intervalSuccesses_eq_sub hint hb0, intervalSuccesses_eq_sub hint ha0]
  dsimp [expectedSuccesses, successIntensity] at hab_int hadj ⊢
  linarith

/-- If the expected number of successes over `[0, 1]` is strictly less than `l`, the optimal
threshold is `0`. -/
theorem lastLthSuccessThreshold_eq_zero_of_lt {p lam : ℝ → ℝ}
    (hcont : ContinuousOn (successIntensity p lam) (Set.Icc (0 : ℝ) 1))
    (hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ successIntensity p lam u)
    {l : ℝ} (hl : intervalSuccesses p lam 0 1 < l) :
    lastLthSuccessThreshold p lam l = 0 := by
  have hant := antitoneOn_intervalSuccesses_right hcont hnonneg
  have hemp : {t ∈ Set.Icc (0 : ℝ) 1 | l ≤ intervalSuccesses p lam t 1} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro ht
    exact (hant ⟨le_rfl, zero_le_one⟩ ht ht.1).trans_lt hl
  rw [lastLthSuccessThreshold, hemp, Real.sSup_empty, max_eq_left le_rfl]

/-- When `l ≤ intervalSuccesses p lam 0 1`, the optimal threshold `lastLthSuccessThreshold p lam l`
lies in `[0, 1]`. -/
theorem lastLthSuccessThreshold_mem_Icc {p lam : ℝ → ℝ}
    {l : ℝ} (hl : l ≤ intervalSuccesses p lam 0 1) :
    lastLthSuccessThreshold p lam l ∈ Set.Icc (0 : ℝ) 1 := by
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | l ≤ intervalSuccesses p lam t 1}
  have hne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hl⟩
  have hsub : S ⊆ Set.Icc 0 1 := fun _ ht ↦ ht.1
  have hsup_mem : sSup S ∈ Set.Icc 0 1 :=
    ⟨(le_csSup (bddAbove_Icc.mono hsub) hne.some_mem).trans' (hsub hne.some_mem).1,
      csSup_le hne fun _ ht ↦ ht.1.2⟩
  have hmax : max 0 (sSup S) = sSup S := max_eq_right hsup_mem.1
  rw [lastLthSuccessThreshold, hmax]
  exact hsup_mem

/-- When `0 ≤ l ≤ intervalSuccesses p lam 0 1` and `successIntensity p lam` is continuous on
`[0, 1]`, the expected number of remaining successes from the optimal threshold equals `l`. -/
theorem intervalSuccesses_lastLthSuccessThreshold {p lam : ℝ → ℝ}
    (hcont : ContinuousOn (successIntensity p lam) (Set.Icc (0 : ℝ) 1))
    {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l ≤ intervalSuccesses p lam 0 1) :
    intervalSuccesses p lam (lastLthSuccessThreshold p lam l) 1 = l := by
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | l ≤ intervalSuccesses p lam t 1}
  have hne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hl₁⟩
  have hcontM := continuousOn_intervalSuccesses_right hcont
  have hclosed : IsClosed S :=
    hcontM.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed fun _ ht ↦ ht.1
  have hmem : sSup S ∈ S := hcomp.sSup_mem hne
  have hmax : lastLthSuccessThreshold p lam l = sSup S := max_eq_right hmem.1.1
  rw [hmax]
  by_cases h1 : sSup S = 1
  · have hM1 : intervalSuccesses p lam 1 1 = 0 := by simp [intervalSuccesses]
    have hle0 : l ≤ 0 := by simpa [h1, hM1] using hmem.2
    rw [h1, hM1]
    linarith
  · have hlt1 : sSup S < 1 := lt_of_le_of_ne hmem.1.2 h1
    refine le_antisymm ?_ hmem.2
    by_contra hgt
    have hgt' : l < intervalSuccesses p lam (sSup S) 1 := not_le.mp hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hcontM (sSup S) hmem.1) (intervalSuccesses p lam (sSup S) 1 - l) (sub_pos.mpr hgt')
    set t' : ℝ := min 1 (sSup S + δ / 2)
    have ht'_gt : sSup S < t' := lt_min hlt1 (by linarith)
    have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨hmem.1.1.trans ht'_gt.le, min_le_left _ _⟩
    have hdist : dist t' (sSup S) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
      have : t' ≤ sSup S + δ / 2 := min_le_right _ _
      linarith
    have hdiff := hball ht'_Icc hdist
    rw [Real.dist_eq] at hdiff
    have hlt_sub : intervalSuccesses p lam (sSup S) 1 - intervalSuccesses p lam t' 1 <
        intervalSuccesses p lam (sSup S) 1 - l := by
      have h1' := (neg_le_abs _).trans_lt hdiff
      rwa [neg_sub] at h1'
    have ht'_mem : t' ∈ S := ⟨ht'_Icc, by linarith⟩
    have hsubS : S ⊆ Set.Icc 0 1 := fun _ hx ↦ hx.1
    exact not_lt_of_ge (le_csSup (bddAbove_Icc.mono hsubS) ht'_mem) ht'_gt

/-! ### Continuous-Time Bruss Optimal Winning Probability -/

/-- Poisson probability `exp (-m) * m ^ l / l!` of observing `l` successes when the expected
number of remaining successes is `m`. -/
@[expose] def poissonWinProb (m : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-m) * m ^ l / (l ! : ℝ)

/-- For `0 ≤ m`, `poissonWinProb m l` agrees with the real mass of `{l}` under
`ProbabilityTheory.poissonMeasure (Real.toNNReal m)`. -/
theorem poissonWinProb_eq_poissonMeasure_real {m : ℝ} (hm : 0 ≤ m) (l : ℕ) :
    poissonWinProb m l = (ProbabilityTheory.poissonMeasure (Real.toNNReal m) {l}).toReal := by
  rw [ProbabilityTheory.poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
    Real.coe_toNNReal _ hm, poissonWinProb]

/-- For `l ≥ 1`, `poissonWinProb m l` is maximized over `m ≥ 0` at `m = l`. -/
theorem poissonWinProb_le_self {l : ℕ} (hl : 1 ≤ l) {m : ℝ} (hm : 0 ≤ m) :
    poissonWinProb m l ≤ poissonWinProb (l : ℝ) l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hl)
  have hfac_pos : (0 : ℝ) < (l ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  by_cases hm0 : m = 0
  · subst hm0
    have hl0 : l ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hl)
    simp only [poissonWinProb, zero_pow hl0, mul_zero, zero_div]
    positivity
  · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hlog : Real.log (m / (l : ℝ)) ≤ m / (l : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hl_pos)
    have hmul : (l : ℝ) * Real.log (m / (l : ℝ)) ≤ m - (l : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog hl_pos.le
      rwa [mul_sub, mul_div_cancel₀ _ hl_pos.ne', mul_one] at this
    have hexp : Real.exp ((l : ℝ) - m) * (m / (l : ℝ)) ^ l ≤ 1 := by
      have hexp' : Real.exp ((l : ℝ) - m + (l : ℝ) * Real.log (m / (l : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hm_pos hl_pos)] at hexp'
    have hratio : Real.exp (-m) * m ^ l =
        (Real.exp ((l : ℝ) - m) * (m / (l : ℝ)) ^ l) * (Real.exp (-(l : ℝ)) * (l : ℝ) ^ l) := by
      calc Real.exp (-m) * m ^ l
          = Real.exp ((l : ℝ) - m + -(l : ℝ)) * ((m / (l : ℝ)) ^ l * (l : ℝ) ^ l) := by
            congr 1
            · ring_nf
            · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero l hl_pos.ne')]
        _ = (Real.exp ((l : ℝ) - m) * (m / (l : ℝ)) ^ l) * (Real.exp (-(l : ℝ)) * (l : ℝ) ^ l) := by
            rw [Real.exp_add]
            ring
    dsimp [poissonWinProb]
    rw [hratio]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) hexp) hfac_pos.le

/-- Strict uniqueness of the maximizer `m = l` for `l ≥ 1` and `m ≥ 0`. -/
theorem poissonWinProb_lt_self {l : ℕ} (hl : 1 ≤ l) {m : ℝ} (hm : 0 ≤ m) (hne : m ≠ (l : ℝ)) :
    poissonWinProb m l < poissonWinProb (l : ℝ) l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hl)
  have hfac_pos : (0 : ℝ) < (l ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  by_cases hm0 : m = 0
  · subst hm0
    have hl0 : l ≠ 0 := Nat.ne_of_gt (Nat.succ_le_iff.mp hl)
    simp only [poissonWinProb, zero_pow hl0, mul_zero, zero_div]
    positivity
  · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hdiv_ne : m / (l : ℝ) ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hl_pos.ne').mp h1)
    have hlog : Real.log (m / (l : ℝ)) < m / (l : ℝ) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hm_pos hl_pos) hdiv_ne
    have hmul : (l : ℝ) * Real.log (m / (l : ℝ)) < m - (l : ℝ) := by
      have := mul_lt_mul_of_pos_left hlog hl_pos
      rwa [mul_sub, mul_div_cancel₀ _ hl_pos.ne', mul_one] at this
    have hexp : Real.exp ((l : ℝ) - m) * (m / (l : ℝ)) ^ l < 1 := by
      have hexp' : Real.exp ((l : ℝ) - m + (l : ℝ) * Real.log (m / (l : ℝ))) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith
      rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hm_pos hl_pos)] at hexp'
    have hratio : Real.exp (-m) * m ^ l =
        (Real.exp ((l : ℝ) - m) * (m / (l : ℝ)) ^ l) * (Real.exp (-(l : ℝ)) * (l : ℝ) ^ l) := by
      calc Real.exp (-m) * m ^ l
          = Real.exp ((l : ℝ) - m + -(l : ℝ)) * ((m / (l : ℝ)) ^ l * (l : ℝ) ^ l) := by
            congr 1
            · ring_nf
            · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero l hl_pos.ne')]
        _ = (Real.exp ((l : ℝ) - m) * (m / (l : ℝ)) ^ l) * (Real.exp (-(l : ℝ)) * (l : ℝ) ^ l) := by
            rw [Real.exp_add]
            ring
    dsimp [poissonWinProb]
    rw [hratio]
    exact div_lt_div_of_pos_right
      (mul_lt_of_lt_one_left (by positivity) hexp) hfac_pos

/-- For `l = 1`, the optimal continuous-time winning probability equals `exp (-1)`. -/
theorem poissonWinProb_one_self : poissonWinProb 1 1 = Real.exp (-1) := by
  simp [poissonWinProb]

/-! ### Scaling-Limit Example: Continuous-Time Karamata–Stirling Profile -/

/-- Continuous-time scaling limit `kappa / (kappa + t)` of the Karamata–Stirling profile. -/
@[expose] def karamataStirlingScalingLimit (kappa t : ℝ) : ℝ :=
  kappa / (kappa + t)

/-- If `theta n / n → kappa` (`0 < kappa`) and `(k n - 1) / n → t` (`0 ≤ t`), then the discrete
Karamata–Stirling probability `theta n / (theta n + k n - 1)` converges to `kappa / (kappa + t)`. -/
theorem tendsto_karamataStirling_scaling {theta : ℕ → ℝ} {k : ℕ → ℕ} {kappa t : ℝ}
    (hkappa : 0 < kappa) (ht : 0 ≤ t)
    (htheta : Filter.Tendsto (fun n : ℕ ↦ theta n / (n : ℝ)) Filter.atTop (nhds kappa))
    (hk : Filter.Tendsto (fun n : ℕ ↦ ((k n : ℝ) - 1) / (n : ℝ)) Filter.atTop (nhds t)) :
    Filter.Tendsto (fun n : ℕ ↦ theta n / (theta n + (k n : ℝ) - 1)) Filter.atTop
      (nhds (karamataStirlingScalingLimit kappa t)) := by
  have hden_lim : Filter.Tendsto
      (fun n : ℕ ↦ theta n / (n : ℝ) + ((k n : ℝ) - 1) / (n : ℝ)) Filter.atTop
      (nhds (kappa + t)) :=
    htheta.add hk
  have hkt_ne : kappa + t ≠ 0 := by linarith
  have hdiv := htheta.div hden_lim hkt_ne
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  calc theta n / (n : ℝ) / (theta n / (n : ℝ) + ((k n : ℝ) - 1) / (n : ℝ))
      = (theta n / (n : ℝ)) / ((theta n + (k n : ℝ) - 1) / (n : ℝ)) := by
        congr 1; ring
    _ = theta n / (theta n + (k n : ℝ) - 1) :=
        div_div_div_cancel_right₀ hn_ne _ _

/-- Power-law arrival intensity `(t + kappa) ^ alpha`. -/
@[expose] def powerArrivalIntensity (kappa alpha t : ℝ) : ℝ :=
  (t + kappa) ^ alpha

/-- Combined power-law success intensity `kappa * (t + kappa) ^ (alpha - 1)`. -/
@[expose] def powerSuccessIntensity (kappa alpha t : ℝ) : ℝ :=
  kappa * (t + kappa) ^ (alpha - 1)

/-- Whenever `0 < t + kappa`, the product of `karamataStirlingScalingLimit kappa t` and
`powerArrivalIntensity kappa alpha t` equals `powerSuccessIntensity kappa alpha t`. -/
theorem successIntensity_karamataStirling_power_of_pos {kappa alpha t : ℝ} (hpos : 0 < t + kappa) :
    successIntensity (karamataStirlingScalingLimit kappa) (powerArrivalIntensity kappa alpha) t =
      powerSuccessIntensity kappa alpha t := by
  dsimp [successIntensity, karamataStirlingScalingLimit, powerArrivalIntensity,
    powerSuccessIntensity]
  have hinv : (kappa + t)⁻¹ = (t + kappa) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, add_comm]
  calc kappa / (kappa + t) * (t + kappa) ^ alpha
      = kappa * ((kappa + t)⁻¹ * (t + kappa) ^ alpha) := by ring
    _ = kappa * ((t + kappa) ^ (-1 : ℝ) * (t + kappa) ^ alpha) := by rw [hinv]
    _ = kappa * (t + kappa) ^ (alpha - 1) := by
        rw [← Real.rpow_add hpos]
        congr 2; ring

/-- For `0 < kappa` and `0 ≤ t`, the product of `karamataStirlingScalingLimit kappa t` and
`powerArrivalIntensity kappa alpha t` equals `powerSuccessIntensity kappa alpha t`. -/
theorem successIntensity_karamataStirling_power {kappa alpha t : ℝ} (hkappa : 0 < kappa)
    (ht : 0 ≤ t) :
    successIntensity (karamataStirlingScalingLimit kappa) (powerArrivalIntensity kappa alpha) t =
      powerSuccessIntensity kappa alpha t :=
  successIntensity_karamataStirling_power_of_pos (by linarith)

/-- Expected number of successes on `[t₀, t₁]` for `alpha = 0`, given by
`kappa * log ((t₁ + kappa) / (t₀ + kappa))`. -/
theorem intervalSuccesses_power_zero {kappa t₀ t₁ : ℝ} (hkappa : 0 < kappa) (ht₀ : 0 ≤ t₀)
    (ht₁ : 0 ≤ t₁) :
    intervalSuccesses (karamataStirlingScalingLimit kappa) (powerArrivalIntensity kappa 0) t₀ t₁ =
      kappa * Real.log ((t₁ + kappa) / (t₀ + kappa)) := by
  have hderiv : ∀ u ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun x ↦ kappa * Real.log (x + kappa))
        (successIntensity (karamataStirlingScalingLimit kappa) (powerArrivalIntensity kappa 0) u)
        u := by
    intro u hu
    have hu0 : 0 ≤ u := (le_min ht₀ ht₁).trans hu.1
    have hpos : 0 < u + kappa := by linarith
    have hd := ((hasDerivAt_id' u).add_const kappa).log hpos.ne'
    convert hd.const_mul kappa using 1
    dsimp [successIntensity, karamataStirlingScalingLimit, powerArrivalIntensity]
    rw [Real.rpow_zero, mul_one, add_comm]
    ring
  have hint : IntervalIntegrable
      (successIntensity (karamataStirlingScalingLimit kappa) (powerArrivalIntensity kappa 0))
      volume t₀ t₁ := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 ≤ u := (le_min ht₀ ht₁).trans hu.1
    have hpos : 0 < kappa + u := by linarith
    have hcont_den : ContinuousAt (fun x ↦ kappa + x) u :=
      (continuous_const.add continuous_id).continuousAt
    have hcont_pow : ContinuousAt (fun x ↦ (x + kappa) ^ (0 : ℝ)) u := by
      simp [continuousAt_const]
    exact ((continuousAt_const.div hcont_den hpos.ne').mul hcont_pow).continuousWithinAt
  rw [intervalSuccesses, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    ← mul_sub, Real.log_div (by linarith) (by linarith)]

private theorem max_zero_sSup_Icc_le {c : ℝ} (hc1 : c < 1) :
    max 0 (sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ c}) = max 0 c := by
  by_cases hc0 : c < 0
  · have hemp : {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ c} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro ⟨⟨h0, _⟩, hle⟩; linarith
    rw [hemp, Real.sSup_empty, max_eq_left le_rfl, max_eq_left hc0.le]
  · push Not at hc0
    have hIcc : {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ c} = Set.Icc 0 c := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, hle⟩ ↦ ⟨⟨h0, hle.trans hc1.le⟩, hle⟩⟩
    rw [hIcc, csSup_Icc hc0]

/-- Optimal threshold for selecting the last `l`-th success in the `alpha = 0` power-law model. -/
theorem lastLthSuccessThreshold_power_zero {kappa l : ℝ} (hkappa : 0 < kappa) (hl : 0 < l) :
    lastLthSuccessThreshold (karamataStirlingScalingLimit kappa) (powerArrivalIntensity kappa 0) l =
      max 0 ((kappa + 1) * Real.exp (-l / kappa) - kappa) := by
  set t_cand : ℝ := (kappa + 1) * Real.exp (-l / kappa) - kappa
  have hexp_lt : Real.exp (-l / kappa) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hl) hkappa)
  have hcand_lt1 : t_cand < 1 := by
    dsimp [t_cand]
    nlinarith
  have hiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      l ≤ intervalSuccesses (karamataStirlingScalingLimit kappa)
        (powerArrivalIntensity kappa 0) t 1 ↔ t ≤ t_cand := by
    intro t ht
    rw [intervalSuccesses_power_zero hkappa ht.1 zero_le_one]
    have ht_pos : 0 < t + kappa := by linarith [ht.1]
    have h1_pos : 0 < 1 + kappa := by linarith
    have hdiv_pos : 0 < (1 + kappa) / (t + kappa) := div_pos h1_pos ht_pos
    rw [← div_le_iff₀' hkappa, Real.le_log_iff_exp_le hdiv_pos, le_div_iff₀ ht_pos]
    have hexp_cancel1 : Real.exp (l / kappa) * Real.exp (-l / kappa) = 1 := by
      rw [← Real.exp_add]
      have : l / kappa + -l / kappa = 0 := by ring
      rw [this, Real.exp_zero]
    have hexp_cancel2 : Real.exp (-l / kappa) * Real.exp (l / kappa) = 1 := by
      rw [mul_comm, hexp_cancel1]
    constructor
    · intro hle
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-l / kappa)).le
      have hmul' : t + kappa ≤ (1 + kappa) * Real.exp (-l / kappa) := by
        calc t + kappa = (Real.exp (l / kappa) * Real.exp (-l / kappa)) * (t + kappa) := by
              rw [hexp_cancel1, one_mul]
          _ = Real.exp (l / kappa) * (t + kappa) * Real.exp (-l / kappa) := by ring
          _ ≤ (1 + kappa) * Real.exp (-l / kappa) := hmul
      dsimp [t_cand]
      linarith
    · intro hle
      have hle' : t + kappa ≤ (1 + kappa) * Real.exp (-l / kappa) := by
        dsimp [t_cand] at hle; linarith
      have hmul := mul_le_mul_of_nonneg_right hle' (Real.exp_pos (l / kappa)).le
      calc Real.exp (l / kappa) * (t + kappa)
          = (t + kappa) * Real.exp (l / kappa) := by ring
        _ ≤ (1 + kappa) * Real.exp (-l / kappa) * Real.exp (l / kappa) := hmul
        _ = (1 + kappa) * (Real.exp (-l / kappa) * Real.exp (l / kappa)) := by ring
        _ = 1 + kappa := by rw [hexp_cancel2, mul_one]
  have hset : {t ∈ Set.Icc (0 : ℝ) 1 |
      l ≤ intervalSuccesses (karamataStirlingScalingLimit kappa)
        (powerArrivalIntensity kappa 0) t 1} =
      {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ t_cand} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨ht, hM⟩ ↦ ⟨ht, (hiff t ht).mp hM⟩, fun ⟨ht, hle⟩ ↦ ⟨ht, (hiff t ht).mpr hle⟩⟩
  rw [lastLthSuccessThreshold, hset]
  exact max_zero_sSup_Icc_le hcand_lt1

/-- Explicit Poisson probability of `l` arrivals in `(t, 1]` for the `alpha = 0` power-law model. -/
theorem poissonWinProb_power_zero {kappa t : ℝ} (hkappa : 0 < kappa) (ht : 0 ≤ t) (l : ℕ) :
    poissonWinProb (intervalSuccesses (karamataStirlingScalingLimit kappa)
      (powerArrivalIntensity kappa 0) t 1) l =
      (1 / (l ! : ℝ)) * (-kappa * Real.log ((t + kappa) / (1 + kappa))) ^ l *
        ((t + kappa) / (1 + kappa)) ^ kappa := by
  have ht_pos : 0 < t + kappa := by linarith
  have h1_pos : 0 < 1 + kappa := by linarith
  have hq_pos : 0 < (t + kappa) / (1 + kappa) := div_pos ht_pos h1_pos
  have hinv_q : (1 + kappa) / (t + kappa) = ((t + kappa) / (1 + kappa))⁻¹ :=
    (inv_div _ _).symm
  rw [intervalSuccesses_power_zero hkappa ht zero_le_one, hinv_q, Real.log_inv]
  have hm_eq : kappa * -Real.log ((t + kappa) / (1 + kappa)) =
      -kappa * Real.log ((t + kappa) / (1 + kappa)) := by ring
  rw [poissonWinProb, hm_eq]
  have hexp_rpow : Real.exp (-(-kappa * Real.log ((t + kappa) / (1 + kappa)))) =
      ((t + kappa) / (1 + kappa)) ^ kappa := by
    rw [Real.rpow_def_of_pos hq_pos]
    congr 1; ring
  rw [hexp_rpow]
  ring

/-- Evaluating `poissonWinProb` at the `alpha = 0` threshold
`(kappa + 1) * exp (-l / kappa) - kappa` yields `exp (-l) * l ^ l / l!`. -/
theorem poissonWinProb_power_zero_at_threshold {kappa : ℝ} (hkappa : 0 < kappa) (l : ℕ)
    (ht : 0 ≤ (kappa + 1) * Real.exp (-(l : ℝ) / kappa) - kappa) :
    poissonWinProb (intervalSuccesses (karamataStirlingScalingLimit kappa)
      (powerArrivalIntensity kappa 0)
      ((kappa + 1) * Real.exp (-(l : ℝ) / kappa) - kappa) 1) l =
      poissonWinProb (l : ℝ) l := by
  rw [intervalSuccesses_power_zero hkappa ht zero_le_one]
  have hadd : (kappa + 1) * Real.exp (-(l : ℝ) / kappa) - kappa + kappa =
      (1 + kappa) * Real.exp (-(l : ℝ) / kappa) := by ring
  have h1_ne : (1 + kappa) ≠ 0 := by linarith
  have hdiv : (1 + kappa) / ((1 + kappa) * Real.exp (-(l : ℝ) / kappa)) =
      Real.exp ((l : ℝ) / kappa) := by
    rw [div_mul_eq_div_div, div_self h1_ne, one_div, ← Real.exp_neg, neg_div, neg_neg]
  rw [hadd, hdiv, Real.log_exp, mul_div_cancel₀ _ hkappa.ne']

/-- For `l = 1`, evaluating `poissonWinProb` at the `alpha = 0` threshold yields `exp (-1)`. -/
theorem poissonWinProb_power_zero_at_threshold_one {kappa : ℝ} (hkappa : 0 < kappa)
    (ht : 0 ≤ (kappa + 1) * Real.exp (-1 / kappa) - kappa) :
    poissonWinProb (intervalSuccesses (karamataStirlingScalingLimit kappa)
      (powerArrivalIntensity kappa 0)
      ((kappa + 1) * Real.exp (-1 / kappa) - kappa) 1) 1 =
      Real.exp (-1) := by
  have h := poissonWinProb_power_zero_at_threshold hkappa 1 (by simpa using ht)
  simpa [poissonWinProb_one_self] using h

/-- Expected number of successes on `[t₀, t₁]` for `alpha ≠ 0`. -/
theorem intervalSuccesses_power_ne_zero {kappa alpha t₀ t₁ : ℝ} (hkappa : 0 < kappa)
    (halpha : alpha ≠ 0) (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) :
    intervalSuccesses (karamataStirlingScalingLimit kappa)
      (powerArrivalIntensity kappa alpha) t₀ t₁ =
      (kappa / alpha) * ((t₁ + kappa) ^ alpha - (t₀ + kappa) ^ alpha) := by
  have hderiv : ∀ u ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun x ↦ (kappa / alpha) * (x + kappa) ^ alpha)
        (successIntensity (karamataStirlingScalingLimit kappa)
          (powerArrivalIntensity kappa alpha) u) u := by
    intro u hu
    have hu0 : 0 ≤ u := (le_min ht₀ ht₁).trans hu.1
    have hpos : 0 < u + kappa := by linarith
    have hd_base : HasDerivAt (fun x ↦ x + kappa) 1 u := (hasDerivAt_id' u).add_const kappa
    have hd_pow : HasDerivAt (fun x ↦ (x + kappa) ^ alpha)
        (1 * alpha * (u + kappa) ^ (alpha - 1)) u :=
      hd_base.rpow_const (Or.inl hpos.ne')
    convert hd_pow.const_mul (kappa / alpha) using 1
    rw [successIntensity_karamataStirling_power hkappa hu0]
    dsimp [powerSuccessIntensity]
    field_simp [halpha]
  have hint : IntervalIntegrable
      (successIntensity (karamataStirlingScalingLimit kappa) (powerArrivalIntensity kappa alpha))
      volume t₀ t₁ := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 ≤ u := (le_min ht₀ ht₁).trans hu.1
    have hpos : 0 < u + kappa := by linarith
    have hcont_base : ContinuousAt (fun x ↦ x + kappa) u :=
      (continuous_id.add continuous_const).continuousAt
    have hcont_pow : ContinuousAt (fun x ↦ (x + kappa) ^ (alpha - 1)) u :=
      hcont_base.rpow_const (Or.inl hpos.ne')
    have heq : successIntensity (karamataStirlingScalingLimit kappa)
        (powerArrivalIntensity kappa alpha) =ᶠ[𝓝 u] powerSuccessIntensity kappa alpha := by
      filter_upwards [Ioi_mem_nhds (show -kappa < u by linarith)] with x hx
      exact successIntensity_karamataStirling_power_of_pos (by linarith [Set.mem_Ioi.mp hx])
    exact ((continuousAt_const.mul hcont_pow).congr_of_eventuallyEq heq).continuousWithinAt
  rw [intervalSuccesses, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_sub]

/-- Optimal threshold for selecting the last `l`-th success in the `alpha ≠ 0` power-law model. -/
theorem lastLthSuccessThreshold_power_ne_zero {kappa alpha l : ℝ} (hkappa : 0 < kappa)
    (halpha : alpha ≠ 0) (hl : 0 < l) (hpos : alpha * l / kappa < (1 + kappa) ^ alpha) :
    lastLthSuccessThreshold (karamataStirlingScalingLimit kappa)
      (powerArrivalIntensity kappa alpha) l =
      max 0 (((1 + kappa) ^ alpha - alpha * l / kappa) ^ (1 / alpha) - kappa) := by
  set B : ℝ := (1 + kappa) ^ alpha - alpha * l / kappa
  set t_cand : ℝ := B ^ (1 / alpha) - kappa
  have hB_pos : 0 < B := sub_pos.mpr hpos
  have h1_pos : 0 < 1 + kappa := by linarith
  have h1_rpow_pos : 0 < (1 + kappa) ^ alpha := Real.rpow_pos_of_pos h1_pos alpha
  have hcand_lt1 : t_cand < 1 := by
    have hpow_lt : B ^ (1 / alpha) < 1 + kappa := by
      rcases lt_trichotomy alpha 0 with ha_neg | rfl | ha_pos
      · have hB_gt : (1 + kappa) ^ alpha < B := by
          have : alpha * l / kappa < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha_neg hl) hkappa
          dsimp [B]; linarith
        have hlt := Real.rpow_lt_rpow_of_neg h1_rpow_pos hB_gt (one_div_neg.mpr ha_neg)
        rw [one_div alpha] at hlt ⊢
        rwa [Real.rpow_rpow_inv h1_pos.le halpha] at hlt
      · exact False.elim (halpha rfl)
      · have hB_lt : B < (1 + kappa) ^ alpha := by
          have : 0 < alpha * l / kappa := div_pos (mul_pos ha_pos hl) hkappa
          dsimp [B]; linarith
        have hlt := Real.rpow_lt_rpow hB_pos.le hB_lt (one_div_pos.mpr ha_pos)
        rw [one_div alpha] at hlt ⊢
        rwa [Real.rpow_rpow_inv h1_pos.le halpha] at hlt
    dsimp [t_cand]; linarith
  have hiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      l ≤ intervalSuccesses (karamataStirlingScalingLimit kappa)
        (powerArrivalIntensity kappa alpha) t 1 ↔ t ≤ t_cand := by
    intro t ht
    rw [intervalSuccesses_power_ne_zero hkappa halpha ht.1 zero_le_one]
    have ht_pos : 0 < t + kappa := by linarith [ht.1]
    have ht_rpow_pos : 0 < (t + kappa) ^ alpha := Real.rpow_pos_of_pos ht_pos alpha
    rcases lt_trichotomy alpha 0 with ha_neg | rfl | ha_pos
    · have hsub_iff : l ≤ (kappa / alpha) * ((1 + kappa) ^ alpha - (t + kappa) ^ alpha) ↔
          B ≤ (t + kappa) ^ alpha := by
        have hneg_ak : alpha / kappa < 0 := div_neg_of_neg_of_pos ha_neg hkappa
        constructor
        · intro hle
          have hmul := mul_le_mul_of_nonpos_left hle hneg_ak.le
          have hlhs : (alpha / kappa) * l = alpha * l / kappa := by ring
          have hrhs :
              (alpha / kappa) * ((kappa / alpha) * ((1 + kappa) ^ alpha - (t + kappa) ^ alpha)) =
                (1 + kappa) ^ alpha - (t + kappa) ^ alpha := by
            field_simp [hkappa.ne', halpha]
          rw [hlhs, hrhs] at hmul
          dsimp [B]; linarith
        · intro hle
          have hle' : (1 + kappa) ^ alpha - (t + kappa) ^ alpha ≤ alpha * l / kappa := by
            dsimp [B] at hle; linarith
          have hmul := mul_le_mul_of_nonpos_left hle' (div_neg_of_pos_of_neg hkappa ha_neg).le
          have hrhs : (kappa / alpha) * (alpha * l / kappa) = l := by
            field_simp [hkappa.ne', halpha]
          rwa [hrhs] at hmul
      rw [hsub_iff]
      constructor
      · intro hle
        have hr := Real.rpow_le_rpow_of_nonpos hB_pos hle (one_div_neg.mpr ha_neg).le
        rw [one_div alpha] at hr
        rw [Real.rpow_rpow_inv ht_pos.le halpha] at hr
        dsimp [t_cand]; rw [one_div alpha]; linarith
      · intro hle
        have hle' : t + kappa ≤ B ^ (1 / alpha) := by dsimp [t_cand] at hle; linarith
        have hr := Real.rpow_le_rpow_of_nonpos ht_pos hle' ha_neg.le
        rw [one_div alpha] at hr
        rwa [Real.rpow_inv_rpow hB_pos.le halpha] at hr
    · exact False.elim (halpha rfl)
    · have hka_pos : 0 < kappa / alpha := div_pos hkappa ha_pos
      have hdiv_eq : l / (kappa / alpha) = alpha * l / kappa := by
        field_simp [hkappa.ne', halpha]
      have hsub_iff : l ≤ (kappa / alpha) * ((1 + kappa) ^ alpha - (t + kappa) ^ alpha) ↔
          (t + kappa) ^ alpha ≤ B := by
        rw [← div_le_iff₀' hka_pos, hdiv_eq]
        dsimp [B]; constructor <;> intro h <;> linarith
      rw [hsub_iff]
      constructor
      · intro hle
        have hr := Real.rpow_le_rpow ht_rpow_pos.le hle (one_div_pos.mpr ha_pos).le
        rw [one_div alpha] at hr
        rw [Real.rpow_rpow_inv ht_pos.le halpha] at hr
        dsimp [t_cand]; rw [one_div alpha]; linarith
      · intro hle
        have hle' : t + kappa ≤ B ^ (1 / alpha) := by dsimp [t_cand] at hle; linarith
        have hr := Real.rpow_le_rpow ht_pos.le hle' ha_pos.le
        rw [one_div alpha] at hr
        rwa [Real.rpow_inv_rpow hB_pos.le halpha] at hr
  have hset : {t ∈ Set.Icc (0 : ℝ) 1 |
      l ≤ intervalSuccesses (karamataStirlingScalingLimit kappa)
        (powerArrivalIntensity kappa alpha) t 1} =
      {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ t_cand} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨ht, hM⟩ ↦ ⟨ht, (hiff t ht).mp hM⟩, fun ⟨ht, hle⟩ ↦ ⟨ht, (hiff t ht).mpr hle⟩⟩
  rw [lastLthSuccessThreshold, hset]
  exact max_zero_sSup_Icc_le hcand_lt1

/-- Evaluating `poissonWinProb` at the `alpha ≠ 0` threshold
`((1 + kappa) ^ alpha - alpha * l / kappa) ^ (1 / alpha) - kappa` yields `exp (-l) * l ^ l / l!`. -/
theorem poissonWinProb_power_ne_zero_at_threshold {kappa alpha : ℝ} (hkappa : 0 < kappa)
    (halpha : alpha ≠ 0) (l : ℕ) (hpos : alpha * (l : ℝ) / kappa < (1 + kappa) ^ alpha)
    (ht : 0 ≤ ((1 + kappa) ^ alpha - alpha * (l : ℝ) / kappa) ^ (1 / alpha) - kappa) :
    poissonWinProb (intervalSuccesses (karamataStirlingScalingLimit kappa)
      (powerArrivalIntensity kappa alpha)
      (((1 + kappa) ^ alpha - alpha * (l : ℝ) / kappa) ^ (1 / alpha) - kappa) 1) l =
      poissonWinProb (l : ℝ) l := by
  have hB_pos : 0 < (1 + kappa) ^ alpha - alpha * (l : ℝ) / kappa := sub_pos.mpr hpos
  rw [intervalSuccesses_power_ne_zero hkappa halpha ht zero_le_one]
  have hadd : ((1 + kappa) ^ alpha - alpha * (l : ℝ) / kappa) ^ (1 / alpha) - kappa + kappa =
      ((1 + kappa) ^ alpha - alpha * (l : ℝ) / kappa) ^ (1 / alpha) := by ring
  rw [hadd, one_div alpha, Real.rpow_inv_rpow hB_pos.le halpha]
  have hcalc : (kappa / alpha) *
      ((1 + kappa) ^ alpha - ((1 + kappa) ^ alpha - alpha * (l : ℝ) / kappa)) = (l : ℝ) := by
    field_simp [hkappa.ne', halpha]
    ring
  rw [hcalc]

end Papers.arxiv_2406_15616
