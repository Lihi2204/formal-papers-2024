/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Camper, "A Szeg\H{o} Limit Theorem
   for Radially-Compressed Toeplitz Operators", arXiv:2412.00612v1,
   https://arxiv.org/abs/2412.00612. Original paper copyright (c) 2024 Trevor Camper, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Radial Moment Weights and Boundary-Escaping Probability Measures

This module formalizes the radial moment weight structure `RadialMomentWeight` on `(0, R)` for
`0 < R ≤ ∞`, the induced radial probability measures `dμ_n(r) = c_{2n+1}⁻¹ r^{2n+1} dμ(r)`, and
the boundary-concentration and Cesàro weak-limit results of Section 2.

## Main declarations

- `Papers.arxiv_2412_00612.radialSet`: the open interval `(0, R)` in `ℝ` for `R : ℝ≥0∞`.
- `Papers.arxiv_2412_00612.radialFilter`: the left-hand boundary filter `r → R⁻` on `ℝ`.
- `Papers.arxiv_2412_00612.RadialMomentWeight`: radial weight density `μ` on `(0, R)` with
  positive moment sequence `c_n = ∫_0^R r^n μ(r) dr`, monotonic ratios `c_{n+1}/c_n → R`, and
  full support `[0, R]`.
- `Papers.arxiv_2412_00612.RadialMomentWeight.radialProbMeasure`: the probability measure
  `dμ_n(r) = (1 / c_{2n+1}) r^{2n+1} μ(r) dr` on `(0, R)`.
- `Papers.arxiv_2412_00612.RadialMomentWeight.tendsto_radialProbMeasure_Iio_zero`: mass
  concentration near `R`, `μ_n((-∞, R̃)) → 0` for every `R̃ < R`.
- `Papers.arxiv_2412_00612.RadialMomentWeight.HasMomentRatioLimit`: the asymptotic condition
  `c_{2ℓ+m+1} / (√c_{2ℓ+2m+1} √c_{2ℓ+1}) → 1` as `ℓ → ∞`, proved automatically when `R < ∞`.
- `Papers.arxiv_2412_00612.RadialMomentWeight.tendsto_integral_radialProbMeasure`: weak
  convergence `∫_0^R σ(r) dμ_n(r) → L` for bounded measurable `σ` with `σ(r) → L` as `r → R⁻`.
- `Papers.arxiv_2412_00612.RadialMomentWeight.tendsto_cesaro_integral_radialProbMeasure`:
  Cesàro average convergence `(N + 1)⁻¹ ∑_{n=0}^N ∫_0^R σ(r) dμ_n(r) → L`.
- `Papers.arxiv_2412_00612.HasRadialLimit`: radial limit predicate `σ(r e^{iθ}) → σ̃(θ)` as
  `r → R⁻` and `L¹`-convergence of radial slices.

## Source correspondence

- `main.tex` (`arXiv:2412.00612v1`, Section 1–2: Definition 2.1,
  Proposition 2.2, Lemma 2.3, Lemma 2.4, Definition 2.5).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2412_00612

/-! ### Radial Intervals and Left-Limit Filter -/

/-- The open radial interval `(0, R)` in `ℝ` associated with a radius `R : ℝ≥0∞`. -/
def radialSet (R : ℝ≥0∞) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ENNReal.ofReal r < R}

/-- Left-hand boundary filter `r → R⁻` on `ℝ` (`atTop` when `R = ⊤`, `𝓝[<] R.toReal` otherwise). -/
def radialFilter (R : ℝ≥0∞) : Filter ℝ :=
  if R = ⊤ then atTop else 𝓝[<] R.toReal

lemma mem_radialSet_iff {R : ℝ≥0∞} {r : ℝ} :
    r ∈ radialSet R ↔ 0 < r ∧ ENNReal.ofReal r < R :=
  Iff.rfl

lemma radialSet_top : radialSet ⊤ = Ioi (0 : ℝ) := by
  ext r
  simp [radialSet]

lemma radialSet_of_ne_top {R : ℝ≥0∞} (hR : R ≠ ⊤) :
    radialSet R = Ioo (0 : ℝ) R.toReal := by
  ext r
  simp only [radialSet, mem_ofPred_eq, mem_Ioo, and_congr_right_iff]
  intro hr
  exact ENNReal.ofReal_lt_iff_lt_toReal hr.le hR

lemma isOpen_radialSet (R : ℝ≥0∞) : IsOpen (radialSet R) := by
  by_cases hR : R = ⊤
  · subst hR
    rw [radialSet_top]
    exact isOpen_Ioi
  · rw [radialSet_of_ne_top hR]
    exact isOpen_Ioo

lemma measurableSet_radialSet (R : ℝ≥0∞) : MeasurableSet (radialSet R) :=
  (isOpen_radialSet R).measurableSet

lemma radialSet_subset_Ioi (R : ℝ≥0∞) : radialSet R ⊆ Ioi (0 : ℝ) :=
  fun _ hr ↦ hr.1

lemma instNeBot_radialFilter (R : ℝ≥0∞) : (radialFilter R).NeBot := by
  unfold radialFilter
  split_ifs with htop
  · exact atTop_neBot
  · exact nhdsLT_neBot R.toReal

lemma eventually_mem_radialSet_radialFilter {R : ℝ≥0∞} (hR : 0 < R) :
    ∀ᶠ r in radialFilter R, r ∈ radialSet R := by
  unfold radialFilter
  split_ifs with htop
  · subst htop
    rw [radialSet_top]
    exact eventually_gt_atTop 0
  · rw [radialSet_of_ne_top htop]
    have hpos : 0 < R.toReal := ENNReal.toReal_pos hR.ne' htop
    have hgt : ∀ᶠ r in 𝓝[<] R.toReal, r ∈ Ioi (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hpos)
    filter_upwards [hgt, self_mem_nhdsWithin] with r hr0 hrR
    exact ⟨hr0, hrR⟩

lemma eventually_gt_radialFilter {R : ℝ≥0∞} (hR : 0 < R) {Rtilde : ℝ}
    (hRtilde : ENNReal.ofReal Rtilde < R) :
    ∀ᶠ r in radialFilter R, Rtilde < r := by
  unfold radialFilter
  split_ifs with htop
  · exact eventually_gt_atTop Rtilde
  · have hlt : Rtilde < R.toReal := by
      rcases le_or_gt Rtilde 0 with hle | hgt
      · exact lt_of_le_of_lt hle (ENNReal.toReal_pos hR.ne' htop)
      · exact (ENNReal.ofReal_lt_iff_lt_toReal hgt.le htop).mp hRtilde
    exact nhdsWithin_le_nhds (Ioi_mem_nhds hlt)

/-! ### Radial Moment Weights and Induced Probability Measures -/

/-- A radial weight function `μ` on `(0, R)` (`0 < R ≤ ∞`) whose moments
`c_n = ∫_0^R r^n μ(r) dr` are strictly positive with monotonic consecutive ratios converging to
`R`, and whose support is `[0, R]`. -/
structure RadialMomentWeight where
  /-- Radial density `μ : ℝ → ℝ` on `(0, R)`. -/
  density : ℝ → ℝ
  /-- Radius `R ∈ (0, ∞]` of the disc `𝔻(0, R)`. -/
  radius : ℝ≥0∞
  /-- Moment sequence `c_n = ∫_0^R r^n μ(r) dr`. -/
  moment : ℕ → ℝ
  /-- Positivity of the radius `R`. -/
  radius_pos : 0 < radius
  /-- Measurability of the radial density `μ`. -/
  measurable_density : Measurable density
  /-- Nonnegativity of `μ` on `(0, R)`. -/
  density_nonneg : ∀ r ∈ radialSet radius, 0 ≤ density r
  /-- Support condition `supp(μ) = [0, R]`: positive mass on every boundary shell `(R₁, R)`. -/
  support_pos : ∀ R₁ : ℝ, ENNReal.ofReal R₁ < radius →
    0 < ∫ r in radialSet radius ∩ Ioi R₁, density r
  /-- Positivity of all moments `c_n > 0`. -/
  moment_pos : ∀ n : ℕ, 0 < moment n
  /-- Monotonicity of consecutive moment ratios `{c_{n+1} / c_n}`. -/
  ratio_monotone :
    Monotone (fun n : ℕ ↦ moment (n + 1) / moment n) ∨
    Antitone (fun n : ℕ ↦ moment (n + 1) / moment n)
  /-- Radius `R = lim_{n → ∞} c_{n+1} / c_n` in `[0, ∞]`. -/
  tendsto_ratio :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (moment (n + 1) / moment n)) atTop (𝓝 radius)
  /-- Integrability of `r^n * μ(r)` on `(0, R)` for every `n : ℕ`. -/
  integrable_moment : ∀ n : ℕ,
    IntegrableOn (fun r : ℝ ↦ r ^ n * density r) (radialSet radius) volume
  /-- Moment identity `c_n = ∫_0^R r^n μ(r) dr`. -/
  moment_eq : ∀ n : ℕ,
    moment n = ∫ r in radialSet radius, r ^ n * density r

namespace RadialMomentWeight

variable (w : RadialMomentWeight)

/-- The radial base measure `dμ(r) = μ(r) dr` restricted to `(0, R)`. -/
def baseMeasure : Measure ℝ :=
  (volume.restrict (radialSet w.radius)).withDensity fun r ↦ ENNReal.ofReal (w.density r)

lemma baseMeasure_univ :
    w.baseMeasure univ = ENNReal.ofReal (w.moment 0) := by
  rw [baseMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnonneg : 0 ≤ᵐ[volume.restrict (radialSet w.radius)] w.density :=
    ae_restrict_of_forall_mem (measurableSet_radialSet w.radius) fun r hr ↦ w.density_nonneg r hr
  have hint : IntegrableOn w.density (radialSet w.radius) volume := by
    simpa using w.integrable_moment 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  simpa using (w.moment_eq 0).symm

instance instIsFiniteMeasure_baseMeasure : IsFiniteMeasure w.baseMeasure where
  measure_univ_lt_top := by
    rw [w.baseMeasure_univ]
    exact ENNReal.ofReal_lt_top

/-- The non-normalized density `r ↦ c_{2n+1}⁻¹ * (r^{2n+1} * μ(r))` of `μ_n`. -/
def radialProbDensity (n : ℕ) (r : ℝ) : ℝ :=
  (w.moment (2 * n + 1))⁻¹ * (r ^ (2 * n + 1) * w.density r)

lemma radialProbDensity_def (n : ℕ) (r : ℝ) :
    w.radialProbDensity n r = (w.moment (2 * n + 1))⁻¹ * (r ^ (2 * n + 1) * w.density r) :=
  rfl

/-- Definition 2.1 (`arXiv:2412.00612`): the induced probability measure
`dμ_n(r) = (1 / c_{2n+1}) r^{2n+1} μ(r) dr` on `(0, R)`. -/
def radialProbMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (radialSet w.radius)).withDensity fun r ↦
    ENNReal.ofReal (w.radialProbDensity n r)

lemma measurable_radialProbDensity (n : ℕ) : Measurable (w.radialProbDensity n) :=
  measurable_const.mul ((measurable_id.pow_const (2 * n + 1)).mul w.measurable_density)

lemma radialProbDensity_nonneg (n : ℕ) {r : ℝ} (hr : r ∈ radialSet w.radius) :
    0 ≤ w.radialProbDensity n r := by
  unfold radialProbDensity
  have hc : 0 ≤ (w.moment (2 * n + 1))⁻¹ := inv_nonneg.mpr (w.moment_pos _).le
  have hrpow : 0 ≤ r ^ (2 * n + 1) := pow_nonneg hr.1.le _
  exact mul_nonneg hc (mul_nonneg hrpow (w.density_nonneg r hr))

lemma integrableOn_radialProbDensity (n : ℕ) :
    IntegrableOn (w.radialProbDensity n) (radialSet w.radius) volume :=
  (w.integrable_moment (2 * n + 1)).const_mul _

lemma integral_radialProbDensity_eq_one (n : ℕ) :
    ∫ r in radialSet w.radius, w.radialProbDensity n r = 1 := by
  simp only [radialProbDensity, integral_const_mul, ← w.moment_eq (2 * n + 1)]
  exact inv_mul_cancel₀ (w.moment_pos (2 * n + 1)).ne'

lemma radialProbMeasure_apply (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    w.radialProbMeasure n s =
      ENNReal.ofReal (∫ r in radialSet w.radius ∩ s, w.radialProbDensity n r) := by
  rw [radialProbMeasure, withDensity_apply _ hs]
  have hmeas_int : MeasurableSet (radialSet w.radius ∩ s) :=
    (measurableSet_radialSet w.radius).inter hs
  have hae_s : 0 ≤ᵐ[volume.restrict (radialSet w.radius ∩ s)] w.radialProbDensity n :=
    ae_restrict_of_forall_mem hmeas_int fun r hr ↦ w.radialProbDensity_nonneg n hr.1
  have hint_s : IntegrableOn (w.radialProbDensity n) (radialSet w.radius ∩ s) volume :=
    (w.integrableOn_radialProbDensity n).mono_set inter_subset_left
  have hrest : (volume.restrict (radialSet w.radius)).restrict s =
      volume.restrict (radialSet w.radius ∩ s) := by
    rw [Measure.restrict_restrict hs, inter_comm]
  rw [hrest, ← ofReal_integral_eq_lintegral_ofReal hint_s hae_s]

lemma radialProbMeasure_real_apply (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (w.radialProbMeasure n).real s =
      ∫ r in radialSet w.radius ∩ s, w.radialProbDensity n r := by
  rw [Measure.real, w.radialProbMeasure_apply n hs, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg ((measurableSet_radialSet w.radius).inter hs)
    fun r hr ↦ w.radialProbDensity_nonneg n hr.1

instance instIsProbabilityMeasure_radialProbMeasure (n : ℕ) :
    IsProbabilityMeasure (w.radialProbMeasure n) where
  measure_univ := by
    rw [w.radialProbMeasure_apply n MeasurableSet.univ, inter_univ,
      w.integral_radialProbDensity_eq_one n, ENNReal.ofReal_one]

lemma integral_radialProbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) :
    ∫ r, f r ∂(w.radialProbMeasure n) =
      ∫ r in radialSet w.radius, w.radialProbDensity n r • f r := by
  rw [radialProbMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun r ↦ ENNReal.ofReal (w.radialProbDensity n r))
    (ENNReal.measurable_ofReal.comp (w.measurable_radialProbDensity n))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_radialSet w.radius) fun r hr ↦ ?_
  rw [ENNReal.toReal_ofReal (w.radialProbDensity_nonneg n hr)]

/-- Proposition 2.2 (Part 1) of `arXiv:2412.00612`: for every `R̃ < R`, the probability measures
`μ_n` satisfy `μ_n((-∞, R̃)) → 0` as `n → ∞`. -/
theorem tendsto_radialProbMeasure_Iio_zero {Rtilde : ℝ}
    (hRtilde : ENNReal.ofReal Rtilde < w.radius) :
    Tendsto (fun n : ℕ ↦ (w.radialProbMeasure n).real (Iio Rtilde)) atTop (𝓝 0) := by
  rcases le_or_gt Rtilde 0 with hle | hpos
  · have hzero : ∀ n : ℕ, (w.radialProbMeasure n).real (Iio Rtilde) = 0 := by
      intro n
      rw [w.radialProbMeasure_real_apply n measurableSet_Iio]
      have hemp : radialSet w.radius ∩ Iio Rtilde = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_radialSet_iff, mem_Iio, mem_empty_iff_false, iff_false,
          not_and]
        intro hr0 hrlt
        linarith [hr0.1]
      rw [hemp, setIntegral_empty]
    simp [hzero]
  · obtain ⟨R₁, hRtilde_lt, hR₁_lt⟩ : ∃ R₁ : ℝ, Rtilde < R₁ ∧ ENNReal.ofReal R₁ < w.radius := by
      by_cases htop : w.radius = ⊤
      · exact ⟨Rtilde + 1, lt_add_one Rtilde, by simp [htop]⟩
      · have hlt : Rtilde < w.radius.toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal hpos.le htop).mp hRtilde
        refine ⟨(Rtilde + w.radius.toReal) / 2, by linarith, ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop]
        linarith
    have hR₁_pos : 0 < R₁ := lt_trans hpos hRtilde_lt
    let S₁ := radialSet w.radius ∩ Ioi R₁
    have hS₁_meas : MeasurableSet S₁ :=
      (measurableSet_radialSet w.radius).inter measurableSet_Ioi
    have hI₁_pos : 0 < ∫ r in S₁, w.density r := w.support_pos R₁ hR₁_lt
    let C : ℝ := (∫ r in radialSet w.radius, w.density r) / (∫ r in S₁, w.density r)
    have hratio_lt : Rtilde / R₁ < 1 := (div_lt_one hR₁_pos).mpr hRtilde_lt
    have hratio_nonneg : 0 ≤ Rtilde / R₁ := div_nonneg hpos.le hR₁_pos.le
    have hint0 : IntegrableOn w.density (radialSet w.radius) volume := by
      simpa using w.integrable_moment 0
    have hbound : ∀ n : ℕ,
        (w.radialProbMeasure n).real (Iio Rtilde) ≤ C * (Rtilde / R₁) ^ (2 * n + 1) := by
      intro n
      rw [w.radialProbMeasure_real_apply n measurableSet_Iio]
      have hnum : ∫ r in radialSet w.radius ∩ Iio Rtilde, r ^ (2 * n + 1) * w.density r ≤
          Rtilde ^ (2 * n + 1) * ∫ r in radialSet w.radius, w.density r := by
        calc
          ∫ r in radialSet w.radius ∩ Iio Rtilde, r ^ (2 * n + 1) * w.density r
              ≤ ∫ r in radialSet w.radius ∩ Iio Rtilde, Rtilde ^ (2 * n + 1) * w.density r := by
            refine setIntegral_mono_on
              ((w.integrable_moment (2 * n + 1)).mono_set inter_subset_left)
              ((hint0.mono_set inter_subset_left).const_mul (Rtilde ^ (2 * n + 1)))
              ((measurableSet_radialSet w.radius).inter measurableSet_Iio) fun r hr ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hr.1.1.le hr.2.le _) (w.density_nonneg r hr.1)
          _ = Rtilde ^ (2 * n + 1) * ∫ r in radialSet w.radius ∩ Iio Rtilde, w.density r :=
            integral_const_mul _ _
          _ ≤ Rtilde ^ (2 * n + 1) * ∫ r in radialSet w.radius, w.density r := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hpos.le _)
            refine setIntegral_mono_set hint0
              (ae_restrict_of_forall_mem (measurableSet_radialSet w.radius)
                fun r hr ↦ w.density_nonneg r hr)
              inter_subset_left.eventuallySubset
      have hden : R₁ ^ (2 * n + 1) * ∫ r in S₁, w.density r ≤ w.moment (2 * n + 1) := by
        rw [w.moment_eq (2 * n + 1)]
        calc
          R₁ ^ (2 * n + 1) * ∫ r in S₁, w.density r
              = ∫ r in S₁, R₁ ^ (2 * n + 1) * w.density r := (integral_const_mul _ _).symm
          _ ≤ ∫ r in S₁, r ^ (2 * n + 1) * w.density r := by
            refine setIntegral_mono_on
              ((hint0.mono_set inter_subset_left).const_mul (R₁ ^ (2 * n + 1)))
              ((w.integrable_moment (2 * n + 1)).mono_set inter_subset_left)
              hS₁_meas fun r hr ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hR₁_pos.le hr.2.le _) (w.density_nonneg r hr.1)
          _ ≤ ∫ r in radialSet w.radius, r ^ (2 * n + 1) * w.density r := by
            refine setIntegral_mono_set (w.integrable_moment (2 * n + 1))
              (ae_restrict_of_forall_mem (measurableSet_radialSet w.radius)
                fun r hr ↦ mul_nonneg (pow_nonneg hr.1.le _) (w.density_nonneg r hr))
              inter_subset_left.eventuallySubset
      have hden_pos : 0 < R₁ ^ (2 * n + 1) * ∫ r in S₁, w.density r :=
        mul_pos (pow_pos hR₁_pos _) hI₁_pos
      calc
        ∫ r in radialSet w.radius ∩ Iio Rtilde, w.radialProbDensity n r
            = (w.moment (2 * n + 1))⁻¹ *
                ∫ r in radialSet w.radius ∩ Iio Rtilde, r ^ (2 * n + 1) * w.density r := by
              simp only [radialProbDensity, integral_const_mul]
        _ ≤ (R₁ ^ (2 * n + 1) * ∫ r in S₁, w.density r)⁻¹ *
              (Rtilde ^ (2 * n + 1) * ∫ r in radialSet w.radius, w.density r) := by
            refine mul_le_mul (inv_anti₀ hden_pos hden) hnum ?_ (inv_nonneg.mpr hden_pos.le)
            exact setIntegral_nonneg ((measurableSet_radialSet w.radius).inter measurableSet_Iio)
              fun r hr ↦ mul_nonneg (pow_nonneg hr.1.1.le _) (w.density_nonneg r hr.1)
        _ = C * (Rtilde / R₁) ^ (2 * n + 1) := by
            simp only [C, div_pow]
            field_simp [hI₁_pos.ne', (pow_pos hR₁_pos (2 * n + 1)).ne']
    have hidx_tendsto : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have ht : Tendsto (fun n : ℕ ↦ C * (Rtilde / R₁) ^ (2 * n + 1)) atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ ↦ (Rtilde / R₁) ^ (2 * n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).comp hidx_tendsto
      simpa using hp.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n ↦ ?_) hbound
    exact ENNReal.toReal_nonneg

/-- Normalized moment weight `c_{j + l + 1} / (√c_{2j+1} √c_{2l+1})`. -/
def momentWeight (j l : ℕ) : ℝ :=
  w.moment (j + l + 1) / (Real.sqrt (w.moment (2 * j + 1)) * Real.sqrt (w.moment (2 * l + 1)))

lemma momentWeight_nonneg (j l : ℕ) : 0 ≤ w.momentWeight j l := by
  unfold momentWeight
  exact div_nonneg (w.moment_pos _).le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma momentWeight_symm (j l : ℕ) : w.momentWeight j l = w.momentWeight l j := by
  unfold momentWeight
  rw [add_comm j l, mul_comm (Real.sqrt (w.moment (2 * j + 1)))]

lemma momentWeight_self (j : ℕ) : w.momentWeight j j = 1 := by
  unfold momentWeight
  have hpos : 0 < w.moment (2 * j + 1) := w.moment_pos _
  have htwo : j + j + 1 = 2 * j + 1 := by ring
  rw [htwo, Real.mul_self_sqrt hpos.le, div_self hpos.ne']

lemma momentWeight_le_one (j l : ℕ) : w.momentWeight j l ≤ 1 := by
  have hj_pos : 0 < w.moment (2 * j + 1) := w.moment_pos _
  have hl_pos : 0 < w.moment (2 * l + 1) := w.moment_pos _
  have hden_pos : 0 < Real.sqrt (w.moment (2 * j + 1)) * Real.sqrt (w.moment (2 * l + 1)) :=
    mul_pos (Real.sqrt_pos.mpr hj_pos) (Real.sqrt_pos.mpr hl_pos)
  rw [momentWeight, div_le_one hden_pos]
  let A : ℝ := Real.sqrt (w.moment (2 * l + 1))
  let B : ℝ := Real.sqrt (w.moment (2 * j + 1))
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hl_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hj_pos
  have hsq_nonneg : 0 ≤ ∫ r in radialSet w.radius,
      (A * r ^ j - B * r ^ l) ^ 2 * (r * w.density r) := by
    refine setIntegral_nonneg (measurableSet_radialSet w.radius) fun r hr ↦ ?_
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hr.1.le (w.density_nonneg r hr))
  have h_expand : (fun r : ℝ ↦ (A * r ^ j - B * r ^ l) ^ 2 * (r * w.density r)) =
      fun r : ℝ ↦
        A ^ 2 * (r ^ (2 * j + 1) * w.density r) -
        (2 * A * B) * (r ^ (j + l + 1) * w.density r) +
        B ^ 2 * (r ^ (2 * l + 1) * w.density r) := by
    ext r
    ring
  have hint_expand : ∫ r in radialSet w.radius, (A * r ^ j - B * r ^ l) ^ 2 * (r * w.density r) =
      A ^ 2 * w.moment (2 * j + 1) -
      (2 * A * B) * w.moment (j + l + 1) +
      B ^ 2 * w.moment (2 * l + 1) := by
    rw [h_expand]
    have h1 := (w.integrable_moment (2 * j + 1)).const_mul (A ^ 2)
    have h2 := (w.integrable_moment (j + l + 1)).const_mul (2 * A * B)
    have h3 := (w.integrable_moment (2 * l + 1)).const_mul (B ^ 2)
    change ∫ r in radialSet w.radius,
        ((fun x ↦ A ^ 2 * (x ^ (2 * j + 1) * w.density x) -
          2 * A * B * (x ^ (j + l + 1) * w.density x)) r +
        (fun x ↦ B ^ 2 * (x ^ (2 * l + 1) * w.density x)) r) = _
    rw [integral_add
        (f := fun x ↦ A ^ 2 * (x ^ (2 * j + 1) * w.density x) -
          2 * A * B * (x ^ (j + l + 1) * w.density x))
        (g := fun x ↦ B ^ 2 * (x ^ (2 * l + 1) * w.density x)) (h1.sub h2) h3,
      integral_sub
        (f := fun x ↦ A ^ 2 * (x ^ (2 * j + 1) * w.density x))
        (g := fun x ↦ 2 * A * B * (x ^ (j + l + 1) * w.density x)) h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← w.moment_eq (2 * j + 1), ← w.moment_eq (j + l + 1), ← w.moment_eq (2 * l + 1)]
  rw [hint_expand] at hsq_nonneg
  have hA_sq : A ^ 2 = w.moment (2 * l + 1) := Real.sq_sqrt hl_pos.le
  have hB_sq : B ^ 2 = w.moment (2 * j + 1) := Real.sq_sqrt hj_pos.le
  rw [hA_sq, hB_sq] at hsq_nonneg
  have hprod_pos : 0 < 2 * A * B := by positivity
  have hdiff : 0 ≤ 2 * A * B * (B * A - w.moment (j + l + 1)) := by
    have : 2 * A * B * (B * A - w.moment (j + l + 1)) =
        w.moment (2 * l + 1) * w.moment (2 * j + 1) -
        2 * A * B * w.moment (j + l + 1) +
        w.moment (2 * j + 1) * w.moment (2 * l + 1) := by
      calc
        2 * A * B * (B * A - w.moment (j + l + 1))
            = 2 * (B ^ 2) * (A ^ 2) - 2 * A * B * w.moment (j + l + 1) := by ring
        _ = 2 * w.moment (2 * j + 1) * w.moment (2 * l + 1) -
            2 * A * B * w.moment (j + l + 1) := by rw [hA_sq, hB_sq]
        _ = w.moment (2 * l + 1) * w.moment (2 * j + 1) -
            2 * A * B * w.moment (j + l + 1) +
            w.moment (2 * j + 1) * w.moment (2 * l + 1) := by ring
    linarith
  have hle : w.moment (j + l + 1) ≤ B * A :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff hprod_pos)
  simpa [A, B] using hle

/-- Asymptotic diagonal moment-ratio condition from Proposition 2.2 (Part 2) of
`arXiv:2412.00612`: `c_{2l + m + 1} / (√c_{2l + 2m + 1} √c_{2l + 1}) → 1` as `l → ∞`. -/
def HasMomentRatioLimit : Prop :=
  ∀ m : ℕ, Tendsto (fun l : ℕ ↦ w.momentWeight (l + m) l) atTop (𝓝 1)

/-- Proposition 2.2 (Part 2) of `arXiv:2412.00612`: when `R < ∞`, `HasMomentRatioLimit w` holds
automatically from `c_{n+1}/c_n → R`. -/
theorem hasMomentRatioLimit_of_ne_top (htop : w.radius ≠ ⊤) : w.HasMomentRatioLimit := by
  intro m
  let R : ℝ := w.radius.toReal
  have hR_pos : 0 < R := ENNReal.toReal_pos w.radius_pos.ne' htop
  have hratio : Tendsto (fun n : ℕ ↦ w.moment (n + 1) / w.moment n) atTop (𝓝 R) := by
    have hcont : ContinuousAt ENNReal.toReal w.radius := ENNReal.continuousAt_toReal htop
    have h := hcont.tendsto.comp w.tendsto_ratio
    refine h.congr fun n ↦ ?_
    exact ENNReal.toReal_ofReal (div_nonneg (w.moment_pos _).le (w.moment_pos _).le)
  have hprod : ∀ k : ℕ, Tendsto (fun l : ℕ ↦ w.moment (2 * l + k + 1) / w.moment (2 * l + 1))
      atTop (𝓝 (R ^ k)) := by
    intro k
    induction k with
    | zero =>
      simp [div_self (w.moment_pos _).ne']
    | succ k ih =>
      have hidx_tendsto : Tendsto (fun l : ℕ ↦ 2 * l + (k + 1)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun l hl ↦ by omega⟩
      have hstep : Tendsto (fun l : ℕ ↦ w.moment (2 * l + k + 2) / w.moment (2 * l + k + 1))
          atTop (𝓝 R) :=
        hratio.comp hidx_tendsto
      have hmul := ih.mul hstep
      rw [← pow_succ] at hmul
      refine hmul.congr fun l ↦ ?_
      have hne : w.moment (2 * l + k + 1) ≠ 0 := (w.moment_pos _).ne'
      have hidx : 2 * l + (k + 1) + 1 = 2 * l + k + 2 := by ring
      rw [hidx]
      field_simp [hne]
  have hm := hprod m
  have h2m : Tendsto (fun l : ℕ ↦ Real.sqrt (w.moment (2 * l + 2 * m + 1) / w.moment (2 * l + 1)))
      atTop (𝓝 (R ^ m)) := by
    have hsqrt := (hprod (2 * m)).sqrt
    have hRsqrt : Real.sqrt (R ^ (2 * m)) = R ^ m := by
      rw [pow_mul', Real.sqrt_sq (pow_nonneg hR_pos.le m)]
    rwa [hRsqrt] at hsqrt
  have hdiv := hm.div h2m (pow_ne_zero m hR_pos.ne')
  rw [div_self (pow_ne_zero m hR_pos.ne')] at hdiv
  refine hdiv.congr fun l ↦ ?_
  dsimp only [Pi.div_apply]
  have hl_pos : 0 < w.moment (2 * l + 1) := w.moment_pos _
  have hidx1 : (l + m) + l + 1 = 2 * l + m + 1 := by ring
  have hidx2 : 2 * (l + m) + 1 = 2 * l + 2 * m + 1 := by ring
  unfold momentWeight
  rw [hidx1, hidx2, Real.sqrt_div (w.moment_pos _).le]
  field_simp [(Real.sqrt_pos.mpr hl_pos).ne']
  rw [Real.sq_sqrt hl_pos.le]

/-- Lemma 2.3 of `arXiv:2412.00612`: if `f : ℝ → ℂ` is bounded and measurable on `(0, R)` and
`f(r) → L` as `r → R⁻`, then `∫_0^R f(r) dμ_n(r) → L` as `n → ∞`. -/
theorem tendsto_integral_radialProbMeasure {f : ℝ → ℂ} {L : ℂ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (radialSet w.radius)))
    (hf_bdd : ∀ r ∈ radialSet w.radius, ‖f r‖ ≤ M)
    (hf_lim : Tendsto f (radialFilter w.radius) (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ∫ r, f r ∂(w.radialProbMeasure n)) atTop (𝓝 L) := by
  have hM_nonneg : 0 ≤ M := by
    have : (radialFilter w.radius).NeBot := instNeBot_radialFilter w.radius
    obtain ⟨r₀, hr₀⟩ := (eventually_mem_radialSet_radialFilter w.radius_pos).exists
    exact le_trans (norm_nonneg _) (hf_bdd r₀ hr₀)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Rtilde, hRtilde_lt, h_near⟩ :
      ∃ Rtilde : ℝ, ENNReal.ofReal Rtilde < w.radius ∧
        ∀ r ∈ radialSet w.radius, Rtilde ≤ r → dist (f r) L < ε / 2 := by
    unfold radialFilter at hf_lim
    split_ifs at hf_lim with htop
    · rw [Metric.tendsto_atTop] at hf_lim
      obtain ⟨N, hN⟩ := hf_lim (ε / 2) (half_pos hε)
      exact ⟨N, by simp [htop], fun r _ hr ↦ hN r hr⟩
    · rw [Metric.tendsto_nhdsWithin_nhds] at hf_lim
      obtain ⟨δ, hδ, hN⟩ := hf_lim (ε / 2) (half_pos hε)
      have hRpos : 0 < w.radius.toReal := ENNReal.toReal_pos w.radius_pos.ne' htop
      let Rtilde := w.radius.toReal - min (δ / 2) (w.radius.toReal / 2)
      refine ⟨Rtilde, ?_, fun r hr hge ↦ ?_⟩
      · have hpos_rt : 0 < Rtilde := by
          dsimp [Rtilde]
          linarith [min_le_right (δ / 2) (w.radius.toReal / 2)]
        rw [ENNReal.ofReal_lt_iff_lt_toReal hpos_rt.le htop]
        dsimp [Rtilde]
        linarith [lt_min (half_pos hδ) (half_pos hRpos)]
      · have hr_lt : r < w.radius.toReal := by
          rw [radialSet_of_ne_top htop] at hr
          exact hr.2
        apply hN hr_lt
        rw [Real.dist_eq, abs_lt]
        constructor
        · dsimp [Rtilde] at hge
          linarith [min_le_left (δ / 2) (w.radius.toReal / 2)]
        · linarith
  let B : ℝ := M + ‖L‖ + 1
  have hB_pos : 0 < B := by positivity
  have hprob_lim := w.tendsto_radialProbMeasure_Iio_zero hRtilde_lt
  rw [Metric.tendsto_atTop] at hprob_lim
  obtain ⟨N, hN⟩ := hprob_lim (ε / (2 * B)) (div_pos hε (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsmall : (w.radialProbMeasure n).real (Iio Rtilde) < ε / (2 * B) := by
    have h0 := hN n hn
    rw [Real.dist_eq, sub_zero] at h0
    exact (abs_lt.mp h0).2
  rw [w.integral_radialProbMeasure n f]
  have hint_dens : IntegrableOn (w.radialProbDensity n) (radialSet w.radius) volume :=
    w.integrableOn_radialProbDensity n
  have hint_dens_c : IntegrableOn (fun r ↦ (w.radialProbDensity n r : ℂ))
      (radialSet w.radius) volume :=
    hint_dens.ofReal
  have hint_prod : IntegrableOn (fun r ↦ w.radialProbDensity n r • (f r - L))
      (radialSet w.radius) volume := by
    have hm : IntegrableOn (fun r ↦ (f r - L) * (w.radialProbDensity n r : ℂ))
        (radialSet w.radius) volume := by
      refine Integrable.bdd_mul (c := M + ‖L‖) hint_dens_c
        (hf_meas.sub aestronglyMeasurable_const) ?_
      refine ae_restrict_of_forall_mem (measurableSet_radialSet w.radius) fun r hr ↦ ?_
      calc
        ‖f r - L‖ ≤ ‖f r‖ + ‖L‖ := norm_sub_le _ _
        _ ≤ M + ‖L‖ := add_le_add_left (hf_bdd r hr) _
    refine hm.congr_fun (fun r _ ↦ ?_) (measurableSet_radialSet w.radius)
    rw [Complex.real_smul, mul_comm]
  have h_sub_eq : (∫ r in radialSet w.radius, w.radialProbDensity n r • f r) - L =
      ∫ r in radialSet w.radius, w.radialProbDensity n r • (f r - L) := by
    have h1 : IntegrableOn (fun r ↦ w.radialProbDensity n r • f r) (radialSet w.radius) volume := by
      have hm : IntegrableOn (fun r ↦ f r * (w.radialProbDensity n r : ℂ))
          (radialSet w.radius) volume :=
        Integrable.bdd_mul (c := M) hint_dens_c hf_meas
          (ae_restrict_of_forall_mem (measurableSet_radialSet w.radius) fun r hr ↦ hf_bdd r hr)
      refine hm.congr_fun (fun r _ ↦ ?_) (measurableSet_radialSet w.radius)
      rw [Complex.real_smul, mul_comm]
    have h2 : IntegrableOn (fun r ↦ w.radialProbDensity n r • L) (radialSet w.radius) volume :=
      hint_dens.smul_const L
    have hL : (∫ r in radialSet w.radius, w.radialProbDensity n r • L) = L := by
      rw [integral_smul_const, w.integral_radialProbDensity_eq_one n, one_smul]
    simp_rw [smul_sub]
    rw [integral_sub h1 h2, hL]
  rw [dist_eq_norm, h_sub_eq]
  have hpart : radialSet w.radius =
      (radialSet w.radius ∩ Iio Rtilde) ∪ (radialSet w.radius ∩ Ici Rtilde) := by
    ext r
    simp only [mem_inter_iff, mem_union, mem_Iio, mem_Ici]
    by_cases hr : r < Rtilde
    · simp [hr]
    · have hge : Rtilde ≤ r := not_lt.mp hr
      simp [hge]
  have hdisj : Disjoint (radialSet w.radius ∩ Iio Rtilde) (radialSet w.radius ∩ Ici Rtilde) := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    exact not_lt_of_ge hr2.2 hr1.2
  have hmeas_lt : MeasurableSet (radialSet w.radius ∩ Iio Rtilde) :=
    (measurableSet_radialSet w.radius).inter measurableSet_Iio
  have hmeas_ge : MeasurableSet (radialSet w.radius ∩ Ici Rtilde) :=
    (measurableSet_radialSet w.radius).inter measurableSet_Ici
  have hsplit : (∫ r in radialSet w.radius, w.radialProbDensity n r • (f r - L)) =
      (∫ r in radialSet w.radius ∩ Iio Rtilde, w.radialProbDensity n r • (f r - L)) +
      (∫ r in radialSet w.radius ∩ Ici Rtilde, w.radialProbDensity n r • (f r - L)) := by
    conv_lhs => rw [hpart]
    exact setIntegral_union hdisj hmeas_ge
      (hint_prod.mono_set inter_subset_left) (hint_prod.mono_set inter_subset_left)
  rw [hsplit]
  have h1 : ‖∫ r in radialSet w.radius ∩ Iio Rtilde, w.radialProbDensity n r • (f r - L)‖ ≤
      B * (w.radialProbMeasure n).real (Iio Rtilde) := by
    rw [w.radialProbMeasure_real_apply n measurableSet_Iio]
    calc
      ‖∫ r in radialSet w.radius ∩ Iio Rtilde, w.radialProbDensity n r • (f r - L)‖
          ≤ ∫ r in radialSet w.radius ∩ Iio Rtilde,
              ‖w.radialProbDensity n r • (f r - L)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r in radialSet w.radius ∩ Iio Rtilde, B * w.radialProbDensity n r := by
          refine setIntegral_mono_on
            (hint_prod.mono_set inter_subset_left).norm
            ((hint_dens.mono_set inter_subset_left).const_mul B)
            hmeas_lt fun r hr ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (w.radialProbDensity_nonneg n hr.1), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (w.radialProbDensity_nonneg n hr.1)
          calc
            ‖f r - L‖ ≤ ‖f r‖ + ‖L‖ := norm_sub_le _ _
            _ ≤ M + ‖L‖ := add_le_add_left (hf_bdd r hr.1) _
            _ ≤ B := by dsimp [B]; linarith
      _ = B * ∫ r in radialSet w.radius ∩ Iio Rtilde, w.radialProbDensity n r :=
          integral_const_mul _ _
  have h2 : ‖∫ r in radialSet w.radius ∩ Ici Rtilde, w.radialProbDensity n r • (f r - L)‖ ≤
      ε / 2 := by
    calc
      ‖∫ r in radialSet w.radius ∩ Ici Rtilde, w.radialProbDensity n r • (f r - L)‖
          ≤ ∫ r in radialSet w.radius ∩ Ici Rtilde,
              ‖w.radialProbDensity n r • (f r - L)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r in radialSet w.radius ∩ Ici Rtilde, (ε / 2) * w.radialProbDensity n r := by
          refine setIntegral_mono_on
            (hint_prod.mono_set inter_subset_left).norm
            ((hint_dens.mono_set inter_subset_left).const_mul (ε / 2))
            hmeas_ge fun r hr ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (w.radialProbDensity_nonneg n hr.1), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (w.radialProbDensity_nonneg n hr.1)
          rw [← dist_eq_norm]
          exact (h_near r hr.1 hr.2).le
      _ = (ε / 2) * ∫ r in radialSet w.radius ∩ Ici Rtilde, w.radialProbDensity n r :=
          integral_const_mul _ _
      _ ≤ (ε / 2) * ∫ r in radialSet w.radius, w.radialProbDensity n r := by
          refine mul_le_mul_of_nonneg_left ?_ (half_pos hε).le
          exact setIntegral_mono_set hint_dens
            (ae_restrict_of_forall_mem (measurableSet_radialSet w.radius)
              fun r hr ↦ w.radialProbDensity_nonneg n hr)
            inter_subset_left.eventuallySubset
      _ = ε / 2 := by rw [w.integral_radialProbDensity_eq_one n, mul_one]
  have h1_lt : B * (w.radialProbMeasure n).real (Iio Rtilde) < ε / 2 := by
    calc
      B * (w.radialProbMeasure n).real (Iio Rtilde) < B * (ε / (2 * B)) :=
        mul_lt_mul_of_pos_left hsmall hB_pos
      _ = ε / 2 := by field_simp [hB_pos.ne']
  calc
    ‖(∫ r in radialSet w.radius ∩ Iio Rtilde, w.radialProbDensity n r • (f r - L)) +
        (∫ r in radialSet w.radius ∩ Ici Rtilde, w.radialProbDensity n r • (f r - L))‖
        ≤ ‖∫ r in radialSet w.radius ∩ Iio Rtilde, w.radialProbDensity n r • (f r - L)‖ +
          ‖∫ r in radialSet w.radius ∩ Ici Rtilde, w.radialProbDensity n r • (f r - L)‖ :=
          norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (lt_of_le_of_lt h1 h1_lt) h2
    _ = ε := add_halves ε

/-- Elementary Cesàro convergence for sequences in a normed space. -/
lemma tendsto_cesaro {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {L : E} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ)⁻¹) • ∑ n ∈ Finset.range (N + 1), u n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hu (ε / 2) (half_pos hε)
  let S₀ : ℝ := ∑ n ∈ Finset.range K, ‖u n - L‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * S₀ / ε + K)
  refine ⟨max K N₀, fun N hN ↦ ?_⟩
  have hKN : K ≤ N := le_trans (le_max_left _ _) hN
  have hN₀N : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hN1_pos : (0 : ℝ) < N + 1 := by positivity
  have hsum_id : ((N + 1 : ℝ)⁻¹) • (∑ n ∈ Finset.range (N + 1), u n) - L =
      ((N + 1 : ℝ)⁻¹) • ∑ n ∈ Finset.range (N + 1), (u n - L) := by
    have hL : L = ((N + 1 : ℝ)⁻¹) • (∑ _ ∈ Finset.range (N + 1), L) := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,
        Nat.cast_one, ← mul_smul, inv_mul_cancel₀ hN1_pos.ne', one_smul]
    conv_lhs => rw [hL]
    rw [← smul_sub, Finset.sum_sub_distrib]
  rw [dist_eq_norm, hsum_id, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN1_pos)]
  have hsplit : ∑ n ∈ Finset.range (N + 1), ‖u n - L‖ =
      (∑ n ∈ Finset.range K, ‖u n - L‖) +
      (∑ n ∈ Finset.Ico K (N + 1), ‖u n - L‖) :=
    (Finset.sum_range_add_sum_Ico (fun n ↦ ‖u n - L‖) (by omega)).symm
  have htail : ∑ n ∈ Finset.Ico K (N + 1), ‖u n - L‖ ≤ (N + 1 : ℝ) * (ε / 2) := by
    calc
      ∑ n ∈ Finset.Ico K (N + 1), ‖u n - L‖
          ≤ ∑ _ ∈ Finset.Ico K (N + 1), (ε / 2) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [Finset.mem_Ico] at hn
            rw [← dist_eq_norm]
            exact (hK n hn.1).le
      _ = ((Finset.Ico K (N + 1)).card : ℝ) * (ε / 2) := by simp
      _ ≤ (N + 1 : ℝ) * (ε / 2) := by
          gcongr
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le (N + 1) K
  have hhead : S₀ / (N + 1 : ℝ) < ε / 2 := by
    have hgt : 2 * S₀ / ε < N + 1 := by
      have : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN₀N
      linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
    rw [div_lt_iff₀ hN1_pos]
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  calc
    (N + 1 : ℝ)⁻¹ * ‖∑ n ∈ Finset.range (N + 1), (u n - L)‖
        ≤ (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), ‖u n - L‖ := by
          gcongr
          exact norm_sum_le _ _
    _ = S₀ / (N + 1 : ℝ) + (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.Ico K (N + 1), ‖u n - L‖ := by
          rw [hsplit, mul_add, inv_mul_eq_div]
    _ ≤ S₀ / (N + 1 : ℝ) + (N + 1 : ℝ)⁻¹ * ((N + 1 : ℝ) * (ε / 2)) := by
          gcongr
    _ = S₀ / (N + 1 : ℝ) + ε / 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hN1_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add_left hhead (ε / 2)
    _ = ε := add_halves ε

/-- Lemma 2.4 of `arXiv:2412.00612`: Cesàro convergence of the radial expectations
`(N + 1)⁻¹ ∑_{n=0}^N ∫_0^R f(r) dμ_n(r) → L` as `N → ∞`. -/
theorem tendsto_cesaro_integral_radialProbMeasure {f : ℝ → ℂ} {L : ℂ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (radialSet w.radius)))
    (hf_bdd : ∀ r ∈ radialSet w.radius, ‖f r‖ ≤ M)
    (hf_lim : Tendsto f (radialFilter w.radius) (𝓝 L)) :
    Tendsto (fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹) • ∑ n ∈ Finset.range (N + 1), ∫ r, f r ∂(w.radialProbMeasure n))
      atTop (𝓝 L) :=
  tendsto_cesaro (w.tendsto_integral_radialProbMeasure hf_meas hf_bdd hf_lim)

end RadialMomentWeight

/-! ### Radial Limits on the Disc `𝔻(0, R)` -/

open AddCircle

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Pointwise evaluation at radius `r` and angle `θ : AddCircle (2 * π)` on `ℂ`. -/
def polarEval (r : ℝ) (θ : AddCircle (2 * π)) : ℂ :=
  (r : ℂ) * (AddCircle.toCircle θ : ℂ)

lemma polarEval_def (r : ℝ) (θ : AddCircle (2 * π)) :
    polarEval r θ = (r : ℂ) * (AddCircle.toCircle θ : ℂ) :=
  rfl

/-- Definition 2.5 of `arXiv:2412.00612`: a bounded measurable function `σ : ℂ → ℝ` on `𝔻(0, R)`
has radial limit `σ̃ : AddCircle (2 * π) → ℝ` if `σ(r e^{iθ}) → σ̃(θ)` as `r → R⁻` for
almost every `θ ∈ AddCircle (2 * π)` (in particular, whenever it holds pointwise for all `θ`). -/
def HasRadialLimit (R : ℝ≥0∞) (σ : ℂ → ℝ) (σtilde : AddCircle (2 * π) → ℝ) : Prop :=
  ∀ᵐ θ ∂(haarAddCircle (T := 2 * π)),
    Tendsto (fun r : ℝ ↦ σ (polarEval r θ)) (radialFilter R) (𝓝 (σtilde θ))

lemma hasRadialLimit_of_forall {R : ℝ≥0∞} {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ}
    (h : ∀ θ : AddCircle (2 * π),
      Tendsto (fun r : ℝ ↦ σ (polarEval r θ)) (radialFilter R) (𝓝 (σtilde θ))) :
    HasRadialLimit R σ σtilde :=
  ae_of_all _ h

/-- If `σ` is bounded by `M` on `𝔻(0, R)` and has radial limit `σ̃`, then the angular `L¹`
discrepancy `∫ θ, |σ(r e^{iθ}) - σ̃(θ)| dθ/(2π)` converges to `0` as `r → R⁻`. -/
theorem tendsto_angular_L1_diff_zero {R : ℝ≥0∞} (hR : 0 < R)
    {σ : ℂ → ℝ} {σtilde : AddCircle (2 * π) → ℝ} {M : ℝ}
    (hσ_meas : Measurable σ)
    (hσtilde_meas : Measurable σtilde)
    (hσ_bdd : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < R → |σ z| ≤ M)
    (hσtilde_bdd : ∀ θ : AddCircle (2 * π), |σtilde θ| ≤ M)
    (hlim : HasRadialLimit R σ σtilde) :
    Tendsto (fun r : ℝ ↦
      ∫ θ : AddCircle (2 * π), |σ (polarEval r θ) - σtilde θ| ∂(haarAddCircle (T := 2 * π)))
      (radialFilter R) (𝓝 0) := by
  have : (radialFilter R).IsCountablyGenerated := by
    unfold radialFilter
    split_ifs <;> infer_instance
  rw [tendsto_iff_seq_tendsto]
  intro r hr
  have hpolar_meas : ∀ t : ℝ, Measurable (fun θ : AddCircle (2 * π) ↦ polarEval t θ) := fun t ↦
    measurable_const.mul (continuous_subtype_val.comp continuous_toCircle).measurable
  have hev_mem : ∀ᶠ k : ℕ in atTop, r k ∈ radialSet R :=
    hr.eventually (eventually_mem_radialSet_radialFilter hR)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_mem
  let F : ℕ → AddCircle (2 * π) → ℝ := fun k θ ↦ |σ (polarEval (r (k + K)) θ) - σtilde θ|
  suffices hshift : Tendsto (fun k : ℕ ↦
      ∫ θ : AddCircle (2 * π), F k θ ∂(haarAddCircle (T := 2 * π))) atTop (𝓝 0) by
    exact (tendsto_add_atTop_iff_nat K).mp hshift
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (haarAddCircle (T := 2 * π)) := fun k ↦
    ((hσ_meas.comp (hpolar_meas (r (k + K)))).sub hσtilde_meas).norm.aestronglyMeasurable
  have hF_bdd : ∀ k : ℕ, ∀ᵐ θ ∂(haarAddCircle (T := 2 * π)), ‖F k θ‖ ≤ M + M := by
    intro k
    refine ae_of_all _ fun θ ↦ ?_
    have hrk : r (k + K) ∈ radialSet R := hK (k + K) (Nat.le_add_left K k)
    have hr_norm : ‖polarEval (r (k + K)) θ‖ = r (k + K) := by
      simp [polarEval, Circle.norm_coe, abs_of_pos hrk.1]
    dsimp [F]
    rw [abs_abs]
    calc
      |σ (polarEval (r (k + K)) θ) - σtilde θ| ≤ |σ (polarEval (r (k + K)) θ)| + |σtilde θ| :=
        abs_sub _ _
      _ ≤ M + M := add_le_add (hσ_bdd _ (by rw [hr_norm]; exact hrk.2)) (hσtilde_bdd θ)
  have hF_lim : ∀ᵐ θ ∂(haarAddCircle (T := 2 * π)), Tendsto (fun k ↦ F k θ) atTop (𝓝 0) := by
    have hlim' : ∀ᵐ θ ∂(haarAddCircle (T := 2 * π)),
        Tendsto (fun t : ℝ ↦ σ (polarEval t θ)) (radialFilter R) (𝓝 (σtilde θ)) := hlim
    filter_upwards [hlim'] with θ hθ
    have hcomp := (hθ.comp (hr.comp (tendsto_add_atTop_nat K))).sub
      (tendsto_const_nhds (x := σtilde θ))
    rw [sub_self] at hcomp
    simpa [F, Real.norm_eq_abs] using hcomp.norm
  have hzero : ∫ _ : AddCircle (2 * π), (0 : ℝ) ∂(haarAddCircle (T := 2 * π)) = 0 := by simp
  rw [← hzero]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ M + M) hF_meas
    (integrable_const (M + M)) hF_bdd hF_lim

end Papers.arxiv_2412_00612
