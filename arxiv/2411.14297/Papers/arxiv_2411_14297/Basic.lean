module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v1), https://arxiv.org/abs/2411.14297v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Foundations of Exceedance-Based Local Dimension and Peaks-over-Threshold Limits

Formalizes the observable and regular-variation foundations in Section 2 (`Background`) of
Ignacio del Amo, George Datseris, and Mark Holland, *"Limitations of the Generalized Pareto
Distribution-based estimators for the local dimension"* (`arXiv:2411.14297v1`).

## Main declarations
- `hittingObservable`, `selfOrbitObservable`: logarithmic distance observables
  $X_i = -\log \|T^i x_0 - \zeta\|$ and $Y_i^j = -\log \|T^i x_0 - T^j x_0\|$.
- `HasLocalDimensionAt`, `IsRegularlyVaryingMeasureAt`: local dimension $\Delta^l_\zeta$ (guarded
  by positive finite ball mass near $0$) and regular variation of ball mass
  $r \mapsto \mu(B_r(\zeta))$ as $r \to 0^+$.
- `hasLocalDimensionAt_of_isRegularlyVaryingMeasureAt`, `localDim_eq_regularVariationIndex`:
  regular variation with index $\gamma$ implies local dimension $\Delta^l_\zeta = \gamma$.
- `isSlowlyVaryingAtZero_ballMeasure_mul_rpow_neg`: slow variation at $0$ of
  $l(r) = \mu(B_r(\zeta)) r^{-\Delta^l_\zeta}$.
- `tendsto_exceedanceCDF_exponential`, `tendsto_cond_hittingObservable_exponential`: exponential
  Peaks-over-Threshold limit $H(u) = 1 - e^{-\Delta^l_\zeta u}$ for ball-mass ratios and
  conditional hitting exceedances.

## Source correspondence
- `MAIN.tex` Section 2 (`Background`, lines 126–175), equations `(1)`–`(8)`.

## Formalization Notes
- `MAIN.tex` lines 135 and 139 condition on `{u > g_q}` rather than `{X_n > g_q}`; see
  `README.md#formalization-notes` (moving-maximum PoT/block-maxima errata are in
  `MovingMaxPoT.lean` and `Errata.lean`).
-/

namespace Papers.arxiv_2411_14297

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Topology

public section

/-! ### Hitting and self-orbit logarithmic observables -/

section Observables

variable {X : Type*} [PseudoMetricSpace X]

/-- The hitting-time logarithmic observable $X_i = -\log d(T^i x_0, \zeta)$ along an orbit of
$T : X \to X$ relative to a reference point $\zeta \in X$. -/
@[expose]
noncomputable def hittingObservable (T : X → X) (x₀ ζ : X) (i : ℕ) : ℝ :=
  -Real.log (dist ((T^[i]) x₀) ζ)

/-- Definitional unfolding of `hittingObservable`. -/
lemma hittingObservable_def (T : X → X) (x₀ ζ : X) (i : ℕ) :
    hittingObservable T x₀ ζ i = -Real.log (dist ((T^[i]) x₀) ζ) :=
  rfl

/-- The self-orbit logarithmic observable $Y_i^j = -\log d(T^i x_0, T^j x_0)$ using an orbit
point $T^j x_0$ as reference. -/
@[expose]
noncomputable def selfOrbitObservable (T : X → X) (x₀ : X) (i j : ℕ) : ℝ :=
  -Real.log (dist ((T^[i]) x₀) ((T^[j]) x₀))

/-- Definitional unfolding of `selfOrbitObservable`. -/
lemma selfOrbitObservable_def (T : X → X) (x₀ : X) (i j : ℕ) :
    selfOrbitObservable T x₀ i j = -Real.log (dist ((T^[i]) x₀) ((T^[j]) x₀)) :=
  rfl

/-- Self-orbit observables are instances of `hittingObservable` with reference point `T^[j] x₀`. -/
lemma selfOrbitObservable_eq_hittingObservable (T : X → X) (x₀ : X) (i j : ℕ) :
    selfOrbitObservable T x₀ i j = hittingObservable T x₀ ((T^[j]) x₀) i :=
  rfl

/-- Away from the reference point `ζ` (where `-Real.log 0 = 0` by totalization), the exceedance
event `g < hittingObservable T x₀ ζ i` is equivalent to `(T^[i]) x₀ ∈ Metric.ball ζ (exp (-g))`. -/
theorem hittingObservable_gt_iff_mem_ball {T : X → X} {x₀ ζ : X} {i : ℕ}
    (hne : dist ((T^[i]) x₀) ζ ≠ 0) (g : ℝ) :
    g < hittingObservable T x₀ ζ i ↔ (T^[i]) x₀ ∈ Metric.ball ζ (Real.exp (-g)) := by
  have hpos : 0 < dist ((T^[i]) x₀) ζ := lt_of_le_of_ne dist_nonneg hne.symm
  rw [hittingObservable_def, Metric.mem_ball, lt_neg, Real.log_lt_iff_lt_exp hpos]

/-- `hittingObservable T · ζ i` is measurable whenever `T` is measurable on a pseudometric
space with Borel-compatible open sets. -/
lemma measurable_hittingObservable [MeasurableSpace X] [OpensMeasurableSpace X]
    {T : X → X} (hT : Measurable T) (ζ : X) (i : ℕ) :
    Measurable (fun x ↦ hittingObservable T x ζ i) := by
  change Measurable (fun x ↦ -Real.log (dist ((T^[i]) x) ζ))
  exact (((continuous_id.dist continuous_const).measurable.comp (hT.iterate i)).log).neg

/-- Away from `ζ` (`μ {ζ} = 0`), for a `T`-invariant finite measure `μ` on a metric space and
`0 ≤ u`, the ratio of exceedances over threshold `g` equals the concentric ball-mass ratio:
`μ.real {x | g < hittingObservable T x ζ i ∧ hittingObservable T x ζ i - g ≤ u} /
  μ.real {x | g < hittingObservable T x ζ i} =
    1 - μ.real (Metric.ball ζ (exp (-u - g))) / μ.real (Metric.ball ζ (exp (-g)))`. -/
theorem hittingObservable_ratio_sub_le {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {T : Y → Y} {μ : Measure Y}
    (hT : MeasurePreserving T μ μ) [IsFiniteMeasure μ] {ζ : Y} (hζ : μ {ζ} = 0)
    (i : ℕ) (g : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hpos : μ (Metric.ball ζ (Real.exp (-g))) ≠ 0) :
    μ.real {x | g < hittingObservable T x ζ i ∧ hittingObservable T x ζ i - g ≤ u} /
        μ.real {x | g < hittingObservable T x ζ i} =
      1 - μ.real (Metric.ball ζ (Real.exp (-u - g))) /
        μ.real (Metric.ball ζ (Real.exp (-g))) := by
  have hm_iter : MeasurePreserving (T^[i]) μ μ := hT.iterate i
  have hms_sing : MeasurableSet ({ζ} : Set Y) := isClosed_singleton.measurableSet
  have hnull : μ ((T^[i]) ⁻¹' {ζ}) = 0 := by
    rw [hm_iter.measure_preimage hms_sing.nullMeasurableSet, hζ]
  have hae_gt : ({x | g < hittingObservable T x ζ i} : Set Y) =ᵐ[μ]
      ((T^[i]) ⁻¹' Metric.ball ζ (Real.exp (-g))) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull,
      measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull⟩
    · by_contra hnot
      have hne : dist ((T^[i]) x) ζ ≠ 0 := fun hd ↦ hnot (by simp [dist_eq_zero.mp hd])
      exact hx2 ((hittingObservable_gt_iff_mem_ball hne g).mp hx1)
    · by_contra hnot
      have hne : dist ((T^[i]) x) ζ ≠ 0 := fun hd ↦ hnot (by simp [dist_eq_zero.mp hd])
      exact hx2 ((hittingObservable_gt_iff_mem_ball hne g).mpr hx1)
  have hae_inter :
      ({x | g < hittingObservable T x ζ i ∧ hittingObservable T x ζ i - g ≤ u} : Set Y) =ᵐ[μ]
        ((T^[i]) ⁻¹' (Metric.ball ζ (Real.exp (-g)) \ Metric.ball ζ (Real.exp (-u - g)))) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull,
      measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull⟩
    · by_contra hnot
      have hne : dist ((T^[i]) x) ζ ≠ 0 := fun hd ↦ hnot (by simp [dist_eq_zero.mp hd])
      have h1 := hittingObservable_gt_iff_mem_ball hne g
      have h2 := hittingObservable_gt_iff_mem_ball hne (u + g)
      have hexp : -(u + g) = -u - g := by ring
      rw [hexp] at h2
      refine hx2 ⟨h1.mp hx1.1, fun hb ↦ ?_⟩
      have hlt := h2.mpr hb
      linarith [hx1.2]
    · by_contra hnot
      have hne : dist ((T^[i]) x) ζ ≠ 0 := fun hd ↦ hnot (by simp [dist_eq_zero.mp hd])
      have h1 := hittingObservable_gt_iff_mem_ball hne g
      have h2 := hittingObservable_gt_iff_mem_ball hne (u + g)
      have hexp : -(u + g) = -u - g := by ring
      rw [hexp] at h2
      refine hx2 ⟨h1.mpr hx1.1, ?_⟩
      by_contra hgt
      push Not at hgt
      exact hx1.2 (h2.mp (by linarith))
  have hμ_gt : μ {x | g < hittingObservable T x ζ i} = μ (Metric.ball ζ (Real.exp (-g))) := by
    rw [measure_congr hae_gt, hm_iter.measure_preimage measurableSet_ball.nullMeasurableSet]
  have hμ_inter :
      μ {x | g < hittingObservable T x ζ i ∧ hittingObservable T x ζ i - g ≤ u} =
        μ (Metric.ball ζ (Real.exp (-g)) \ Metric.ball ζ (Real.exp (-u - g))) := by
    rw [measure_congr hae_inter, hm_iter.measure_preimage
      (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet]
  have hsub : Metric.ball ζ (Real.exp (-u - g)) ⊆ Metric.ball ζ (Real.exp (-g)) :=
    Metric.ball_subset_ball (Real.exp_le_exp.mpr (by linarith))
  have hr_pos : 0 < μ.real (Metric.ball ζ (Real.exp (-g))) :=
    ENNReal.toReal_pos hpos (measure_ne_top μ _)
  rw [Measure.real, Measure.real, hμ_gt, hμ_inter,
    measure_sdiff hsub measurableSet_ball.nullMeasurableSet (measure_ne_top μ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)]
  change (μ.real (Metric.ball ζ (Real.exp (-g))) -
      μ.real (Metric.ball ζ (Real.exp (-u - g)))) /
      μ.real (Metric.ball ζ (Real.exp (-g))) = _
  field_simp [hr_pos.ne']

/-- Conditional probability identity for threshold exceedances of `hittingObservable`:
`(μ[| {x | g < hittingObservable T x ζ i}]).real {x | hittingObservable T x ζ i - g ≤ u} =
  1 - μ.real (Metric.ball ζ (exp (-u - g))) / μ.real (Metric.ball ζ (exp (-g)))`. -/
theorem cond_hittingObservable_sub_le {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {T : Y → Y} {μ : Measure Y}
    (hT : MeasurePreserving T μ μ) [IsFiniteMeasure μ] {ζ : Y} (hζ : μ {ζ} = 0)
    (i : ℕ) (g : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hpos : μ (Metric.ball ζ (Real.exp (-g))) ≠ 0) :
    (μ[| {x | g < hittingObservable T x ζ i}]).real
        {x | hittingObservable T x ζ i - g ≤ u} =
      1 - μ.real (Metric.ball ζ (Real.exp (-u - g))) /
        μ.real (Metric.ball ζ (Real.exp (-g))) := by
  have hm_obs : Measurable (fun x ↦ hittingObservable T x ζ i) :=
    measurable_hittingObservable hT.measurable ζ i
  have hms_gt : MeasurableSet {x | g < hittingObservable T x ζ i} :=
    measurableSet_lt measurable_const hm_obs
  have hcond : (μ[| {x | g < hittingObservable T x ζ i}]).real
        {x | hittingObservable T x ζ i - g ≤ u} =
      μ.real {x | g < hittingObservable T x ζ i ∧ hittingObservable T x ζ i - g ≤ u} /
        μ.real {x | g < hittingObservable T x ζ i} := by
    rw [Measure.real, ProbabilityTheory.cond_apply hms_gt, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul]
    rfl
  rw [hcond]
  exact hittingObservable_ratio_sub_le hT hζ i g hu hpos

end Observables

/-! ### Local dimension and regular variation of ball measures -/

section RegularVariation

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` has local dimension `d : ℝ` at `ζ : X` if `μ` assigns positive finite mass to
sufficiently small open balls around `ζ` and
$\lim_{r \to 0^+} \frac{\log \mu(B_r(\zeta))}{\log r} = d$. -/
@[expose]
def HasLocalDimensionAt (μ : Measure X) (ζ : X) (d : ℝ) : Prop :=
  (∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ.real (Metric.ball ζ r)) ∧
    Tendsto (fun r : ℝ ↦ Real.log (μ.real (Metric.ball ζ r)) / Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 d)

/-- Definitional unfolding of `HasLocalDimensionAt`. -/
lemma hasLocalDimensionAt_def (μ : Measure X) (ζ : X) (d : ℝ) :
    HasLocalDimensionAt μ ζ d =
      ((∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ.real (Metric.ball ζ r)) ∧
        Tendsto (fun r : ℝ ↦ Real.log (μ.real (Metric.ball ζ r)) / Real.log r)
          (𝓝[>] (0 : ℝ)) (𝓝 d)) :=
  rfl

/-- `HasLocalDimensionAt μ ζ d` implies `MeasureTheory.lowerLocalDim μ ζ = (d : EReal)`. -/
theorem lowerLocalDim_eq_of_hasLocalDimensionAt {μ : Measure X} {ζ : X} {d : ℝ}
    (hdim : HasLocalDimensionAt μ ζ d) :
    lowerLocalDim μ ζ = (d : EReal) := by
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.ball ζ r) ∧ μ (Metric.ball ζ r) ≠ ⊤ :=
    hdim.1.mono fun _ hr ↦
      ⟨(ENNReal.toReal_pos_iff.mp hr).1, (ENNReal.toReal_pos_iff.mp hr).2.ne⟩
  rw [lowerLocalDim_eq_liminf_coe_log_div_log hpos]
  have hcoe : Tendsto
      (fun r : ℝ ↦ ((Real.log (μ.real (Metric.ball ζ r)) / Real.log r : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) :=
    (Continuous.tendsto continuous_coe_real_ereal d).comp hdim.2
  exact hcoe.liminf_eq

/-- A measure `μ` is regularly varying at `ζ : X` with index `γ : ℝ` if
$\lim_{r \to 0^+} \frac{\mu(B_{br}(\zeta))}{\mu(B_r(\zeta))} = b^\gamma$ for every
$b \in (0, 1]$. -/
@[expose]
def IsRegularlyVaryingMeasureAt (μ : Measure X) (ζ : X) (γ : ℝ) : Prop :=
  (∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ.real (Metric.ball ζ r)) ∧
    ∀ b : ℝ, 0 < b → b ≤ 1 →
      Tendsto (fun r : ℝ ↦ μ.real (Metric.ball ζ (b * r)) / μ.real (Metric.ball ζ r))
        (𝓝[>] (0 : ℝ)) (𝓝 (b ^ γ))

/-- Definitional unfolding of `IsRegularlyVaryingMeasureAt`. -/
lemma isRegularlyVaryingMeasureAt_def (μ : Measure X) (ζ : X) (γ : ℝ) :
    IsRegularlyVaryingMeasureAt μ ζ γ =
      ((∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ.real (Metric.ball ζ r)) ∧
        ∀ b : ℝ, 0 < b → b ≤ 1 →
          Tendsto (fun r : ℝ ↦ μ.real (Metric.ball ζ (b * r)) / μ.real (Metric.ball ζ r))
            (𝓝[>] (0 : ℝ)) (𝓝 (b ^ γ))) :=
  rfl

private lemma tendsto_mul_const_nhdsGT {b : ℝ} (hb : 0 < b) :
    Tendsto (fun r : ℝ ↦ b * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((continuous_const_mul b).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hb hr

private lemma eventually_Ioo_zero_one_nhdsGT :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

/-- `IsRegularlyVaryingMeasureAt μ ζ γ` is equivalent to `Asymptotics.IsRegularlyVaryingAtZero`
for the ball-mass function `r ↦ μ.real (Metric.ball ζ r)`. -/
theorem isRegularlyVaryingMeasureAt_iff_isRegularlyVaryingAtZero
    {μ : Measure X} {ζ : X} {γ : ℝ} :
    IsRegularlyVaryingMeasureAt μ ζ γ ↔
      Asymptotics.IsRegularlyVaryingAtZero (fun r : ℝ ↦ μ.real (Metric.ball ζ r)) γ := by
  rw [Asymptotics.isRegularlyVaryingAtZero_iff]
  refine ⟨fun ⟨hpos, hlim⟩ ↦ ⟨hpos, fun c hc ↦ ?_⟩,
    fun ⟨hpos, hlim⟩ ↦ ⟨hpos, fun b hb _ ↦ hlim b hb⟩⟩
  by_cases hc1 : c ≤ 1
  · exact hlim c hc hc1
  · push Not at hc1
    have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hcinv_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1.le
    have h1 := (hlim c⁻¹ hcinv_pos hcinv_le).comp (tendsto_mul_const_nhdsGT hc)
    have h2 : Tendsto (fun r : ℝ ↦
        (μ.real (Metric.ball ζ (c⁻¹ * (c * r))) / μ.real (Metric.ball ζ (c * r)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (((c⁻¹) ^ γ)⁻¹)) :=
      h1.inv₀ (Real.rpow_pos_of_pos hcinv_pos γ).ne'
    have hpow : ((c⁻¹) ^ γ)⁻¹ = c ^ γ := by
      rw [Real.inv_rpow hc.le, inv_inv]
    rw [hpow] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    have hcancel : c⁻¹ * (c * r) = r := by field_simp [hc.ne']
    rw [hcancel, inv_div]

/-- The regular variation index `γ` is uniquely determined when `IsRegularlyVaryingMeasureAt μ ζ γ`
holds. -/
theorem IsRegularlyVaryingMeasureAt.index_unique {μ : Measure X} {ζ : X} {γ₁ γ₂ : ℝ}
    (h₁ : IsRegularlyVaryingMeasureAt μ ζ γ₁) (h₂ : IsRegularlyVaryingMeasureAt μ ζ γ₂) :
    γ₁ = γ₂ := by
  rw [isRegularlyVaryingMeasureAt_iff_isRegularlyVaryingAtZero,
    Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv] at h₁ h₂
  linarith [h₁.index_unique h₂]

private lemma tendsto_dyadic_ballMeasure_log_div {μ : Measure X} {ζ : X} {γ : ℝ}
    (hrv : IsRegularlyVaryingMeasureAt μ ζ γ) :
    Tendsto (fun k : ℕ ↦
        Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ k))) / Real.log ((1 / 2 : ℝ) ^ k))
      atTop (𝓝 γ) := by
  have hb_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hlog_b : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg hb_pos (by norm_num)).ne
  have hdyad_gt : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one hb_pos.le (by norm_num)) ?_
    exact Eventually.of_forall fun k ↦ pow_pos hb_pos k
  obtain ⟨hpos_ev, hlim⟩ := hrv
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
  obtain ⟨δ, hδ_pos, hpos_δ⟩ := hpos_ev
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ_pos (show (1 / 2 : ℝ) < 1 by norm_num)
  have hpos_geK : ∀ m : ℕ, 0 < μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + m))) := by
    intro m
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ (K + m) := pow_pos hb_pos (K + m)
    have hlt : (1 / 2 : ℝ) ^ (K + m) < δ :=
      (pow_le_pow_of_le_one hb_pos.le (by norm_num) (Nat.le_add_right K m)).trans_lt hK
    exact hpos_δ (by simpa [Real.dist_eq, abs_of_pos hpow_pos] using hlt) hpow_pos
  have hstep : Tendsto (fun j : ℕ ↦
      Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + (j + 1)))) /
        μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + j)))) / Real.log (1 / 2 : ℝ))
      atTop (𝓝 γ) := by
    have haddK : Tendsto (fun j : ℕ ↦ K + j) atTop atTop :=
      (tendsto_add_atTop_nat K).congr fun j ↦ Nat.add_comm j K
    have hshift : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (K + j)) atTop (𝓝[>] (0 : ℝ)) :=
      hdyad_gt.comp haddK
    have h1 := ((Real.continuousAt_log (Real.rpow_pos_of_pos hb_pos γ).ne').tendsto.comp
      ((hlim (1 / 2) hb_pos (by norm_num)).comp hshift)).div_const (Real.log (1 / 2 : ℝ))
    rw [Real.log_rpow hb_pos, mul_div_cancel_right₀ _ hlog_b] at h1
    refine h1.congr fun j ↦ ?_
    change Real.log (μ.real (Metric.ball ζ (1 / 2 * (1 / 2) ^ (K + j))) /
        μ.real (Metric.ball ζ ((1 / 2) ^ (K + j)))) / Real.log (1 / 2) = _
    rw [← pow_succ', Nat.add_assoc]
  have hces := hstep.cesaro
  have hconst : Tendsto (fun m : ℕ ↦
      Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ K))) /
        (((K + m : ℕ) : ℝ) * Real.log (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have haddK : Tendsto (fun m : ℕ ↦ K + m) atTop atTop :=
      (tendsto_add_atTop_nat K).congr fun m ↦ Nat.add_comm m K
    have hinv : Tendsto (fun m : ℕ ↦ (((K + m : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp haddK)
    have hmul := (tendsto_const_nhds (x := Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ K))) /
      Real.log (1 / 2 : ℝ))).mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr fun m ↦ ?_
    ring
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((K + m : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ (K : ℝ) * ((m : ℝ))⁻¹) atTop (𝓝 ((K : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hinv
    have hden : Tendsto (fun m : ℕ ↦ ((1 : ℝ) + (K : ℝ) * ((m : ℝ))⁻¹)⁻¹)
        atTop (𝓝 ((1 : ℝ) + 0)⁻¹) :=
      (tendsto_const_nhds.add hinv).inv₀ (by norm_num)
    rw [add_zero, inv_one] at hden
    refine hden.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hm_ne]
    ring
  have hcomb : Tendsto (fun m : ℕ ↦
      Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + m)))) /
        Real.log ((1 / 2 : ℝ) ^ (K + m)))
      atTop (𝓝 (1 * γ + 0)) := by
    refine ((hratio.mul hces).add hconst).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm_ne : ((K + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htele : ∑ j ∈ Finset.range m,
        Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + (j + 1)))) /
          μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + j)))) / Real.log (1 / 2 : ℝ) =
        (Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + m)))) -
          Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ K)))) / Real.log (1 / 2 : ℝ) := by
      rw [← Finset.sum_div]
      congr 1
      have hlog_eq : ∀ j ∈ Finset.range m,
          Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + (j + 1)))) /
            μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + j)))) =
          Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + (j + 1))))) -
            Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + j)))) := fun j _ ↦
        Real.log_div (hpos_geK (j + 1)).ne' (hpos_geK j).ne'
      rw [Finset.sum_congr rfl hlog_eq, Finset.sum_range_sub
        (fun j ↦ Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (K + j)))))]
      simp
    rw [htele, Real.log_pow]
    field_simp [hm_ne, hkm_ne, hlog_b]
    ring
  rw [one_mul, add_zero] at hcomb
  exact (tendsto_add_atTop_iff_nat K).mp
    (hcomb.congr fun m ↦ by rw [Nat.add_comm m K])

/-- If a measure `μ` is regularly varying at `ζ` with index `γ`, then `μ` has local dimension `γ`
at `ζ`. -/
theorem hasLocalDimensionAt_of_isRegularlyVaryingMeasureAt {μ : Measure X} {ζ : X} {γ : ℝ}
    (hrv : IsRegularlyVaryingMeasureAt μ ζ γ) :
    HasLocalDimensionAt μ ζ γ := by
  have hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball ζ r) ≠ ⊤ :=
    hrv.1.mono fun _ hr ↦ (ENNReal.toReal_pos_iff.mp hr).2.ne
  refine ⟨hrv.1, ?_⟩
  have hb_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg hb_pos (by norm_num)
  have hlogb_eq : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hdyad := tendsto_dyadic_ballMeasure_log_div hrv
  let kOf : ℝ → ℕ := fun r ↦ ⌊-Real.log r / Real.log 2⌋₊
  have hkOf_atTop : Tendsto kOf (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hlog2_pos
  have hk_ratio_lo : Tendsto (fun r : ℝ ↦ ((kOf r : ℝ) * Real.log (1 / 2 : ℝ)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ ↦ (kOf r : ℝ) / (-Real.log r / Real.log 2))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hdiv_atTop : Tendsto (fun r : ℝ ↦ -Real.log r / Real.log 2) (𝓝[>] (0 : ℝ)) atTop :=
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hlog2_pos
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun r : ℝ ↦ 1 - (-Real.log r / Real.log 2)⁻¹)
        (h := fun _ ↦ 1) ?_ tendsto_const_nhds ?_ ?_
      · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hdiv_atTop)
      · filter_upwards [hdiv_atTop.eventually_gt_atTop 0] with r hr
        have hlt : -Real.log r / Real.log 2 - 1 ≤ (kOf r : ℝ) :=
          (Nat.sub_one_lt_floor (-Real.log r / Real.log 2)).le
        calc 1 - (-Real.log r / Real.log 2)⁻¹
            = (-Real.log r / Real.log 2) / (-Real.log r / Real.log 2) -
                1 / (-Real.log r / Real.log 2) := by rw [div_self hr.ne', one_div]
          _ = (-Real.log r / Real.log 2 - 1) / (-Real.log r / Real.log 2) := (sub_div _ _ _).symm
          _ ≤ (kOf r : ℝ) / (-Real.log r / Real.log 2) :=
              div_le_div_of_nonneg_right hlt hr.le
      · filter_upwards [hdiv_atTop.eventually_gt_atTop 0] with r hr
        exact (div_le_one hr).mpr (Nat.floor_le hr.le)
    refine h1.congr' ?_
    filter_upwards [eventually_Ioo_zero_one_nhdsGT] with r ⟨hr0, hr1⟩
    have hlogr_ne : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
    rw [hlogb_eq]
    field_simp [hlog2_pos.ne', hlogr_ne]
  have hk_ratio_hi : Tendsto
      (fun r : ℝ ↦ (((kOf r + 1 : ℕ) : ℝ) * Real.log (1 / 2 : ℝ)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hstep : Tendsto (fun r : ℝ ↦ ((kOf r + 1 : ℕ) : ℝ) / (kOf r : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun r : ℝ ↦ (1 : ℝ) + ((kOf r : ℝ))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hkOf_atTop))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hkOf_atTop.eventually_ge_atTop 1] with r hr
      have hkne : (kOf r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hkne]
    have hmul := hstep.mul hk_ratio_lo
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hkOf_atTop.eventually_ge_atTop 1, eventually_Ioo_zero_one_nhdsGT]
      with r hr ⟨hr0, hr1⟩
    have hkne : (kOf r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlogr_ne : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
    field_simp [hkne, hlogr_ne]
  have hlo : Tendsto (fun r : ℝ ↦
      (Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r)))) /
        Real.log ((1 / 2 : ℝ) ^ (kOf r))) *
      (((kOf r : ℝ) * Real.log (1 / 2 : ℝ)) / Real.log r))
      (𝓝[>] (0 : ℝ)) (𝓝 (γ * 1)) :=
    (hdyad.comp hkOf_atTop).mul hk_ratio_lo
  have hhi : Tendsto (fun r : ℝ ↦
      (Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r + 1)))) /
        Real.log ((1 / 2 : ℝ) ^ (kOf r + 1))) *
      ((((kOf r + 1 : ℕ) : ℝ) * Real.log (1 / 2 : ℝ)) / Real.log r))
      (𝓝[>] (0 : ℝ)) (𝓝 (γ * 1)) :=
    ((hdyad.comp (tendsto_add_atTop_nat 1)).comp hkOf_atTop).mul hk_ratio_hi
  rw [mul_one] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · have hdyad_k : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) ^ (kOf r)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hb_pos.le (by norm_num)).comp hkOf_atTop) ?_
      exact Eventually.of_forall fun r ↦ pow_pos hb_pos (kOf r)
    filter_upwards [eventually_Ioo_zero_one_nhdsGT, hrv.1, hdyad_k.eventually hfin,
      hkOf_atTop.eventually_ge_atTop 1] with r ⟨hr0, hr1⟩ hpos_r hfin_k hk1
    have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    have hr_le : r ≤ (1 / 2 : ℝ) ^ (kOf r) := by
      have hk_le : (kOf r : ℝ) ≤ -Real.log r / Real.log 2 :=
        Nat.floor_le (div_nonneg (neg_nonneg.mpr hlogr_neg.le) hlog2_pos.le)
      have hmul_le : (kOf r : ℝ) * Real.log 2 ≤ -Real.log r := (le_div_iff₀ hlog2_pos).mp hk_le
      have hpow_eq : (1 / 2 : ℝ) ^ (kOf r) = Real.exp (-((kOf r : ℝ) * Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos, hlogb_eq]
        ring_nf
      rw [hpow_eq]
      conv_lhs => rw [← Real.exp_log hr0]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmeas_le : μ.real (Metric.ball ζ r) ≤ μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r))) :=
      ENNReal.toReal_mono hfin_k (measure_mono (Metric.ball_subset_ball hr_le))
    have hlog_le : Real.log (μ.real (Metric.ball ζ r)) ≤
        Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r)))) :=
      Real.log_le_log hpos_r hmeas_le
    have hdiv_ge : Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r)))) / Real.log r ≤
        Real.log (μ.real (Metric.ball ζ r)) / Real.log r :=
      div_le_div_of_nonpos_of_le hlogr_neg.le hlog_le
    have hkne : (kOf r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r)))) /
        Real.log ((1 / 2 : ℝ) ^ (kOf r)) *
        (((kOf r : ℝ) * Real.log (1 / 2 : ℝ)) / Real.log r) =
        Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r)))) / Real.log r := by
      rw [Real.log_pow]
      field_simp [hkne, hlogb_neg.ne, hlogr_neg.ne]
    rwa [hrew]
  · have hdyad_k1 : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) ^ (kOf r + 1))
        (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((tendsto_pow_atTop_nhds_zero_of_lt_one hb_pos.le (by norm_num)).comp
          (tendsto_add_atTop_nat 1)).comp hkOf_atTop) ?_
      exact Eventually.of_forall fun r ↦ pow_pos hb_pos (kOf r + 1)
    filter_upwards [eventually_Ioo_zero_one_nhdsGT, hfin, hdyad_k1.eventually hrv.1]
      with r ⟨hr0, hr1⟩ hfin_r hpos_k1
    have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    have hlt_r : (1 / 2 : ℝ) ^ (kOf r + 1) < r := by
      have hlt_k1 : -Real.log r / Real.log 2 < ((kOf r + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (-Real.log r / Real.log 2)
      have hmul_lt : -Real.log r < ((kOf r + 1 : ℕ) : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hlog2_pos).mp hlt_k1
      have hpow_eq : (1 / 2 : ℝ) ^ (kOf r + 1) =
          Real.exp (-(((kOf r + 1 : ℕ) : ℝ) * Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos, hlogb_eq]
        ring_nf
      rw [hpow_eq]
      conv_rhs => rw [← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hmeas_le : μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r + 1))) ≤
        μ.real (Metric.ball ζ r) :=
      ENNReal.toReal_mono hfin_r (measure_mono (Metric.ball_subset_ball hlt_r.le))
    have hlog_le : Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r + 1)))) ≤
        Real.log (μ.real (Metric.ball ζ r)) :=
      Real.log_le_log hpos_k1 hmeas_le
    have hdiv_le : Real.log (μ.real (Metric.ball ζ r)) / Real.log r ≤
        Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r + 1)))) / Real.log r :=
      div_le_div_of_nonpos_of_le hlogr_neg.le hlog_le
    have hk1ne : ((kOf r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hrew : Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r + 1)))) /
        Real.log ((1 / 2 : ℝ) ^ (kOf r + 1)) *
        ((((kOf r + 1 : ℕ) : ℝ) * Real.log (1 / 2 : ℝ)) / Real.log r) =
        Real.log (μ.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (kOf r + 1)))) / Real.log r := by
      rw [Real.log_pow]
      field_simp [hk1ne, hlogb_neg.ne, hlogr_neg.ne]
    rwa [hrew]

/-- Equality $\gamma = \Delta^l_\zeta$ between the regular variation index and the local
dimension when both exist. -/
theorem localDim_eq_regularVariationIndex {μ : Measure X} {ζ : X} {d γ : ℝ}
    (hdim : HasLocalDimensionAt μ ζ d) (hrv : IsRegularlyVaryingMeasureAt μ ζ γ) :
    γ = d :=
  tendsto_nhds_unique (hasLocalDimensionAt_of_isRegularlyVaryingMeasureAt hrv).2 hdim.2

/-- When `μ` is regularly varying at `ζ` with index `d`, the normalized factor
$l(r) = \mu(B_r(\zeta)) r^{-d}$ is slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_ballMeasure_mul_rpow_neg {μ : Measure X} {ζ : X} {d : ℝ}
    (hrv : IsRegularlyVaryingMeasureAt μ ζ d) :
    Asymptotics.IsSlowlyVaryingAtZero (fun r : ℝ ↦ r ^ (-d) * μ.real (Metric.ball ζ r)) := by
  rw [isRegularlyVaryingMeasureAt_iff_isRegularlyVaryingAtZero,
    Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv,
    Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul,
    Asymptotics.isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv] at hrv
  refine hrv.congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [inv_inv, Real.inv_rpow hr.le, neg_neg]
  rw [← Real.rpow_neg hr.le]

/-- Under `HasLocalDimensionAt μ ζ d`, the normalized factor $l(r) = r^{-d} \mu(B_r(\zeta))$
satisfies $\lim_{r \to 0^+} \frac{\log l(r)}{\log r} = 0$. -/
theorem tendsto_log_slowlyVarying_factor_div_log {μ : Measure X} {ζ : X} {d : ℝ}
    (hdim : HasLocalDimensionAt μ ζ d) :
    Tendsto (fun r : ℝ ↦ Real.log (r ^ (-d) * μ.real (Metric.ball ζ r)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsub : Tendsto
      (fun r : ℝ ↦ Real.log (μ.real (Metric.ball ζ r)) / Real.log r - d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using hdim.2.sub_const d
  refine hsub.congr' ?_
  filter_upwards [hdim.1, eventually_Ioo_zero_one_nhdsGT] with r hr_pos ⟨hr0, hr1⟩
  have hrpow_pos : 0 < r ^ (-d) := Real.rpow_pos_of_pos hr0 (-d)
  have hlogr_ne : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
  rw [Real.log_mul hrpow_pos.ne' hr_pos.ne', Real.log_rpow hr0 (-d)]
  field_simp [hlogr_ne]
  ring

/-- Under regular variation with index `d` at `ζ`, the Peaks-over-Threshold ball-mass excess ratio
converges to the exponential distribution $1 - e^{-d u}$ for every $u \ge 0$. -/
theorem tendsto_exceedanceCDF_exponential {μ : Measure X} {ζ : X} {d : ℝ}
    (hrv : IsRegularlyVaryingMeasureAt μ ζ d) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun g : ℝ ↦
        1 - μ.real (Metric.ball ζ (Real.exp (-u - g))) / μ.real (Metric.ball ζ (Real.exp (-g))))
      atTop (𝓝 (1 - Real.exp (-d * u))) := by
  have hb_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hb_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_gt : Tendsto (fun g : ℝ ↦ Real.exp (-g)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) ?_
    exact Eventually.of_forall fun g ↦ Real.exp_pos (-g)
  have hlim := (hrv.2 (Real.exp (-u)) hb_pos hb_le).comp hexp_gt
  have hpow : (Real.exp (-u)) ^ d = Real.exp (-d * u) := by
    rw [← Real.exp_mul]
    ring_nf
  rw [hpow] at hlim
  refine (tendsto_const_nhds.sub hlim).congr fun g ↦ ?_
  dsimp only [Function.comp_apply]
  have hexp_add : Real.exp (-u) * Real.exp (-g) = Real.exp (-u - g) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp_add]

/-- End-to-end Peaks-over-Threshold convergence for `hittingObservable`: for a `T`-invariant
finite measure `μ` with `μ {ζ} = 0` that is regularly varying at `ζ` with index `d`, the
conditional exceedance distribution converges to $1 - e^{-d u}$ for every $u \ge 0$. -/
theorem tendsto_cond_hittingObservable_exponential {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {T : Y → Y} {μ : Measure Y}
    (hT : MeasurePreserving T μ μ) [IsFiniteMeasure μ] {ζ : Y} (hζ : μ {ζ} = 0)
    {d : ℝ} (hrv : IsRegularlyVaryingMeasureAt μ ζ d) (i : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun g : ℝ ↦
        (μ[| {x | g < hittingObservable T x ζ i}]).real
          {x | hittingObservable T x ζ i - g ≤ u})
      atTop (𝓝 (1 - Real.exp (-d * u))) := by
  have hexp_gt : Tendsto (fun g : ℝ ↦ Real.exp (-g)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      (Eventually.of_forall fun g ↦ Real.exp_pos (-g))
  refine (tendsto_exceedanceCDF_exponential hrv hu).congr' ?_
  filter_upwards [hexp_gt.eventually hrv.1] with g hpos
  exact (cond_hittingObservable_sub_le hT hζ i g hu
    (ENNReal.toReal_pos_iff.mp hpos).1.ne').symm

end RegularVariation

end

end Papers.arxiv_2411_14297
