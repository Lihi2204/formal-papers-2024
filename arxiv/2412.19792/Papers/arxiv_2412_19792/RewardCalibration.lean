module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Balashankar, Ziteng Sun, Jonathan
   Berant, Jacob Eisenstein, Michael Collins, Adrian Hutter, Jong Lee, Chirag Nagpal, Flavien
   Prost, Aradhana Sinha, Ananda Theertha Suresh, Ahmad Beirami, "InfAlign: Inference-aware
   language model alignment", arXiv:2412.19792 (v1), https://arxiv.org/abs/2412.19792. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19792.Defs
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import TauCeti.Probability.Quantile
import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz

/-!
# Properties of Reward Calibration (`arXiv:2412.19792v1`)

Formalizes the properties of the calibrated reward `C_{r, μ}(x, y)` (Section 4.1,
`lem:monotone`, `lem:canonical`, `lem:reward_uniform`) and the finite-sample
Dvoretzky–Kiefer–Wolfowitz error bound for empirical reward calibration (Section 4.4,
`sec:implementation`) from Balashankar et al., *InfAlign: Inference-aware language model
alignment* (`arXiv:2412.19792v1`):

## Main declarations

- `Papers.arxiv_2412_19792.calibratedReward_mem_Icc`,
  `Papers.arxiv_2412_19792.calibratedReward_monotone`: boundedness and monotonicity of
  calibrated rewards (`lem:monotone`, `ctrl_new.tex:58-62`).
- `Papers.arxiv_2412_19792.calibratedReward_comp_strictMono`,
  `Papers.arxiv_2412_19792.calibratedReward_comp_strictMono_eq`: invariance under strictly
  increasing reward transformations (`lem:canonical`, `ctrl_new.tex:68-76`).
- `Papers.arxiv_2412_19792.calibratedReward_eq_cdf_of_continuous`,
  `Papers.arxiv_2412_19792.volume_restrict_Icc_eq_uniformMeasure`,
  `Papers.arxiv_2412_19792.lem_reward_uniform`,
  `Papers.arxiv_2412_19792.integral_comp_calibratedReward_eq`,
  `Papers.arxiv_2412_19792.integral_comp_calibratedReward_eq_setIntegral`: uniform
  distribution of calibrated rewards for continuous policies (`lem:reward_uniform`,
  `ctrl_new.tex:80-90`).
- `Papers.arxiv_2412_19792.calibratedReward_eq_cdf_add_measureReal_Iio`,
  `Papers.arxiv_2412_19792.empiricalCalibratedReward_eq_cdf_add_measureReal_Iio`,
  `Papers.arxiv_2412_19792.abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist`,
  `Papers.arxiv_2412_19792.abs_empiricalCalibratedReward_sub_le_ks`,
  `Papers.arxiv_2412_19792.lem_empirical_calibration_dkw`,
  `Papers.arxiv_2412_19792.lem_empirical_calibration_dkw_sSup`: uniform concentration of
  empirical reward calibration via the Dvoretzky–Kiefer–Wolfowitz inequality
  (`sec:implementation`, `main.tex:617-623`).

All results in this module (including the DKW bounds via `PaperLib`) use only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_19792

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section CalibrationProperties

variable {X Y : Type*} [MeasurableSpace Y]

/-- **Boundedness of calibrated rewards** (`lem:monotone`, `ctrl_new.tex:58-62`): for a
probability measure `μ` and measurable reward `r x`, the calibrated reward `C_{r, μ}(x, y)`
lies in `[0, 1]`. -/
theorem calibratedReward_mem_Icc {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ : Measure Y) [IsProbabilityMeasure μ] (y : Y) :
    calibratedReward r μ x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨calibratedReward_nonneg r μ x y, calibratedReward_le_one hr μ y⟩

/-- **Monotonicity of calibrated rewards** (`lem:monotone`, `ctrl_new.tex:58-62`): for a finite
measure `μ` and measurable reward `r x`, `r x z ≤ r x y` implies
`C_{r, μ}(x, z) ≤ C_{r, μ}(x, y)`. -/
theorem calibratedReward_monotone {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ : Measure Y) [IsFiniteMeasure μ] {z y : Y} (h : r x z ≤ r x y) :
    calibratedReward r μ x z ≤ calibratedReward r μ x y := by
  rw [calibratedReward_def, calibratedReward_def]
  exact integral_mono (integrable_winIndicator_right hr μ z)
    (integrable_winIndicator_right hr μ y) (fun w ↦ winIndicator_mono_left h w)

/-- **Invariance under strictly monotone reward transformations** (`lem:canonical`,
`ctrl_new.tex:68-76`): for any measure `μ` and strictly monotone increasing `m : ℝ → ℝ`,
`C_{m ∘ r, μ}(x, y) = C_{r, μ}(x, y)`. -/
theorem calibratedReward_comp_strictMono {r : X → Y → ℝ} {m : ℝ → ℝ} (hm : StrictMono m)
    (μ : Measure Y) (x : X) (y : Y) :
    calibratedReward (fun x' y' ↦ m (r x' y')) μ x y = calibratedReward r μ x y := by
  simp only [calibratedReward_def, winIndicator_comp_strictMono hm]

/-- **Function-level invariance under strictly monotone reward transformations**
(`lem:canonical`, `ctrl_new.tex:68-76`): `C_{m ∘ r, μ} = C_{r, μ}` for any measure `μ` and
strictly monotone increasing `m : ℝ → ℝ`. -/
theorem calibratedReward_comp_strictMono_eq {r : X → Y → ℝ} {m : ℝ → ℝ} (hm : StrictMono m)
    (μ : Measure Y) :
    calibratedReward (fun x' y' ↦ m (r x' y')) μ = calibratedReward r μ := by
  ext x y
  exact calibratedReward_comp_strictMono hm μ x y

/-- For a continuous policy `μ` at prompt `x`, the calibrated reward agrees everywhere with the
pushforward reward CDF: `C_{r, μ}(x, y) = cdf (μ.map (r x)) (r x y)`. -/
theorem calibratedReward_eq_cdf_of_continuous {r : X → Y → ℝ} {μ : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) (y : Y) :
    calibratedReward r μ x y = cdf (μ.map (r x)) (r x y) := by
  obtain ⟨hprob, hr, hnull⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hsing : {z | r x y = r x z} = (r x) ⁻¹' {r x y} := by
    ext z
    simp [eq_comm]
  have hzero : μ {z | r x y = r x z} = 0 := by
    rw [hsing, ← Measure.map_apply hr (measurableSet_singleton _)]
    exact measure_singleton _
  have hzero_real : μ.real {z | r x y = r x z} = 0 := by
    simp [Measure.real, hzero]
  have hsub : (r x) ⁻¹' Set.Iic (r x y) = {z | r x z < r x y} ∪ {z | r x y = r x z} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq]
    rw [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint {z | r x z < r x y} {z | r x y = r x z} := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact h1.ne h2.symm
  have hm2 : MeasurableSet {z | r x y = r x z} := measurableSet_eq_fun measurable_const hr
  have hreal_lt : μ.real {z | r x z < r x y} = (μ.map (r x)).real (Set.Iic (r x y)) := by
    rw [map_measureReal_apply hr measurableSet_Iic, hsub, measureReal_union hdisj hm2,
      hzero_real, add_zero]
  rw [calibratedReward_eq_measureReal hr μ y, hzero_real, mul_zero, add_zero, hreal_lt,
    ← cdf_eq_real]

/-- Lebesgue measure restricted to `[0, 1]` equals `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem volume_restrict_Icc_eq_uniformMeasure :
    volume.restrict (Set.Icc (0 : ℝ) 1) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm

/-- **Uniformity of calibrated rewards** (`lem:reward_uniform`, `ctrl_new.tex:80-90`): for a
continuous policy `μ` at prompt `x`, pushing `μ` forward by `C_{r, μ}(x, ·)` yields the uniform
distribution on `[0, 1]`. -/
theorem lem_reward_uniform {r : X → Y → ℝ} {μ : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) :
    μ.map (calibratedReward r μ x) = TauCeti.Probability.uniformMeasure 0 1 := by
  obtain ⟨hprob, hr, hnull⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hfun : calibratedReward r μ x = cdf (μ.map (r x)) ∘ r x := by
    ext y
    exact calibratedReward_eq_cdf_of_continuous hc y
  rw [hfun, ← Measure.map_map (cdf (μ.map (r x))).mono.measurable hr,
    Measure.cdf_map_eq_volume_restrict (μ.map (r x)), volume_restrict_Icc_eq_uniformMeasure]

/-- Expected value of any measurable transformation of the calibrated reward under a continuous
policy equals its Lebesgue integral over `[0, 1]`. -/
theorem integral_comp_calibratedReward_eq {r : X → Y → ℝ} {μ : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (calibratedReward r μ x y) ∂μ = ∫ u in (0 : ℝ)..1, f u := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hm : AEMeasurable (calibratedReward r μ x) μ :=
    (measurable_calibratedReward hr μ).aemeasurable
  calc
    ∫ y, f (calibratedReward r μ x y) ∂μ
      = ∫ u, f u ∂(μ.map (calibratedReward r μ x)) :=
          (integral_map hm hf.aestronglyMeasurable).symm
    _ = ∫ u, f u ∂(TauCeti.Probability.uniformMeasure 0 1) := by
          rw [lem_reward_uniform hc]
    _ = ∫ u in (0 : ℝ)..1, f u := by
          rw [TauCeti.Probability.integral_uniformMeasure zero_le_one f]
          simp

/-- Set-integral form of `integral_comp_calibratedReward_eq` over `Set.Ioc 0 1`. -/
theorem integral_comp_calibratedReward_eq_setIntegral {r : X → Y → ℝ} {μ : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (calibratedReward r μ x y) ∂μ = ∫ u in Set.Ioc (0 : ℝ) 1, f u := by
  rw [integral_comp_calibratedReward_eq hc hf, intervalIntegral.integral_of_le zero_le_one]

/-- Integrability of a measurable function composed with `calibratedReward` is equivalent to
integrability on `(0, 1]` when the policy is continuous. -/
theorem integrable_comp_calibratedReward_iff {r : X → Y → ℝ} {μ : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun y ↦ f (calibratedReward r μ x y)) μ ↔ IntegrableOn f (Set.Ioc (0 : ℝ) 1) := by
  obtain ⟨_, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hm : AEMeasurable (calibratedReward r μ x) μ :=
    (measurable_calibratedReward hr μ).aemeasurable
  change Integrable (f ∘ calibratedReward r μ x) μ ↔ IntegrableOn f (Set.Ioc (0 : ℝ) 1)
  rw [← integrable_map_measure hf.aestronglyMeasurable hm, lem_reward_uniform hc,
    ← volume_restrict_Icc_eq_uniformMeasure, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    IntegrableOn]

end CalibrationProperties

section EmpiricalCalibrationDKW

private noncomputable def leftCdf (Q : Measure ℝ) (t : ℝ) : ℝ :=
  Q.real (Set.Iio t)

private lemma leftCdf_eq (Q : Measure ℝ) (t : ℝ) : leftCdf Q t = Q.real (Set.Iio t) :=
  rfl

/-- Exact tie-preserving expression for the calibrated reward in terms of the right-continuous
CDF and left-limit CDF of the pushforward reward distribution `μ.map (r x)`. -/
theorem calibratedReward_eq_cdf_add_measureReal_Iio {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ : Measure Y) [IsProbabilityMeasure μ] (y : Y) :
    calibratedReward r μ x y =
      (cdf (μ.map (r x)) (r x y) + (μ.map (r x)).real (Set.Iio (r x y))) / 2 := by
  have hlt_pre : {z | r x z < r x y} = (r x) ⁻¹' Set.Iio (r x y) := rfl
  have hIic_split : (r x) ⁻¹' Set.Iic (r x y) = {z | r x z < r x y} ∪ {z | r x y = r x z} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq]
    rw [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint {z | r x z < r x y} {z | r x y = r x z} := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact h1.ne h2.symm
  have hm2 : MeasurableSet {z | r x y = r x z} := measurableSet_eq_fun measurable_const hr
  have hcdf_eq : cdf (μ.map (r x)) (r x y) =
      μ.real {z | r x z < r x y} + μ.real {z | r x y = r x z} := by
    rw [cdf_eq_real, map_measureReal_apply hr measurableSet_Iic, hIic_split,
      measureReal_union hdisj hm2]
  have hleft_eq : (μ.map (r x)).real (Set.Iio (r x y)) = μ.real {z | r x z < r x y} := by
    rw [map_measureReal_apply hr measurableSet_Iio, hlt_pre]
  rw [calibratedReward_eq_measureReal hr μ y, hcdf_eq, hleft_eq]
  ring

private lemma empiricalMeasureOfFintype_real_apply {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ).real s =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, s.indicator (1 : ℝ → ℝ) (v i) := by
  rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : v i ∈ s <;> simp [hi]
  · intro i _
    by_cases hi : v i ∈ s <;> simp [hi]

/-- Exact tie-preserving expression for the empirical calibrated reward in terms of the empirical
CDF and left-limit empirical CDF of the sample rewards `(r x (z i))_{i ∈ κ}`. -/
theorem empiricalCalibratedReward_eq_cdf_add_measureReal_Iio {X Y κ : Type*}
    [Fintype κ] [Nonempty κ] (r : X → Y → ℝ) (x : X) (z : κ → Y) (y : Y) :
    empiricalCalibratedReward r x z y =
      (cdf (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ r x (z i)) : Measure ℝ)
          (r x y) +
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ r x (z i)) : Measure ℝ).real
          (Set.Iio (r x y))) / 2 := by
  let v : κ → ℝ := fun i ↦ r x (z i)
  let Qhat : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ)
  change empiricalCalibratedReward r x z y = (cdf Qhat (r x y) + Qhat.real (Set.Iio (r x y))) / 2
  have hcdf : cdf Qhat (r x y) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, (Set.Iic (r x y)).indicator (1 : ℝ → ℝ) (v i) := by
    rw [cdf_eq_real]
    exact empiricalMeasureOfFintype_real_apply v measurableSet_Iic
  have hIio : Qhat.real (Set.Iio (r x y)) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, (Set.Iio (r x y)).indicator (1 : ℝ → ℝ) (v i) :=
    empiricalMeasureOfFintype_real_apply v measurableSet_Iio
  rw [empiricalCalibratedReward_def, hcdf, hIio]
  have hsum :
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, (Set.Iic (r x y)).indicator (1 : ℝ → ℝ) (v i) +
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, (Set.Iio (r x y)).indicator (1 : ℝ → ℝ) (v i) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ i : κ, ((Set.Iic (r x y)).indicator (1 : ℝ → ℝ) (v i) +
          (Set.Iio (r x y)).indicator (1 : ℝ → ℝ) (v i)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
  rw [hsum, mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [winIndicator_def]
  rcases lt_trichotomy (r x (z i)) (r x y) with hlt | heq | hgt
  · simp [v, hlt, hlt.le, hlt.ne']
  · simp [v, heq]
  · simp [v, not_le_of_gt hgt, not_lt_of_gt hgt, ne_of_lt hgt]

/-- The Kolmogorov–Smirnov distance dominates the difference of left-limit CDFs `Q.real (Iio t)`
for any two Borel probability measures on `ℝ`. -/
theorem abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : ℝ) :
    |P.real (Set.Iio t) - Q.real (Set.Iio t)| ≤ kolmogorovSmirnovDist P Q := by
  let A : ℕ → Set ℝ := fun n ↦ Set.Iic (t - 1 / ((n : ℝ) + 1))
  have hmono : Monotone A := by
    intro m n hmn s hs
    simp only [A, Set.mem_Iic] at hs ⊢
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le hm_pos hle
    linarith
  have hUnion : (⋃ n : ℕ, A n) = Set.Iio t := by
    ext s
    simp only [Set.mem_iUnion, A, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
      exact ⟨n, by linarith⟩
  have htend_meas : ∀ (R : Measure ℝ) [IsProbabilityMeasure R],
      Tendsto (fun n : ℕ ↦ cdf R (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 (leftCdf R t)) := by
    intro R _
    have hmeas : Tendsto (fun n : ℕ ↦ R (A n)) atTop (𝓝 (R (Set.Iio t))) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    have hreal : Tendsto (fun n : ℕ ↦ R.real (A n)) atTop (𝓝 (leftCdf R t)) := by
      rw [leftCdf_eq]
      exact (ENNReal.continuousAt_toReal (measure_ne_top R (Set.Iio t))).tendsto.comp hmeas
    refine hreal.congr fun n ↦ ?_
    exact (cdf_eq_real R (t - 1 / ((n : ℝ) + 1))).symm
  have hdiff : Tendsto
      (fun n : ℕ ↦ |cdf P (t - 1 / ((n : ℝ) + 1)) - cdf Q (t - 1 / ((n : ℝ) + 1))|)
      atTop (𝓝 |leftCdf P t - leftCdf Q t|) :=
    ((htend_meas P).sub (htend_meas Q)).abs
  rw [← leftCdf_eq P t, ← leftCdf_eq Q t]
  refine le_of_tendsto hdiff (Eventually.of_forall fun n ↦ ?_)
  exact abs_cdf_sub_le_kolmogorovSmirnovDist P Q (t - 1 / ((n : ℝ) + 1))

/-- Deterministic pointwise error bound: the uniform error between empirical and population
calibrated rewards is bounded by the Kolmogorov–Smirnov distance between the empirical and
population pushforward reward distributions. -/
theorem abs_empiricalCalibratedReward_sub_le_ks {X Y κ : Type*} [MeasurableSpace Y]
    [Fintype κ] [Nonempty κ] {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    (μ : Measure Y) [IsProbabilityMeasure μ] (z : κ → Y) :
    ∀ y : Y,
      |empiricalCalibratedReward r x z y - calibratedReward r μ x y| ≤
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ r x (z i)) : Measure ℝ)
          (μ.map (r x)) := by
  intro y
  let Qhat : Measure ℝ :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ r x (z i)) : Measure ℝ)
  let Q : Measure ℝ := μ.map (r x)
  rw [empiricalCalibratedReward_eq_cdf_add_measureReal_Iio r x z y,
    calibratedReward_eq_cdf_add_measureReal_Iio hr μ y]
  have h1 : |cdf Qhat (r x y) - cdf Q (r x y)| ≤ kolmogorovSmirnovDist Qhat Q :=
    abs_cdf_sub_le_kolmogorovSmirnovDist Qhat Q (r x y)
  have h2 : |Qhat.real (Set.Iio (r x y)) - Q.real (Set.Iio (r x y))| ≤
      kolmogorovSmirnovDist Qhat Q :=
    abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist Qhat Q (r x y)
  have halg :
      |(cdf Qhat (r x y) + Qhat.real (Set.Iio (r x y))) / 2 -
          (cdf Q (r x y) + Q.real (Set.Iio (r x y))) / 2| =
        |(cdf Qhat (r x y) - cdf Q (r x y)) +
          (Qhat.real (Set.Iio (r x y)) - Q.real (Set.Iio (r x y)))| / 2 := by
    have hsub :
        (cdf Qhat (r x y) + Qhat.real (Set.Iio (r x y))) / 2 -
          (cdf Q (r x y) + Q.real (Set.Iio (r x y))) / 2 =
        ((cdf Qhat (r x y) - cdf Q (r x y)) +
          (Qhat.real (Set.Iio (r x y)) - Q.real (Set.Iio (r x y)))) / 2 := by ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [halg]
  have htri :
      |(cdf Qhat (r x y) - cdf Q (r x y)) +
          (Qhat.real (Set.Iio (r x y)) - Q.real (Set.Iio (r x y)))| ≤
        |cdf Qhat (r x y) - cdf Q (r x y)| +
          |Qhat.real (Set.Iio (r x y)) - Q.real (Set.Iio (r x y))| :=
    abs_add_le _ _
  linarith

/-- **Empirical calibration concentration bound** (`sec:implementation`, `main.tex:617-623`): for
measurable reward `r x`, measurable i.i.d. rollouts `(Z_i)_{i ∈ κ}` distributed according to
`μ`, and any `δ > 0`, with probability at least `1 - δ` the empirical calibrated reward
approximates the true calibrated reward uniformly over `y : Y` within
`√(log(2 / δ) / (2 |κ|))`. -/
theorem lem_empirical_calibration_dkw {Ω X Y κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype κ] [Nonempty κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {Z : κ → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, P.map (Z i) = μ)
    (hindep : iIndepFun Z P) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ y : Y,
      |empiricalCalibratedReward r x (fun i ↦ Z i ω) y - calibratedReward r μ x y| ≤
        Real.sqrt (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)))} := by
  by_cases hδ2 : δ ≤ 2
  · let η : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)))
    let R : κ → Ω → ℝ := fun i ω ↦ r x (Z i ω)
    have hR : ∀ i, Measurable (R i) := fun i ↦ hr.comp (hZ i)
    have hmapR : ∀ i, P.map (R i) = μ.map (r x) := fun i ↦ by
      change P.map ((r x) ∘ (Z i)) = μ.map (r x)
      rw [← Measure.map_map hr (hZ i), hmap i]
    have hindepR : iIndepFun R P := hindep.comp (fun _ ↦ r x) (fun _ ↦ hr)
    have hdkw := measureReal_kolmogorovSmirnovDist_le_ge hR hmapR hindepR
      (Real.sqrt_nonneg (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ))))
    have hlog_nonneg : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr hδ2)
    have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have harg_nonneg : 0 ≤ Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)) :=
      div_nonneg hlog_nonneg (by positivity)
    have hsq : η ^ 2 = Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)) :=
      Real.sq_sqrt harg_nonneg
    have hexp : 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) = δ := by
      have hmul : -2 * (Fintype.card κ : ℝ) * η ^ 2 = -Real.log (2 / δ) := by
        rw [hsq]
        have hne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
        field_simp
      rw [hmul, Real.exp_neg, Real.exp_log (div_pos two_pos hδ)]
      field_simp
    change 1 - 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) ≤
      P.real {ω | kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ R i ω) : Measure ℝ)
        (μ.map (r x)) ≤ η} at hdkw
    rw [hexp] at hdkw
    have hsub : {ω | kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ R i ω) : Measure ℝ)
        (μ.map (r x)) ≤ η} ⊆
        {ω | ∀ y : Y,
          |empiricalCalibratedReward r x (fun i ↦ Z i ω) y - calibratedReward r μ x y| ≤ η} := by
      intro ω hω y
      exact (abs_empiricalCalibratedReward_sub_le_ks hr μ (fun i ↦ Z i ω) y).trans hω
    exact hdkw.trans (measureReal_mono hsub)
  · have hlt : 1 - δ < 0 := by linarith
    exact hlt.le.trans measureReal_nonneg

/-- Supremum formulation of `lem_empirical_calibration_dkw` over a nonempty response space `Y`. -/
theorem lem_empirical_calibration_dkw_sSup {Ω X Y κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [Nonempty Y] [Fintype κ] [Nonempty κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {r : X → Y → ℝ} {x : X} (hr : Measurable (r x))
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {Z : κ → Ω → Y} (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, P.map (Z i) = μ)
    (hindep : iIndepFun Z P) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω |
      sSup (Set.range fun y : Y ↦
        |empiricalCalibratedReward r x (fun i ↦ Z i ω) y - calibratedReward r μ x y|) ≤
        Real.sqrt (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)))} := by
  refine (lem_empirical_calibration_dkw hr hZ hmap hindep hδ).trans (measureReal_mono ?_)
  intro ω hω
  exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hω)

end EmpiricalCalibrationDKW

end Papers.arxiv_2412_19792

end
