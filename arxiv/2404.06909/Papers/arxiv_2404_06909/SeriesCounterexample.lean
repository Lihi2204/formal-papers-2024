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

public import Papers.arxiv_2404_06909.AgingClasses

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Series-System Counterexample Analysis (`arXiv:2404.06909v1`, Subsection 3.2)

Formalization and errata analysis of Counterexample 3.1 from `arXiv:2404.06909v1` (2024-04-10):
tail-repaired component probability laws `counterexampleComp1` and `counterexampleComp2`, their
independent series system `counterexampleSeriesMeasure`, baseline `IsIwAFR` membership under
distinct weights `w₁ ≠ w₂`, component non-`IsIFRA` / non-`IsIwAFR 1` witnesses
(`not_isIFRA_counterexampleComp1`, `not_isIwAFR_one_counterexampleComp1`), and source discrepancies
counterexamples.

## Main declarations

- `counterexampleRawWeight1`, `counterexampleWeight1`, `counterexampleHazard1`,
  `counterexampleWeight2`, `counterexampleHazard2`, `counterexampleComp1`, `counterexampleComp2`,
  `counterexampleSeriesMeasure`, `counterexampleRawSeriesHazard`,
  `counterexampleRawSeriesMeasure`.
- `not_isProbabilityMeasure_weightedSurvivalMeasure_raw1`,
  `isProbabilityMeasure_counterexampleComp1`, `isProbabilityMeasure_counterexampleComp2`,
  `isProbabilityMeasure_counterexampleSeriesMeasure`,
  `isProbabilityMeasure_counterexampleRawSeriesMeasure`.
- `isIwAFR_weibullMeasure_comp1_raw`, `isIwAFR_weibullMeasure_comp1`,
  `isIwAFR_weibullMeasure_comp2`, `not_isIFR_counterexampleComp1`,
  `strictMonoOn_weightedFailureRate_comp2_erratum`, `isIFR_counterexampleComp2`,
  `hazardRate_counterexampleSeriesMeasure`, `arithMeanHazard_counterexampleComp1_ten_lt_one`,
  `not_isIFRA_counterexampleComp1`, `not_isIwAFR_one_counterexampleComp1`,
  `arithMeanHazard_counterexampleSeriesMeasure_ten_lt_one`,
  `not_isIFRA_counterexampleSeriesMeasure`, `not_isIwAFR_one_counterexampleSeriesMeasure`,
  `arithMeanHazard_counterexampleRawSeriesMeasure_ten_lt_one`,
  `not_isIwAFR_one_counterexampleRawSeriesMeasure`, `not_isIFRA_counterexampleRawSeriesMeasure`,
  `isIFR_and_isIFRA_series_of_equal_params_erratum`.

## Source correspondence
- `main.tex` (lines 273–292, 364–368): Example 3.1
  and Counterexample 3.1.

## Formalization Notes
- `main.tex:273–286, 366` (`not_isProbabilityMeasure_weightedSurvivalMeasure_raw1`).
- `main.tex:367–368` (`strictMonoOn_weightedFailureRate_comp2_erratum`,
  `isIFR_and_isIFRA_series_of_equal_params_erratum`, `not_isIFRA_counterexampleComp1`,
  `not_isIwAFR_one_counterexampleComp1`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2404_06909

section SeriesCounterexample

/-- Exponential first component weight `w₁(t) = Real.exp (-t)`. -/
noncomputable def counterexampleRawWeight1 (t : ℝ) : ℝ := Real.exp (-t)
/-- Tail-repaired first component weight (`w₁(t) = exp (-t) + 1 / 1000`). -/
noncomputable def counterexampleWeight1 (t : ℝ) : ℝ := Real.exp (-t) + 1 / 1000
/-- First component baseline Weibull hazard (`h₁(t) = 200 * t`). -/
noncomputable def counterexampleHazard1 (t : ℝ) : ℝ := 200 * t
/-- Complementary second component weight `w₂(t) = 1 - Real.exp (-t)`. -/
noncomputable def counterexampleWeight2 (t : ℝ) : ℝ := 1 - Real.exp (-t)
/-- Second component baseline Weibull hazard (`h₂(t) = 2 * t`). -/
noncomputable def counterexampleHazard2 (t : ℝ) : ℝ := 2 * t
/-- First weighted component probability measure using `counterexampleWeight1`. -/
noncomputable def counterexampleComp1 : Measure ℝ :=
  weightedSurvivalMeasure counterexampleWeight1 counterexampleHazard1
/-- Second weighted component probability measure using `counterexampleWeight2`. -/
noncomputable def counterexampleComp2 : Measure ℝ :=
  weightedSurvivalMeasure counterexampleWeight2 counterexampleHazard2
/-- Independent two-component series system built from `counterexampleComp1` and
`counterexampleComp2`. -/
noncomputable def counterexampleSeriesMeasure : Measure ℝ :=
  (counterexampleComp1.prod counterexampleComp2).map (fun p : ℝ × ℝ ↦ min p.1 p.2)
/-- Complementarily weighted Weibull hazard sum `200 * t * exp (-t) + 2 * t * (1 - exp (-t))`. -/
noncomputable def counterexampleRawSeriesHazard (t : ℝ) : ℝ :=
  counterexampleRawWeight1 t * counterexampleHazard1 t +
    counterexampleWeight2 t * counterexampleHazard2 t
/-- Probability measure with unit weight and hazard `counterexampleRawSeriesHazard`. -/
noncomputable def counterexampleRawSeriesMeasure : Measure ℝ :=
  weightedSurvivalMeasure (fun _ ↦ 1) counterexampleRawSeriesHazard

private theorem continuous_exp_neg : Continuous (fun t : ℝ ↦ Real.exp (-t)) :=
  Real.continuous_exp.comp continuous_neg

private theorem integral_exp_neg_mul_id (x : ℝ) :
    ∫ u in (0 : ℝ)..x, Real.exp (-u) * u = 1 - (x + 1) * Real.exp (-x) := by
  have hd : ∀ u ∈ Set.uIcc 0 x,
      HasDerivAt (fun t ↦ 1 - (t + 1) * Real.exp (-t)) (Real.exp (-u) * u) u := fun u _ ↦
    ((hasDerivAt_const u (1 : ℝ)).sub (((hasDerivAt_id u).add_const 1).mul (by
      simpa using (hasDerivAt_neg u).exp :
      HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-u)) u))).congr_deriv (by dsimp [id]; ring)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun u ↦ Real.exp (-u) * u).intervalIntegrable 0 x)

private theorem integral_counterexampleRaw1 (x : ℝ) :
    ∫ u in (0 : ℝ)..x, counterexampleRawWeight1 u * counterexampleHazard1 u =
      200 * (1 - (x + 1) * Real.exp (-x)) := by
  rw [show (fun u ↦ counterexampleRawWeight1 u * counterexampleHazard1 u) =
      fun u ↦ 200 * (Real.exp (-u) * u) from funext fun u ↦ by
        dsimp [counterexampleRawWeight1, counterexampleHazard1]; ring,
    intervalIntegral.integral_const_mul, integral_exp_neg_mul_id]

private theorem integral_counterexample1 (x : ℝ) :
    ∫ u in (0 : ℝ)..x, counterexampleWeight1 u * counterexampleHazard1 u =
      200 * (1 - (x + 1) * Real.exp (-x)) + x ^ 2 / 10 := by
  rw [show (fun u ↦ counterexampleWeight1 u * counterexampleHazard1 u) =
      fun u ↦ 200 * (Real.exp (-u) * u) + (1 / 5 : ℝ) * u from funext fun u ↦ by
        dsimp [counterexampleWeight1, counterexampleHazard1]; ring,
    intervalIntegral.integral_add ((by fun_prop : Continuous fun u ↦
        (200 : ℝ) * (Real.exp (-u) * u)).intervalIntegrable 0 x)
      ((by fun_prop : Continuous fun u ↦ (1 / 5 : ℝ) * u).intervalIntegrable 0 x),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul_id, integral_id]; ring

private theorem integral_counterexample2 (x : ℝ) :
    ∫ u in (0 : ℝ)..x, counterexampleWeight2 u * counterexampleHazard2 u =
      x ^ 2 - 2 * (1 - (x + 1) * Real.exp (-x)) := by
  rw [show (fun u ↦ counterexampleWeight2 u * counterexampleHazard2 u) =
      fun u ↦ (2 : ℝ) * u - 2 * (Real.exp (-u) * u) from funext fun u ↦ by
        dsimp [counterexampleWeight2, counterexampleHazard2]; ring,
    intervalIntegral.integral_sub ((by fun_prop : Continuous fun u ↦
        (2 : ℝ) * u).intervalIntegrable 0 x)
      ((by fun_prop : Continuous fun u ↦ (2 : ℝ) * (Real.exp (-u) * u)).intervalIntegrable 0 x),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_exp_neg_mul_id]; ring

private theorem integral_counterexampleRawSeries (x : ℝ) :
    ∫ u in (0 : ℝ)..x, (1 : ℝ) * counterexampleRawSeriesHazard u =
      198 * (1 - (x + 1) * Real.exp (-x)) + x ^ 2 := by
  have h1 : IntervalIntegrable (fun u ↦ counterexampleRawWeight1 u * counterexampleHazard1 u)
      volume 0 x :=
    (continuous_exp_neg.mul (continuous_const.mul continuous_id)).intervalIntegrable 0 x
  have h2 : IntervalIntegrable (fun u ↦ counterexampleWeight2 u * counterexampleHazard2 u)
      volume 0 x := ((continuous_const.sub continuous_exp_neg).mul
        (continuous_const.mul continuous_id)).intervalIntegrable 0 x
  rw [show (fun u ↦ (1 : ℝ) * counterexampleRawSeriesHazard u) =
      fun u ↦ counterexampleRawWeight1 u * counterexampleHazard1 u +
        counterexampleWeight2 u * counterexampleHazard2 u from funext fun u ↦ by
        dsimp [counterexampleRawSeriesHazard]; ring, intervalIntegral.integral_add h1 h2,
    integral_counterexampleRaw1, integral_counterexample2]; ring

private theorem one_sub_add_one_mul_exp_neg_nonneg (x : ℝ) : 0 ≤ 1 - (x + 1) * Real.exp (-x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, ← sub_nonneg] at h

private theorem comp1_hyp :
    (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ counterexampleWeight1 u) ∧
      (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ counterexampleHazard1 u) ∧
      ContinuousOn (fun u ↦ counterexampleWeight1 u * counterexampleHazard1 u) (Set.Ici 0) ∧
      Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, counterexampleWeight1 u * counterexampleHazard1 u)
        atTop atTop :=
  ⟨fun _ _ ↦ by dsimp [counterexampleWeight1]; positivity,
   fun _ hu ↦ by dsimp [counterexampleHazard1]; linarith [Set.mem_Ici.mp hu],
   ((continuous_exp_neg.add continuous_const).mul
     (continuous_const.mul continuous_id)).continuousOn,
   tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _; rw
     [integral_counterexample1]; linarith [one_sub_add_one_mul_exp_neg_nonneg x])
     ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 10))⟩

private theorem comp2_hyp :
    (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ counterexampleWeight2 u) ∧
      (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ counterexampleHazard2 u) ∧
      ContinuousOn (fun u ↦ counterexampleWeight2 u * counterexampleHazard2 u) (Set.Ici 0) ∧
      Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, counterexampleWeight2 u * counterexampleHazard2 u)
        atTop atTop :=
  ⟨fun _ hu ↦ by dsimp [counterexampleWeight2]; linarith
      [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ici.mp hu))],
   fun _ hu ↦ by dsimp [counterexampleHazard2]; linarith [Set.mem_Ici.mp hu],
   ((continuous_const.sub continuous_exp_neg).mul
     (continuous_const.mul continuous_id)).continuousOn,
   tendsto_atTop_mono' atTop (by
     filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; rw [integral_counterexample2]
     linarith [mul_nonneg (by linarith [Set.mem_Ici.mp hx] : 0 ≤ x + 1) (Real.exp_pos (-x)).le])
     ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))⟩

private theorem rawSeries_hyp :
    (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ (1 : ℝ)) ∧
      (∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ counterexampleRawSeriesHazard u) ∧
      ContinuousOn (fun u ↦ (1 : ℝ) * counterexampleRawSeriesHazard u) (Set.Ici 0) ∧
      Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, (1 : ℝ) * counterexampleRawSeriesHazard u)
        atTop atTop :=
  ⟨fun _ _ ↦ zero_le_one, fun u hu ↦ by
    dsimp [counterexampleRawSeriesHazard, counterexampleRawWeight1, counterexampleHazard1,
      counterexampleWeight2, counterexampleHazard2]
    have h2 : 0 ≤ 1 - Real.exp (-u) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ici.mp hu)))
    have hu0 : 0 ≤ u := Set.mem_Ici.mp hu; positivity,
   (continuous_const.mul ((continuous_exp_neg.mul (continuous_const.mul continuous_id)).add
     ((continuous_const.sub continuous_exp_neg).mul
       (continuous_const.mul continuous_id)))).continuousOn,
   tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _; rw
     [integral_counterexampleRawSeries]; linarith [one_sub_add_one_mul_exp_neg_nonneg x])
     (tendsto_pow_atTop (by norm_num : 2 ≠ 0))⟩

private theorem continuousOn_primitive_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, f u) (Set.Ici 0) := fun t ht ↦ by
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hint : IntervalIntegrable f volume 0 (t + 1) :=
    (hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht1
  have hprim : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, f u) (Set.Icc 0 (t + 1)) := by
    simpa only [Set.uIcc_of_le ht1] using
      intervalIntegral.continuousOn_primitive_interval' hint (by simp [ht1])
  exact (hprim t ⟨Set.mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Set.Iio (t + 1), isOpen_Iio, by simp, fun _ ⟨hy1, hy2⟩ ↦ ⟨hy2, (Set.mem_Iio.mp hy1).le⟩⟩)

private theorem continuousOn_weightedSurvivalFun {w h : ℝ → ℝ}
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) :
    ContinuousOn (weightedSurvivalFun w h) (Set.Ici 0) :=
  ContinuousOn.congr (Real.continuous_exp.comp_continuousOn
    (continuousOn_primitive_Ici hcont).neg) fun _ _ ↦ weightedSurvivalFun_def _ _ _

private theorem hasDerivAt_weightedSurvivalFun {w h : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) :
    HasDerivAt (weightedSurvivalFun w h) (-weightedDensityFun w h t) t := by
  have hd0 := intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    ((hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    ((hcont t ht.le).continuousAt (Ici_mem_nhds ht))
  refine ((hd0.neg.exp).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ weightedSurvivalFun_def w h _)).congr_deriv ?_
  rw [weightedDensityFun_def, weightedSurvivalFun_def, Pi.neg_apply]; ring

private theorem weightedSurvivalMeasure_Ioc_eq_ofReal (w h : ℝ → ℝ)
    (hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u * h u)
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0)) (n : ℕ) :
    weightedSurvivalMeasure w h (Set.Ioc (0 : ℝ) (n : ℝ)) =
      ENNReal.ofReal (1 - weightedSurvivalFun w h (n : ℝ)) := by
  have hS := continuousOn_weightedSurvivalFun hcont
  have hf : ContinuousOn (weightedDensityFun w h) (Set.Icc 0 (n : ℝ)) :=
    ContinuousOn.congr ((hcont.mul hS).mono Set.Icc_subset_Ici_self)
      fun _ _ ↦ weightedDensityFun_def _ _ _
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (n : ℝ))] weightedDensityFun w h :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ by
      rw [weightedDensityFun_def, weightedSurvivalFun_def]
      exact mul_nonneg (hnn x hx.1) (Real.exp_pos _).le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Nat.cast_nonneg n)
    (hS.neg.mono Set.Icc_subset_Ici_self) (fun _ ht ↦ (hasDerivAt_weightedSurvivalFun ht.1
      hcont).neg.congr_deriv (neg_neg _)) (hf.intervalIntegrable_of_Icc (Nat.cast_nonneg n))
  rw [weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Ioc,
    show ∫⁻ x in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (if 0 < x then weightedDensityFun w h x
      else 0) = ∫⁻ x in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (weightedDensityFun w h x) from
      setLIntegral_congr_fun measurableSet_Ioc fun _ hx ↦ by simp [hx.1],
    ← ofReal_integral_eq_lintegral_ofReal (hf.intervalIntegrable_of_Icc (Nat.cast_nonneg n)).1
      hnn_ae, ← intervalIntegral.integral_of_le (Nat.cast_nonneg n), hftc]
  change ENNReal.ofReal (-weightedSurvivalFun w h (n : ℝ) - -weightedSurvivalFun w h 0) = _
  simp only [weightedSurvivalFun_def, intervalIntegral.integral_same, neg_zero, Real.exp_zero]
  ring_nf

/-- `weightedSurvivalMeasure counterexampleRawWeight1 counterexampleHazard1` is not a probability
measure (total mass at most `ENNReal.ofReal (1 - Real.exp (-200)) < 1`). -/
theorem not_isProbabilityMeasure_weightedSurvivalMeasure_raw1 :
    weightedSurvivalMeasure counterexampleRawWeight1 counterexampleHazard1 Set.univ ≤
      ENNReal.ofReal (1 - Real.exp (-200)) ∧ ¬ IsProbabilityMeasure
        (weightedSurvivalMeasure counterexampleRawWeight1 counterexampleHazard1) := by
  have huniv_eq : weightedSurvivalMeasure counterexampleRawWeight1 counterexampleHazard1 Set.univ =
      weightedSurvivalMeasure counterexampleRawWeight1 counterexampleHazard1 (Set.Ioi 0) := by
    rw [← Set.Iic_union_Ioi (a := (0 : ℝ)), measure_union (Set.Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi, weightedSurvivalMeasure_def, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero measurableSet_Iic fun _ hx ↦ by simp [not_lt.mpr (Set.mem_Iic.mp hx)],
      zero_add]
  have hlim : Tendsto (fun n : ℕ ↦ weightedSurvivalMeasure counterexampleRawWeight1
        counterexampleHazard1 (Set.Ioc (0 : ℝ) (n : ℝ))) atTop
      (𝓝 (weightedSurvivalMeasure counterexampleRawWeight1 counterexampleHazard1 (Set.Ioi 0))) := by
    rw [show Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ) from Set.ext fun x ↦
      ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge x; Set.mem_iUnion.mpr ⟨n, hx, hn⟩,
       fun hx ↦ let ⟨_, h, _⟩ := Set.mem_iUnion.mp hx; h⟩]
    exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)
  have hle_univ : weightedSurvivalMeasure counterexampleRawWeight1 counterexampleHazard1 Set.univ ≤
      ENNReal.ofReal (1 - Real.exp (-200)) := huniv_eq ▸ le_of_tendsto hlim (.of_forall fun n ↦ by
    rw [weightedSurvivalMeasure_Ioc_eq_ofReal counterexampleRawWeight1 counterexampleHazard1
      (fun _ hu ↦ mul_nonneg (Real.exp_pos _).le (by
        dsimp [counterexampleHazard1]; linarith [Set.mem_Ioi.mp hu]))
      (continuous_exp_neg.mul (continuous_const.mul continuous_id)).continuousOn n]
    refine ENNReal.ofReal_le_ofReal ?_; rw [weightedSurvivalFun_def, integral_counterexampleRaw1]
    have hnn : 0 ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ)) := by positivity
    linarith [Real.exp_le_exp.mpr (by linarith :
      -200 ≤ -(200 * (1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ)))))])
  refine ⟨hle_univ, fun hprob ↦ ?_⟩
  rw [hprob.measure_univ, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))] at hle_univ
  linarith [Real.exp_pos (-200 : ℝ)]

/-- `counterexampleComp1` is a genuine probability measure on `ℝ`. -/
theorem isProbabilityMeasure_counterexampleComp1 : IsProbabilityMeasure counterexampleComp1 :=
  isProbabilityMeasure_weightedSurvivalMeasure comp1_hyp.1 comp1_hyp.2.1 comp1_hyp.2.2.1
    comp1_hyp.2.2.2

/-- `counterexampleComp2` is a genuine probability measure on `ℝ`. -/
theorem isProbabilityMeasure_counterexampleComp2 : IsProbabilityMeasure counterexampleComp2 :=
  isProbabilityMeasure_weightedSurvivalMeasure comp2_hyp.1 comp2_hyp.2.1 comp2_hyp.2.2.1
    comp2_hyp.2.2.2

/-- `counterexampleSeriesMeasure` is a genuine probability measure on `ℝ`. -/
theorem isProbabilityMeasure_counterexampleSeriesMeasure :
    IsProbabilityMeasure counterexampleSeriesMeasure := by
  let _ := isProbabilityMeasure_counterexampleComp1
  let _ := isProbabilityMeasure_counterexampleComp2
  exact ⟨by rw [counterexampleSeriesMeasure, Measure.map_apply
    (measurable_fst.min measurable_snd) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private theorem isIwAFR_weibull_quad (w : ℝ → ℝ) {s : ℝ} (c : ℝ) (hs : 0 < s)
    (hcoeff : 2 / s ^ 2 = c) (hw_cont : Continuous w) (hw_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < w u)
    (hc_nn : 0 ≤ c) : IsIwAFR w (TauCeti.Probability.weibullMeasure 2 s) := by
  have hh_eq : ∀ t > 0, hazardRate (TauCeti.Probability.weibullMeasure 2 s) t = c * t := fun t ht ↦
    by rw [hazardRate_weibullMeasure two_pos hs ht, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
       calc 2 / s * (t / s) = (2 / s ^ 2) * t := by ring
         _ = c * t := by rw [hcoeff]
  have hmono : MonotoneOn (hazardRate (TauCeti.Probability.weibullMeasure 2 s)) (Set.Ioi 0) :=
    fun x hx y hy hxy ↦ by rw [hh_eq x hx, hh_eq y hy]; exact mul_le_mul_of_nonneg_left hxy hc_nn
  refine isIwAFR_iff.mpr <| monotoneOn_weightedAFR (fun u hu ↦ (hw_pos u hu).le)
    (fun x _ ↦ hw_cont.intervalIntegrable 0 x)
    (fun x hx ↦ intervalIntegral.integral_pos hx hw_cont.continuousOn
      (fun u hu ↦ (hw_pos u hu.1).le) ⟨x, ⟨hx.le, le_rfl⟩, hw_pos x hx⟩)
    (fun x hx ↦ ?_) hmono
  have hint : IntervalIntegrable (fun u ↦ w u * (c * u)) volume 0 x :=
    (hw_cont.mul (continuous_const.mul continuous_id)).intervalIntegrable 0 x
  exact hint.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <| ae_of_all _ fun u hu ↦ by
    rw [Set.uIoc_of_le hx.le] at hu; dsimp only; rw [hh_eq u hu.1]

private theorem two_div_hundred_rpow_sq : 2 / ((100 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 200 := by
  have hsq : ((100 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (100 : ℝ)⁻¹ := by rw [← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]
  rw [hsq]; norm_num

/-- Component 1 baseline Weibull law belongs to `IsIwAFR counterexampleRawWeight1`. -/
theorem isIwAFR_weibullMeasure_comp1_raw : IsIwAFR counterexampleRawWeight1
    (TauCeti.Probability.weibullMeasure 2 ((100 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
  isIwAFR_weibull_quad counterexampleRawWeight1 200 (Real.rpow_pos_of_pos (by norm_num) _)
    two_div_hundred_rpow_sq continuous_exp_neg (fun _ _ ↦ Real.exp_pos _) (by norm_num)

/-- Component 1 baseline Weibull law belongs to `IsIwAFR counterexampleWeight1`. -/
theorem isIwAFR_weibullMeasure_comp1 : IsIwAFR counterexampleWeight1
    (TauCeti.Probability.weibullMeasure 2 ((100 : ℝ) ^ (-(1 / 2 : ℝ)))) :=
  isIwAFR_weibull_quad counterexampleWeight1 200 (Real.rpow_pos_of_pos (by norm_num) _)
    two_div_hundred_rpow_sq (continuous_exp_neg.add continuous_const)
    (fun _ _ ↦ by dsimp [counterexampleWeight1]; positivity) (by norm_num)

/-- Component 2 baseline Weibull law belongs to `IsIwAFR counterexampleWeight2`. -/
theorem isIwAFR_weibullMeasure_comp2 :
    IsIwAFR counterexampleWeight2 (TauCeti.Probability.weibullMeasure 2 1) :=
  isIwAFR_weibull_quad counterexampleWeight2 2 one_pos (by norm_num)
    (continuous_const.sub continuous_exp_neg)
    (fun _ hu ↦ sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mem_Ioi.mp hu))))
    (by norm_num)

private theorem isIFR_weightedSurvivalMeasure_iff_monotoneOn {w h : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ici 0, 0 ≤ w u) (hh : ∀ u ∈ Set.Ici 0, 0 ≤ h u)
    (hcont : ContinuousOn (fun u ↦ w u * h u) (Set.Ici 0))
    (htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, w u * h u) atTop atTop) :
    IsIFR (weightedSurvivalMeasure w h) ↔ MonotoneOn (fun t ↦ w t * h t) (Set.Ioi 0) := by
  let μ := weightedSurvivalMeasure w h
  let _ := isProbabilityMeasure_weightedSurvivalMeasure hw hh hcont htop
  have hS_eq : Set.EqOn (survivalFun μ) (weightedSurvivalFun w h) (Set.Ici 0) :=
    fun _ ht ↦ survivalFun_weightedSurvivalMeasure hw hh hcont htop ht
  have hS_cont : ContinuousOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} :=
    (ContinuousOn.congr (continuousOn_weightedSurvivalFun hcont) fun _ ht ↦ hS_eq ht).mono
      fun _ ht ↦ ht.1
  have hderiv : ∀ t, 0 < t → 0 < survivalFun μ t →
      HasDerivAt (cdf μ) (weightedDensityFun w h t) t :=
    fun t ht _ ↦ (((hasDerivAt_const t (1 : ℝ)).sub
      (hasDerivAt_weightedSurvivalFun ht hcont)).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds ht] with u hu
        change cdf μ u = 1 - weightedSurvivalFun w h u
        rw [← hS_eq hu.le, survivalFun_def]; ring)).congr_deriv (by ring)
  rw [isIFR_iff_monotoneOn_hazard hS_cont hderiv, show {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} =
    Set.Ioi 0 from Set.ext fun t ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by
      rw [hS_eq (mem_Ioi.mp h).le, weightedSurvivalFun_def]; exact Real.exp_pos _⟩⟩]
  have heq : ∀ s ∈ Set.Ioi (0 : ℝ), weightedDensityFun w h s / survivalFun μ s = w s * h s :=
    fun s hs ↦ by rw [hS_eq hs.le, weightedDensityFun_def, mul_div_cancel_right₀ _
      (by rw [weightedSurvivalFun_def]; exact (Real.exp_pos _).ne')]
  exact ⟨fun hm s hs t ht hst ↦ by simpa only [heq s hs, heq t ht] using hm hs ht hst,
    fun hm s hs t ht hst ↦ by simpa only [heq s hs, heq t ht] using hm hs ht hst⟩

/-- Component 1 `counterexampleComp1` is not `IsIFR`. -/
theorem not_isIFR_counterexampleComp1 : ¬ IsIFR counterexampleComp1 := by
  rw [counterexampleComp1, isIFR_weightedSurvivalMeasure_iff_monotoneOn
    comp1_hyp.1 comp1_hyp.2.1 comp1_hyp.2.2.1 comp1_hyp.2.2.2]
  intro hmono; have h15 := hmono one_pos (by norm_num : (5 : ℝ) ∈ Set.Ioi 0) (by norm_num)
  dsimp [counterexampleWeight1, counterexampleHazard1] at h15
  have hprod1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he_m1 : (1 / 3 : ℝ) < Real.exp (-1) := by
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 : ℝ), Real.exp_pos (-1 : ℝ)]
  have he_5 : (140 : ℝ) < Real.exp 5 := by
    have hpow := pow_lt_pow_left₀ (lt_trans (by norm_num : (2.7 : ℝ) < _) Real.exp_one_gt_d9)
      (by norm_num) (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  have hprod5 : Real.exp 5 * Real.exp (-5) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he_m5 : Real.exp (-5) < (1 / 140 : ℝ) := by
    nlinarith [he_5, Real.exp_pos (5 : ℝ), Real.exp_pos (-5 : ℝ)]
  linarith

/-- For all `a > 0`, `b > 1`, and `m > 0`, the function
`t ↦ a * b * t ^ (b - 1) * (1 - Real.exp (-m * t))` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_weightedFailureRate_comp2_erratum {a b m : ℝ}
    (ha : 0 < a) (hb : 1 < b) (hm : 0 < m) :
    StrictMonoOn (fun t ↦ a * b * t ^ (b - 1) * (1 - Real.exp (-m * t))) (Set.Ioi 0) := by
  intro x hx y _ hxy; have hC : 0 < a * b := mul_pos ha (by linarith)
  have hpow := Real.rpow_lt_rpow (mem_Ioi.mp hx).le hxy (sub_pos.mpr hb)
  have hexp : 1 - Real.exp (-m * x) < 1 - Real.exp (-m * y) := by
    linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_iff_pos.mpr hm))]
  have hwx : 0 < 1 - Real.exp (-m * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hm) hx))
  have hmul := mul_lt_mul'' hpow hexp (Real.rpow_pos_of_pos hx _).le hwx.le; nlinarith

/-- Component 2 `counterexampleComp2` belongs to `IsIFR`. -/
theorem isIFR_counterexampleComp2 : IsIFR counterexampleComp2 := by
  rw [counterexampleComp2, isIFR_weightedSurvivalMeasure_iff_monotoneOn
    comp2_hyp.1 comp2_hyp.2.1 comp2_hyp.2.2.1 comp2_hyp.2.2.2]
  intro s hs t ht hst; rcases hst.eq_or_lt with rfl | hlt; · exact le_rfl
  have heq : ∀ u : ℝ, 1 * 2 * u ^ ((2 : ℝ) - 1) * (1 - Real.exp (-1 * u)) =
      counterexampleWeight2 u * counterexampleHazard2 u := fun u ↦ by
    dsimp [counterexampleWeight2, counterexampleHazard2]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_one_mul]; ring
  dsimp only; rw [← heq s, ← heq t]
  exact (strictMonoOn_weightedFailureRate_comp2_erratum one_pos one_lt_two one_pos hs ht hlt).le

private theorem survivalFun_counterexampleSeriesMeasure {t : ℝ} (ht : 0 ≤ t) :
    survivalFun counterexampleSeriesMeasure t =
      weightedSurvivalFun counterexampleWeight1 counterexampleHazard1 t *
        weightedSurvivalFun counterexampleWeight2 counterexampleHazard2 t := by
  let _ := isProbabilityMeasure_counterexampleComp1
  let _ := isProbabilityMeasure_counterexampleComp2
  let _ := isProbabilityMeasure_counterexampleSeriesMeasure
  rw [counterexampleSeriesMeasure, survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply (measurable_fst.min measurable_snd) measurableSet_Ioi,
    show (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Ioi t = Set.Ioi t ×ˢ Set.Ioi t from
      Set.ext fun p ↦ by simp [lt_min_iff],
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi, counterexampleComp1,
    counterexampleComp2, survivalFun_weightedSurvivalMeasure comp1_hyp.1 comp1_hyp.2.1
      comp1_hyp.2.2.1 comp1_hyp.2.2.2 ht,
    survivalFun_weightedSurvivalMeasure comp2_hyp.1 comp2_hyp.2.1 comp2_hyp.2.2.1
      comp2_hyp.2.2.2 ht]

private theorem cumHazardFun_counterexampleSeriesMeasure {t : ℝ} (ht : 0 ≤ t) :
    cumHazardFun counterexampleSeriesMeasure t =
      198 * (1 - (t + 1) * Real.exp (-t)) + (11 / 10) * t ^ 2 := by
  rw [cumHazardFun_def, survivalFun_counterexampleSeriesMeasure ht, weightedSurvivalFun_def,
    weightedSurvivalFun_def, ← Real.exp_add, Real.log_exp, integral_counterexample1,
    integral_counterexample2]; ring

/-- Hazard rate of `counterexampleSeriesMeasure` on `(0, ∞)`. -/
theorem hazardRate_counterexampleSeriesMeasure {t : ℝ} (ht : 0 < t) :
    hazardRate counterexampleSeriesMeasure t =
      counterexampleWeight1 t * counterexampleHazard1 t +
        counterexampleWeight2 t * counterexampleHazard2 t := by
  have hd : HasDerivAt (fun x ↦ 198 * (1 - (x + 1) * Real.exp (-x)) + (11 / 10) * x ^ 2)
      (counterexampleWeight1 t * counterexampleHazard1 t +
        counterexampleWeight2 t * counterexampleHazard2 t) t := by
    have h1 : HasDerivAt (fun x ↦ 1 - (x + 1) * Real.exp (-x)) (Real.exp (-t) * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).add_const 1).mul (by
        simpa using (hasDerivAt_neg t).exp))).congr_deriv (by dsimp [id]; ring)
    refine ((h1.const_mul 198).add ((by simpa using hasDerivAt_pow 2 t :
      HasDerivAt (fun x ↦ x ^ 2) (2 * t) t).const_mul (11 / 10))).congr_deriv ?_
    dsimp [counterexampleWeight1, counterexampleHazard1, counterexampleWeight2,
      counterexampleHazard2]; ring
  rw [hazardRate_def]
  exact (hd.hasDerivWithinAt.congr (fun _ hu ↦ cumHazardFun_counterexampleSeriesMeasure
    (ht.le.trans hu)) (cumHazardFun_counterexampleSeriesMeasure ht.le)).derivWithin
    (uniqueDiffWithinAt_Ici t)

private theorem not_isIwAFR_one_of_arithMean_lt {μ : Measure ℝ}
    (hlt : arithMeanHazard μ 10 < arithMeanHazard μ 1) : ¬ IsIwAFR (fun _ ↦ 1) μ := by
  intro hIw; have hle := (isIwAFR_iff.mp hIw) one_pos (by norm_num : (10 : ℝ) ∈ Set.Ioi 0)
    (by norm_num)
  rw [weightedAFR_one, weightedAFR_one, unweightedAFR_hazardRate_eq_arithMeanHazard _ one_ne_zero,
    unweightedAFR_hazardRate_eq_arithMeanHazard _ (by norm_num)] at hle; linarith

private theorem not_isIFRA_of_survival_exp_bound {μ : Measure ℝ} {a c : ℝ} (ha : 198 ≤ a)
    (h1 : survivalFun μ 1 = Real.exp (-(a * (1 - 2 * Real.exp (-1)) + c)))
    (h10 : survivalFun μ 10 = Real.exp (-(a * (1 - 11 * Real.exp (-10)) + 100 * c)))
    (hc : c ≤ 11 / 10) : ¬ IsIFRA μ := by
  intro hIFRA
  have hle := (isIFRA_iff.mp hIFRA) (α := 1 / 10) (t := 10) (by norm_num) (by norm_num)
    (by norm_num)
  rw [show (1 / 10 : ℝ) * 10 = 1 by norm_num, h10, h1, ← Real.exp_mul, Real.exp_le_exp] at hle
  nlinarith [Real.exp_pos (-10), Real.exp_neg_one_lt_d9]

private theorem arithMeanHazard_ten_lt_one_of_eq {μ : Measure ℝ} {a c : ℝ} (ha : 198 ≤ a)
    (hc : c ≤ 11 / 10)
    (hval : ∀ t > 0, arithMeanHazard μ t =
      (a * (1 - (t + 1) * Real.exp (-t)) + c * t ^ 2) / t) :
    arithMeanHazard μ 10 < arithMeanHazard μ 1 := by
  rw [hval 10 (by norm_num), hval 1 one_pos]
  nlinarith [Real.exp_pos (-10), Real.exp_neg_one_lt_d9]

/-- `arithMeanHazard counterexampleComp1 10 < arithMeanHazard counterexampleComp1 1`. -/
theorem arithMeanHazard_counterexampleComp1_ten_lt_one :
    arithMeanHazard counterexampleComp1 10 < arithMeanHazard counterexampleComp1 1 :=
  arithMeanHazard_ten_lt_one_of_eq (a := 200) (c := 1 / 10) (by norm_num) (by norm_num)
      fun t ht ↦ by
    rw [arithMeanHazard_of_ne_zero _ ht.ne', show ∫ u in (0 : ℝ)..t,
        hazardRate counterexampleComp1 u = ∫ u in (0 : ℝ)..t,
          counterexampleWeight1 u * counterexampleHazard1 u from by
        rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ by
          rw [counterexampleComp1, hazardRate_weightedSurvivalMeasure
            comp1_hyp.1 comp1_hyp.2.1 comp1_hyp.2.2.1 comp1_hyp.2.2.2 hu.1],
      integral_counterexample1]; ring

/-- Component 1 `counterexampleComp1` already fails `IsIFRA`. -/
theorem not_isIFRA_counterexampleComp1 : ¬ IsIFRA counterexampleComp1 :=
  not_isIFRA_of_survival_exp_bound (a := 200) (c := 1 / 10) (by norm_num)
    (by rw [counterexampleComp1, survivalFun_weightedSurvivalMeasure comp1_hyp.1 comp1_hyp.2.1
      comp1_hyp.2.2.1 comp1_hyp.2.2.2 (by norm_num), weightedSurvivalFun_def,
      integral_counterexample1]; congr 1; ring)
    (by rw [counterexampleComp1, survivalFun_weightedSurvivalMeasure comp1_hyp.1 comp1_hyp.2.1
      comp1_hyp.2.2.1 comp1_hyp.2.2.2 (by norm_num), weightedSurvivalFun_def,
      integral_counterexample1]; congr 1; ring) (by norm_num)

/-- Component 1 `counterexampleComp1` already fails `IsIwAFR (fun _ ↦ 1)`. -/
theorem not_isIwAFR_one_counterexampleComp1 : ¬ IsIwAFR (fun _ ↦ 1) counterexampleComp1 :=
  not_isIwAFR_one_of_arithMean_lt arithMeanHazard_counterexampleComp1_ten_lt_one

/-- `arithMeanHazard counterexampleSeriesMeasure 10 <
arithMeanHazard counterexampleSeriesMeasure 1`. -/
theorem arithMeanHazard_counterexampleSeriesMeasure_ten_lt_one :
    arithMeanHazard counterexampleSeriesMeasure 10 <
      arithMeanHazard counterexampleSeriesMeasure 1 :=
  arithMeanHazard_ten_lt_one_of_eq (a := 198) (c := 11 / 10) le_rfl le_rfl fun t ht ↦ by
    rw [arithMeanHazard_of_ne_zero _ ht.ne']
    have hcongr : ∫ u in (0 : ℝ)..t, hazardRate counterexampleSeriesMeasure u =
        ∫ u in (0 : ℝ)..t, (counterexampleWeight1 u * counterexampleHazard1 u +
          counterexampleWeight2 u * counterexampleHazard2 u) := by
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦
        hazardRate_counterexampleSeriesMeasure hu.1
    have h1 : IntervalIntegrable (fun u ↦ counterexampleWeight1 u * counterexampleHazard1 u)
        volume 0 t := ((continuous_exp_neg.add continuous_const).mul
        (continuous_const.mul continuous_id)).intervalIntegrable 0 t
    have h2 : IntervalIntegrable (fun u ↦ counterexampleWeight2 u * counterexampleHazard2 u)
        volume 0 t := ((continuous_const.sub continuous_exp_neg).mul
        (continuous_const.mul continuous_id)).intervalIntegrable 0 t
    rw [hcongr, intervalIntegral.integral_add h1 h2, integral_counterexample1,
      integral_counterexample2]; ring

/-- `counterexampleSeriesMeasure` is not `IsIFRA`. -/
theorem not_isIFRA_counterexampleSeriesMeasure : ¬ IsIFRA counterexampleSeriesMeasure :=
  not_isIFRA_of_survival_exp_bound (a := 198) (c := 11 / 10) le_rfl
    (by rw [survivalFun_counterexampleSeriesMeasure (by norm_num), weightedSurvivalFun_def,
      weightedSurvivalFun_def, ← Real.exp_add, integral_counterexample1,
      integral_counterexample2]; congr 1; ring)
    (by rw [survivalFun_counterexampleSeriesMeasure (by norm_num), weightedSurvivalFun_def,
      weightedSurvivalFun_def, ← Real.exp_add, integral_counterexample1,
      integral_counterexample2]; congr 1; ring) le_rfl

/-- `counterexampleSeriesMeasure` is not `IsIwAFR (fun _ ↦ 1)`. -/
theorem not_isIwAFR_one_counterexampleSeriesMeasure :
    ¬ IsIwAFR (fun _ ↦ 1) counterexampleSeriesMeasure :=
  not_isIwAFR_one_of_arithMean_lt arithMeanHazard_counterexampleSeriesMeasure_ten_lt_one

/-- `counterexampleRawSeriesMeasure` is a genuine probability measure on `ℝ`. -/
theorem isProbabilityMeasure_counterexampleRawSeriesMeasure :
    IsProbabilityMeasure counterexampleRawSeriesMeasure :=
  isProbabilityMeasure_weightedSurvivalMeasure rawSeries_hyp.1 rawSeries_hyp.2.1
    rawSeries_hyp.2.2.1 rawSeries_hyp.2.2.2

/-- `arithMeanHazard counterexampleRawSeriesMeasure 10 <
arithMeanHazard counterexampleRawSeriesMeasure 1`. -/
theorem arithMeanHazard_counterexampleRawSeriesMeasure_ten_lt_one :
    arithMeanHazard counterexampleRawSeriesMeasure 10 <
      arithMeanHazard counterexampleRawSeriesMeasure 1 :=
  arithMeanHazard_ten_lt_one_of_eq (a := 198) (c := 1) le_rfl (by norm_num) fun t ht ↦ by
    rw [arithMeanHazard_of_ne_zero _ ht.ne', show ∫ u in (0 : ℝ)..t,
        hazardRate counterexampleRawSeriesMeasure u = ∫ u in (0 : ℝ)..t,
          (1 : ℝ) * counterexampleRawSeriesHazard u from by
        rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ by
          rw [counterexampleRawSeriesMeasure, hazardRate_weightedSurvivalMeasure
            rawSeries_hyp.1 rawSeries_hyp.2.1 rawSeries_hyp.2.2.1 rawSeries_hyp.2.2.2 hu.1],
      integral_counterexampleRawSeries]; ring

/-- `counterexampleRawSeriesMeasure` is not `IsIwAFR (fun _ ↦ 1)`. -/
theorem not_isIwAFR_one_counterexampleRawSeriesMeasure :
    ¬ IsIwAFR (fun _ ↦ 1) counterexampleRawSeriesMeasure :=
  not_isIwAFR_one_of_arithMean_lt arithMeanHazard_counterexampleRawSeriesMeasure_ten_lt_one

/-- `counterexampleRawSeriesMeasure` is not `IsIFRA`. -/
theorem not_isIFRA_counterexampleRawSeriesMeasure : ¬ IsIFRA counterexampleRawSeriesMeasure :=
  not_isIFRA_of_survival_exp_bound (a := 198) (c := 1) le_rfl
    (by rw [counterexampleRawSeriesMeasure, survivalFun_weightedSurvivalMeasure rawSeries_hyp.1
      rawSeries_hyp.2.1 rawSeries_hyp.2.2.1 rawSeries_hyp.2.2.2 (by norm_num),
      weightedSurvivalFun_def, integral_counterexampleRawSeries]; congr 1; ring)
    (by rw [counterexampleRawSeriesMeasure, survivalFun_weightedSurvivalMeasure rawSeries_hyp.1
      rawSeries_hyp.2.1 rawSeries_hyp.2.2.1 rawSeries_hyp.2.2.2 (by norm_num),
      weightedSurvivalFun_def, integral_counterexampleRawSeries]; congr 1; ring) (by norm_num)

/-- For any `n : ℝ`, the equal-parameter weighted hazard sum equals `2 * t` and yields a law in
both `IsIFR` and `IsIFRA`. -/
theorem isIFR_and_isIFRA_series_of_equal_params_erratum {n : ℝ} :
    (∀ t, Real.exp (n * t) * (2 * t) + (1 - Real.exp (n * t)) * (2 * t) = 2 * t) ∧
      IsIFR (weightedSurvivalMeasure (fun _ ↦ 1)
        (fun t ↦ Real.exp (n * t) * (2 * t) + (1 - Real.exp (n * t)) * (2 * t))) ∧
      IsIFRA (weightedSurvivalMeasure (fun _ ↦ 1)
        (fun t ↦ Real.exp (n * t) * (2 * t) + (1 - Real.exp (n * t)) * (2 * t))) := by
  have hsum : ∀ t, Real.exp (n * t) * (2 * t) + (1 - Real.exp (n * t)) * (2 * t) = 2 * t :=
    fun _ ↦ by ring
  let h : ℝ → ℝ := fun t ↦ Real.exp (n * t) * (2 * t) + (1 - Real.exp (n * t)) * (2 * t)
  have hw : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ (1 : ℝ) := fun _ _ ↦ zero_le_one
  have hh : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ h u := fun _ hu ↦ by
    dsimp [h]; rw [hsum]; linarith [Set.mem_Ici.mp hu]
  have hc : ContinuousOn (fun u ↦ (1 : ℝ) * h u) (Set.Ici 0) :=
    (by dsimp [h]; fun_prop : Continuous fun u ↦ (1 : ℝ) * h u).continuousOn
  have htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, (1 : ℝ) * h u) atTop atTop := by
    simp_rw [show ∀ x : ℝ, ∫ u in (0 : ℝ)..x, (1 : ℝ) * h u = x ^ 2 from fun x ↦ by
      rw [show (fun u ↦ (1 : ℝ) * h u) = fun u ↦ 2 * u from funext fun u ↦ by
        dsimp [h]; rw [one_mul, hsum], intervalIntegral.integral_const_mul, integral_id]; ring]
    exact tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hIFR : IsIFR (weightedSurvivalMeasure (fun _ ↦ 1) h) := by
    rw [isIFR_weightedSurvivalMeasure_iff_monotoneOn hw hh hc htop]
    intro _ _ _ _ hst; dsimp only [h]; rw [one_mul, one_mul, hsum, hsum]; linarith
  exact ⟨hsum, hIFR, by
    let _ := hIFR; refine isIFRA_of_isIFR ?_
    rw [survivalFun_weightedSurvivalMeasure hw hh hc htop le_rfl, weightedSurvivalFun_def]; simp⟩

end SeriesCounterexample

end Papers.arxiv_2404_06909
