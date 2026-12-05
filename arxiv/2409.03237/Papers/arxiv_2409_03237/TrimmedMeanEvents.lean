module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03237.TrimmedMeanOrder
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Population Quantiles and Bad-Event Probability Bounds for the Trimmed Mean

Population quantile definitions, clamped moment bounds, and Bennett/Bernstein bad-event
probability bounds supporting the univariate trimmed-mean concentration theorem (`Algorithm 1` /
Theorem 3 of Maity and Mitra, `arXiv:2409.03237v1`, Section 4).

## Main declarations

* `Papers.«arxiv-2409.03237».lowerQuantile` / `upperQuantile`: population quantiles on `ℝ`.
* `Papers.«arxiv-2409.03237».abs_integral_clampInterval_sub_le`: clamped reward bias bound.
* `Papers.«arxiv-2409.03237».event1_clean_outliers_prob_le` /
  `event2_lo_quantile_prob_le` / `event2_hi_quantile_prob_le`: split-1 bad-event bounds.
* `Papers.«arxiv-2409.03237».event3_boundary_prob_le` / `event4_clamped_avg_prob_le`:
  split-2 boundary and Bernstein bad-event bounds.

## Source correspondence

* Section 4 (`\label{sec:Algorithm}`), Theorem 3 (`\label{thm:lugosi}`): `lowerQuantile`,
  `upperQuantile`, `abs_integral_clampInterval_sub_le`, `event1_clean_outliers_prob_le`,
  `event2_lo_quantile_prob_le`, `event2_hi_quantile_prob_le`, `event3_boundary_prob_le`,
  `event4_clamped_avg_prob_le`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2409_03237

/-! ### Univariate Quantiles and Concentration Helpers -/
section ProbabilityHelpers

/-- Pushforward of a probability measure along an a.e.-measurable map is a probability measure. -/
lemma isProbabilityMeasure_map_of_aemeasurable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measureReal_le_one_of_prob
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ.real s ≤ 1 := by
  rw [Measure.real]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← measure_univ (μ := μ)]
  exact measure_mono (Set.subset_univ s)

/-- Five-event union bound for `Measure.real`. -/
lemma measureReal_le_of_subset_five
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B E₁ E₂ E₃ E₄ E₅ : Set Ω}
    (hsub : B ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))))
    {p₁ p₂ p₃ p₄ p₅ : ℝ}
    (h1 : μ.real E₁ ≤ p₁) (h2 : μ.real E₂ ≤ p₂) (h3 : μ.real E₃ ≤ p₃)
    (h4 : μ.real E₄ ≤ p₄) (h5 : μ.real E₅ ≤ p₅) :
    μ.real B ≤ p₁ + p₂ + p₃ + p₄ + p₅ := by
  calc
    μ.real B ≤ μ.real (E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅)))) := measureReal_mono hsub
    _ ≤ μ.real E₁ + μ.real (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))) := measureReal_union_le _ _
    _ ≤ μ.real E₁ + (μ.real E₂ + μ.real (E₃ ∪ (E₄ ∪ E₅))) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ μ.real E₁ + (μ.real E₂ + (μ.real E₃ + μ.real (E₄ ∪ E₅))) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ μ.real E₁ + (μ.real E₂ + (μ.real E₃ + (μ.real E₄ + μ.real E₅))) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ p₁ + (p₂ + (p₃ + (p₄ + p₅))) := by gcongr
    _ = p₁ + p₂ + p₃ + p₄ + p₅ := by ring

/-- Subadditivity of `Real.sqrt` on non-negative reals. -/
lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + 2 * Real.sqrt a * Real.sqrt b + Real.sqrt b ^ 2 := by ring
  rw [hsq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Lower `α`-quantile of a measure `ν` on `ℝ`. -/
@[expose] def lowerQuantile (ν : Measure ℝ) (α : ℝ) : ℝ :=
  sSup {x : ℝ | ν.real (Set.Iio x) ≤ α}

/-- Definitional unfolding of `lowerQuantile`. -/
lemma lowerQuantile_def (ν : Measure ℝ) (α : ℝ) :
    lowerQuantile ν α = sSup {x : ℝ | ν.real (Set.Iio x) ≤ α} := rfl

/-- Upper `α`-quantile of a measure `ν` on `ℝ`. -/
@[expose] def upperQuantile (ν : Measure ℝ) (α : ℝ) : ℝ :=
  -lowerQuantile (ν.map Neg.neg) α

/-- Definitional unfolding of `upperQuantile`. -/
lemma upperQuantile_def (ν : Measure ℝ) (α : ℝ) :
    upperQuantile ν α = -lowerQuantile (ν.map Neg.neg) α := rfl

private lemma lowerQuantile_set_nonempty (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) :
    {x : ℝ | ν.real (Set.Iio x) ≤ α}.Nonempty := by
  have hanti : Antitone (fun n : ℕ ↦ Set.Iio (-(n : ℝ))) := fun m n hmn ↦
    Set.Iio_subset_Iio (neg_le_neg (Nat.cast_le.mpr hmn))
  have hinter : (⋂ n : ℕ, Set.Iio (-(n : ℝ))) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge (-x)
    exact ⟨n, by linarith⟩
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ measurableSet_Iio.nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  rw [hinter, measure_empty] at ht
  have ht_real : Tendsto (fun n : ℕ ↦ ν.real (Set.Iio (-(n : ℝ)))) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht_real).2 α hα).exists
  exact ⟨-(n : ℝ), hn.le⟩

/-- Upper boundedness of the lower-quantile sublevel set `{x : ℝ | ν.real (Set.Iio x) ≤ α}`
when `α < 1`. -/
lemma lowerQuantile_set_bddAbove (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα : α < 1) :
    BddAbove {x : ℝ | ν.real (Set.Iio x) ≤ α} := by
  have hmono : Monotone (fun n : ℕ ↦ Set.Iio (n : ℝ)) := fun m n hmn ↦
    Set.Iio_subset_Iio (Nat.cast_le.mpr hmn)
  have hunion : (⋃ n : ℕ, Set.Iio (n : ℝ)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]; exact exists_nat_gt x
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hunion, measure_univ] at ht
  have ht_real : Tendsto (fun n : ℕ ↦ ν.real (Set.Iio (n : ℝ))) atTop (𝓝 1) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht_real).1 α hα).exists
  refine ⟨(n : ℝ), fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hx
  by_contra hgt; push Not at hgt
  have hsub : ν.real (Set.Iio (n : ℝ)) ≤ ν.real (Set.Iio x) :=
    measureReal_mono (Set.Iio_subset_Iio hgt.le)
  linarith

private lemma measureReal_Iio_lowerQuantile_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ν.real (Set.Iio (lowerQuantile ν α)) ≤ α := by
  set q := lowerQuantile ν α
  set S := {x : ℝ | ν.real (Set.Iio x) ≤ α}
  have hne : S.Nonempty := lowerQuantile_set_nonempty ν hα₀
  have hmono : Monotone (fun n : ℕ ↦ Set.Iio (q - 1 / ((n : ℝ) + 1))) := by
    intro m n hmn; refine Set.Iio_subset_Iio ?_
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hunion : (⋃ n : ℕ, Set.Iio (q - 1 / ((n : ℝ) + 1))) = Set.Iio q := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Iio]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (q - x))
      refine ⟨n, ?_⟩
      have hqx : 0 < q - x := sub_pos.mpr hx
      have hn1 : 1 / (q - x) < (n : ℝ) + 1 := by linarith
      have hdiv : 1 / ((n : ℝ) + 1) < q - x := by
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hqx] at hn1; linarith
      linarith
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hunion] at ht
  have ht_real : Tendsto (fun n : ℕ ↦ ν.real (Set.Iio (q - 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (ν.real (Set.Iio q))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht
  refine le_of_tendsto' ht_real fun n ↦ ?_
  have hlt : q - 1 / ((n : ℝ) + 1) < q := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hne hlt
  exact (measureReal_mono (Set.Iio_subset_Iio hy.le)).trans hyS

private lemma le_measureReal_Iic_lowerQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₁ : α < 1) :
    α ≤ ν.real (Set.Iic (lowerQuantile ν α)) := by
  set q := lowerQuantile ν α
  set S := {x : ℝ | ν.real (Set.Iio x) ≤ α}
  have hbdd : BddAbove S := lowerQuantile_set_bddAbove ν hα₁
  have hanti : Antitone (fun n : ℕ ↦ Set.Iio (q + 1 / ((n : ℝ) + 1))) := by
    intro m n hmn; refine Set.Iio_subset_Iio ?_
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hinter : (⋂ n : ℕ, Set.Iio (q + 1 / ((n : ℝ) + 1))) = Set.Iic q := by
    ext x; simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic]
    refine ⟨fun hx ↦ ?_, fun hx n ↦ ?_⟩
    · by_contra hgt; push Not at hgt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - q))
      have hxq : 0 < x - q := sub_pos.mpr hgt
      have hn1 : 1 / (x - q) < (n : ℝ) + 1 := by linarith
      have hdiv : 1 / ((n : ℝ) + 1) < x - q := by
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hxq] at hn1; linarith
      linarith [hx n]
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ measurableSet_Iio.nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  rw [hinter] at ht
  have ht_real : Tendsto (fun n : ℕ ↦ ν.real (Set.Iio (q + 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (ν.real (Set.Iic q))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht
  refine ge_of_tendsto' ht_real fun n ↦ ?_
  have hgt : q < q + 1 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hnot : q + 1 / ((n : ℝ) + 1) ∉ S := fun hmem ↦ (le_csSup hbdd hmem).not_gt hgt
  simp only [S, Set.mem_ofPred_eq, not_le] at hnot
  exact hnot.le

private lemma measureReal_Ioi_upperQuantile_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ν.real (Set.Ioi (upperQuantile ν α)) ≤ α := by
  have : IsProbabilityMeasure (ν.map Neg.neg) :=
    isProbabilityMeasure_map_of_aemeasurable ν measurable_neg.aemeasurable
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (lowerQuantile (ν.map Neg.neg) α) =
      Set.Ioi (upperQuantile ν α) := by ext x; simp [upperQuantile, neg_lt]
  have hmap : (ν.map Neg.neg).real (Set.Iio (lowerQuantile (ν.map Neg.neg) α)) =
      ν.real (Set.Ioi (upperQuantile ν α)) := by
    rw [← hpre, Measure.real, Measure.map_apply measurable_neg measurableSet_Iio]; rfl
  exact hmap ▸ measureReal_Iio_lowerQuantile_le (ν.map Neg.neg) hα₀ hα₁

private lemma le_measureReal_Ici_upperQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₁ : α < 1) :
    α ≤ ν.real (Set.Ici (upperQuantile ν α)) := by
  have : IsProbabilityMeasure (ν.map Neg.neg) :=
    isProbabilityMeasure_map_of_aemeasurable ν measurable_neg.aemeasurable
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (lowerQuantile (ν.map Neg.neg) α) =
      Set.Ici (upperQuantile ν α) := by ext x; simp [upperQuantile, neg_le]
  have hmap : (ν.map Neg.neg).real (Set.Iic (lowerQuantile (ν.map Neg.neg) α)) =
      ν.real (Set.Ici (upperQuantile ν α)) := by
    rw [← hpre, Measure.real, Measure.map_apply measurable_neg measurableSet_Iic]; rfl
  exact hmap ▸ le_measureReal_Iic_lowerQuantile (ν.map Neg.neg) hα₁

private lemma measureReal_sum_ge_le_exp_bernstein_of_bounded
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b v_max u : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb_abs : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hb_pos : 0 < b)
    (hv_bound : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v_max)
    (hu : 0 < u) :
    μ.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-u ^ 2 / (2 * (v_max + b * u / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa [Real.norm_eq_abs] using hb_abs i hi)
  have hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b := fun i hi ↦
    (hb_abs i hi).mono fun _ hω ↦ (le_abs_self _).trans hω
  set v := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω)
  rcases hv_nonneg.eq_or_lt with hv_zero | hv_pos
  · rw [h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv_zero.symm hu]
    exact Real.exp_nonneg _
  · calc
      μ.real {ω | u ≤ ∑ i ∈ s, X i ω}
        ≤ Real.exp (-(v / b ^ 2) * bennettRate (b * u / v)) :=
          h_indep.measureReal_sum_ge_le_exp_bennettRate hL2 hmean hb hb_pos hv_pos hu.le
      _ ≤ Real.exp (-u ^ 2 / (2 * (v + b * u / 3))) :=
          exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hu.le
      _ ≤ Real.exp (-u ^ 2 / (2 * (v_max + b * u / 3))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div, neg_div, neg_le_neg_iff]
          have hden : 0 < 2 * (v + b * u / 3) := by positivity
          exact div_le_div_of_nonneg_left (sq_nonneg u) hden (by linarith)

private lemma integral_ind_mem_eq_measureReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Z Z₀ : Ω → ℝ} (hZ_ident : IdentDistrib Z Z₀ μ μ) (hZ₀_meas : AEMeasurable Z₀ μ)
    {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
    μ[fun ω ↦ if Z ω ∈ S then (1 : ℝ) else 0] = μ.real {ω | Z₀ ω ∈ S} := by
  have hind_meas : Measurable (fun x : ℝ ↦ if x ∈ S then (1 : ℝ) else 0) :=
    Measurable.ite hS measurable_const measurable_const
  have h1 : (fun ω ↦ if Z ω ∈ S then (1 : ℝ) else 0) =
      (fun x : ℝ ↦ if x ∈ S then (1 : ℝ) else 0) ∘ Z := rfl
  rw [h1, (hZ_ident.comp hind_meas).integral_eq]
  have hind_ind : (fun x : ℝ ↦ if x ∈ S then (1 : ℝ) else 0) = S.indicator 1 := by
    ext x; simp [Set.indicator]
  rw [hind_ind]
  have hmap_int : ∫ x, S.indicator (1 : ℝ → ℝ) (Z₀ x) ∂μ =
      ∫ y, S.indicator (1 : ℝ → ℝ) y ∂(μ.map Z₀) :=
    (integral_map hZ₀_meas (measurable_const.indicator hS).aestronglyMeasurable).symm
  change ∫ x, S.indicator (1 : ℝ → ℝ) (Z₀ x) ∂μ = μ.real {ω | Z₀ ω ∈ S}
  rw [hmap_int, integral_indicator_one hS, Measure.real,
    Measure.map_apply_of_aemeasurable hZ₀_meas hS]
  rfl

private lemma measureReal_card_mem_gt_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {Z : Fin m → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ i, IdentDistrib (Z i) Z₀ μ μ)
    (hZ₀_meas : AEMeasurable Z₀ μ) {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {p u : ℝ} (hp : μ.real {ω | Z₀ ω ∈ S} ≤ p) (hu : 0 < u) :
    μ.real {ω | (m : ℝ) * p + u <
      ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ)} ≤
      Real.exp (-u ^ 2 / (2 * ((m : ℝ) * p + u / 3))) := by
  let ind : Fin m → Ω → ℝ := fun i ω ↦ if Z i ω ∈ S then 1 else 0
  have hind_meas : Measurable (fun x : ℝ ↦ if x ∈ S then (1 : ℝ) else 0) :=
    Measurable.ite hS measurable_const measurable_const
  have hind_indep : iIndepFun ind μ := hZ_indep.comp _ (fun _ ↦ hind_meas)
  have hind_int : ∀ i, μ[ind i] ≤ p := fun i ↦
    (integral_ind_mem_eq_measureReal (hZ_ident i) hZ₀_meas hS).le.trans hp
  let X : Fin m → Ω → ℝ := fun i ω ↦ ind i ω - μ[ind i]
  have hX_indep : iIndepFun X μ :=
    show iIndepFun (fun i ↦ (fun x ↦ x - μ[ind i]) ∘ ind i) μ from
      hind_indep.comp (fun i x ↦ x - μ[ind i]) fun _ ↦ measurable_id.sub measurable_const
  have hX_meas : ∀ i ∈ Finset.univ, AEMeasurable (X i) μ := fun i _ ↦
    (hind_meas.comp_aemeasurable (hZ_ident i).aemeasurable_fst).sub aemeasurable_const
  have hX_int : ∀ i ∈ Finset.univ, Integrable (ind i) μ := fun i _ ↦
    Integrable.of_bound
      (hind_meas.comp_aemeasurable (hZ_ident i).aemeasurable_fst).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by simp only [ind]; split_ifs <;> norm_num)
  have hX_mean : ∀ i ∈ Finset.univ, μ[X i] = 0 := fun i hi ↦ by
    rw [integral_sub (hX_int i hi) (integrable_const _)]; simp
  have hX_abs : ∀ i ∈ Finset.univ, ∀ᵐ ω ∂μ, |X i ω| ≤ 1 := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have h0 : 0 ≤ μ[ind i] := integral_nonneg fun ω' ↦ by
        simp only [ind]; split_ifs <;> norm_num
      have h1 : μ[ind i] ≤ 1 := by
        calc
          μ[ind i] ≤ ∫ _ω', (1 : ℝ) ∂μ :=
            integral_mono (hX_int i (Finset.mem_univ i)) (integrable_const 1)
              fun ω' ↦ by simp only [ind]; split_ifs <;> norm_num
          _ = 1 := by simp
      simp only [X, ind, abs_le]; split_ifs <;> constructor <;> linarith
  have hX_var : ∑ i : Fin m, ∫ ω, X i ω ^ 2 ∂μ ≤ (m : ℝ) * p := by
    calc
      ∑ i : Fin m, ∫ ω, X i ω ^ 2 ∂μ ≤ ∑ _i : Fin m, p := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hind_meas_i : AEMeasurable (ind i) μ :=
          hind_meas.comp_aemeasurable (hZ_ident i).aemeasurable_fst
        have hmem : MemLp (ind i) 2 μ := MemLp.of_bound hind_meas_i.aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun ω ↦ by simp only [ind]; split_ifs <;> norm_num)
        rw [(variance_eq_integral hind_meas_i).symm]
        calc
          variance (ind i) μ ≤ μ[ind i ^ 2] := variance_le_expectation_sq hmem.aestronglyMeasurable
          _ = μ[ind i] := by congr 1; ext ω; simp only [Pi.pow_apply, ind]; split_ifs <;> norm_num
          _ ≤ p := hind_int i
      _ = (m : ℝ) * p := by simp
  have hsub : {ω | (m : ℝ) * p + u <
      ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ)} ⊆
      {ω | u ≤ ∑ i : Fin m, X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard : ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ) =
        ∑ i : Fin m, ind i ω := by simp [ind, Finset.sum_boole]
    have hmean_sum : ∑ i : Fin m, μ[ind i] ≤ (m : ℝ) * p :=
      (Finset.sum_le_sum fun i _ ↦ hind_int i).trans (by simp)
    have hsum : ∑ i : Fin m, X i ω = (∑ i : Fin m, ind i ω) - ∑ i : Fin m, μ[ind i] :=
      Finset.sum_sub_distrib (f := fun i ↦ ind i ω) (g := fun i ↦ μ[ind i])
    linarith
  calc
    μ.real {ω | (m : ℝ) * p + u <
        ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ)}
      ≤ μ.real {ω | u ≤ ∑ i : Fin m, X i ω} := measureReal_mono hsub
    _ ≤ Real.exp (-u ^ 2 / (2 * ((m : ℝ) * p + 1 * u / 3))) :=
        measureReal_sum_ge_le_exp_bernstein_of_bounded hX_indep hX_meas hX_mean hX_abs
          zero_lt_one hX_var hu
    _ = Real.exp (-u ^ 2 / (2 * ((m : ℝ) * p + u / 3))) := by ring_nf

private lemma measureReal_card_mem_le_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {Z : Fin m → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ i, IdentDistrib (Z i) Z₀ μ μ)
    (hZ₀_meas : AEMeasurable Z₀ μ) {S : Set ℝ} [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    {q_min : ℝ} (hq : q_min < μ.real {ω | Z₀ ω ∈ S}) :
    μ.real {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ) ≤
      (m : ℝ) * q_min} ≤
      Real.exp (-((μ.real {ω | Z₀ ω ∈ S} - q_min) * (m : ℝ)) ^ 2 /
        (2 * (μ.real {ω | Z₀ ω ∈ S} * (m : ℝ) +
          ((μ.real {ω | Z₀ ω ∈ S} - q_min) * (m : ℝ)) / 3))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases lt_or_ge q_min 0 with hq_neg | hq_min_nn
  · have hemp : {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ) ≤
        (m : ℝ) * q_min} ⊆ ∅ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hcard_nn : (0 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ) :=
        Nat.cast_nonneg _
      have hmq_lt : (m : ℝ) * q_min < 0 := mul_neg_of_pos_of_neg hm_pos hq_neg
      linarith
    have hzero : μ.real {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ) ≤
        (m : ℝ) * q_min} = 0 := by
      rw [measureReal_eq_zero_iff]; exact measure_mono_null hemp measure_empty
    rw [hzero]; exact Real.exp_nonneg _
  set q := μ.real {ω | Z₀ ω ∈ S}
  have hq_pos : 0 < q := hq_min_nn.trans_lt hq
  let ind : Fin m → Ω → ℝ := fun i ω ↦ if Z i ω ∈ S then 1 else 0
  have hind_meas : Measurable (fun x : ℝ ↦ if x ∈ S then (1 : ℝ) else 0) :=
    Measurable.ite hS measurable_const measurable_const
  have hind_indep : iIndepFun ind μ := hZ_indep.comp _ (fun _ ↦ hind_meas)
  have hind_int : ∀ i, μ[ind i] = q := fun i ↦
    integral_ind_mem_eq_measureReal (hZ_ident i) hZ₀_meas hS
  let X : Fin m → Ω → ℝ := fun i ω ↦ q - ind i ω
  have hX_indep : iIndepFun X μ :=
    show iIndepFun (fun i ↦ (fun x ↦ q - x) ∘ ind i) μ from
      hind_indep.comp (fun _ x ↦ q - x) fun _ ↦ measurable_const.sub measurable_id
  have hX_meas : ∀ i ∈ Finset.univ, AEMeasurable (X i) μ := fun i _ ↦
    aemeasurable_const.sub (hind_meas.comp_aemeasurable (hZ_ident i).aemeasurable_fst)
  have hX_int : ∀ i ∈ Finset.univ, Integrable (ind i) μ := fun i _ ↦
    Integrable.of_bound
      (hind_meas.comp_aemeasurable (hZ_ident i).aemeasurable_fst).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by simp only [ind]; split_ifs <;> norm_num)
  have hX_mean : ∀ i ∈ Finset.univ, μ[X i] = 0 := fun i hi ↦ by
    rw [integral_sub (integrable_const _) (hX_int i hi), integral_const]; simp [hind_int i]
  have hX_abs : ∀ i ∈ Finset.univ, ∀ᵐ ω ∂μ, |X i ω| ≤ 1 := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have hq_le1 : q ≤ 1 := measureReal_le_one_of_prob μ _
      simp only [X, ind, abs_le]; split_ifs <;> constructor <;> linarith
  have hX_var : ∑ i : Fin m, ∫ ω, X i ω ^ 2 ∂μ ≤ q * (m : ℝ) := by
    calc
      ∑ i : Fin m, ∫ ω, X i ω ^ 2 ∂μ ≤ ∑ _i : Fin m, q := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hind_meas_i : AEMeasurable (ind i) μ :=
          hind_meas.comp_aemeasurable (hZ_ident i).aemeasurable_fst
        have hmem : MemLp (ind i) 2 μ := MemLp.of_bound hind_meas_i.aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun ω ↦ by simp only [ind]; split_ifs <;> norm_num)
        have hveq : ∫ ω, X i ω ^ 2 ∂μ = variance (ind i) μ := by
          have hXeq : X i = fun ω ↦ -(ind i ω - μ[ind i]) := by
            ext ω; dsimp only [X]; rw [hind_int i]; ring
          rw [hXeq]; simpa only [neg_sq] using (variance_eq_integral hind_meas_i).symm
        rw [hveq]
        calc
          variance (ind i) μ ≤ μ[ind i ^ 2] := variance_le_expectation_sq hmem.aestronglyMeasurable
          _ = μ[ind i] := by congr 1; ext ω; simp only [Pi.pow_apply, ind]; split_ifs <;> norm_num
          _ = q := hind_int i
      _ = q * (m : ℝ) := by simp; ring
  set u := (q - q_min) * (m : ℝ)
  have hu_pos : 0 < u := mul_pos (sub_pos.mpr hq) hm_pos
  have hsub : {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ) ≤
      (m : ℝ) * q_min} ⊆ {ω | u ≤ ∑ i : Fin m, X i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard : ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ) =
        ∑ i : Fin m, ind i ω := by simp [ind, Finset.sum_boole]
    have hsum : ∑ i : Fin m, X i ω = q * (m : ℝ) - ∑ i : Fin m, ind i ω := by
      simp [X, Finset.sum_sub_distrib, mul_comm]
    dsimp only [u]; linarith
  calc
    μ.real {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z i ω ∈ S)).card : ℝ) ≤
        (m : ℝ) * q_min}
      ≤ μ.real {ω | u ≤ ∑ i : Fin m, X i ω} := measureReal_mono hsub
    _ ≤ Real.exp (-u ^ 2 / (2 * (q * (m : ℝ) + 1 * u / 3))) :=
        measureReal_sum_ge_le_exp_bernstein_of_bounded hX_indep hX_meas hX_mean hX_abs
          zero_lt_one hX_var hu_pos
    _ = Real.exp (-u ^ 2 / (2 * (q * (m : ℝ) + u / 3))) := by ring_nf

/-- Bias bound `|𝔼[clampInterval (μ[Z] - τ) (μ[Z] + τ) Z - μ[Z]]| ≤ σ_Z ^ 2 / τ` when
`variance Z μ ≤ σ_Z ^ 2`. -/
lemma abs_integral_clampInterval_sub_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) {σ_Z τ : ℝ} (hτ : 0 < τ)
    (hvar : variance Z μ ≤ σ_Z ^ 2) :
    |∫ ω, (clampInterval (μ[Z] - τ) (μ[Z] + τ) (Z ω) - μ[Z]) ∂μ| ≤ σ_Z ^ 2 / τ := by
  set μ_Z := μ[Z]
  set W : Ω → ℝ := fun ω ↦ clampInterval (μ_Z - τ) (μ_Z + τ) (Z ω) - μ_Z
  have hZ_meas : AEMeasurable Z μ := hZ.aestronglyMeasurable.aemeasurable
  have hW_meas : AEMeasurable W μ :=
    ((measurable_clampInterval (μ_Z - τ) (μ_Z + τ)).sub measurable_const).comp_aemeasurable hZ_meas
  have hW_int : Integrable W μ := by
    refine Integrable.of_bound hW_meas.aestronglyMeasurable τ
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hmem := clampInterval_mem_Icc (by linarith : μ_Z - τ ≤ μ_Z + τ) (Z ω)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hmem.1, hmem.2]
  have hZ_int : Integrable (fun ω ↦ Z ω - μ_Z) μ :=
    (hZ.integrable one_le_two).sub (integrable_const _)
  have hZ_mean : ∫ ω, (Z ω - μ_Z) ∂μ = 0 := by
    rw [integral_sub (hZ.integrable one_le_two) (integrable_const _)]; simp [μ_Z]
  have hsq_int : Integrable (fun ω ↦ (Z ω - μ_Z) ^ 2 / τ) μ :=
    Integrable.div_const (by simpa [μ_Z] using (hZ.sub (memLp_const μ_Z)).integrable_sq) τ
  have hdiff_eq : ∫ ω, W ω ∂μ = ∫ ω, (W ω - (Z ω - μ_Z)) ∂μ := by
    rw [integral_sub hW_int hZ_int, hZ_mean, sub_zero]
  rw [hdiff_eq]
  calc
    |∫ ω, (W ω - (Z ω - μ_Z)) ∂μ|
      ≤ ∫ ω, |W ω - (Z ω - μ_Z)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (Z ω - μ_Z) ^ 2 / τ ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hsq_int
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [W]; rw [clampInterval_def]
        split_ifs with h1 h2
        · have hpos : 0 < Z ω - μ_Z - τ := by linarith
          rw [abs_of_neg (by linarith : μ_Z + τ - μ_Z - (Z ω - μ_Z) < 0)]
          have hsq : τ * (Z ω - μ_Z - τ) ≤ (Z ω - μ_Z) ^ 2 := by nlinarith
          rw [le_div_iff₀ hτ]; linarith
        · have hpos : 0 < μ_Z - τ - Z ω := by linarith
          rw [abs_of_pos (by linarith : 0 < μ_Z - τ - μ_Z - (Z ω - μ_Z))]
          have hsq : τ * (μ_Z - τ - Z ω) ≤ (Z ω - μ_Z) ^ 2 := by nlinarith
          rw [le_div_iff₀ hτ]; linarith
        · simp only [sub_self, abs_zero]; positivity
    _ = (∫ ω, (Z ω - μ_Z) ^ 2 ∂μ) / τ := integral_div τ _
    _ = variance Z μ / τ := by rw [variance_eq_integral hZ_meas]
    _ ≤ σ_Z ^ 2 / τ := div_le_div_of_nonneg_right hvar hτ.le

private lemma variance_clampInterval_sub_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) {σ_Z τ : ℝ} (hτ : 0 ≤ τ)
    (hvar : variance Z μ ≤ σ_Z ^ 2) :
    ∫ ω, ((clampInterval (μ[Z] - τ) (μ[Z] + τ) (Z ω) - μ[Z]) -
      μ[fun ω' ↦ clampInterval (μ[Z] - τ) (μ[Z] + τ) (Z ω') - μ[Z]]) ^ 2 ∂μ ≤ σ_Z ^ 2 := by
  set μ_Z := μ[Z]
  set W : Ω → ℝ := fun ω ↦ clampInterval (μ_Z - τ) (μ_Z + τ) (Z ω) - μ_Z
  have hZ_meas : AEMeasurable Z μ := hZ.aestronglyMeasurable.aemeasurable
  have hW_meas : AEMeasurable W μ :=
    ((measurable_clampInterval (μ_Z - τ) (μ_Z + τ)).sub measurable_const).comp_aemeasurable hZ_meas
  have hZ_sq_int : Integrable (fun ω ↦ (Z ω - μ_Z) ^ 2) μ := by
    simpa [μ_Z] using (hZ.sub (memLp_const μ_Z)).integrable_sq
  calc
    ∫ ω, (W ω - μ[W]) ^ 2 ∂μ = variance W μ := (variance_eq_integral hW_meas).symm
    _ ≤ μ[W ^ 2] := variance_le_expectation_sq hW_meas.aestronglyMeasurable
    _ ≤ ∫ ω, (Z ω - μ_Z) ^ 2 ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          hZ_sq_int (Filter.Eventually.of_forall fun ω ↦ ?_)
        have habs : |W ω| ≤ |Z ω - μ_Z| := by
          have heq : W ω = clampInterval (-τ) τ (Z ω - μ_Z) := by
            simp only [W, clampInterval_def, gt_iff_lt]; split_ifs <;> linarith
          rw [heq]; exact abs_clampInterval_sub_le_abs_sub (by linarith) hτ (Z ω - μ_Z)
        exact sq_le_sq.mpr habs
    _ = variance Z μ := (variance_eq_integral hZ_meas).symm
    _ ≤ σ_Z ^ 2 := hvar

end ProbabilityHelpers

/-! ### Modular Bad-Event Probability Bounds -/

section EventBounds

/-- Lower bound `1 < Real.log (4 / δ)` for `0 < δ < 1`. -/
lemma log_four_div_gt_one {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 < Real.log (4 / δ) := by
  have hexp : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
  have h4 : 4 < 4 / δ := by rw [lt_div_iff₀ hδ₀]; linarith
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (4 / δ) := Real.log_lt_log (Real.exp_pos 1) (hexp.trans h4)

private lemma log_six_div_le_two_mul {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Real.log (6 / δ) ≤ 2 * Real.log (4 / δ) := by
  have hL : 1 < Real.log (4 / δ) := log_four_div_gt_one hδ₀ hδ₁
  have hlog32 : Real.log (3 / 2) ≤ 1 := by
    have h32 : (3 / 2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc
      Real.log (3 / 2) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h32
      _ = 1 := Real.log_exp 1
  have h6 : 6 / δ = (3 / 2) * (4 / δ) := by ring
  rw [h6, Real.log_mul (by norm_num) (by positivity)]
  linarith

/-- Upper bound `Real.log (16 / δ) ≤ 3 * Real.log (4 / δ)` for `0 < δ < 1`. -/
lemma log_sixteen_div_le_three_mul {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Real.log (16 / δ) ≤ 3 * Real.log (4 / δ) := by
  have hL : 1 < Real.log (4 / δ) := log_four_div_gt_one hδ₀ hδ₁
  have hlog4 : Real.log 4 < 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h2 : (4 : ℝ) < Real.exp 2 := by
      calc
        (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc
      Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h2
      _ = 2 := Real.log_exp 2
  have h16 : 16 / δ = 4 * (4 / δ) := by ring
  rw [h16, Real.log_mul (by norm_num) (by positivity)]
  linarith

private lemma bernstein_quantile_exp_le {q ζ m L : ℝ} (hq_ge : 2 * ζ ≤ q)
    (hζ_pos : 0 < ζ) (hm_pos : 0 < m) (hL_nn : 0 ≤ L) (hL_le : 12 * L ≤ ζ * m) :
    Real.exp (-((q - (5 / 4) * ζ) * m) ^ 2 /
      (2 * (q * m + ((q - (5 / 4) * ζ) * m) / 3))) ≤ Real.exp (-L) := by
  have hq_pos : 0 < q := by linarith
  set u := (q - (5 / 4) * ζ) * m
  have hu_nn : 0 ≤ u := mul_nonneg (by linarith) hm_pos.le
  have hu_le : u ≤ q * m := mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
  have hden : 2 * (q * m + u / 3) ≤ (8 / 3) * q * m := by linarith
  have hdiv_ge : u ^ 2 / ((8 / 3) * q * m) ≤ u ^ 2 / (2 * (q * m + u / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hden
  have hnum_ge : (27 / 256) * (ζ * m) ≤ u ^ 2 / ((8 / 3) * q * m) := by
    have halg : u ^ 2 / ((8 / 3) * q * m) =
        ((3 / 8) * (((q - (5 / 4) * ζ) / q) * (q - (5 / 4) * ζ))) * m := by
      dsimp only [u]; field_simp [hq_pos.ne', hm_pos.ne']
    rw [halg]
    have h1 : (3 / 8 : ℝ) ≤ (q - (5 / 4) * ζ) / q := by rw [le_div_iff₀ hq_pos]; linarith
    have h2 : (3 / 4) * ζ ≤ q - (5 / 4) * ζ := by linarith
    have hprod : (3 / 8) * ((3 / 4) * ζ) ≤ ((q - (5 / 4) * ζ) / q) * (q - (5 / 4) * ζ) :=
      mul_le_mul h1 h2 (mul_nonneg (by norm_num) hζ_pos.le) (div_nonneg (by linarith) hq_pos.le)
    have hprod_m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (a := (3 / 8 : ℝ)) hprod (by norm_num)) hm_pos.le
    linarith
  have hlin : L ≤ u ^ 2 / (2 * (q * m + u / 3)) := by linarith
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_le_neg_iff]
  exact hlin

/-- Probability bound `≤ δ / 6` that more than `(3 / 8) * ζ * m` clean samples in the first split
fall outside `[μ_Z - τ, μ_Z + τ]`. -/
lemma event1_clean_outliers_prob_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {Z₁ : Fin m → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZ₁_indep : iIndepFun Z₁ μ) (hZ₁_ident : ∀ i, IdentDistrib (Z₁ i) Z₀ μ μ)
    (hZ₀_meas : AEMeasurable Z₀ μ) {δ μ_Z τ ζ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hζ_pos : 0 < ζ)
    (hL_le : 12 * Real.log (4 / δ) ≤ ζ * (m : ℝ))
    (htail : μ.real {ω | τ ≤ |Z₀ ω - μ_Z|} ≤ ζ / 16) :
    μ.real {ω | (3 / 8) * ζ * (m : ℝ) <
      ((Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ∉ Set.Icc (μ_Z - τ) (μ_Z + τ))).card : ℝ)} ≤
      δ / 6 := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp : μ.real {ω | Z₀ ω ∈ (Set.Icc (μ_Z - τ) (μ_Z + τ))ᶜ} ≤ ζ / 16 := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans htail
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hω ⊢
    rw [le_abs]; rcases hω with h | h
    · right; linarith
    · left; linarith
  have hsub : {ω | (3 / 8) * ζ * (m : ℝ) <
      ((Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ∉ Set.Icc (μ_Z - τ) (μ_Z + τ))).card : ℝ)} ⊆
      {ω | (m : ℝ) * (ζ / 16) + (5 / 16) * ζ * (m : ℝ) <
      ((Finset.univ.filter
        (fun i : Fin m ↦ Z₁ i ω ∈ (Set.Icc (μ_Z - τ) (μ_Z + τ))ᶜ)).card : ℝ)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hω ⊢; linarith
  have hlog6 := log_six_div_le_two_mul hδ₀ hδ₁
  have hlin : Real.log (6 / δ) ≤ (75 / 256) * (ζ * (m : ℝ)) := by
    calc
      Real.log (6 / δ) ≤ 2 * Real.log (4 / δ) := hlog6
      _ ≤ (75 / 256) * (12 * Real.log (4 / δ)) := by
          have hL_nn : 0 ≤ Real.log (4 / δ) := zero_le_one.trans (log_four_div_gt_one hδ₀ hδ₁).le
          linarith
      _ ≤ (75 / 256) * (ζ * (m : ℝ)) := by linarith
  calc
    μ.real {ω | (3 / 8) * ζ * (m : ℝ) <
        ((Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ∉ Set.Icc (μ_Z - τ) (μ_Z + τ))).card : ℝ)}
      ≤ μ.real {ω | (m : ℝ) * (ζ / 16) + (5 / 16) * ζ * (m : ℝ) <
          ((Finset.univ.filter
            (fun i : Fin m ↦ Z₁ i ω ∈ (Set.Icc (μ_Z - τ) (μ_Z + τ))ᶜ)).card : ℝ)} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-((5 / 16) * ζ * (m : ℝ)) ^ 2 /
          (2 * ((m : ℝ) * (ζ / 16) + ((5 / 16) * ζ * (m : ℝ)) / 3))) :=
        measureReal_card_mem_gt_le_exp hZ₁_indep hZ₁_ident hZ₀_meas
          measurableSet_Icc.compl hp (by positivity)
    _ ≤ Real.exp (-Real.log (6 / δ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hnum : -((5 / 16) * ζ * (m : ℝ)) ^ 2 /
            (2 * ((m : ℝ) * (ζ / 16) + ((5 / 16) * ζ * (m : ℝ)) / 3)) =
            -(75 / 256) * (ζ * (m : ℝ)) := by field_simp [hζ_pos.ne', hm_pos.ne']; ring
        rw [hnum]; linarith
    _ = δ / 6 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

private lemma floor_trimZeta_add_floor_eps_lt {m : ℕ} (hm : 0 < m)
    {ε δ ζ : ℝ} (hε₀ : 0 ≤ ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hζ_eq : ζ = trimZeta ε δ (2 * m)) (hζ_pos : 0 < ζ) (hζ_lt : ζ < 1 / 2) :
    ((⌊ζ * (m : ℝ)⌋₊ + ⌊ε * (2 * (m : ℝ) + 1)⌋₊ : ℕ) : ℝ) <
      (5 / 4) * ζ * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  push_cast
  have hk_le : (⌊ζ * (m : ℝ)⌋₊ : ℝ) ≤ ζ * (m : ℝ) := Nat.floor_le (mul_nonneg hζ_pos.le hm_pos.le)
  have hc_le : (⌊ε * (2 * (m : ℝ) + 1)⌋₊ : ℝ) ≤ ε * (2 * (m : ℝ) + 1) :=
    Nat.floor_le (mul_nonneg hε₀ (by positivity))
  have hζ_r : ζ = 8 * ε + 12 * Real.log (4 / δ) / (m : ℝ) := by
    rw [hζ_eq]; simp only [trimZeta_def, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hζm : ζ * (m : ℝ) = 8 * ε * (m : ℝ) + 12 * Real.log (4 / δ) := by
    rw [hζ_r]; field_simp [hm_pos.ne']
  have h1 : (1 : ℝ) < Real.log (4 / δ) := log_four_div_gt_one hδ₀ hδ₁
  have hrem : 0 ≤ 12 * Real.log (4 / δ) / (m : ℝ) := by positivity
  have h8ε : 8 * ε ≤ ζ := by linarith
  have hexp : ε * (2 * (m : ℝ) + 1) = 2 * ε * (m : ℝ) + ε := by ring
  linarith

private lemma card_filter_le_add_ne {m : ℕ} (z y : Fin m → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin m ↦ P (z i))).card ≤
      (Finset.univ.filter (fun i : Fin m ↦ P (y i))).card +
      (Finset.univ.filter (fun i : Fin m ↦ y i ≠ z i)).card := by
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_cases heq : y i = z i
  · left; rwa [heq]
  · right; exact heq

/-- Probability bound `≤ δ / 4` that the empirical lower trimmed quantile exceeds
`lowerQuantile (μ.map Z₀) (2 * ζ)`. -/
lemma event2_lo_quantile_prob_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {Z₁ Y₁ : Fin m → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZ₁_indep : iIndepFun Z₁ μ) (hZ₁_ident : ∀ i, IdentDistrib (Z₁ i) Z₀ μ μ)
    (hZ₀_meas : AEMeasurable Z₀ μ) {ε δ ζ : ℝ}
    (hε₀ : 0 ≤ ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hζ_eq : ζ = trimZeta ε δ (2 * m)) (hζ_pos : 0 < ζ) (hζ_lt : ζ < 1 / 2)
    (hL_le : 12 * Real.log (4 / δ) ≤ ζ * (m : ℝ))
    (hcont₁ : ∀ ω, (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card ≤
      ⌊ε * (2 * (m : ℝ) + 1)⌋₊) :
    μ.real {ω | lowerQuantile (μ.map Z₀) (2 * ζ) <
      (trimQuantiles ε δ hm (fun i ↦ Y₁ i ω)).1} ≤ δ / 4 := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL_nn : 0 ≤ Real.log (4 / δ) := zero_le_one.trans (log_four_div_gt_one hδ₀ hδ₁).le
  set ν := μ.map Z₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_aemeasurable μ hZ₀_meas
  set q_lo := lowerQuantile ν (2 * ζ)
  set q₁ := μ.real {ω | Z₀ ω ∈ Set.Iic q_lo}
  have hq₁_eq : q₁ = ν.real (Set.Iic q_lo) := by
    dsimp only [q₁, ν]
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hZ₀_meas measurableSet_Iic]
    rfl
  have hq₁_ge : 2 * ζ ≤ q₁ := hq₁_eq ▸ le_measureReal_Iic_lowerQuantile ν (by linarith)
  have hq₁_gt : (5 / 4) * ζ < q₁ := by linarith
  have hkc_lt := floor_trimZeta_add_floor_eps_lt hm hε₀ hδ₀ hδ₁ hζ_eq hζ_pos hζ_lt
  have hE_sub : {ω | q_lo < (trimQuantiles ε δ hm (fun i ↦ Y₁ i ω)).1} ⊆
      {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ∈ Set.Iic q_lo)).card : ℝ) ≤
      (m : ℝ) * ((5 / 4) * ζ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hω ⊢
    have hY_lt : (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≤ q_lo)).card ≤ ⌊ζ * (m : ℝ)⌋₊ := by
      by_contra hge; push Not at hge
      have hge' : ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ + 1 ≤
          (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≤ q_lo)).card := by rw [← hζ_eq]; omega
      exact hω.not_ge (trimQuantiles_fst_le_of_card_le hm
        (hζ_eq ▸ hζ_pos.le) (hζ_eq ▸ hζ_lt) hge')
    have h1 : (Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ≤ q_lo)).card ≤
        ⌊ζ * (m : ℝ)⌋₊ + ⌊ε * (2 * (m : ℝ) + 1)⌋₊ :=
      (card_filter_le_add_ne (fun i ↦ Z₁ i ω) (fun i ↦ Y₁ i ω) (· ≤ q_lo)).trans
        (Nat.add_le_add hY_lt (hcont₁ ω))
    have h1r : ((Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ≤ q_lo)).card : ℝ) ≤
        ((⌊ζ * (m : ℝ)⌋₊ + ⌊ε * (2 * (m : ℝ) + 1)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [h1r.trans hkc_lt.le]
  calc
    μ.real {ω | q_lo < (trimQuantiles ε δ hm (fun i ↦ Y₁ i ω)).1}
      ≤ μ.real {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ∈ Set.Iic q_lo)).card : ℝ) ≤
          (m : ℝ) * ((5 / 4) * ζ)} := measureReal_mono hE_sub
    _ ≤ Real.exp (-((q₁ - (5 / 4) * ζ) * (m : ℝ)) ^ 2 /
          (2 * (q₁ * (m : ℝ) + ((q₁ - (5 / 4) * ζ) * (m : ℝ)) / 3))) :=
        measureReal_card_mem_le_le_exp hm hZ₁_indep hZ₁_ident hZ₀_meas measurableSet_Iic hq₁_gt
    _ ≤ Real.exp (-Real.log (4 / δ)) :=
        bernstein_quantile_exp_le hq₁_ge hζ_pos hm_pos hL_nn hL_le
    _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Probability bound `≤ δ / 4` that the empirical upper trimmed quantile falls below
`upperQuantile (μ.map Z₀) (2 * ζ)`. -/
lemma event2_hi_quantile_prob_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {Z₁ Y₁ : Fin m → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZ₁_indep : iIndepFun Z₁ μ) (hZ₁_ident : ∀ i, IdentDistrib (Z₁ i) Z₀ μ μ)
    (hZ₀_meas : AEMeasurable Z₀ μ) {ε δ ζ : ℝ}
    (hε₀ : 0 ≤ ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hζ_eq : ζ = trimZeta ε δ (2 * m)) (hζ_pos : 0 < ζ) (hζ_lt : ζ < 1 / 2)
    (hL_le : 12 * Real.log (4 / δ) ≤ ζ * (m : ℝ))
    (hcont₁ : ∀ ω, (Finset.univ.filter (fun i : Fin m ↦ Y₁ i ω ≠ Z₁ i ω)).card ≤
      ⌊ε * (2 * (m : ℝ) + 1)⌋₊) :
    μ.real {ω | (trimQuantiles ε δ hm (fun i ↦ Y₁ i ω)).2 <
      upperQuantile (μ.map Z₀) (2 * ζ)} ≤ δ / 4 := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL_nn : 0 ≤ Real.log (4 / δ) := zero_le_one.trans (log_four_div_gt_one hδ₀ hδ₁).le
  set ν := μ.map Z₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_aemeasurable μ hZ₀_meas
  set q_hi := upperQuantile ν (2 * ζ)
  set q₂ := μ.real {ω | Z₀ ω ∈ Set.Ici q_hi}
  have hq₂_eq : q₂ = ν.real (Set.Ici q_hi) := by
    dsimp only [q₂, ν]
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hZ₀_meas measurableSet_Ici]
    rfl
  have hq₂_ge : 2 * ζ ≤ q₂ := hq₂_eq ▸ le_measureReal_Ici_upperQuantile ν (by linarith)
  have hq₂_gt : (5 / 4) * ζ < q₂ := by linarith
  have hkc_lt := floor_trimZeta_add_floor_eps_lt hm hε₀ hδ₀ hδ₁ hζ_eq hζ_pos hζ_lt
  have hE_sub : {ω | (trimQuantiles ε δ hm (fun i ↦ Y₁ i ω)).2 < q_hi} ⊆
      {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ∈ Set.Ici q_hi)).card : ℝ) ≤
      (m : ℝ) * ((5 / 4) * ζ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_Ici] at hω ⊢
    have hY_lt : (Finset.univ.filter (fun i : Fin m ↦ q_hi ≤ Y₁ i ω)).card ≤ ⌊ζ * (m : ℝ)⌋₊ := by
      by_contra hge; push Not at hge
      have hge' : ⌊trimZeta ε δ (2 * m) * (m : ℝ)⌋₊ + 1 ≤
          (Finset.univ.filter (fun i : Fin m ↦ q_hi ≤ Y₁ i ω)).card := by rw [← hζ_eq]; omega
      exact hω.not_ge (le_trimQuantiles_snd_of_card_le hm
        (hζ_eq ▸ hζ_pos.le) (hζ_eq ▸ hζ_lt) hge')
    have h1 : (Finset.univ.filter (fun i : Fin m ↦ q_hi ≤ Z₁ i ω)).card ≤
        ⌊ζ * (m : ℝ)⌋₊ + ⌊ε * (2 * (m : ℝ) + 1)⌋₊ :=
      (card_filter_le_add_ne (fun i ↦ Z₁ i ω) (fun i ↦ Y₁ i ω) (q_hi ≤ ·)).trans
        (Nat.add_le_add hY_lt (hcont₁ ω))
    have h1r : ((Finset.univ.filter (fun i : Fin m ↦ q_hi ≤ Z₁ i ω)).card : ℝ) ≤
        ((⌊ζ * (m : ℝ)⌋₊ + ⌊ε * (2 * (m : ℝ) + 1)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [h1r.trans hkc_lt.le]
  calc
    μ.real {ω | (trimQuantiles ε δ hm (fun i ↦ Y₁ i ω)).2 < q_hi}
      ≤ μ.real {ω | ((Finset.univ.filter (fun i : Fin m ↦ Z₁ i ω ∈ Set.Ici q_hi)).card : ℝ) ≤
          (m : ℝ) * ((5 / 4) * ζ)} := measureReal_mono hE_sub
    _ ≤ Real.exp (-((q₂ - (5 / 4) * ζ) * (m : ℝ)) ^ 2 /
          (2 * (q₂ * (m : ℝ) + ((q₂ - (5 / 4) * ζ) * (m : ℝ)) / 3))) :=
        measureReal_card_mem_le_le_exp hm hZ₁_indep hZ₁_ident hZ₀_meas measurableSet_Ici hq₂_gt
    _ ≤ Real.exp (-Real.log (4 / δ)) :=
        bernstein_quantile_exp_le hq₂_ge hζ_pos hm_pos hL_nn hL_le
    _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Probability bound `≤ δ / 6` that more than `6 * ζ * m` clean samples in the second split fall
outside `[lowerQuantile (μ.map Z₀) (2 * ζ), upperQuantile (μ.map Z₀) (2 * ζ)]`. -/
lemma event3_boundary_prob_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {Z₂ : Fin m → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZ₂_indep : iIndepFun Z₂ μ) (hZ₂_ident : ∀ i, IdentDistrib (Z₂ i) Z₀ μ μ)
    (hZ₀_meas : AEMeasurable Z₀ μ) {δ ζ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hζ_pos : 0 < ζ) (hζ_lt : ζ < 1 / 2)
    (hL_le : 12 * Real.log (4 / δ) ≤ ζ * (m : ℝ)) :
    μ.real {ω | 6 * ζ * (m : ℝ) <
      ((Finset.univ.filter (fun i : Fin m ↦
        Z₂ i ω ∉ Set.Icc (lowerQuantile (μ.map Z₀) (2 * ζ))
          (upperQuantile (μ.map Z₀) (2 * ζ)))).card : ℝ)} ≤ δ / 6 := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set ν := μ.map Z₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_aemeasurable μ hZ₀_meas
  set q_lo := lowerQuantile ν (2 * ζ)
  set q_hi := upperQuantile ν (2 * ζ)
  have hp : μ.real {ω | Z₀ ω ∈ (Set.Icc q_lo q_hi)ᶜ} ≤ 4 * ζ := by
    have hsub : {ω | Z₀ ω ∈ (Set.Icc q_lo q_hi)ᶜ} ⊆
        {ω | Z₀ ω ∈ Set.Iio q_lo} ∪ {ω | Z₀ ω ∈ Set.Ioi q_hi} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, not_and_or,
        not_le, Set.mem_union, Set.mem_Iio, Set.mem_Ioi] at hω ⊢
      exact hω
    have hmap_lo : μ.real {ω | Z₀ ω ∈ Set.Iio q_lo} = ν.real (Set.Iio q_lo) := by
      dsimp only [ν]; rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hZ₀_meas measurableSet_Iio]; rfl
    have hmap_hi : μ.real {ω | Z₀ ω ∈ Set.Ioi q_hi} = ν.real (Set.Ioi q_hi) := by
      dsimp only [ν]; rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable hZ₀_meas measurableSet_Ioi]; rfl
    calc
      μ.real {ω | Z₀ ω ∈ (Set.Icc q_lo q_hi)ᶜ}
        ≤ μ.real ({ω | Z₀ ω ∈ Set.Iio q_lo} ∪ {ω | Z₀ ω ∈ Set.Ioi q_hi}) := measureReal_mono hsub
      _ ≤ μ.real {ω | Z₀ ω ∈ Set.Iio q_lo} + μ.real {ω | Z₀ ω ∈ Set.Ioi q_hi} :=
          measureReal_union_le _ _
      _ ≤ 2 * ζ + 2 * ζ := by
          rw [hmap_lo, hmap_hi]
          exact add_le_add (measureReal_Iio_lowerQuantile_le ν (by linarith) (by linarith))
            (measureReal_Ioi_upperQuantile_le ν (by linarith) (by linarith))
      _ = 4 * ζ := by ring
  have hsub : {ω | 6 * ζ * (m : ℝ) <
      ((Finset.univ.filter (fun i : Fin m ↦ Z₂ i ω ∉ Set.Icc q_lo q_hi)).card : ℝ)} ⊆
      {ω | (m : ℝ) * (4 * ζ) + 2 * ζ * (m : ℝ) <
      ((Finset.univ.filter (fun i : Fin m ↦ Z₂ i ω ∈ (Set.Icc q_lo q_hi)ᶜ)).card : ℝ)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hω ⊢; linarith
  have hlog6 := log_six_div_le_two_mul hδ₀ hδ₁
  have hlin : Real.log (6 / δ) ≤ (3 / 7) * (ζ * (m : ℝ)) := by
    calc
      Real.log (6 / δ) ≤ 2 * Real.log (4 / δ) := hlog6
      _ ≤ (3 / 7) * (12 * Real.log (4 / δ)) := by
          have hL_nn : 0 ≤ Real.log (4 / δ) := zero_le_one.trans (log_four_div_gt_one hδ₀ hδ₁).le
          linarith
      _ ≤ (3 / 7) * (ζ * (m : ℝ)) := by linarith
  calc
    μ.real {ω | 6 * ζ * (m : ℝ) <
        ((Finset.univ.filter (fun i : Fin m ↦ Z₂ i ω ∉ Set.Icc q_lo q_hi)).card : ℝ)}
      ≤ μ.real {ω | (m : ℝ) * (4 * ζ) + 2 * ζ * (m : ℝ) <
          ((Finset.univ.filter (fun i : Fin m ↦ Z₂ i ω ∈ (Set.Icc q_lo q_hi)ᶜ)).card : ℝ)} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-(2 * ζ * (m : ℝ)) ^ 2 /
          (2 * ((m : ℝ) * (4 * ζ) + (2 * ζ * (m : ℝ)) / 3))) :=
        measureReal_card_mem_gt_le_exp hZ₂_indep hZ₂_ident hZ₀_meas
          measurableSet_Icc.compl hp (by positivity)
    _ ≤ Real.exp (-Real.log (6 / δ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hnum : -(2 * ζ * (m : ℝ)) ^ 2 /
            (2 * ((m : ℝ) * (4 * ζ) + (2 * ζ * (m : ℝ)) / 3)) = -(3 / 7) * (ζ * (m : ℝ)) := by
          field_simp [hζ_pos.ne', hm_pos.ne']; ring
        rw [hnum]; linarith
    _ = δ / 6 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Bernstein tail bound `≤ δ / 6` for the average of centered clamped observations in the second
split. -/
lemma event4_clamped_avg_prob_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) {Z₂ : Fin m → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZ₂_indep : iIndepFun Z₂ μ) (hZ₂_ident : ∀ i, IdentDistrib (Z₂ i) Z₀ μ μ)
    (hZ₀_mem : MemLp Z₀ 2 μ) {δ σ_Z τ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hσ : 0 ≤ σ_Z) (hτ_pos : 0 < τ)
    (hZ₀_var : variance Z₀ μ ≤ σ_Z ^ 2) :
    μ.real {ω | σ_Z * Real.sqrt (2 * Real.log (16 / δ) / (m : ℝ)) +
        (4 * τ / 3) * (Real.log (16 / δ) / (m : ℝ)) <
      |(1 / (m : ℝ)) * ∑ i : Fin m,
        ((clampInterval (μ[Z₀] - τ) (μ[Z₀] + τ) (Z₂ i ω) - μ[Z₀]) -
          μ[fun ω' ↦ clampInterval (μ[Z₀] - τ) (μ[Z₀] + τ) (Z₂ i ω') - μ[Z₀]])|} ≤ δ / 6 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set μ_Z := μ[Z₀]
  let W : Fin m → Ω → ℝ := fun i ω ↦ clampInterval (μ_Z - τ) (μ_Z + τ) (Z₂ i ω) - μ_Z
  have hcl_meas : Measurable (fun x : ℝ ↦ clampInterval (μ_Z - τ) (μ_Z + τ) x - μ_Z) :=
    (measurable_clampInterval (μ_Z - τ) (μ_Z + τ)).sub measurable_const
  have hW_indep : iIndepFun W μ := hZ₂_indep.comp _ (fun _ ↦ hcl_meas)
  have hW_meas : ∀ i : Fin m, AEMeasurable (W i) μ := fun i ↦
    hcl_meas.comp_aemeasurable (hZ₂_ident i).aemeasurable_fst
  have hW_bound : ∀ i : Fin m, ∀ ω, |W i ω| ≤ τ := fun i ω ↦ by
    have hmem := clampInterval_mem_Icc (by linarith : μ_Z - τ ≤ μ_Z + τ) (Z₂ i ω)
    dsimp only [W]; rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
  have hW_int : ∀ i : Fin m, Integrable (W i) μ := fun i ↦
    Integrable.of_bound (hW_meas i).aestronglyMeasurable τ
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bound i ω)
  let Yc : Fin m → Ω → ℝ := fun i ω ↦ W i ω - μ[W i]
  have hYc_indep : iIndepFun Yc μ :=
    show iIndepFun (fun i ↦ (fun x ↦ x - μ[W i]) ∘ W i) μ from
      hW_indep.comp (fun i x ↦ x - μ[W i]) fun _ ↦ measurable_id.sub measurable_const
  have hYc_meas : ∀ i ∈ Finset.univ, AEMeasurable (Yc i) μ := fun i _ ↦
    (hW_meas i).sub aemeasurable_const
  have hYc_mean : ∀ i ∈ Finset.univ, μ[Yc i] = 0 := fun i _ ↦ by
    rw [integral_sub (hW_int i) (integrable_const _)]; simp
  have hmean_le : ∀ i : Fin m, |μ[W i]| ≤ τ := fun i ↦ by
    calc
      |μ[W i]| ≤ ∫ ω', |W i ω'| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω', τ ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const τ) (Filter.Eventually.of_forall (hW_bound i))
      _ = τ := by simp
  have hYc_abs : ∀ i : Fin m, ∀ ω, |Yc i ω| ≤ 2 * τ := fun i ω ↦
    by linarith [abs_sub (W i ω) (μ[W i]), hW_bound i ω, hmean_le i]
  have hYc_var : ∑ i : Fin m, ∫ ω, Yc i ω ^ 2 ∂μ ≤ (m : ℝ) * σ_Z ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ : Fin m ↦ σ_Z ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
    have h2 := variance_clampInterval_sub_le ((hZ₂_ident i).memLp_iff.mpr hZ₀_mem) hτ_pos.le
      (((hZ₂_ident i).variance_eq).le.trans hZ₀_var)
    rwa [(hZ₂_ident i).integral_eq] at h2
  set L₁₆ := Real.log (16 / δ)
  have hL₁₆_pos : 0 < L₁₆ := Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
  set dev := σ_Z * Real.sqrt (2 * L₁₆ / (m : ℝ)) + (4 * τ / 3) * (L₁₆ / (m : ℝ))
  set u := (m : ℝ) * dev
  have hdev_pos : 0 < dev := by dsimp only [dev]; positivity
  have hu_pos : 0 < u := mul_pos hm_pos hdev_pos
  have hE_sub : {ω | dev < |(1 / (m : ℝ)) * ∑ i : Fin m, Yc i ω|} ⊆
      {ω | u ≤ |∑ i : Fin m, Yc i ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos), one_div_mul_eq_div, lt_div_iff₀ hm_pos] at hω
    dsimp only [u]; linarith
  have h2τ_pos : 0 < 2 * τ := by positivity
  have hYc_le_pos : ∀ i ∈ Finset.univ, ∀ᵐ ω ∂μ, |Yc i ω| ≤ 2 * τ := fun i _ ↦
    Filter.Eventually.of_forall (hYc_abs i)
  have hneg_indep : iIndepFun (fun i ω ↦ -Yc i ω) μ :=
    hYc_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hneg_abs : ∀ i ∈ Finset.univ, ∀ᵐ ω ∂μ, |-Yc i ω| ≤ 2 * τ := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦ by rw [abs_neg]; exact hYc_abs i ω
  have hneg_var : ∑ i : Fin m, ∫ ω, (-Yc i ω) ^ 2 ∂μ ≤ (m : ℝ) * σ_Z ^ 2 := by
    simpa only [neg_sq] using hYc_var
  have hup := measureReal_sum_ge_le_exp_bernstein_of_bounded hYc_indep hYc_meas hYc_mean
    hYc_le_pos h2τ_pos hYc_var hu_pos
  have hlo := measureReal_sum_ge_le_exp_bernstein_of_bounded hneg_indep
    (fun i hi ↦ (hYc_meas i hi).neg)
    (fun i hi ↦ by simpa [integral_neg] using hYc_mean i hi) hneg_abs h2τ_pos hneg_var hu_pos
  simp only [Finset.sum_neg_distrib] at hlo
  have hexp_le : Real.exp (-u ^ 2 / (2 * ((m : ℝ) * σ_Z ^ 2 + (2 * τ) * u / 3))) ≤ δ / 12 := by
    calc
      Real.exp (-u ^ 2 / (2 * ((m : ℝ) * σ_Z ^ 2 + (2 * τ) * u / 3)))
        ≤ Real.exp (-L₁₆) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
          have hu_eq : u = (m : ℝ) * σ_Z * Real.sqrt (2 * L₁₆ / (m : ℝ)) +
              (4 * τ / 3) * L₁₆ := by
            dsimp only [u, dev]; field_simp [hm_pos.ne']
          have hsq : u ^ 2 = 2 * (m : ℝ) * σ_Z ^ 2 * L₁₆ +
              (8 / 3) * (m : ℝ) * σ_Z * τ * Real.sqrt (2 * L₁₆ / (m : ℝ)) * L₁₆ +
              (16 / 9) * τ ^ 2 * L₁₆ ^ 2 := by
            have h1 : ((m : ℝ) * σ_Z * Real.sqrt (2 * L₁₆ / (m : ℝ)) + (4 * τ / 3) * L₁₆) ^ 2 =
                (m : ℝ) ^ 2 * σ_Z ^ 2 * Real.sqrt (2 * L₁₆ / (m : ℝ)) ^ 2 +
                (8 / 3) * (m : ℝ) * σ_Z * τ * Real.sqrt (2 * L₁₆ / (m : ℝ)) * L₁₆ +
                (16 / 9) * τ ^ 2 * L₁₆ ^ 2 := by ring
            rw [hu_eq, h1, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne']
          have hquad : L₁₆ * (2 * ((m : ℝ) * σ_Z ^ 2 + (2 * τ) * u / 3)) =
              2 * (m : ℝ) * σ_Z ^ 2 * L₁₆ +
              (4 / 3) * (m : ℝ) * σ_Z * τ * Real.sqrt (2 * L₁₆ / (m : ℝ)) * L₁₆ +
              (16 / 9) * τ ^ 2 * L₁₆ ^ 2 := by rw [hu_eq]; ring
          have hcross : 0 ≤ (m : ℝ) * σ_Z * τ * Real.sqrt (2 * L₁₆ / (m : ℝ)) * L₁₆ := by positivity
          linarith
      _ = δ / 16 := by dsimp only [L₁₆]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ ≤ δ / 12 := by linarith
  calc
    μ.real {ω | dev < |(1 / (m : ℝ)) * ∑ i : Fin m, Yc i ω|}
      ≤ μ.real {ω | u ≤ |∑ i : Fin m, Yc i ω|} := measureReal_mono hE_sub
    _ ≤ μ.real {ω | u ≤ ∑ i : Fin m, Yc i ω} + μ.real {ω | u ≤ -∑ i : Fin m, Yc i ω} := by
        have hsub2 : {ω | u ≤ |∑ i : Fin m, Yc i ω|} ⊆
            {ω | u ≤ ∑ i : Fin m, Yc i ω} ∪ {ω | u ≤ -∑ i : Fin m, Yc i ω} := by
          intro ω hω; simp only [Set.mem_ofPred_eq, le_abs, Set.mem_union] at hω ⊢; exact hω
        exact (measureReal_mono hsub2).trans (measureReal_union_le _ _)
    _ ≤ δ / 12 + δ / 12 := add_le_add (hup.trans hexp_le) (hlo.trans hexp_le)
    _ = δ / 6 := by ring
end EventBounds
end Papers.arxiv_2409_03237
