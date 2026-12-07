module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Popovski, "Time, Simultaneity, and
   Causality in Wireless Networks with Sensing and Communications", arXiv:2401.08258 (v2),
   https://arxiv.org/abs/2401.08258. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08258.SystemModel
public import TauCeti.Probability.Distributions.Uniform.AddCircle
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sections 3.1, 3.2, and 4.1: Uniform-Offset TWI Violation Probabilities

This module formalizes the uniform-offset Temporal Window of Integration (TWI) window-crossing
probabilities, shift invariance, two-sensor simultaneity analysis (Section 3.1), sensing-and-
digital causality violation Cases 1 and 2 and Examples 1–3 (Section 3.2), and $N$-input
simultaneity violation (Section 4.1) of Petar Popovski, *"Time, Simultaneity, and Causality in
Wireless Networks with Sensing and Communications"* (`arXiv:2401.08258v2`), under standard Lean
axioms.

## Main declarations

- **Uniform-offset TWI window-crossing probabilities & shift invariance**:
  - `measurableSet_shiftedTwiTimestamp_lt`
  - `measureReal_shiftedTwiTimestamp_lt`
  - `measureReal_shiftedTwiTimestamp_gt_eq`
  - `measureReal_shiftedTwiTimestamp_ne`
  - `measureReal_shiftedTwiTimestamp_le_add_const`
  - `hasLaw_syncSensorDetectionTime_uniformMeasure`
- **Section 3.1 (Two Sensory Inputs)**:
  - `asyncTwoSensorWindow_iff`
  - `asyncTwoSensorThroughputLoss_ge`
  - `syncTwoSensorSimultaneityViolation_prob`
  - `syncTwoSensorSimultaneityViolation_prob_eq_one_of_lt`
- **Section 3.2 Case 1 (Physical Event Triggers Digital Transmission) & Examples 1, 3**:
  - `case1DigitalTime`, `case1DigitalTime_def`, `case1DigitalTime_apply`
  - `case1SensingTime`, `case1SensingTime_def`, `case1SensingTime_apply`
  - `case1CausalityViolation_prob`
  - `case1_noViolation_offset_iff`, `case1_prob_eq_zero_of_gt`
  - `case1_certainViolation_offset_iff`, `case1_prob_eq_one_of_lt`
  - `case1_mitigation_window_iff`, `case1_prob_lt_one_of_mitigation_window`
  - `case1_rv_prob_lt_one_of_mitigation_window`
  - `example1_zero_causality_violation`
  - `example3_case1_prob_antitone_tau_a`
- **Section 3.2 Case 2 (Digital Transmission Triggers Physical Event) & Example 2**:
  - `case2DigitalTime`, `case2DigitalTime_def`, `case2DigitalTime_apply`
  - `case2SensingTime`, `case2SensingTime_def`, `case2SensingTime_apply`
  - `case2CausalityViolation_prob`
  - `case2_noViolation_offset_iff`, `case2_prob_eq_zero_of_lt`, `case2_rv_prob_eq_zero_of_lt`
  - `case2_certainViolation_offset_iff`, `case2_prob_eq_one_of_lt`
  - `case2_prob_lt_one_of_mitigation_window`, `case2_rv_prob_lt_one_of_mitigation_window`
  - `example2_case2_prob_pos_of_gt`
- **Section 4.1 ($N$-Input Simultaneity Violation)**:
  - `nInputDigitalTime`, `nInputDigitalTime_def`, `nInputDigitalTime_apply`
  - `nInputSensingTime`, `nInputSensingTime_def`, `nInputSensingTime_apply`
  - `nInputSimultaneityViolation_prob`
  - `nInputSimultaneityViolation_integral_prob`
  - `nInputSimultaneityViolation_prod_prob`

## Source correspondence

- **Uniform-offset TWI crossing law & synchronous sensor law**: For an integration window of
  duration $W > 0$ whose phase offset $\omega$ is uniformly distributed on $(a, a + W]$, reducing
  $\omega$ modulo $W$ yields normalized Haar measure on $\mathbb{R} / W\mathbb{Z}$, giving crossing
  probability $\min\{1, (t_2 - t_1) / W\}$ for $t_1 \le t_2$ and invariance under common time
  translations $(t_1, t_2) \mapsto (t_1 + c, t_2 + c)$ (`measureReal_shiftedTwiTimestamp_lt`,
  `measureReal_shiftedTwiTimestamp_le_add_const`). Moreover, if the synchronous sensor phase
  offset $\phi_s$ is uniform on $(0, T_s]$, then $T_{p,s} = \tau_s + \phi_s + T_s$ is uniform on
  $(\tau_s + T_s, \tau_s + 2 T_s]$ (`hasLaw_syncSensorDetectionTime_uniformMeasure`).
- **Section 3.1 (Simultaneity with Two Sensory Inputs)**:
  - Asynchronous window condition $W \ge \max\{T_{s,1}, \tau_{s,2} - \tau_{s,1} + T_{s,2}\}$
    and event throughput loss lower bound $W / T_{s,2} \ge 1 + (\tau_{s,2} - \tau_{s,1}) / T_{s,2}$:
    `asyncTwoSensorWindow_iff` and `asyncTwoSensorThroughputLoss_ge`.
  - Synchronous TWI simultaneity violation probability
    $\Pr[\mathcal{V}_s] = \min\{1, (t_{S_2} - t_{S_1}) / W\}$ and unit-probability regime
    $W < t_{S_2} - t_{S_1}$:
    `syncTwoSensorSimultaneityViolation_prob` and
    `syncTwoSensorSimultaneityViolation_prob_eq_one_of_lt`.
- **Section 3.2 (Causality Violation with a Sensing and a Digital Input)**:
  - Case 1 (physical event triggers digital transmission): arrival times
    $t_D = \tau_a + T_{AB}$ and $t_S = \tau_s + \phi_s + T_s$, causality violation probability
    $\Pr[\mathcal{V}_c] = \min\{1, \max\{0, t_S - t_D\} / W\}$, zero-violation and certain-
    violation regimes, fixed-parameter and bounded-support random-variable mitigation window
    bounds $W \ge 2 T_s + \tau_{s,\max} - T_{\min} - \tau_{a,\min}$ (eq. (16)), Example 1, and
    Example 3 (predictive model reducing $\tau_a$ to zero or negative values increases
    $\Pr[\mathcal{V}_c]$): `case1DigitalTime`, `case1SensingTime`, `case1CausalityViolation_prob`,
    `case1_noViolation_offset_iff`, `case1_prob_eq_zero_of_gt`, `case1_certainViolation_offset_iff`,
    `case1_prob_eq_one_of_lt`, `case1_mitigation_window_iff`,
    `case1_prob_lt_one_of_mitigation_window`, `case1_rv_prob_lt_one_of_mitigation_window`,
    `example1_zero_causality_violation`, and `example3_case1_prob_antitone_tau_a`.
  - Case 2 (digital transmission triggers physical event): arrival times
    $t_D = T_{AB}$ and $t_S = \tau_s + \tau_a + \phi_s + T_s$, causality violation probability
    $\Pr[\mathcal{V}_c] = \min\{1, \max\{0, t_D - t_S\} / W\}$, fixed-parameter and
    bounded-support random-variable zero-violation regimes (eq. (20)), certain-violation
    characterization and unit-probability regime, strict mitigation window bounds
    $W > T_{\max} - T_s - \tau_{a,\min} - \tau_{s,\min}$ (repaired eq. (22)), and Example 2
    (LEO satellite scenario with $T_s + \tau_a + \tau_s + \phi_s < T_{AB}$ yields
    $\Pr[\mathcal{V}_c] > 0$): `case2DigitalTime`, `case2SensingTime`,
    `case2CausalityViolation_prob`, `case2_noViolation_offset_iff`, `case2_prob_eq_zero_of_lt`,
    `case2_rv_prob_eq_zero_of_lt`, `case2_certainViolation_offset_iff`, `case2_prob_eq_one_of_lt`,
    `case2_prob_lt_one_of_mitigation_window`, `case2_rv_prob_lt_one_of_mitigation_window`, and
    `example2_case2_prob_pos_of_gt`.
- **Section 4.1 ($N$-Input Simultaneity Violation)**:
  - Digital and asynchronous sensing arrival times, conditional simultaneity violation probability
    $\Pr[\mathcal{V}_s \mid \mathcal{T}] = \min\{1, (t_{\max} - t_{\min}) / W\}$, marginal
    expectation over independent arrival times, and product-distribution specialization:
    `nInputDigitalTime`, `nInputSensingTime`, `nInputSimultaneityViolation_prob`,
    `nInputSimultaneityViolation_integral_prob`, and `nInputSimultaneityViolation_prod_prob`.

## Formalization notes

- In Section 3.2 Case 2, eq. (22) states
  $W_{\min} \ge T_{\max} - T_s - \tau_{a,\min} - \tau_{s,\min}$ for mitigation; since $\phi_s = 0$
  and $T_{AB} = T_{\max}$ are attainable and yield $t_D - t_S = W$ with violation probability $1$
  at equality (`erratum_eq22_boundary_counterexample`), `case2_prob_lt_one_of_mitigation_window` and
  `case2_rv_prob_lt_one_of_mitigation_window` require the strict inequality
  $T_{\max} - T_s - \tau_{a,\min} - \tau_{s,\min} < W$.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2401_08258

private lemma measureReal_uniform_prod_eq_integral {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {Z : Ω → α} (hZ : Measurable Z) (hind : IndepFun ω Z P)
    {S : Set (α × ℝ)} (hS : MeasurableSet S)
    (f : α → ℝ) (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_eq : ∀ z, (TauCeti.Probability.uniformMeasure a (a + W)).real (Prod.mk z ⁻¹' S) = f z) :
    P.real {η | (Z η, ω η) ∈ S} = ∫ η, f (Z η) ∂P := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hZω : IndepFun Z ω P := hind.symm
  have hmap : P.map (fun η ↦ (Z η, ω η)) =
      (P.map Z).prod (TauCeti.Probability.uniformMeasure a (a + W)) := by
    rw [hZω.map_prod_eq_prod_map_map hZ.aemeasurable hω.aemeasurable, hω.map_eq]
  have hpre : {η | (Z η, ω η) ∈ S} = (fun η ↦ (Z η, ω η)) ⁻¹' S := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable (hZ.aemeasurable.prodMk hω.aemeasurable) hS,
    hmap, Measure.prod_apply hS]
  have hslice : ∀ z : α,
      TauCeti.Probability.uniformMeasure a (a + W) (Prod.mk z ⁻¹' S) = ENNReal.ofReal (f z) := by
    intro z
    rw [← hf_eq z, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hslice]
  have hint : ∫ z, f z ∂(P.map Z) = (∫⁻ z, ENNReal.ofReal (f z) ∂(P.map Z)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
      hf_meas.aestronglyMeasurable
  rw [← hint, integral_map hZ.aemeasurable hf_meas.aestronglyMeasurable]

private lemma integral_lt_one_of_ae_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ η, 0 ≤ f η) (hf_le : ∀ η, f η ≤ 1) (hf_lt : ∀ᵐ η ∂P, f η < 1) :
    ∫ η, f η ∂P < 1 := by
  have hf_int : Integrable f P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nonneg η)]
    exact hf_le η
  let g : Ω → ℝ := fun η ↦ 1 - f η
  have hg_int : Integrable g P := (integrable_const (1 : ℝ)).sub hf_int
  have hg_pos : ∀ᵐ η ∂P, 0 < g η := hf_lt.mono fun _ h ↦ sub_pos.mpr h
  have hsupp : 0 < P (Function.support g) := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    have hcompl : P (Function.support g)ᶜ = 0 := ae_iff.mp (hg_pos.mono fun _ h ↦ h.ne')
    have huniv : P Set.univ ≤ P (Function.support g) + P (Function.support g)ᶜ := by
      rw [← Set.union_compl_self (Function.support g)]
      exact measure_union_le _ _
    rw [measure_univ, h0, hcompl, add_zero] at huniv
    simp at huniv
  have hint_pos : 0 < ∫ η, g η ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (hg_pos.mono fun _ h ↦ h.le) hg_int).mpr hsupp
  have hint_sub : ∫ η, g η ∂P = 1 - ∫ η, f η ∂P := by
    simpa [g] using integral_sub (integrable_const (1 : ℝ)) hf_int
  linarith

/-! ### Uniform-Offset TWI Window-Crossing Probabilities and Shift Invariance -/

private theorem measurable_shiftedTwiTimestamp_uncurry (W : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ shiftedTwiTimestamp W p.1 p.2 := by
  have hceil : Measurable (Int.ceil : ℝ → ℤ) := by
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : (Int.ceil : ℝ → ℤ) ⁻¹' {k} = Set.Ioc ((k : ℝ) - 1) (k : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc, Int.ceil_eq_iff]
    rw [hpre]
    exact measurableSet_Ioc
  have hdiv : Measurable fun p : ℝ × ℝ ↦ (p.2 - p.1) / W :=
    ((continuous_snd.sub continuous_fst).div_const W).measurable
  have heq : (fun p : ℝ × ℝ ↦ shiftedTwiTimestamp W p.1 p.2) =
      fun p : ℝ × ℝ ↦ ⌈(p.2 - p.1) / W⌉ :=
    funext fun p ↦ shiftedTwiTimestamp_apply W p.1 p.2
  rw [heq]
  exact hceil.comp hdiv

private theorem shiftedTwiTimestamp_lt_iff_equivIco_lt {W : ℝ} [hFact : Fact (0 < W)]
    {t₁ t₂ : ℝ} (hlt : t₂ - t₁ < W) (x : ℝ) :
    shiftedTwiTimestamp W x t₁ < shiftedTwiTimestamp W x t₂ ↔
      (AddCircle.equivIco W t₁ (x : AddCircle W) : ℝ) < t₂ := by
  have hW : 0 < W := hFact.out
  rw [shiftedTwiTimestamp_lt_iff hW]
  constructor
  · rintro ⟨k, hk₁, hk₂⟩
    have hz : x + (k : ℝ) * W ∈ Set.Ico t₁ (t₁ + W) := ⟨by linarith, by linarith⟩
    have hcoe : ((x + (k : ℝ) * W : ℝ) : AddCircle W) = (x : AddCircle W) := by
      rw [QuotientAddGroup.eq]
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg]
      ring
    rw [← hcoe, AddCircle.equivIco_coe_of_mem hz]
    linarith
  · intro hy
    set y : ℝ := (AddCircle.equivIco W t₁ (x : AddCircle W) : ℝ)
    have hy_mem : y ∈ Set.Ico t₁ (t₁ + W) := (AddCircle.equivIco W t₁ (x : AddCircle W)).2
    have hcoe : (y : AddCircle W) = (x : AddCircle W) := AddCircle.coe_equivIco
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe)
    have hm' : (m : ℝ) * W = -y + x := by simpa [zsmul_eq_mul] using hm
    refine ⟨-m, ?_, ?_⟩
    · have hy₁ : t₁ ≤ y := hy_mem.1
      push_cast
      linarith
    · push_cast
      linarith

/-- For `W > 0` and any arrival times `t₁, t₂`, the set of window offsets `ω` at which
`shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂` is Borel measurable. -/
theorem measurableSet_shiftedTwiTimestamp_lt {W : ℝ} (hW : 0 < W) (t₁ t₂ : ℝ) :
    MeasurableSet {ω : ℝ | shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂} := by
  have heq : {ω : ℝ | shiftedTwiTimestamp W ω t₁ < shiftedTwiTimestamp W ω t₂} =
      ⋃ k : ℤ, Set.Ico (t₁ - (k : ℝ) * W) (t₂ - (k : ℝ) * W) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ico]
    exact shiftedTwiTimestamp_lt_iff hW
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- When the window offset `ω` is uniformly distributed on an interval of length `W > 0` and
`t₁ ≤ t₂`, the probability that `t₁` and `t₂` receive strictly ordered shifted TWI timestamps
is `min 1 ((t₂ - t₁) / W)`. -/
theorem measureReal_shiftedTwiTimestamp_lt {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    P.real {η | shiftedTwiTimestamp W (ω η) t₁ < shiftedTwiTimestamp W (ω η) t₂} =
      min 1 ((t₂ - t₁) / W) := by
  by_cases hge : W ≤ t₂ - t₁
  · have huniv : {η | shiftedTwiTimestamp W (ω η) t₁ < shiftedTwiTimestamp W (ω η) t₂} =
        Set.univ := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact shiftedTwiTimestamp_lt_of_sub_ge hW hge
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one,
      min_eq_left ((one_le_div hW).mpr hge)]
  · push Not at hge
    have hFact : Fact (0 < W) := ⟨hW⟩
    let Y : Ω → ℝ := fun η ↦ (AddCircle.equivIco W t₁ (ω η : AddCircle W) : ℝ)
    have hY : HasLaw Y (TauCeti.Probability.uniformMeasure t₁ (t₁ + W)) P :=
      (hω.coe_uniformMeasure).equivIco_haarAddCircle t₁
    have hset : {η | shiftedTwiTimestamp W (ω η) t₁ < shiftedTwiTimestamp W (ω η) t₂} =
        {η | Y η < t₂} := by
      ext η
      exact shiftedTwiTimestamp_lt_iff_equivIco_lt hge (ω η)
    rw [hset, hY.measureReal_eq measurableSet_Iio]
    have hmeas : TauCeti.Probability.uniformMeasure t₁ (t₁ + W) (Set.Iio t₂) =
        ENNReal.ofReal ((t₂ - t₁) / (t₁ + W - t₁)) :=
      TauCeti.Probability.uniformMeasure_Iio (by linarith) (by linarith)
    have hring : t₁ + W - t₁ = W := by ring
    have hIio : {x : ℝ | x < t₂} = Set.Iio t₂ := rfl
    rw [Measure.real, hIio, hmeas, hring,
      ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr ht) hW.le),
      min_eq_right ((div_lt_one hW).mpr hge).le]

/-- When the window offset `ω` is uniformly distributed on an interval of length `W > 0`, the
probability that `t₂` receives a strictly smaller shifted TWI timestamp than `t₁` is
`min 1 (max 0 (t₁ - t₂) / W)`. -/
theorem measureReal_shiftedTwiTimestamp_gt_eq {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P) (t₁ t₂ : ℝ) :
    P.real {η | shiftedTwiTimestamp W (ω η) t₂ < shiftedTwiTimestamp W (ω η) t₁} =
      min 1 (max 0 (t₁ - t₂) / W) := by
  rcases le_total t₂ t₁ with ht | ht
  · rw [measureReal_shiftedTwiTimestamp_lt hW a hω ht, max_eq_right (sub_nonneg.mpr ht)]
  · have hempty : {η | shiftedTwiTimestamp W (ω η) t₂ < shiftedTwiTimestamp W (ω η) t₁} = ∅ := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact shiftedTwiTimestamp_monotone hW (ω η) ht
    rw [hempty, measureReal_empty, max_eq_left (sub_nonpos.mpr ht), zero_div,
      min_eq_right zero_le_one]

/-- When the window offset `ω` is uniformly distributed on an interval of length `W > 0`, the
probability that `t₁` and `t₂` receive distinct shifted TWI timestamps is
`min 1 (|t₂ - t₁| / W)`. -/
theorem measureReal_shiftedTwiTimestamp_ne {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P) (t₁ t₂ : ℝ) :
    P.real {η | shiftedTwiTimestamp W (ω η) t₁ ≠ shiftedTwiTimestamp W (ω η) t₂} =
      min 1 (|t₂ - t₁| / W) := by
  rcases le_total t₁ t₂ with ht | ht
  · have hset : {η | shiftedTwiTimestamp W (ω η) t₁ ≠ shiftedTwiTimestamp W (ω η) t₂} =
        {η | shiftedTwiTimestamp W (ω η) t₁ < shiftedTwiTimestamp W (ω η) t₂} := by
      ext η
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hne ↦ lt_of_le_of_ne (shiftedTwiTimestamp_monotone hW (ω η) ht) hne, ne_of_lt⟩
    rw [hset, measureReal_shiftedTwiTimestamp_lt hW a hω ht, abs_of_nonneg (sub_nonneg.mpr ht)]
  · have hset : {η | shiftedTwiTimestamp W (ω η) t₁ ≠ shiftedTwiTimestamp W (ω η) t₂} =
        {η | shiftedTwiTimestamp W (ω η) t₂ < shiftedTwiTimestamp W (ω η) t₁} := by
      ext η
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hne ↦ lt_of_le_of_ne (shiftedTwiTimestamp_monotone hW (ω η) ht) hne.symm,
        fun hlt ↦ (ne_of_lt hlt).symm⟩
    rw [hset, measureReal_shiftedTwiTimestamp_lt hW a hω ht, abs_of_nonpos (sub_nonpos.mpr ht),
      neg_sub]

private theorem measureReal_shiftedTwiTimestamp_le {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P) (t₁ t₂ : ℝ) :
    P.real {η | shiftedTwiTimestamp W (ω η) t₁ ≤ shiftedTwiTimestamp W (ω η) t₂} =
      1 - min 1 (max 0 (t₁ - t₂) / W) := by
  have hProb : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hs : MeasurableSet {x : ℝ | shiftedTwiTimestamp W x t₂ < shiftedTwiTimestamp W x t₁} :=
    measurableSet_shiftedTwiTimestamp_lt hW t₂ t₁
  have hcompl : {x : ℝ | shiftedTwiTimestamp W x t₁ ≤ shiftedTwiTimestamp W x t₂} =
      {x : ℝ | shiftedTwiTimestamp W x t₂ < shiftedTwiTimestamp W x t₁}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  have hcompl_meas :
      MeasurableSet {x : ℝ | shiftedTwiTimestamp W x t₁ ≤ shiftedTwiTimestamp W x t₂} := by
    rw [hcompl]
    exact hs.compl
  rw [hω.measureReal_eq hcompl_meas, hcompl, measureReal_compl hs, Measure.real, measure_univ,
    ENNReal.toReal_one, ← hω.measureReal_eq hs, measureReal_shiftedTwiTimestamp_gt_eq hW a hω t₁ t₂]

/-- Under a uniformly distributed window offset `ω` on an interval of length `W > 0`, the
probability that `shiftedTwiTimestamp W (ω η) t₁ ≤ shiftedTwiTimestamp W (ω η) t₂` is
invariant under shifting both arrival times by any common constant `c`. -/
theorem measureReal_shiftedTwiTimestamp_le_add_const {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P) (t₁ t₂ c : ℝ) :
    P.real {η | shiftedTwiTimestamp W (ω η) (t₁ + c) ≤
        shiftedTwiTimestamp W (ω η) (t₂ + c)} =
      P.real {η | shiftedTwiTimestamp W (ω η) t₁ ≤ shiftedTwiTimestamp W (ω η) t₂} := by
  rw [measureReal_shiftedTwiTimestamp_le hW a hω (t₁ + c) (t₂ + c),
    measureReal_shiftedTwiTimestamp_le hW a hω t₁ t₂]
  have hsub : t₁ + c - (t₂ + c) = t₁ - t₂ := by ring
  rw [hsub]

end Probability

/-- If a synchronous sensor phase offset `φ` has uniform law on `(0, T_s]` (`T_s > 0`), then the
detection time `syncSensorDetectionTime τ_s (φ η) T_s = τ_s + φ η + T_s` has uniform law on
`(τ_s + T_s, τ_s + 2 * T_s]`. -/
theorem hasLaw_syncSensorDetectionTime_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ_s T_s : ℝ} (hT : 0 < T_s)
    {φ : Ω → ℝ} (hφ : HasLaw φ (TauCeti.Probability.uniformMeasure 0 T_s) P) :
    HasLaw (fun η ↦ syncSensorDetectionTime τ_s (φ η) T_s)
      (TauCeti.Probability.uniformMeasure (τ_s + T_s) (τ_s + 2 * T_s)) P := by
  let f : ℝ → ℝ := fun y ↦ τ_s + y + T_s
  have hf : Measurable f := (measurable_const.add measurable_id).add measurable_const
  have hae : (fun η ↦ syncSensorDetectionTime τ_s (φ η) T_s) = f ∘ φ := by
    ext η
    simp [f, syncSensorDetectionTime_apply]
  refine ⟨?_, ?_⟩
  · rw [hae]
    exact hf.comp_aemeasurable hφ.aemeasurable
  · have haff : Measurable fun x : ℝ ↦ 0 + (T_s - 0) * x :=
      measurable_const.add (measurable_const.mul measurable_id)
    have hcomp : (f ∘ fun x : ℝ ↦ 0 + (T_s - 0) * x) =
        fun x : ℝ ↦ (τ_s + T_s) + ((τ_s + 2 * T_s) - (τ_s + T_s)) * x := by
      ext x
      dsimp [f]
      ring
    rw [hae, ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hφ.aemeasurable, hφ.map_eq,
      ← TauCeti.Probability.map_uniformMeasure_affine hT, Measure.map_map hf haff, hcomp,
      TauCeti.Probability.map_uniformMeasure_affine (by linarith)]

/-! ### Two Sensory Inputs -/

/-- For two asynchronous sensors with propagation delays `τ_s₁, τ_s₂` and integration windows
`T_s₁, T_s₂`, an asynchronous TWI of size `W` starting with sensor 1 captures both detections if
and only if `max T_s₁ (τ_s₂ - τ_s₁ + T_s₂) ≤ W`. -/
theorem asyncTwoSensorWindow_iff (τ_s₁ τ_s₂ T_s₁ T_s₂ W : ℝ) :
    (T_s₁ ≤ W ∧ τ_s₂ + T_s₂ ≤ τ_s₁ + W) ↔ max T_s₁ (τ_s₂ - τ_s₁ + T_s₂) ≤ W := by
  rw [max_le_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩

/-- When an asynchronous TWI of duration `W` captures both sensory detections from two sensors
with `0 < T_s₂`, the event throughput loss relative to sensor 2 is at least
`1 + (τ_s₂ - τ_s₁) / T_s₂`. -/
theorem asyncTwoSensorThroughputLoss_ge {τ_s₁ τ_s₂ T_s₁ T_s₂ W : ℝ} (hTs₂ : 0 < T_s₂)
    (hW : max T_s₁ (τ_s₂ - τ_s₁ + T_s₂) ≤ W) :
    1 + (τ_s₂ - τ_s₁) / T_s₂ ≤ eventThroughputLoss W T_s₂ := by
  rw [eventThroughputLoss_apply]
  have hle : τ_s₂ - τ_s₁ + T_s₂ ≤ W := (le_max_right T_s₁ _).trans hW
  have hdiv : (τ_s₂ - τ_s₁ + T_s₂) / T_s₂ ≤ W / T_s₂ := div_le_div_of_nonneg_right hle hTs₂.le
  have heq : 1 + (τ_s₂ - τ_s₁) / T_s₂ = (τ_s₂ - τ_s₁ + T_s₂) / T_s₂ := by
    field_simp
    ring
  linarith

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For two asynchronous sensors whose detection times satisfy
`asyncSensorDetectionTime τ_s₁ T_s₁ ≤ asyncSensorDetectionTime τ_s₂ T_s₂`, the probability of
simultaneity violation under a uniform-offset synchronous TWI of size `W > 0` equals
`min 1 ((asyncSensorDetectionTime τ_s₂ T_s₂ - asyncSensorDetectionTime τ_s₁ T_s₁) / W)`. -/
theorem syncTwoSensorSimultaneityViolation_prob {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s₁ τ_s₂ T_s₁ T_s₂ : ℝ}
    (hle : asyncSensorDetectionTime τ_s₁ T_s₁ ≤ asyncSensorDetectionTime τ_s₂ T_s₂) :
    P.real {η | shiftedSimultaneityViolation W (ω η)
        (asyncSensorDetectionTime τ_s₁ T_s₁) (asyncSensorDetectionTime τ_s₂ T_s₂)} =
      min 1 ((asyncSensorDetectionTime τ_s₂ T_s₂ - asyncSensorDetectionTime τ_s₁ T_s₁) / W) := by
  let t₁ : ℝ := asyncSensorDetectionTime τ_s₁ T_s₁
  let t₂ : ℝ := asyncSensorDetectionTime τ_s₂ T_s₂
  have hset : {η | shiftedSimultaneityViolation W (ω η) t₁ t₂} =
      {η | shiftedTwiTimestamp W (ω η) t₁ < shiftedTwiTimestamp W (ω η) t₂} := by
    ext η
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, shiftedSimultaneityViolation_iff]
    exact ⟨fun hne ↦ lt_of_le_of_ne (shiftedTwiTimestamp_monotone hW (ω η) hle) hne, ne_of_lt⟩
  rw [hset]
  exact measureReal_shiftedTwiTimestamp_lt hW a hω hle

/-- For two asynchronous sensors whose detection times satisfy
`W < asyncSensorDetectionTime τ_s₂ T_s₂ - asyncSensorDetectionTime τ_s₁ T_s₁`, the probability of
simultaneity violation under a uniform-offset synchronous TWI of size `W > 0` equals `1`. -/
theorem syncTwoSensorSimultaneityViolation_prob_eq_one_of_lt {W : ℝ} (hW : 0 < W) (a : ℝ)
    {ω : Ω → ℝ} (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s₁ τ_s₂ T_s₁ T_s₂ : ℝ}
    (hWlt : W < asyncSensorDetectionTime τ_s₂ T_s₂ - asyncSensorDetectionTime τ_s₁ T_s₁) :
    P.real {η | shiftedSimultaneityViolation W (ω η)
        (asyncSensorDetectionTime τ_s₁ T_s₁) (asyncSensorDetectionTime τ_s₂ T_s₂)} = 1 := by
  have hle : asyncSensorDetectionTime τ_s₁ T_s₁ ≤ asyncSensorDetectionTime τ_s₂ T_s₂ := by
    linarith
  rw [syncTwoSensorSimultaneityViolation_prob hW a hω hle]
  exact min_eq_left ((one_le_div hW).mpr hWlt.le)

end Probability

/-! ### Causality Violation with a Sensing and a Digital Input: Physical Causes Digital -/

/-- Arrival time `τ_a + T_AB` of the digital event at receiver `B` when a physical event
triggers digital transmission at sender `A` after action time `τ_a` and link transmission time
`T_AB`. -/
@[expose] def case1DigitalTime (τ_a T_AB : ℝ) : ℝ :=
  τ_a + T_AB

/-- Definitional unfolding of `case1DigitalTime`. -/
theorem case1DigitalTime_def (τ_a T_AB : ℝ) :
    case1DigitalTime τ_a T_AB = τ_a + T_AB :=
  rfl

/-- Evaluation lemma for `case1DigitalTime`. -/
@[simp, grind =]
theorem case1DigitalTime_apply (τ_a T_AB : ℝ) :
    case1DigitalTime τ_a T_AB = τ_a + T_AB :=
  rfl

/-- Detection time `τ_s + φ_s + T_s` of the sensing event at receiver `B` when a physical event
propagates to `B`'s synchronous sensor in time `τ_s` and waits `φ_s` before a sensing window of
duration `T_s`. -/
@[expose] def case1SensingTime (τ_s φ_s T_s : ℝ) : ℝ :=
  τ_s + φ_s + T_s

/-- Definitional unfolding of `case1SensingTime`. -/
theorem case1SensingTime_def (τ_s φ_s T_s : ℝ) :
    case1SensingTime τ_s φ_s T_s = τ_s + φ_s + T_s :=
  rfl

/-- Evaluation lemma for `case1SensingTime`. -/
@[simp, grind =]
theorem case1SensingTime_apply (τ_s φ_s T_s : ℝ) :
    case1SensingTime τ_s φ_s T_s = τ_s + φ_s + T_s :=
  rfl

/-- When a physical event triggers a digital transmission, causality violation never occurs
(`case1SensingTime τ_s φ_s T_s < case1DigitalTime τ_a T_AB`) if and only if
`φ_s < T_AB + τ_a - T_s - τ_s`. -/
theorem case1_noViolation_offset_iff (τ_s φ_s T_s τ_a T_AB : ℝ) :
    case1SensingTime τ_s φ_s T_s < case1DigitalTime τ_a T_AB ↔
      φ_s < T_AB + τ_a - T_s - τ_s := by
  simp only [case1SensingTime_apply, case1DigitalTime_apply]
  constructor <;> intro h <;> linarith

/-- When a physical event triggers a digital transmission, causality violation is certain
(`W ≤ case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB`) if and only if
`W + T_AB + τ_a - T_s - τ_s ≤ φ_s`. -/
theorem case1_certainViolation_offset_iff (τ_s φ_s T_s τ_a T_AB W : ℝ) :
    W ≤ case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB ↔
      W + T_AB + τ_a - T_s - τ_s ≤ φ_s := by
  simp only [case1SensingTime_apply, case1DigitalTime_apply]
  constructor <;> intro h <;> linarith

/-- When a physical event triggers a digital transmission, the TWI duration `W` bounds the arrival
gap `case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB ≤ W` if and only if
`T_s + τ_s + φ_s - T_AB - τ_a ≤ W`. -/
theorem case1_mitigation_window_iff (τ_s φ_s T_s τ_a T_AB W : ℝ) :
    case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB ≤ W ↔
      T_s + τ_s + φ_s - T_AB - τ_a ≤ W := by
  simp only [case1SensingTime_apply, case1DigitalTime_apply]
  constructor <;> intro h <;> linarith

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Under a uniform-offset TWI of duration `W > 0` when a physical event triggers a digital
transmission, the probability of causality violation is
`min 1 (max 0 (case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB) / W)`. -/
theorem case1CausalityViolation_prob {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    (τ_s φ_s T_s τ_a T_AB : ℝ) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime τ_s φ_s T_s) (case1DigitalTime τ_a T_AB)} =
      min 1 (max 0 (case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB) / W) := by
  simp_rw [shiftedCausalityViolation_iff]
  exact measureReal_shiftedTwiTimestamp_gt_eq hW a hω
    (case1SensingTime τ_s φ_s T_s) (case1DigitalTime τ_a T_AB)

/-- When a physical event triggers a digital transmission with `φ_s < T_s` and
`2 * T_s + τ_s - τ_a < T_AB`, the probability of causality violation is `0`. -/
theorem case1_prob_eq_zero_of_gt {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s φ_s T_s τ_a T_AB : ℝ} (hφ : φ_s < T_s) (hTAB : 2 * T_s + τ_s - τ_a < T_AB) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime τ_s φ_s T_s) (case1DigitalTime τ_a T_AB)} = 0 := by
  rw [case1CausalityViolation_prob hW a hω]
  have hle : case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB ≤ 0 := by
    simp only [case1SensingTime_apply, case1DigitalTime_apply]
    linarith
  rw [max_eq_left hle, zero_div, min_eq_right zero_le_one]

/-- When a physical event triggers a digital transmission with `0 ≤ φ_s` and
`W < T_s + τ_s - T_AB - τ_a`, causality violation occurs with probability `1`. -/
theorem case1_prob_eq_one_of_lt {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s φ_s T_s τ_a T_AB : ℝ} (hφ : 0 ≤ φ_s) (hWlt : W < T_s + τ_s - T_AB - τ_a) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime τ_s φ_s T_s) (case1DigitalTime τ_a T_AB)} = 1 := by
  rw [case1CausalityViolation_prob hW a hω]
  have hge : W ≤ case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB := by
    simp only [case1SensingTime_apply, case1DigitalTime_apply]
    linarith
  rw [max_eq_right (hW.le.trans hge), min_eq_left ((one_le_div hW).mpr hge)]

/-- When a physical event triggers a digital transmission with `φ_s < T_s`, choosing a TWI duration
`2 * T_s + τ_s - T_AB - τ_a ≤ W` guarantees that the probability of causality violation is
strictly less than `1`. -/
theorem case1_prob_lt_one_of_mitigation_window {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s φ_s T_s τ_a T_AB : ℝ} (hφ : φ_s < T_s) (hWmin : 2 * T_s + τ_s - T_AB - τ_a ≤ W) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime τ_s φ_s T_s) (case1DigitalTime τ_a T_AB)} < 1 := by
  rw [case1CausalityViolation_prob hW a hω]
  have hlt : case1SensingTime τ_s φ_s T_s - case1DigitalTime τ_a T_AB < W := by
    simp only [case1SensingTime_apply, case1DigitalTime_apply]
    linarith
  exact min_lt_of_right_lt ((div_lt_one hW).mpr (max_lt hW hlt))

private lemma case1_rv_prob_eq_integral {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s φ_s τ_a T_AB : Ω → ℝ}
    (hτs_meas : Measurable τ_s) (hφ_meas : Measurable φ_s)
    (hτa_meas : Measurable τ_a) (hAB_meas : Measurable T_AB)
    (hind : IndepFun ω (fun η ↦ (τ_s η, φ_s η, τ_a η, T_AB η)) P)
    (T_s : ℝ) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime (τ_s η) (φ_s η) T_s) (case1DigitalTime (τ_a η) (T_AB η))} =
      ∫ η, min 1 (max 0 (case1SensingTime (τ_s η) (φ_s η) T_s -
        case1DigitalTime (τ_a η) (T_AB η)) / W) ∂P := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let Z : Ω → ℝ × ℝ × ℝ × ℝ := fun η ↦ (τ_s η, φ_s η, τ_a η, T_AB η)
  have hZ : Measurable Z := hτs_meas.prodMk (hφ_meas.prodMk (hτa_meas.prodMk hAB_meas))
  let S : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ) :=
    {q | shiftedCausalityViolation W q.2
      (case1SensingTime q.1.1 q.1.2.1 T_s) (case1DigitalTime q.1.2.2.1 q.1.2.2.2)}
  have hS : MeasurableSet S := by
    have hEq : S = {q : (ℝ × ℝ × ℝ × ℝ) × ℝ |
        shiftedTwiTimestamp W q.2 (q.1.2.2.1 + q.1.2.2.2) <
          shiftedTwiTimestamp W q.2 (q.1.1 + q.1.2.1 + T_s)} := by
      ext q
      simp only [S, Set.mem_ofPred_eq, shiftedCausalityViolation_iff, case1DigitalTime_apply,
        case1SensingTime_apply]
    rw [hEq]
    have hm₁ : Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
        shiftedTwiTimestamp W q.2 (q.1.2.2.1 + q.1.2.2.2) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).add
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    have hm₂ : Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
        shiftedTwiTimestamp W q.2 (q.1.1 + q.1.2.1 + T_s) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk
          (((measurable_fst.comp measurable_fst).add
            (measurable_fst.comp (measurable_snd.comp measurable_fst))).add measurable_const))
    exact measurableSet_lt hm₁ hm₂
  let f : ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦
    min 1 (max 0 (case1SensingTime z.1 z.2.1 T_s - case1DigitalTime z.2.2.1 z.2.2.2) / W)
  have hf_meas : Measurable f := by
    have hEq : f = fun z : ℝ × ℝ × ℝ × ℝ ↦
        min 1 (max 0 ((z.1 + z.2.1 + T_s) - (z.2.2.1 + z.2.2.2)) / W) := rfl
    rw [hEq]
    exact measurable_const.min
      ((measurable_const.max
        (((measurable_fst.add (measurable_fst.comp measurable_snd)).add measurable_const).sub
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).add
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))).div_const W)
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦ le_min zero_le_one (div_nonneg (le_max_left 0 _) hW.le)
  have hf_eq : ∀ z : ℝ × ℝ × ℝ × ℝ,
      (TauCeti.Probability.uniformMeasure a (a + W)).real (Prod.mk z ⁻¹' S) = f z := by
    intro z
    exact case1CausalityViolation_prob hW a HasLaw.id z.1 z.2.1 T_s z.2.2.1 z.2.2.2
  exact measureReal_uniform_prod_eq_integral hW a hω hZ hind hS f hf_meas hf_nonneg hf_eq

/-- When a physical event triggers a digital transmission with measurable random delays
`τ_s, φ_s, τ_a, T_AB` independent of `ω`, bounded support sets `S_τs, S_τa, S_AB`,
`φ_s < T_s` almost surely, and `2 * T_s + sSup S_τs - sInf S_AB - sInf S_τa ≤ W`, the probability
of causality violation is strictly less than `1`. -/
theorem case1_rv_prob_lt_one_of_mitigation_window {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s φ_s τ_a T_AB : Ω → ℝ}
    (hτs_meas : Measurable τ_s) (hφ_meas : Measurable φ_s)
    (hτa_meas : Measurable τ_a) (hAB_meas : Measurable T_AB)
    (hind : IndepFun ω (fun η ↦ (τ_s η, φ_s η, τ_a η, T_AB η)) P)
    {T_s : ℝ} {S_τs S_τa S_AB : Set ℝ}
    (hτs_bdd : BddAbove S_τs) (hτa_bdd : BddBelow S_τa) (hAB_bdd : BddBelow S_AB)
    (hτs_mem : ∀ᵐ η ∂P, τ_s η ∈ S_τs) (hτa_mem : ∀ᵐ η ∂P, τ_a η ∈ S_τa)
    (hAB_mem : ∀ᵐ η ∂P, T_AB η ∈ S_AB) (hφ : ∀ᵐ η ∂P, φ_s η < T_s)
    (hWmin : 2 * T_s + sSup S_τs - sInf S_AB - sInf S_τa ≤ W) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime (τ_s η) (φ_s η) T_s) (case1DigitalTime (τ_a η) (T_AB η))} < 1 := by
  rw [case1_rv_prob_eq_integral hW a hω hτs_meas hφ_meas hτa_meas hAB_meas hind T_s]
  let g : Ω → ℝ := fun η ↦ min 1 (max 0 (case1SensingTime (τ_s η) (φ_s η) T_s -
    case1DigitalTime (τ_a η) (T_AB η)) / W)
  have hg_meas : Measurable g :=
    measurable_const.min
      ((measurable_const.max
        (((hτs_meas.add hφ_meas).add measurable_const).sub (hτa_meas.add hAB_meas))).div_const W)
  have hg_lt : ∀ᵐ η ∂P, g η < 1 := by
    filter_upwards [hτs_mem, hφ, hτa_mem, hAB_mem] with η hτs_η hφ_η hτa_η hAB_η
    have h1 : τ_s η ≤ sSup S_τs := le_csSup hτs_bdd hτs_η
    have h2 : sInf S_τa ≤ τ_a η := csInf_le hτa_bdd hτa_η
    have h3 : sInf S_AB ≤ T_AB η := csInf_le hAB_bdd hAB_η
    have hgap :
        case1SensingTime (τ_s η) (φ_s η) T_s - case1DigitalTime (τ_a η) (T_AB η) < W := by
      simp only [case1SensingTime_apply, case1DigitalTime_apply]
      linarith
    exact min_lt_of_right_lt ((div_lt_one hW).mpr (max_lt hW hgap))
  exact integral_lt_one_of_ae_lt_one hg_meas
    (fun _ ↦ le_min zero_le_one (div_nonneg (le_max_left 0 _) hW.le))
    (fun _ ↦ min_le_left 1 _) hg_lt

/-- Numerical verification for the acoustic-vs-radio cellular scenario: with radio propagation
delay `τ_s = 10 μs` (`0.00001 s`), sensor window `T_s = 1 ms` (`0.001 s`), phase offset
`φ_s = 0.5 ms` (`0.0005 s`), acoustic action delay `τ_a = 100 ms` (`0.1 s`), and digital
transmission time `T_AB = 10 μs` (`0.00001 s`), the probability of causality violation is `0`. -/
theorem example1_zero_causality_violation {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime (0.00001 : ℝ) (0.0005 : ℝ) (0.001 : ℝ))
        (case1DigitalTime (0.1 : ℝ) (0.00001 : ℝ))} = 0 :=
  case1_prob_eq_zero_of_gt hW a hω (by norm_num) (by norm_num)

/-- Example 3 (predictive model reducing action delay `τ_a`): in Case 1, reducing `τ_a`
(including to `0` or negative values when device `A` predicts the physical event) monotonically
increases (or leaves unchanged) the causality-violation probability. -/
theorem example3_case1_prob_antitone_tau_a {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s φ_s T_s τ_a₁ τ_a₂ T_AB : ℝ} (hτa : τ_a₁ ≤ τ_a₂) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime τ_s φ_s T_s) (case1DigitalTime τ_a₂ T_AB)} ≤
      P.real {η | shiftedCausalityViolation W (ω η)
        (case1SensingTime τ_s φ_s T_s) (case1DigitalTime τ_a₁ T_AB)} := by
  rw [case1CausalityViolation_prob hW a hω, case1CausalityViolation_prob hW a hω]
  refine min_le_min_left 1 (div_le_div_of_nonneg_right (max_le_max_left 0 ?_) hW.le)
  simp only [case1SensingTime_apply, case1DigitalTime_apply]
  linarith

end Probability

/-! ### Causality Violation with a Sensing and a Digital Input: Digital Causes Physical -/

/-- Arrival time `T_AB` of the digital event at receiver `B` when sender `A` triggers a physical
event simultaneously with starting digital transmission of duration `T_AB`. -/
@[expose] def case2DigitalTime (T_AB : ℝ) : ℝ :=
  T_AB

/-- Definitional unfolding of `case2DigitalTime`. -/
theorem case2DigitalTime_def (T_AB : ℝ) :
    case2DigitalTime T_AB = T_AB :=
  rfl

/-- Evaluation lemma for `case2DigitalTime`. -/
@[simp, grind =]
theorem case2DigitalTime_apply (T_AB : ℝ) :
    case2DigitalTime T_AB = T_AB :=
  rfl

/-- Detection time `τ_s + τ_a + φ_s + T_s` of the sensing event at receiver `B` when sender `A`
triggers a physical event after action time `τ_a`, followed by sensing propagation `τ_s`, sensor
phase offset `φ_s`, and sensor integration window `T_s`. -/
@[expose] def case2SensingTime (τ_s τ_a φ_s T_s : ℝ) : ℝ :=
  τ_s + τ_a + φ_s + T_s

/-- Definitional unfolding of `case2SensingTime`. -/
theorem case2SensingTime_def (τ_s τ_a φ_s T_s : ℝ) :
    case2SensingTime τ_s τ_a φ_s T_s = τ_s + τ_a + φ_s + T_s :=
  rfl

/-- Evaluation lemma for `case2SensingTime`. -/
@[simp, grind =]
theorem case2SensingTime_apply (τ_s τ_a φ_s T_s : ℝ) :
    case2SensingTime τ_s τ_a φ_s T_s = τ_s + τ_a + φ_s + T_s :=
  rfl

/-- When a digital transmission triggers a physical event, causality violation never occurs
(`case2DigitalTime T_AB < case2SensingTime τ_s τ_a φ_s T_s`) if and only if
`T_AB - τ_a - T_s - τ_s < φ_s`. -/
theorem case2_noViolation_offset_iff (τ_s τ_a φ_s T_s T_AB : ℝ) :
    case2DigitalTime T_AB < case2SensingTime τ_s τ_a φ_s T_s ↔
      T_AB - τ_a - T_s - τ_s < φ_s := by
  simp only [case2DigitalTime_apply, case2SensingTime_apply]
  constructor <;> intro h <;> linarith

/-- When a digital transmission triggers a physical event, causality violation is certain
(`W ≤ case2DigitalTime T_AB - case2SensingTime τ_s τ_a φ_s T_s`) if and only if
`W ≤ T_AB - T_s - τ_a - τ_s - φ_s`. -/
theorem case2_certainViolation_offset_iff (τ_s τ_a φ_s T_s T_AB W : ℝ) :
    W ≤ case2DigitalTime T_AB - case2SensingTime τ_s τ_a φ_s T_s ↔
      W ≤ T_AB - T_s - τ_a - τ_s - φ_s := by
  simp only [case2DigitalTime_apply, case2SensingTime_apply]
  constructor <;> intro h <;> linarith

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Under a uniform-offset TWI of duration `W > 0` when a digital transmission triggers a
physical event, the probability of causality violation is
`min 1 (max 0 (case2DigitalTime T_AB - case2SensingTime τ_s τ_a φ_s T_s) / W)`. -/
theorem case2CausalityViolation_prob {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    (τ_s τ_a φ_s T_s T_AB : ℝ) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case2DigitalTime T_AB) (case2SensingTime τ_s τ_a φ_s T_s)} =
      min 1 (max 0 (case2DigitalTime T_AB - case2SensingTime τ_s τ_a φ_s T_s) / W) := by
  simp_rw [shiftedCausalityViolation_iff]
  exact measureReal_shiftedTwiTimestamp_gt_eq hW a hω
    (case2DigitalTime T_AB) (case2SensingTime τ_s τ_a φ_s T_s)

private lemma case2_rv_prob_eq_integral {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s τ_a φ_s T_AB : Ω → ℝ}
    (hτs_meas : Measurable τ_s) (hτa_meas : Measurable τ_a)
    (hφ_meas : Measurable φ_s) (hAB_meas : Measurable T_AB)
    (hind : IndepFun ω (fun η ↦ (τ_s η, τ_a η, φ_s η, T_AB η)) P)
    (T_s : ℝ) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case2DigitalTime (T_AB η)) (case2SensingTime (τ_s η) (τ_a η) (φ_s η) T_s)} =
      ∫ η, min 1 (max 0 (case2DigitalTime (T_AB η) -
        case2SensingTime (τ_s η) (τ_a η) (φ_s η) T_s) / W) ∂P := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let Z : Ω → ℝ × ℝ × ℝ × ℝ := fun η ↦ (τ_s η, τ_a η, φ_s η, T_AB η)
  have hZ : Measurable Z := hτs_meas.prodMk (hτa_meas.prodMk (hφ_meas.prodMk hAB_meas))
  let S : Set ((ℝ × ℝ × ℝ × ℝ) × ℝ) :=
    {q | shiftedCausalityViolation W q.2
      (case2DigitalTime q.1.2.2.2) (case2SensingTime q.1.1 q.1.2.1 q.1.2.2.1 T_s)}
  have hS : MeasurableSet S := by
    have hEq : S = {q : (ℝ × ℝ × ℝ × ℝ) × ℝ |
        shiftedTwiTimestamp W q.2 (q.1.1 + q.1.2.1 + q.1.2.2.1 + T_s) <
          shiftedTwiTimestamp W q.2 q.1.2.2.2} := by
      ext q
      simp only [S, Set.mem_ofPred_eq, shiftedCausalityViolation_iff, case2DigitalTime_apply,
        case2SensingTime_apply]
    rw [hEq]
    have hm₁ : Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
        shiftedTwiTimestamp W q.2 (q.1.1 + q.1.2.1 + q.1.2.2.1 + T_s) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk
          ((((measurable_fst.comp measurable_fst).add
            (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).add
            measurable_const))
    have hm₂ : Measurable fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦
        shiftedTwiTimestamp W q.2 q.1.2.2.2 :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    exact measurableSet_lt hm₁ hm₂
  let f : ℝ × ℝ × ℝ × ℝ → ℝ := fun z ↦
    min 1 (max 0 (case2DigitalTime z.2.2.2 - case2SensingTime z.1 z.2.1 z.2.2.1 T_s) / W)
  have hf_meas : Measurable f := by
    have hEq : f = fun z : ℝ × ℝ × ℝ × ℝ ↦
        min 1 (max 0 (z.2.2.2 - (z.1 + z.2.1 + z.2.2.1 + T_s)) / W) := rfl
    rw [hEq]
    exact measurable_const.min
      ((measurable_const.max
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
          (((measurable_fst.add (measurable_fst.comp measurable_snd)).add
            (measurable_fst.comp (measurable_snd.comp measurable_snd))).add
            measurable_const))).div_const W)
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦ le_min zero_le_one (div_nonneg (le_max_left 0 _) hW.le)
  have hf_eq : ∀ z : ℝ × ℝ × ℝ × ℝ,
      (TauCeti.Probability.uniformMeasure a (a + W)).real (Prod.mk z ⁻¹' S) = f z := by
    intro z
    exact case2CausalityViolation_prob hW a HasLaw.id z.1 z.2.1 z.2.2.1 T_s z.2.2.2
  exact measureReal_uniform_prod_eq_integral hW a hω hZ hind hS f hf_meas hf_nonneg hf_eq

/-- When a digital transmission triggers a physical event with `0 ≤ φ_s` and
`T_AB < T_s + τ_a + τ_s`, the probability of causality violation is `0`. -/
theorem case2_prob_eq_zero_of_lt {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s τ_a φ_s T_s T_AB : ℝ} (hφ : 0 ≤ φ_s) (hTAB : T_AB < T_s + τ_a + τ_s) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case2DigitalTime T_AB) (case2SensingTime τ_s τ_a φ_s T_s)} = 0 := by
  rw [case2CausalityViolation_prob hW a hω]
  have hle : case2DigitalTime T_AB - case2SensingTime τ_s τ_a φ_s T_s ≤ 0 := by
    simp only [case2DigitalTime_apply, case2SensingTime_apply]
    linarith
  rw [max_eq_left hle, zero_div, min_eq_right zero_le_one]

/-- When a digital transmission triggers a physical event with measurable random delays
`τ_s, τ_a, φ_s, T_AB` independent of `ω`, bounded support sets `S_τs, S_τa, S_AB`,
`0 ≤ φ_s` almost surely, and `sSup S_AB < T_s + sInf S_τa + sInf S_τs`, the probability of
causality violation is `0`. -/
theorem case2_rv_prob_eq_zero_of_lt {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s τ_a φ_s T_AB : Ω → ℝ}
    (hτs_meas : Measurable τ_s) (hτa_meas : Measurable τ_a)
    (hφ_meas : Measurable φ_s) (hAB_meas : Measurable T_AB)
    (hind : IndepFun ω (fun η ↦ (τ_s η, τ_a η, φ_s η, T_AB η)) P)
    {T_s : ℝ} {S_τs S_τa S_AB : Set ℝ}
    (hτs_bdd : BddBelow S_τs) (hτa_bdd : BddBelow S_τa) (hAB_bdd : BddAbove S_AB)
    (hτs_mem : ∀ᵐ η ∂P, τ_s η ∈ S_τs) (hτa_mem : ∀ᵐ η ∂P, τ_a η ∈ S_τa)
    (hAB_mem : ∀ᵐ η ∂P, T_AB η ∈ S_AB) (hφ : ∀ᵐ η ∂P, 0 ≤ φ_s η)
    (hTmax : sSup S_AB < T_s + sInf S_τa + sInf S_τs) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case2DigitalTime (T_AB η)) (case2SensingTime (τ_s η) (τ_a η) (φ_s η) T_s)} = 0 := by
  rw [case2_rv_prob_eq_integral hW a hω hτs_meas hτa_meas hφ_meas hAB_meas hind T_s]
  have hae : (fun η ↦ min 1 (max 0 (case2DigitalTime (T_AB η) -
      case2SensingTime (τ_s η) (τ_a η) (φ_s η) T_s) / W)) =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [hτs_mem, hτa_mem, hAB_mem, hφ] with η hτs_η hτa_η hAB_η hφ_η
    have h1 : sInf S_τs ≤ τ_s η := csInf_le hτs_bdd hτs_η
    have h2 : sInf S_τa ≤ τ_a η := csInf_le hτa_bdd hτa_η
    have h3 : T_AB η ≤ sSup S_AB := le_csSup hAB_bdd hAB_η
    have hle :
        case2DigitalTime (T_AB η) - case2SensingTime (τ_s η) (τ_a η) (φ_s η) T_s ≤ 0 := by
      simp only [case2DigitalTime_apply, case2SensingTime_apply]
      linarith
    rw [max_eq_left hle, zero_div, min_eq_right zero_le_one]
  rw [integral_congr_ae hae, integral_zero]

/-- When a digital transmission triggers a physical event and
`W < T_AB - T_s - τ_a - τ_s - φ_s`, causality violation occurs with probability `1`. -/
theorem case2_prob_eq_one_of_lt {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s τ_a φ_s T_s T_AB : ℝ} (hWlt : W < T_AB - T_s - τ_a - τ_s - φ_s) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case2DigitalTime T_AB) (case2SensingTime τ_s τ_a φ_s T_s)} = 1 := by
  rw [case2CausalityViolation_prob hW a hω]
  have hge : W ≤ case2DigitalTime T_AB - case2SensingTime τ_s τ_a φ_s T_s := by
    simp only [case2DigitalTime_apply, case2SensingTime_apply]
    linarith
  rw [max_eq_right (hW.le.trans hge), min_eq_left ((one_le_div hW).mpr hge)]

/-- When a digital transmission triggers a physical event with `0 ≤ φ_s`, choosing a TWI duration
`T_AB - T_s - τ_a - τ_s < W` guarantees that the probability of causality violation is strictly
less than `1` (strict inequality is needed at the boundary because `φ_s = 0` is attainable, giving
arrival gap `W` and violation probability `1` at equality). -/
theorem case2_prob_lt_one_of_mitigation_window {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s τ_a φ_s T_s T_AB : ℝ} (hφ : 0 ≤ φ_s) (hWmin : T_AB - T_s - τ_a - τ_s < W) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case2DigitalTime T_AB) (case2SensingTime τ_s τ_a φ_s T_s)} < 1 := by
  rw [case2CausalityViolation_prob hW a hω]
  have hlt : case2DigitalTime T_AB - case2SensingTime τ_s τ_a φ_s T_s < W := by
    simp only [case2DigitalTime_apply, case2SensingTime_apply]
    linarith
  exact min_lt_of_right_lt ((div_lt_one hW).mpr (max_lt hW hlt))

/-- When a digital transmission triggers a physical event with measurable random delays
`τ_s, τ_a, φ_s, T_AB` independent of `ω`, bounded support sets `S_τs, S_τa, S_AB`,
`0 ≤ φ_s` almost surely, and `sSup S_AB - T_s - sInf S_τa - sInf S_τs < W`, the probability of
causality violation is strictly less than `1`. -/
theorem case2_rv_prob_lt_one_of_mitigation_window {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s τ_a φ_s T_AB : Ω → ℝ}
    (hτs_meas : Measurable τ_s) (hτa_meas : Measurable τ_a)
    (hφ_meas : Measurable φ_s) (hAB_meas : Measurable T_AB)
    (hind : IndepFun ω (fun η ↦ (τ_s η, τ_a η, φ_s η, T_AB η)) P)
    {T_s : ℝ} {S_τs S_τa S_AB : Set ℝ}
    (hτs_bdd : BddBelow S_τs) (hτa_bdd : BddBelow S_τa) (hAB_bdd : BddAbove S_AB)
    (hτs_mem : ∀ᵐ η ∂P, τ_s η ∈ S_τs) (hτa_mem : ∀ᵐ η ∂P, τ_a η ∈ S_τa)
    (hAB_mem : ∀ᵐ η ∂P, T_AB η ∈ S_AB) (hφ : ∀ᵐ η ∂P, 0 ≤ φ_s η)
    (hWmin : sSup S_AB - T_s - sInf S_τa - sInf S_τs < W) :
    P.real {η | shiftedCausalityViolation W (ω η)
        (case2DigitalTime (T_AB η)) (case2SensingTime (τ_s η) (τ_a η) (φ_s η) T_s)} < 1 := by
  rw [case2_rv_prob_eq_integral hW a hω hτs_meas hτa_meas hφ_meas hAB_meas hind T_s]
  let g : Ω → ℝ := fun η ↦ min 1 (max 0 (case2DigitalTime (T_AB η) -
    case2SensingTime (τ_s η) (τ_a η) (φ_s η) T_s) / W)
  have hg_meas : Measurable g :=
    measurable_const.min
      ((measurable_const.max
        (hAB_meas.sub (((hτs_meas.add hτa_meas).add hφ_meas).add measurable_const))).div_const W)
  have hg_lt : ∀ᵐ η ∂P, g η < 1 := by
    filter_upwards [hτs_mem, hτa_mem, hAB_mem, hφ] with η hτs_η hτa_η hAB_η hφ_η
    have h1 : sInf S_τs ≤ τ_s η := csInf_le hτs_bdd hτs_η
    have h2 : sInf S_τa ≤ τ_a η := csInf_le hτa_bdd hτa_η
    have h3 : T_AB η ≤ sSup S_AB := le_csSup hAB_bdd hAB_η
    have hgap :
        case2DigitalTime (T_AB η) - case2SensingTime (τ_s η) (τ_a η) (φ_s η) T_s < W := by
      simp only [case2DigitalTime_apply, case2SensingTime_apply]
      linarith
    exact min_lt_of_right_lt ((div_lt_one hW).mpr (max_lt hW hgap))
  exact integral_lt_one_of_ae_lt_one hg_meas
    (fun _ ↦ le_min zero_le_one (div_nonneg (le_max_left 0 _) hW.le))
    (fun _ ↦ min_le_left 1 _) hg_lt

/-- Example 2 (LEO satellite scenario with large digital transmission time `T_AB`): in Case 2,
whenever `T_s + τ_a + τ_s + φ_s < T_AB`, the causality-violation probability is strictly
positive. -/
theorem example2_case2_prob_pos_of_gt {W : ℝ} (hW : 0 < W) (a : ℝ) {ω : Ω → ℝ}
    (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {τ_s τ_a φ_s T_s T_AB : ℝ} (hTAB : T_s + τ_a + τ_s + φ_s < T_AB) :
    0 < P.real {η | shiftedCausalityViolation W (ω η)
        (case2DigitalTime T_AB) (case2SensingTime τ_s τ_a φ_s T_s)} := by
  rw [case2CausalityViolation_prob hW a hω]
  have hpos : 0 < case2DigitalTime T_AB - case2SensingTime τ_s τ_a φ_s T_s := by
    simp only [case2DigitalTime_apply, case2SensingTime_apply]
    linarith
  exact lt_min zero_lt_one (div_pos (lt_max_of_lt_right hpos) hW)

end Probability

/-! ### $N$-Input Simultaneity Violation -/

/-- Arrival time `τ_a + T_AB` of a digital input triggered by an event at `t = 0` with action
time `τ_a` and link transmission time `T_AB`. -/
@[expose] def nInputDigitalTime (τ_a T_AB : ℝ) : ℝ :=
  τ_a + T_AB

/-- Definitional unfolding of `nInputDigitalTime`. -/
theorem nInputDigitalTime_def (τ_a T_AB : ℝ) :
    nInputDigitalTime τ_a T_AB = τ_a + T_AB :=
  rfl

/-- Evaluation lemma for `nInputDigitalTime`. -/
@[simp, grind =]
theorem nInputDigitalTime_apply (τ_a T_AB : ℝ) :
    nInputDigitalTime τ_a T_AB = τ_a + T_AB :=
  rfl

/-- Detection time `τ_s + T_s` of an asynchronous sensing input triggered by an event at `t = 0`
with propagation delay `τ_s` and sensor integration window `T_s`. -/
@[expose] def nInputSensingTime (τ_s T_s : ℝ) : ℝ :=
  τ_s + T_s

/-- Definitional unfolding of `nInputSensingTime`. -/
theorem nInputSensingTime_def (τ_s T_s : ℝ) :
    nInputSensingTime τ_s T_s = τ_s + T_s :=
  rfl

/-- Evaluation lemma for `nInputSensingTime`. -/
@[simp, grind =]
theorem nInputSensingTime_apply (τ_s T_s : ℝ) :
    nInputSensingTime τ_s T_s = τ_s + T_s :=
  rfl

private theorem measurable_finset_inf' {N : ℕ} [NeZero N] :
    Measurable fun x : Fin N → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x := by
  refine measurable_of_Ici fun c ↦ ?_
  have hset : (fun x : Fin N → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x) ⁻¹' Set.Ici c =
      ⋂ i : Fin N, (fun x : Fin N → ℝ ↦ x i) ⁻¹' Set.Ici c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Finset.le_inf'_iff, Finset.mem_univ,
      forall_true_left, Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (continuous_apply i).measurable

private theorem measurable_finset_sup' {N : ℕ} [NeZero N] :
    Measurable fun x : Fin N → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x := by
  refine measurable_of_Iic fun c ↦ ?_
  have hset : (fun x : Fin N → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) ⁻¹' Set.Iic c =
      ⋂ i : Fin N, (fun x : Fin N → ℝ ↦ x i) ⁻¹' Set.Iic c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Finset.sup'_le_iff, Finset.mem_univ,
      forall_true_left, Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (continuous_apply i).measurable

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Given `N` deterministic arrival times `t : Fin N → ℝ` (`N ≠ 0`) and a uniform-offset TWI of
duration `W > 0`, the probability of an `N`-input simultaneity violation is
`min 1 ((max_i t_i - min_i t_i) / W)`. -/
theorem nInputSimultaneityViolation_prob {N : ℕ} [NeZero N] {W : ℝ} (hW : 0 < W) (a : ℝ)
    {ω : Ω → ℝ} (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    (t : Fin N → ℝ) :
    P.real {η | shiftedNSimultaneityViolation W (ω η) t} =
      min 1 ((Finset.univ.sup' Finset.univ_nonempty t -
        Finset.univ.inf' Finset.univ_nonempty t) / W) := by
  let t_min : ℝ := Finset.univ.inf' Finset.univ_nonempty t
  let t_max : ℝ := Finset.univ.sup' Finset.univ_nonempty t
  have hset : {η | shiftedNSimultaneityViolation W (ω η) t} =
      {η | shiftedTwiTimestamp W (ω η) t_min < shiftedTwiTimestamp W (ω η) t_max} := by
    ext η
    exact shiftedNSimultaneityViolation_iff_inf_lt_sup hW (ω η) t
  have hle : t_min ≤ t_max :=
    (Finset.inf'_le t (Finset.mem_univ 0)).trans (Finset.le_sup' t (Finset.mem_univ 0))
  rw [hset]
  exact measureReal_shiftedTwiTimestamp_lt hW a hω hle

/-- Given `N` measurable arrival times `t : Fin N → Ω → ℝ` (`N ≠ 0`) that are independent of a
uniform-offset TWI `ω` of duration `W > 0`, the probability of an `N`-input simultaneity violation
equals the expectation `∫ η, min 1 ((max_i t_i η - min_i t_i η) / W) ∂P`. -/
theorem nInputSimultaneityViolation_integral_prob {N : ℕ} [NeZero N] {W : ℝ} (hW : 0 < W)
    (a : ℝ) {ω : Ω → ℝ} (hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P)
    {t : Fin N → Ω → ℝ} (ht : ∀ i, Measurable (t i))
    (hind : IndepFun (fun η i ↦ t i η) ω P) :
    P.real {η | shiftedNSimultaneityViolation W (ω η) (fun i ↦ t i η)} =
      ∫ η, min 1 ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ t i η) -
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ t i η)) / W) ∂P := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let T : Ω → (Fin N → ℝ) := fun η i ↦ t i η
  have hTmeas : Measurable T := Measurable.of_eval ht
  have hmap : P.map (fun η ↦ (T η, ω η)) =
      (P.map T).prod (TauCeti.Probability.uniformMeasure a (a + W)) := by
    rw [hind.map_prod_eq_prod_map_map hTmeas.aemeasurable hω.aemeasurable, hω.map_eq]
  let S : Set ((Fin N → ℝ) × ℝ) := {q | shiftedNSimultaneityViolation W q.2 q.1}
  have hS : MeasurableSet S := by
    have hEq : S = {q : (Fin N → ℝ) × ℝ |
        shiftedTwiTimestamp W q.2 (Finset.univ.inf' Finset.univ_nonempty q.1) <
          shiftedTwiTimestamp W q.2 (Finset.univ.sup' Finset.univ_nonempty q.1)} := by
      ext q
      exact shiftedNSimultaneityViolation_iff_inf_lt_sup hW q.2 q.1
    rw [hEq]
    have hm₁ : Measurable fun q : (Fin N → ℝ) × ℝ ↦
        shiftedTwiTimestamp W q.2 (Finset.univ.inf' Finset.univ_nonempty q.1) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk (measurable_finset_inf'.comp measurable_fst))
    have hm₂ : Measurable fun q : (Fin N → ℝ) × ℝ ↦
        shiftedTwiTimestamp W q.2 (Finset.univ.sup' Finset.univ_nonempty q.1) :=
      (measurable_shiftedTwiTimestamp_uncurry W).comp
        (measurable_snd.prodMk (measurable_finset_sup'.comp measurable_fst))
    exact measurableSet_lt hm₁ hm₂
  let g : (Fin N → ℝ) → ℝ := fun x ↦
    min 1 ((Finset.univ.sup' Finset.univ_nonempty x -
      Finset.univ.inf' Finset.univ_nonempty x) / W)
  have hg_meas : Measurable g :=
    measurable_const.min ((measurable_finset_sup'.sub measurable_finset_inf').div_const W)
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    have hle : Finset.univ.inf' Finset.univ_nonempty x ≤
        Finset.univ.sup' Finset.univ_nonempty x :=
      (Finset.inf'_le x (Finset.mem_univ 0)).trans (Finset.le_sup' x (Finset.mem_univ 0))
    exact le_min zero_le_one (div_nonneg (sub_nonneg.mpr hle) hW.le)
  have hpre : {η | shiftedNSimultaneityViolation W (ω η) (fun i ↦ t i η)} =
      (fun η ↦ (T η, ω η)) ⁻¹' S := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply_of_aemeasurable (hTmeas.aemeasurable.prodMk hω.aemeasurable) hS,
    hmap, Measure.prod_apply hS]
  have hslice : ∀ x : Fin N → ℝ,
      TauCeti.Probability.uniformMeasure a (a + W) (Prod.mk x ⁻¹' S) =
        ENNReal.ofReal (g x) := by
    intro x
    have hx : Prod.mk x ⁻¹' S = {r : ℝ | shiftedNSimultaneityViolation W r x} := rfl
    rw [hx, ← ENNReal.ofReal_toReal
      (measure_ne_top (TauCeti.Probability.uniformMeasure a (a + W)) _)]
    exact congrArg ENNReal.ofReal (nInputSimultaneityViolation_prob hW a HasLaw.id x)
  simp_rw [hslice]
  have hint : ∫ x, g x ∂(P.map T) =
      (∫⁻ x, ENNReal.ofReal (g x) ∂(P.map T)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg)
      hg_meas.aestronglyMeasurable
  rw [← hint, integral_map hTmeas.aemeasurable hg_meas.aestronglyMeasurable]

end Probability

/-- Product-distribution specialization of `N`-input simultaneity violation probability on
`(Fin N → ℝ) × ℝ` equipped with `(Measure.pi μ).prod (TauCeti.Probability.uniformMeasure a
(a + W))`. -/
theorem nInputSimultaneityViolation_prod_prob {N : ℕ} [NeZero N] {W : ℝ} (hW : 0 < W)
    (a : ℝ) (μ : Fin N → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi μ).prod (TauCeti.Probability.uniformMeasure a (a + W))).real
        {q : (Fin N → ℝ) × ℝ | shiftedNSimultaneityViolation W q.2 q.1} =
      ∫ x : Fin N → ℝ, min 1 ((Finset.univ.sup' Finset.univ_nonempty x -
        Finset.univ.inf' Finset.univ_nonempty x) / W) ∂Measure.pi μ := by
  have hProbUnif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a (a + W)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  let P : Measure ((Fin N → ℝ) × ℝ) :=
    (Measure.pi μ).prod (TauCeti.Probability.uniformMeasure a (a + W))
  have hProb : IsProbabilityMeasure P := inferInstance
  let ω : (Fin N → ℝ) × ℝ → ℝ := Prod.snd
  let t : Fin N → ((Fin N → ℝ) × ℝ) → ℝ := fun i q ↦ q.1 i
  have hω : HasLaw ω (TauCeti.Probability.uniformMeasure a (a + W)) P :=
    measurePreserving_snd.hasLaw
  have ht : ∀ i : Fin N, Measurable (t i) := fun i ↦
    (measurable_pi_apply i).comp measurable_fst
  have hind : IndepFun (fun q i ↦ t i q) ω P :=
    indepFun_prod measurable_id measurable_id
  have hint := nInputSimultaneityViolation_integral_prob hW a hω ht hind
  have hcomp :
      ∫ q : (Fin N → ℝ) × ℝ, min 1 ((Finset.univ.sup' Finset.univ_nonempty q.1 -
        Finset.univ.inf' Finset.univ_nonempty q.1) / W) ∂P =
      ∫ x : Fin N → ℝ, min 1 ((Finset.univ.sup' Finset.univ_nonempty x -
        Finset.univ.inf' Finset.univ_nonempty x) / W) ∂Measure.pi μ := by
    change ∫ q : (Fin N → ℝ) × ℝ, min 1 ((Finset.univ.sup' Finset.univ_nonempty q.1 -
        Finset.univ.inf' Finset.univ_nonempty q.1) / W)
      ∂((Measure.pi μ).prod (TauCeti.Probability.uniformMeasure a (a + W))) = _
    rw [integral_fun_fst (fun x : Fin N → ℝ ↦
      min 1 ((Finset.univ.sup' Finset.univ_nonempty x -
        Finset.univ.inf' Finset.univ_nonempty x) / W)), probReal_univ, one_smul]
  exact hint.trans hcomp

end Papers.arxiv_2401_08258
