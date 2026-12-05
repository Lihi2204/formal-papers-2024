module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2411_08796.MarkovPreliminaries.Dynkin

/-!
# Green Kernel Stopping Identities: Lemmas 3.3, 3.4, 3.1, and 3.2

This module formalizes Section 3 auxiliary lemmas (`Lemmas 3.1–3.4`, lines 573–712) of Fabián
Crocce and Ernesto Mordecki, *"Optimal stopping for Markov processes with positive jumps"*
(`arXiv:2411.08796v1`):

* **Lemma 3.3** (`\label{harmonic}`, lines 660–688):
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.greenMeasure_apply_eq_lintegral_hittingAfter`,
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.greenMeasure_real_eq_integral_hittingAfter`,
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.greenMeasure_restrict_eq_hittingAfter`.
* **Lemma 3.4** (`\label{lem:generalMin}`, lines 690–712):
  `IsStandardMarkovProcess.integrable_stopped_greenMeasure_setIntegral` and
  `IsStandardMarkovProcess.setIntegral_greenMeasure_eq_integral_hittingAfter`
  (green-measure expectation formula).
* **Lemma 3.1** (`\label{lem:Gsaltos}`, lines 573–606):
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.greenMeasure_apply_eq_mul_of_le`,
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.greenMeasure_apply_eq_mul_of_lt`,
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.greenMeasure_real_eq_mul_of_le`,
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.greenMeasure_real_eq_mul_of_lt`.
* **Lemma 3.2** (`\label{lem:hunt}`, lines 608–643):
  `Papers.«arxiv-2411.08796».setIntegral_Iio_greenMeasure_eq_zero`,
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.eq_setIntegral_Ici_greenMeasure_of_lt`,
  `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.eq_setIntegral_Ici_greenMeasure_of_le`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, Section 3,
  lines 573–712).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_08796

namespace IsStandardMarkovProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-! ### 1. Lemma 3.3 (`\label{harmonic}`, lines 660–688) -/

private lemma hittingAfter_measurability (hM : IsStandardMarkovProcess ℱ P X)
    (α : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    IsStoppingTime ℱ (hittingAfter X B 0) ∧
      Measurable (stoppedValue X (hittingAfter X B 0)) ∧
      Measurable (fun ω ↦ expNegDiscount α (hittingAfter X B 0 ω)) := by
  have hτ : IsStoppingTime ℱ (hittingAfter X B 0) := hM.isStoppingTime_hittingAfter hB 0
  exact ⟨hτ, (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl,
    ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)⟩

/-- **Lemma 3.3 (`\label{harmonic}`, `ℝ≥0∞` form)**: for any Borel set `B`, any `x : ℝ`, and any
Borel `H ⊆ B`, `G_α(x, H) = ∫⁻ ω, ENNReal.ofReal (expNegDiscount α (hittingAfter X B 0 ω)) *
G_α(X_{τ_B} ω, H) ∂(P x)`. -/
theorem greenMeasure_apply_eq_lintegral_hittingAfter (hM : IsStandardMarkovProcess ℱ P X)
    (α : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (x : ℝ) {H : Set ℝ} (hH : MeasurableSet H)
    (hHB : H ⊆ B) :
    greenMeasure P X α x H =
      ∫⁻ ω, ENNReal.ofReal (expNegDiscount α (hittingAfter X B 0 ω)) *
        greenMeasure P X α (stoppedValue X (hittingAfter X B 0) ω) H ∂(P x) := by
  let τ : Ω → WithTop ℝ≥0 := hittingAfter X B 0
  have hτ : IsStoppingTime ℱ τ := hM.isStoppingTime_hittingAfter hB 0
  have hsp := hM.lintegral_greenMeasure_eq_preTau_add_postTau α hτ
    (g := H.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hH) x
  have hlhs : ∫⁻ y, H.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂(greenMeasure P X α x) =
      greenMeasure P X α x H := lintegral_indicator_one hH
  have hpost (ω : Ω) :
      ∫⁻ y, H.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂(greenMeasure P X α (stoppedValue X τ ω)) =
        greenMeasure P X α (stoppedValue X τ ω) H := lintegral_indicator_one hH
  have hpre0 : (∫⁻ ω, (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
      (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
        H.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X s ω)) t ∂TauCeti.nnvolume) ∂(P x)) = 0 := by
    have hzero (ω : Ω) (t : ℝ≥0) : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
        (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
          H.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X s ω)) t = 0 := by
      by_cases ht : (t : WithTop ℝ≥0) < τ ω
      · have hnot : X t ω ∉ B := notMem_of_lt_hittingAfter ht bot_le
        have hnotH : X t ω ∉ H := fun hm ↦ hnot (hHB hm)
        rw [indicator_of_mem ht, indicator_of_notMem hnotH, mul_zero]
      · rw [indicator_of_notMem ht]
    simp_rw [hzero, lintegral_zero]
  rw [hlhs, hpre0, zero_add] at hsp
  simp_rw [hpost] at hsp
  exact hsp

/-- **Lemma 3.3 (`\label{harmonic}`, real-valued form)**: for `α > 0`, any Borel `B`, any `x`, and
any Borel `H ⊆ B`,
`G_α(x, H) = ∫ ω, e^{-α τ_B} G_α(X_{τ_B}, H) ∂(P x)`. -/
theorem greenMeasure_real_eq_integral_hittingAfter (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {B : Set ℝ} (hB : MeasurableSet B) (x : ℝ) {H : Set ℝ}
    (hH : MeasurableSet H) (hHB : H ⊆ B) :
    (greenMeasure P X α x).real H =
      ∫ ω, expNegDiscount α (hittingAfter X B 0 ω) *
        (greenMeasure P X α (stoppedValue X (hittingAfter X B 0) ω)).real H ∂(P x) := by
  have := hM.isProbabilityMeasure x
  have _ := hM.isFiniteMeasure_greenMeasure hα x
  let τ : Ω → WithTop ℝ≥0 := hittingAfter X B 0
  obtain ⟨_, hstop_m, hexp_m⟩ := hM.hittingAfter_measurability α hB
  have hGH_m : Measurable (fun y : ℝ ↦ (greenMeasure P X α y).real H) :=
    ENNReal.measurable_toReal.comp (hM.measurable_greenMeasure_apply hα hH)
  have h_nn (ω : Ω) : 0 ≤ expNegDiscount α (τ ω) *
      (greenMeasure P X α (stoppedValue X τ ω)).real H :=
    mul_nonneg (expNegDiscount_nonneg α _) ENNReal.toReal_nonneg
  have h_enn := hM.greenMeasure_apply_eq_lintegral_hittingAfter α hB x hH hHB
  have h_fin_y (y : ℝ) : greenMeasure P X α y H ≠ ⊤ :=
    have := hM.isFiniteMeasure_greenMeasure hα y
    (measure_lt_top (greenMeasure P X α y) H).ne
  have h_eq' : (∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
      ENNReal.ofReal ((greenMeasure P X α (stoppedValue X τ ω)).real H) ∂(P x)) =
      greenMeasure P X α x H := by
    rw [h_enn]
    refine lintegral_congr fun ω ↦ ?_
    simp only [Measure.real_def]
    rw [ENNReal.ofReal_toReal (h_fin_y (stoppedValue X τ ω))]
  have h_eq : (∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω) *
      (greenMeasure P X α (stoppedValue X τ ω)).real H) ∂(P x)) =
      greenMeasure P X α x H := by
    refine (lintegral_congr fun ω ↦ ?_).trans h_eq'
    exact ENNReal.ofReal_mul (expNegDiscount_nonneg α _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h_nn)
    (hexp_m.mul (hGH_m.comp hstop_m)).aestronglyMeasurable, h_eq]
  rfl

/-- **Lemma 3.3 (`\label{harmonic}`, restricted measure form, line 667)**: for `α > 0`, Borel `B`,
and `x : ℝ`, `(greenMeasure P X α x).restrict B` equals the mixture measure
`B.restrict`-bound via `Bind` of `P x` and `(greenMeasure P X α (X_{τ_B})).restrict B` scaled by
`e^{-α τ_B}`. -/
theorem greenMeasure_restrict_eq_hittingAfter (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {B : Set ℝ} (hB : MeasurableSet B) (x : ℝ) :
    (greenMeasure P X α x).restrict B =
      (P x).bind (fun ω ↦
        ENNReal.ofReal (expNegDiscount α (hittingAfter X B 0 ω)) •
          (greenMeasure P X α (stoppedValue X (hittingAfter X B 0) ω)).restrict B) := by
  let τ : Ω → WithTop ℝ≥0 := hittingAfter X B 0
  have hτ : IsStoppingTime ℱ τ := hM.isStoppingTime_hittingAfter hB 0
  have hstop_m : Measurable (stoppedValue X τ) :=
    (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  have hexp_m : Measurable (fun ω ↦ ENNReal.ofReal (expNegDiscount α (τ ω))) :=
    ENNReal.measurable_ofReal.comp
      ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)
  have hker_m : Measurable (fun ω ↦
      ENNReal.ofReal (expNegDiscount α (τ ω)) •
        (greenMeasure P X α (stoppedValue X τ ω)).restrict B) := by
    refine Measure.measurable_of_measurable_coe _ fun H hH ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hH]
    exact hexp_m.mul
      ((hM.measurable_greenMeasure_apply hα (hH.inter hB)).comp hstop_m)
  refine Measure.ext fun H hH ↦ ?_
  rw [Measure.restrict_apply hH, Measure.bind_apply hH hker_m.aemeasurable,
    hM.greenMeasure_apply_eq_lintegral_hittingAfter α hB x (hH.inter hB) inter_subset_right]
  refine lintegral_congr fun ω ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hH]
  rfl

/-! ### 2. Lemma 3.4 (`\label{lem:generalMin}`, lines 690–712) -/

private lemma lintegral_set_greenMeasure_eq_lintegral_hittingAfter
    (hM : IsStandardMarkovProcess ℱ P X) {α : ℝ} (hα : 0 < α) {B : Set ℝ}
    (hB : MeasurableSet B) {u : ℝ → ℝ≥0∞} (hu : Measurable u) (x : ℝ) :
    ∫⁻ y in B, u y ∂(greenMeasure P X α x) =
      ∫⁻ ω, ENNReal.ofReal (expNegDiscount α (hittingAfter X B 0 ω)) *
        ∫⁻ y in B, u y ∂(greenMeasure P X α (stoppedValue X (hittingAfter X B 0) ω)) ∂(P x) := by
  let τ : Ω → WithTop ℝ≥0 := hittingAfter X B 0
  have hτ : IsStoppingTime ℱ τ := hM.isStoppingTime_hittingAfter hB 0
  have hstop_m : Measurable (stoppedValue X τ) :=
    (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  have hexp_m : Measurable (fun ω ↦ ENNReal.ofReal (expNegDiscount α (τ ω))) :=
    ENNReal.measurable_ofReal.comp
      ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)
  have hker_m : Measurable (fun ω ↦
      ENNReal.ofReal (expNegDiscount α (τ ω)) •
        (greenMeasure P X α (stoppedValue X τ ω)).restrict B) := by
    refine Measure.measurable_of_measurable_coe _ fun H hH ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hH]
    exact hexp_m.mul
      ((hM.measurable_greenMeasure_apply hα (hH.inter hB)).comp hstop_m)
  rw [hM.greenMeasure_restrict_eq_hittingAfter hα hB x,
    Measure.lintegral_bind hker_m.aemeasurable hu.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_smul_measure]
  rfl

/-- **Lemma 3.4 (`\label{lem:generalMin}`, integrability)**: for any Borel `f : ℝ → ℝ` with
`∫_B |f(y)| G_α(x, dy) < ∞` for all `x`, `ω ↦ e^{-α τ_B} F_B(X_{τ_B} ω)` is `P x`-integrable,
where `F_B(x) = ∫_B f(y) G_α(x, dy)`. -/
theorem integrable_stopped_greenMeasure_setIntegral (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : Measurable f) {B : Set ℝ} (hB : MeasurableSet B)
    (hint : ∀ x : ℝ, IntegrableOn f B (greenMeasure P X α x)) (x : ℝ) :
    let F_B : ℝ → ℝ := fun y ↦ ∫ z in B, f z ∂(greenMeasure P X α y)
    Integrable (fun ω ↦ expNegDiscount α (hittingAfter X B 0 ω) *
      F_B (stoppedValue X (hittingAfter X B 0) ω)) (P x) := by
  intro F_B
  let τ : Ω → WithTop ℝ≥0 := hittingAfter X B 0
  obtain ⟨_, hstop_m, hexp_m⟩ := hM.hittingAfter_measurability α hB
  have hFB_m : Measurable F_B := by
    have heq : F_B = fun y ↦ ∫ z, B.indicator f z ∂(greenMeasure P X α y) := by
      ext y; exact (integral_indicator hB).symm
    rw [heq]; exact hM.measurable_integral_greenMeasure hα (hf.indicator hB)
  have h_abs_eq := hM.lintegral_set_greenMeasure_eq_lintegral_hittingAfter hα hB
    (u := fun y ↦ ENNReal.ofReal |f y|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)) x
  have hfin_lhs : (∫⁻ y in B, ENNReal.ofReal |f y| ∂(greenMeasure P X α x)) < ⊤ := by
    have hi := (hint x).2
    rw [hasFiniteIntegral_iff_eNorm] at hi
    simpa only [Real.eNorm_eq_ofReal_abs] using hi
  refine ⟨(hexp_m.mul (hFB_m.comp hstop_m)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (h_abs_eq ▸ hfin_lhs)
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (expNegDiscount_nonneg α _),
    ENNReal.ofReal_mul (expNegDiscount_nonneg α _)]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  have hle_int : |F_B (stoppedValue X τ ω)| ≤
      ∫ z in B, |f z| ∂(greenMeasure P X α (stoppedValue X τ ω)) :=
    abs_integral_le_integral_abs
  have htoReal : (∫ z in B, |f z| ∂(greenMeasure P X α (stoppedValue X τ ω))) =
      (∫⁻ z in B, ENNReal.ofReal |f z| ∂(greenMeasure P X α (stoppedValue X τ ω))).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (continuous_abs.measurable.comp hf).aestronglyMeasurable
  exact (ENNReal.ofReal_le_ofReal (hle_int.trans_eq htoReal)).trans ENNReal.ofReal_toReal_le

/-- **Lemma 3.4 (`\label{lem:generalMin}`)**: for Borel `f : ℝ → ℝ` and Borel `B` with
`∫_B |f(y)| G_α(x, dy) < ∞` for all `x`,
`F_B(x) = E_x[e^{-α τ_B} F_B(X_{τ_B})]` where `F_B(x) = ∫_B f(y) G_α(x, dy)`. -/
theorem setIntegral_greenMeasure_eq_integral_hittingAfter (hM : IsStandardMarkovProcess ℱ P X)
    {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ} (hf : Measurable f) {B : Set ℝ} (hB : MeasurableSet B)
    (hint : ∀ x : ℝ, IntegrableOn f B (greenMeasure P X α x)) (x : ℝ) :
    let F_B : ℝ → ℝ := fun y ↦ ∫ z in B, f z ∂(greenMeasure P X α y)
    F_B x = ∫ ω, expNegDiscount α (hittingAfter X B 0 ω) *
      F_B (stoppedValue X (hittingAfter X B 0) ω) ∂(P x) := by
  intro F_B
  let τ : Ω → WithTop ℝ≥0 := hittingAfter X B 0
  obtain ⟨_, hstop_m, hexp_m⟩ := hM.hittingAfter_measurability α hB
  have h_abs_eq := hM.lintegral_set_greenMeasure_eq_lintegral_hittingAfter hα hB
    (u := fun y ↦ ENNReal.ofReal |f y|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)) x
  have hfin_lhs : (∫⁻ y in B, ENNReal.ofReal |f y| ∂(greenMeasure P X α x)) < ⊤ := by
    have hi := (hint x).2
    rw [hasFiniteIntegral_iff_eNorm] at hi
    simpa only [Real.eNorm_eq_ofReal_abs] using hi
  have hfin_rhs : (∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
      ∫⁻ y in B, ENNReal.ofReal |f y| ∂(greenMeasure P X α (stoppedValue X τ ω)) ∂(P x)) < ⊤ :=
    h_abs_eq ▸ hfin_lhs
  let F : ℝ → ℝ := fun y ↦ max (f y) 0
  let G : ℝ → ℝ := fun y ↦ max (-f y) 0
  have hF_m : Measurable F := hf.max measurable_const
  have hG_m : Measurable G := hf.neg.max measurable_const
  have hF_nn (y : ℝ) : 0 ≤ F y := le_max_right _ _
  have hG_nn (y : ℝ) : 0 ≤ G y := le_max_right _ _
  have hFG_sub (y : ℝ) : f y = F y - G y := by
    by_cases hy : 0 ≤ f y
    · simp [F, G, hy]
    · have hlt : f y < 0 := not_le.mp hy
      simp [F, G, hlt.le]
  have hF_le (y : ℝ) : F y ≤ |f y| := max_le (le_abs_self _) (abs_nonneg _)
  have hG_le (y : ℝ) : G y ≤ |f y| := max_le (neg_le_abs _) (abs_nonneg _)
  have hsplit_nn {u : ℝ → ℝ} (hu_m : Measurable u) (hu_nn : ∀ y, 0 ≤ u y)
      (hu_le : ∀ y, u y ≤ |f y|) :
      (∫ z in B, u z ∂(greenMeasure P X α x)) =
        ∫ ω, expNegDiscount α (τ ω) *
          (∫ z in B, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x) := by
    have hu_int (y : ℝ) : IntegrableOn u B (greenMeasure P X α y) :=
      Integrable.mono (hint y) hu_m.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hu_nn z), Real.norm_eq_abs]; exact hu_le z)
    have hu_eq := hM.lintegral_set_greenMeasure_eq_lintegral_hittingAfter hα hB
      (u := fun y ↦ ENNReal.ofReal (u y)) (ENNReal.measurable_ofReal.comp hu_m) x
    have hl_toReal : (∫ z in B, u z ∂(greenMeasure P X α x)) =
        (∫⁻ z in B, ENNReal.ofReal (u z) ∂(greenMeasure P X α x)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu_nn) hu_m.aestronglyMeasurable
    have hFu_m : Measurable (fun y ↦ ∫ z in B, u z ∂(greenMeasure P X α y)) := by
      have heq : (fun y ↦ ∫ z in B, u z ∂(greenMeasure P X α y)) =
          fun y ↦ ∫ z, B.indicator u z ∂(greenMeasure P X α y) := by
        ext y; exact (integral_indicator hB).symm
      rw [heq]; exact hM.measurable_integral_greenMeasure hα (hu_m.indicator hB)
    have hr_toReal : (∫ ω, expNegDiscount α (τ ω) *
        (∫ z in B, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x)) =
        (∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (∫⁻ z in B, ENNReal.ofReal (u z)
            ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω ↦ mul_nonneg (expNegDiscount_nonneg α _) (integral_nonneg hu_nn))
        (hexp_m.mul (hFu_m.comp hstop_m)).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_mul (expNegDiscount_nonneg α _)]
      congr 1
      have hgu : (∫ z in B, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) =
          (∫⁻ z in B, ENNReal.ofReal (u z) ∂(greenMeasure P X α (stoppedValue X τ ω))).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu_nn) hu_m.aestronglyMeasurable
      have hgu_fin : (∫⁻ z in B, ENNReal.ofReal (u z)
          ∂(greenMeasure P X α (stoppedValue X τ ω))) < ⊤ := by
        have hi := (hu_int (stoppedValue X τ ω)).2
        rw [hasFiniteIntegral_iff_eNorm] at hi
        simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nn _)] using hi
      rw [hgu, ENNReal.ofReal_toReal hgu_fin.ne]
    rw [hl_toReal, hr_toReal, hu_eq]
  have hF_eq := hsplit_nn hF_m hF_nn hF_le
  have hG_eq := hsplit_nn hG_m hG_nn hG_le
  have hFB_sub (y : ℝ) : F_B y = (∫ z in B, F z ∂(greenMeasure P X α y)) -
      ∫ z in B, G z ∂(greenMeasure P X α y) := by
    have hFi : IntegrableOn F B (greenMeasure P X α y) :=
      Integrable.mono (hint y) hF_m.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hF_nn z), Real.norm_eq_abs]; exact hF_le z)
    have hGi : IntegrableOn G B (greenMeasure P X α y) :=
      Integrable.mono (hint y) hG_m.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hG_nn z), Real.norm_eq_abs]; exact hG_le z)
    rw [← integral_sub hFi hGi]
    exact integral_congr_ae (ae_of_all _ fun z ↦ hFG_sub z)
  have h_int_nn {u : ℝ → ℝ} (hu_m : Measurable u) (hu_nn : ∀ y, 0 ≤ u y)
      (hu_le : ∀ y, u y ≤ |f y|) :
      Integrable (fun ω ↦ expNegDiscount α (τ ω) *
        ∫ z in B, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) (P x) := by
    have hu_int (y : ℝ) : IntegrableOn u B (greenMeasure P X α y) :=
      Integrable.mono (hint y) hu_m.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hu_nn z), Real.norm_eq_abs]; exact hu_le z)
    exact hM.integrable_stopped_greenMeasure_setIntegral hα hu_m hB hu_int x
  have h_intF := h_int_nn hF_m hF_nn hF_le
  have h_intG := h_int_nn hG_m hG_nn hG_le
  have heq_f : (fun ω ↦ expNegDiscount α (τ ω) * F_B (stoppedValue X τ ω)) =
      (fun ω ↦ expNegDiscount α (τ ω) *
        (∫ z in B, F z ∂(greenMeasure P X α (stoppedValue X τ ω)))) -
      (fun ω ↦ expNegDiscount α (τ ω) *
        (∫ z in B, G z ∂(greenMeasure P X α (stoppedValue X τ ω)))) := by
    ext ω; dsimp only [Pi.sub_apply]; rw [hFB_sub (stoppedValue X τ ω)]; ring
  rw [hFB_sub x, hF_eq, hG_eq, heq_f]
  exact (integral_sub h_intF h_intG).symm

/-! ### 3. Lemma 3.1 (`\label{lem:Gsaltos}`, lines 573–606) -/

/-- **Lemma 3.1 (`\label{lem:Gsaltos}`, `ℝ≥0∞` form on `{y ≤ z}`)**: for a standard Markov process
with no negative jumps (`hJ : HasNoNegativeJumps X`), if `z < x` and `H` is Borel with
`∀ y ∈ H, y ≤ z`, then
`G_α(x, H) = ENNReal.ofReal (E_x[e^{-α τ_{z}}]) * G_α(z, H)`. -/
theorem greenMeasure_apply_eq_mul_of_le (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α) {z x : ℝ} (hzx : z < x)
    {H : Set ℝ} (hH : MeasurableSet H) (hHz : ∀ y ∈ H, y ≤ z) :
    greenMeasure P X α x H =
      ENNReal.ofReal (∫ ω, expNegDiscount α (hittingAfter X {z} 0 ω) ∂(P x)) *
        greenMeasure P X α z H := by
  have := hM.isProbabilityMeasure x
  let τz : Ω → WithTop ℝ≥0 := hittingAfter X {z} 0
  have hτz : IsStoppingTime ℱ τz := hM.isStoppingTime_hittingAfter (measurableSet_singleton z) 0
  have h_eq : greenMeasure P X α x H =
      ∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τz ω)) *
        greenMeasure P X α (stoppedValue X τz ω) H ∂(P x) := by
    have h1 := hM.greenMeasure_apply_eq_lintegral_hittingAfter α (measurableSet_Iic (a := z))
      x hH hHz
    refine h1.trans (lintegral_congr_ae ?_)
    filter_upwards [hM.init_ae x] with ω hω
    have hhit : hittingAfter X {z} 0 ω = hittingAfter X (Iic z) 0 ω :=
      hJ.hittingAfter_singleton_eq_hittingAfter_Iic ω (hω ▸ hzx)
    have hst : stoppedValue X (hittingAfter X (Iic z) 0) ω = stoppedValue X τz ω := by
      dsimp only [stoppedValue, τz]; rw [hhit]
    dsimp only [τz]; rw [← hhit, hst]
  have hae_val : (fun ω ↦ ENNReal.ofReal (expNegDiscount α (τz ω)) *
      greenMeasure P X α (stoppedValue X τz ω) H) =
      fun ω ↦ ENNReal.ofReal (expNegDiscount α (τz ω)) * greenMeasure P X α z H := by
    ext ω
    by_cases htop : τz ω = ⊤
    · simp [τz, htop]
    · rw [hJ.stoppedValue_hittingAfter_singleton_eq ω htop]
  have hm_exp : Measurable (fun ω ↦ ENNReal.ofReal (expNegDiscount α (τz ω))) :=
    ENNReal.measurable_ofReal.comp
      ((isStoppingTime_measurable_expNegDiscount hτz α).mono hτz.measurableSpace_le le_rfl)
  rw [h_eq, hae_val, lintegral_mul_const (greenMeasure P X α z H) hm_exp]
  congr 1
  have hint : Integrable (fun ω ↦ expNegDiscount α (τz ω)) (P x) :=
    Integrable.of_bound
      ((isStoppingTime_measurable_expNegDiscount hτz α).mono
        hτz.measurableSpace_le le_rfl).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (expNegDiscount_nonneg α _)]
        exact expNegDiscount_le_one hα.le _)
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω ↦ expNegDiscount_nonneg α _)).symm

/-- **Lemma 3.1 (`\label{lem:Gsaltos}`, `ℝ≥0∞` form on `{y < z}`)**: specialization to
`∀ y ∈ H, y < z` matching the exact printed statement at lines 574–575. -/
theorem greenMeasure_apply_eq_mul_of_lt (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α) {z x : ℝ} (hzx : z < x)
    {H : Set ℝ} (hH : MeasurableSet H) (hHz : ∀ y ∈ H, y < z) :
    greenMeasure P X α x H =
      ENNReal.ofReal (∫ ω, expNegDiscount α (hittingAfter X {z} 0 ω) ∂(P x)) *
        greenMeasure P X α z H :=
  hM.greenMeasure_apply_eq_mul_of_le hJ hα hzx hH fun y hy ↦ (hHz y hy).le

/-- **Lemma 3.1 (`\label{lem:Gsaltos}`, real-valued form on `{y ≤ z}`)**: for `z < x` and Borel
`H` with `∀ y ∈ H, y ≤ z`, `G_α(x, H) = E_x[e^{-α τ_{z}}] * G_α(z, H)`. -/
theorem greenMeasure_real_eq_mul_of_le (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α) {z x : ℝ} (hzx : z < x)
    {H : Set ℝ} (hH : MeasurableSet H) (hHz : ∀ y ∈ H, y ≤ z) :
    (greenMeasure P X α x).real H =
      (∫ ω, expNegDiscount α (hittingAfter X {z} 0 ω) ∂(P x)) *
        (greenMeasure P X α z).real H := by
  have := hM.isProbabilityMeasure x
  have _ := hM.isFiniteMeasure_greenMeasure hα z
  have h1 := hM.greenMeasure_apply_eq_mul_of_le hJ hα hzx hH hHz
  simp only [Measure.real_def]
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (integral_nonneg fun ω ↦ expNegDiscount_nonneg α _)]

/-- **Lemma 3.1 (`\label{lem:Gsaltos}`, real-valued form on `{y < z}`)**: for `z < x` and Borel
`H` with `∀ y ∈ H, y < z`, `G_α(x, H) = E_x[e^{-α τ_{z}}] * G_α(z, H)`. -/
theorem greenMeasure_real_eq_mul_of_lt (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α) {z x : ℝ} (hzx : z < x)
    {H : Set ℝ} (hH : MeasurableSet H) (hHz : ∀ y ∈ H, y < z) :
    (greenMeasure P X α x).real H =
      (∫ ω, expNegDiscount α (hittingAfter X {z} 0 ω) ∂(P x)) *
        (greenMeasure P X α z).real H :=
  hM.greenMeasure_real_eq_mul_of_le hJ hα hzx hH fun y hy ↦ (hHz y hy).le

/-! ### 4. Lemma 3.2 (`\label{lem:hunt}`, lines 608–643) -/

/-- **`\eqref{eq:hip}` (line 627)**: if `g xStar = ∫ y, f y ∂(greenMeasure P X α xStar)` and
`g xStar = ∫ y in Ici xStar, f y ∂(greenMeasure P X α xStar)`, then
`∫ y in Iio xStar, f y ∂(greenMeasure P X α xStar) = 0`. -/
theorem setIntegral_Iio_greenMeasure_eq_zero
    (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (α : ℝ) {f g : ℝ → ℝ} {xStar : ℝ}
    (hint : Integrable f (greenMeasure P X α xStar))
    (hg : g xStar = ∫ y, f y ∂(greenMeasure P X α xStar))
    (hroot : g xStar = ∫ y in Ici xStar, f y ∂(greenMeasure P X α xStar)) :
    ∫ y in Iio xStar, f y ∂(greenMeasure P X α xStar) = 0 := by
  have hsplit : (∫ y, f y ∂(greenMeasure P X α xStar)) =
      (∫ y in Iio xStar, f y ∂(greenMeasure P X α xStar)) +
        ∫ y in Ici xStar, f y ∂(greenMeasure P X α xStar) := by
    have hunion : Iio xStar ∪ Ici xStar = univ := Iio_union_Ici
    have hdisj : Disjoint (Iio xStar) (Ici xStar) := Iio_disjoint_Ici le_rfl
    have heq := setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn
    rwa [hunion, setIntegral_univ] at heq
  linarith

/-- **Lemma 3.2 (`\label{lem:hunt}`)**: for a standard Markov process without negative jumps, if
`g x = ∫ y, f y ∂(greenMeasure P X α x)` for all `x` and
`g xStar = ∫ y in Ici xStar, f y ∂(greenMeasure P X α xStar)`, then for all `x > xStar`,
`g x = ∫ y in Ici xStar, f y ∂(greenMeasure P X α x)`. -/
theorem eq_setIntegral_Ici_greenMeasure_of_lt (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α) {f g : ℝ → ℝ} {xStar : ℝ}
    (hint : ∀ x : ℝ, Integrable f (greenMeasure P X α x))
    (hg : ∀ x : ℝ, g x = ∫ y, f y ∂(greenMeasure P X α x))
    (hroot : g xStar = ∫ y in Ici xStar, f y ∂(greenMeasure P X α xStar))
    {x : ℝ} (hx : xStar < x) :
    g x = ∫ y in Ici xStar, f y ∂(greenMeasure P X α x) := by
  have h_hip : ∫ y in Iio xStar, f y ∂(greenMeasure P X α xStar) = 0 :=
    setIntegral_Iio_greenMeasure_eq_zero P X α (hint xStar) (hg xStar) hroot
  have hsplit : (∫ y, f y ∂(greenMeasure P X α x)) =
      (∫ y in Iio xStar, f y ∂(greenMeasure P X α x)) +
        ∫ y in Ici xStar, f y ∂(greenMeasure P X α x) := by
    have heq := setIntegral_union (s := Iio xStar) (t := Ici xStar)
      (Iio_disjoint_Ici le_rfl) measurableSet_Ici (hint x).integrableOn (hint x).integrableOn
    rwa [Iio_union_Ici, setIntegral_univ] at heq
  let c : ℝ := ∫ ω, expNegDiscount α (hittingAfter X {xStar} 0 ω) ∂(P x)
  have hc_nn : 0 ≤ c := integral_nonneg fun ω ↦ expNegDiscount_nonneg α _
  have h_restrict_eq : (greenMeasure P X α x).restrict (Iio xStar) =
      ENNReal.ofReal c • (greenMeasure P X α xStar).restrict (Iio xStar) := by
    refine Measure.ext fun H hH ↦ ?_
    simp only [Measure.restrict_apply hH, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact hM.greenMeasure_apply_eq_mul_of_lt hJ hα hx (hH.inter measurableSet_Iio)
      fun _ hy ↦ hy.2
  have h_Iio_zero : ∫ y in Iio xStar, f y ∂(greenMeasure P X α x) = 0 := by
    rw [h_restrict_eq, integral_smul_measure, ENNReal.toReal_ofReal hc_nn, h_hip, smul_zero]
  rw [hg x, hsplit, h_Iio_zero, zero_add]

/-- **Lemma 3.2 (`\label{lem:hunt}`, `x ≥ x*` form)**: combining `x = x*` (`hroot`) and `x > x*`. -/
theorem eq_setIntegral_Ici_greenMeasure_of_le (hM : IsStandardMarkovProcess ℱ P X)
    (hJ : HasNoNegativeJumps X) {α : ℝ} (hα : 0 < α) {f g : ℝ → ℝ} {xStar : ℝ}
    (hint : ∀ x : ℝ, Integrable f (greenMeasure P X α x))
    (hg : ∀ x : ℝ, g x = ∫ y, f y ∂(greenMeasure P X α x))
    (hroot : g xStar = ∫ y in Ici xStar, f y ∂(greenMeasure P X α xStar))
    {x : ℝ} (hx : xStar ≤ x) :
    g x = ∫ y in Ici xStar, f y ∂(greenMeasure P X α x) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact hroot
  · exact hM.eq_setIntegral_Ici_greenMeasure_of_lt hJ hα hint hg hroot hlt

end IsStandardMarkovProcess

end Papers.arxiv_2411_08796
