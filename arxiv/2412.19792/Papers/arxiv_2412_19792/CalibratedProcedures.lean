module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Balashankar, Ziteng Sun, Jonathan
   Berant, Jacob Eisenstein, Michael Collins, Adrian Hutter, Jong Lee, Chirag Nagpal, Flavien
   Prost, Aradhana Sinha, Ananda Theertha Suresh, Ahmad Beirami, "InfAlign: Inference-aware
   language model alignment", arXiv:2412.19792 (v5), https://arxiv.org/abs/2412.19792. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19792.Defs
public import Papers.arxiv_2412_19792.RewardCalibration
public import Papers.arxiv_2412_19792.KLRegularizedRL

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Calibrated Inference-Time Procedures and Model-Agnostic CTRL Guarantees (`arXiv:2412.19792v5`)

Formalizes Section 4.2 and Appendix B.7 (`thm:calibrated_procedure` and
`thm:calibrated_procedure_extended`, `ctrl_new.tex:137-152`, `app_proof.tex:140-196`) of
Balashankar et al., *InfAlign: Inference-aware language model alignment* (`arXiv:2412.19792v5`):

## Main definitions

- `Papers.arxiv_2412_19792.ctrlPartition`: partition function `∫ u in 0..1, exp (Φ u / β)`.
- `Papers.arxiv_2412_19792.ctrlTiltedCDF`: tilted calibrated-reward CDF `F_{Φ, β}(u)`.
- `Papers.arxiv_2412_19792.ctrlKLDivFormula`: closed-form KL divergence formula for CTRL.
- `Papers.arxiv_2412_19792.ctrlWinRateFormula`: closed-form inference-time win rate formula
  for a calibrated procedure `g` and reward transformation `Φ`.
- `Papers.arxiv_2412_19792.ctrlPolicy`: the CTRL-aligned Gibbs policy
  `gibbsPolicy μ_ref (fun x' y ↦ Φ (calibratedReward r μ_ref x' y)) β x`.

## Main results

- `Papers.arxiv_2412_19792.map_calibratedReward_ctrlPolicy`: pushforward law of
  `calibratedReward r μ_ref x` under `ctrlPolicy`.
- `Papers.arxiv_2412_19792.calibratedReward_ctrlPolicy_eq_ctrlTiltedCDF`:
  `C_{r, ctrlPolicy}(x, y) = F_{Φ, β}(C_{r, μ_ref}(x, y))`.
- `Papers.arxiv_2412_19792.integral_exp_mul_g_comp_ctrlTiltedCDF`: probability integral
  transform identity `∫ u in 0..1, exp (Φ u / β) * g (F_{Φ, β}(u)) = Z * ∫ u in 0..1, g u`.
- `Papers.arxiv_2412_19792.klDiv_ctrlPolicy_eq`: exact KL divergence formula for `ctrlPolicy`.
- `Papers.arxiv_2412_19792.thm_calibrated_procedure_extended`: exact model-independent
  formulas for `inferenceWinRate` and `(klDiv ...).toReal` (`thm:calibrated_procedure_extended`).
- `Papers.arxiv_2412_19792.thm_calibrated_procedure_model_agnostic`: equality of win rate and
  KL divergence across any two continuous language models (`thm:calibrated_procedure`).

All results in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_19792

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

section Definitions

variable {X Y : Type*} [MeasurableSpace Y]

/-- Partition function `Z_{Φ, β} = ∫ u in (0 : ℝ)..1, Real.exp (Φ u / β)` of the CTRL tilted
uniform distribution (`ctrl_new.tex:203`, `app_proof.tex:147`). -/
noncomputable def ctrlPartition (Φ : ℝ → ℝ) (β : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.exp (Φ u / β)

theorem ctrlPartition_def (Φ : ℝ → ℝ) (β : ℝ) :
    ctrlPartition Φ β = ∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) := by
  rfl

/-- Tilted cumulative distribution function
`F_{Φ, β}(u) = (∫ t in (0 : ℝ)..u, Real.exp (Φ t / β)) / ctrlPartition Φ β`
(`ctrl_new.tex:203`, `app_proof.tex:147`). -/
noncomputable def ctrlTiltedCDF (Φ : ℝ → ℝ) (β u : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..u, Real.exp (Φ t / β)) / ctrlPartition Φ β

theorem ctrlTiltedCDF_def (Φ : ℝ → ℝ) (β u : ℝ) :
    ctrlTiltedCDF Φ β u = (∫ t in (0 : ℝ)..u, Real.exp (Φ t / β)) / ctrlPartition Φ β := by
  rfl

/-- Closed-form KL divergence `D_KL(π^*_{R_Φ, β} ‖ π_ref)` for a CTRL-aligned policy on a
continuous language model (`ctrl_new.tex:221`, `app_proof.tex:147-148`). -/
noncomputable def ctrlKLDivFormula (Φ : ℝ → ℝ) (β : ℝ) : ℝ :=
  (1 / β) * ((∫ u in (0 : ℝ)..1, Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β) -
    Real.log (ctrlPartition Φ β)

theorem ctrlKLDivFormula_def (Φ : ℝ → ℝ) (β : ℝ) :
    ctrlKLDivFormula Φ β =
      (1 / β) * ((∫ u in (0 : ℝ)..1, Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β) -
        Real.log (ctrlPartition Φ β) := by
  rfl

/-- Closed-form inference-time win rate `W^P_r(π^*_{R_Φ, β} ≻ π_ref | x)` for a calibrated
inference-time procedure with mapping function `g` (`app_proof.tex:146`). -/
noncomputable def ctrlWinRateFormula (g Φ : ℝ → ℝ) (β : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..1,
      Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u) * (∫ t in (0 : ℝ)..u, g t)) /
    ((∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) *
      (∫ u in (0 : ℝ)..1, g u))

theorem ctrlWinRateFormula_def (g Φ : ℝ → ℝ) (β : ℝ) :
    ctrlWinRateFormula g Φ β =
      (∫ u in (0 : ℝ)..1,
          Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u) * (∫ t in (0 : ℝ)..u, g t)) /
        ((∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) *
          (∫ u in (0 : ℝ)..1, g u)) := by
  rfl

/-- The CTRL-aligned Gibbs policy `π^*_{R_Φ, β}(· | x)` obtained by solving KL-regularized RL
with transformed reward `Φ (C_{r, μ_ref}(x, y))` (`ctrl_new.tex:28-30`). -/
noncomputable def ctrlPolicy (μ_ref : Measure Y) (Φ : ℝ → ℝ) (r : X → Y → ℝ)
    (β : ℝ) (x : X) : Measure Y :=
  gibbsPolicy μ_ref (fun x' y ↦ Φ (calibratedReward r μ_ref x' y)) β x

theorem ctrlPolicy_def (μ_ref : Measure Y) (Φ : ℝ → ℝ) (r : X → Y → ℝ) (β : ℝ) (x : X) :
    ctrlPolicy μ_ref Φ r β x =
      gibbsPolicy μ_ref (fun x' y ↦ Φ (calibratedReward r μ_ref x' y)) β x := by
  rfl

/-- `ctrlPolicy` coincides with the Gibbs policy under `ctrlTransformedReward`. -/
theorem ctrlPolicy_eq_gibbsPolicy_ctrlTransformedReward (π_ref : X → Measure Y)
    (Φ : ℝ → ℝ) (r : X → Y → ℝ) (β : ℝ) (x : X) :
    ctrlPolicy (π_ref x) Φ r β x =
      gibbsPolicy (π_ref x) (ctrlTransformedReward Φ r π_ref) β x := by
  rw [ctrlPolicy_def, gibbsPolicy_def, gibbsPolicy_def]
  have hZ : gibbsPartition (π_ref x) (fun x' y ↦ Φ (calibratedReward r (π_ref x) x' y)) β x =
      gibbsPartition (π_ref x) (ctrlTransformedReward Φ r π_ref) β x := by
    rw [gibbsPartition_def, gibbsPartition_def]
    simp_rw [ctrlTransformedReward_def]
  simp_rw [ctrlTransformedReward_def, hZ]

end Definitions

section BasicTiltedProperties

/-- Positivity of the CTRL partition function `ctrlPartition Φ β`. -/
theorem ctrlPartition_pos {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    0 < ctrlPartition Φ β := by
  rw [ctrlPartition_def, intervalIntegral.integral_of_le zero_le_one]
  have hnn : 0 ≤ ∫ u in Set.Ioc (0 : ℝ) 1, Real.exp (Φ u / β) :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hae : (fun u ↦ Real.exp (Φ u / β)) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hexp).mp h0.symm
  have hnull : volume.restrict (Set.Ioc (0 : ℝ) 1) Set.univ = 0 := by
    have hsub : Set.univ ⊆ {u | Real.exp (Φ u / β) ≠ 0} := fun u _ ↦ (Real.exp_pos _).ne'
    have h0' : volume.restrict (Set.Ioc (0 : ℝ) 1) {u | Real.exp (Φ u / β) ≠ 0} = 0 :=
      ae_iff.mp hae
    exact measure_mono_null hsub h0'
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at hnull
  norm_num at hnull

@[simp]
theorem ctrlTiltedCDF_zero (Φ : ℝ → ℝ) (β : ℝ) : ctrlTiltedCDF Φ β 0 = 0 := by
  simp [ctrlTiltedCDF_def]

theorem ctrlTiltedCDF_one {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    ctrlTiltedCDF Φ β 1 = 1 := by
  rw [ctrlTiltedCDF_def, ← ctrlPartition_def]
  exact div_self (ctrlPartition_pos hexp).ne'

theorem ctrlTiltedCDF_nonneg {Φ : ℝ → ℝ} {β u : ℝ}
    (hexp : IntegrableOn (fun t ↦ Real.exp (Φ t / β)) (Set.Ioc (0 : ℝ) 1))
    (hu : 0 ≤ u) :
    0 ≤ ctrlTiltedCDF Φ β u := by
  rw [ctrlTiltedCDF_def]
  refine div_nonneg ?_ (ctrlPartition_pos hexp).le
  rw [intervalIntegral.integral_of_le hu]
  exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le

theorem ctrlTiltedCDF_le_one {Φ : ℝ → ℝ} {β u : ℝ}
    (hexp : IntegrableOn (fun t ↦ Real.exp (Φ t / β)) (Set.Ioc (0 : ℝ) 1))
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ctrlTiltedCDF Φ β u ≤ 1 := by
  have hpos := ctrlPartition_pos hexp
  rw [ctrlTiltedCDF_def, div_le_one hpos, ctrlPartition_def,
    intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_set hexp (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
  exact Eventually.of_forall (Set.Ioc_subset_Ioc_right hu.2)

theorem ctrlTiltedCDF_mem_Icc {Φ : ℝ → ℝ} {β u : ℝ}
    (hexp : IntegrableOn (fun t ↦ Real.exp (Φ t / β)) (Set.Ioc (0 : ℝ) 1))
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ctrlTiltedCDF Φ β u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ctrlTiltedCDF_nonneg hexp hu.1, ctrlTiltedCDF_le_one hexp hu⟩

theorem monotoneOn_ctrlTiltedCDF {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun t ↦ Real.exp (Φ t / β)) (Set.Ioc (0 : ℝ) 1)) :
    MonotoneOn (ctrlTiltedCDF Φ β) (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  have hpos := ctrlPartition_pos hexp
  rw [ctrlTiltedCDF_def, ctrlTiltedCDF_def, div_le_div_iff_of_pos_right hpos,
    intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hv.1]
  have hvint : IntegrableOn (fun t ↦ Real.exp (Φ t / β)) (Set.Ioc 0 v) :=
    hexp.mono_set (Set.Ioc_subset_Ioc_right hv.2)
  exact setIntegral_mono_set hvint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Eventually.of_forall (Set.Ioc_subset_Ioc_right huv))

private noncomputable def clampedTiltedCDF (Φ : ℝ → ℝ) (β u : ℝ) : ℝ :=
  ctrlTiltedCDF Φ β (max 0 (min 1 u))

private lemma clampedTiltedCDF_eq_of_mem_Icc {Φ : ℝ → ℝ} {β u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    clampedTiltedCDF Φ β u = ctrlTiltedCDF Φ β u := by
  simp [clampedTiltedCDF, min_eq_right hu.2, max_eq_right hu.1]

private lemma monotone_clampedTiltedCDF {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun t ↦ Real.exp (Φ t / β)) (Set.Ioc (0 : ℝ) 1)) :
    Monotone (clampedTiltedCDF Φ β) := by
  intro u v huv
  refine monotoneOn_ctrlTiltedCDF hexp ?_ ?_ ?_
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact max_le_max_left 0 (min_le_min_left 1 huv)

private lemma measurable_clampedTiltedCDF {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun t ↦ Real.exp (Φ t / β)) (Set.Ioc (0 : ℝ) 1)) :
    Measurable (clampedTiltedCDF Φ β) :=
  (monotone_clampedTiltedCDF hexp).measurable

private noncomputable def clampedGIntegral (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(max 0 (min 1 u)), g t

private lemma clampedGIntegral_eq_of_mem_Icc (g : ℝ → ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    clampedGIntegral g u = ∫ t in (0 : ℝ)..u, g t := by
  simp [clampedGIntegral, min_eq_right hu.2, max_eq_right hu.1]

private lemma monotone_clampedGIntegral {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u)
    (hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) 1)) :
    Monotone (clampedGIntegral g) := by
  intro u v huv
  let cu := max 0 (min 1 u)
  let cv := max 0 (min 1 v)
  have hcu : cu ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcv : cv ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcuv : cu ≤ cv := max_le_max_left 0 (min_le_min_left 1 huv)
  change ∫ t in (0 : ℝ)..cu, g t ≤ ∫ t in (0 : ℝ)..cv, g t
  rw [intervalIntegral.integral_of_le hcu.1, intervalIntegral.integral_of_le hcv.1]
  have hintv : IntegrableOn g (Set.Ioc 0 cv) := hg_int.mono_set (Set.Ioc_subset_Ioc_right hcv.2)
  refine setIntegral_mono_set hintv ?_ (Eventually.of_forall (Set.Ioc_subset_Ioc_right hcuv))
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
  exact hg_nonneg t ⟨ht.1.le, ht.2.trans hcv.2⟩

private lemma measurable_clampedGIntegral {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u)
    (hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) 1)) :
    Measurable (clampedGIntegral g) :=
  (monotone_clampedGIntegral hg_nonneg hg_int).measurable

end BasicTiltedProperties

section MeasureHelpers

private lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {U : α → β} (hU : Measurable U) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (fun x ↦ w (U x))).map U = (μ.map U).withDensity w := by
  ext s hs
  rw [Measure.map_apply hU hs, withDensity_apply _ (hU hs), withDensity_apply _ hs,
    ← lintegral_indicator (hU hs), ← lintegral_indicator hs]
  have hind : (U ⁻¹' s).indicator (fun x ↦ w (U x)) = fun x ↦ s.indicator w (U x) := by
    ext x
    by_cases hx : U x ∈ s <;> simp [Set.indicator, hx]
  rw [hind, lintegral_map (hw.indicator hs) hU]

private lemma measure_Ioc_eq_zero_of_cdf_le {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {t₀ t : ℝ} (ht : t₀ ≤ t) (hcdf : cdf Q t ≤ cdf Q t₀) :
    Q (Set.Ioc t₀ t) = 0 := by
  have hunion : Set.Iic t = Set.Iic t₀ ∪ Set.Ioc t₀ t := by
    ext z
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hz
      rcases le_or_gt z t₀ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hz⟩
    · rintro (hz | ⟨_, hz⟩)
      · exact hz.trans ht
      · exact hz
  have hdisj : Disjoint (Set.Iic t₀) (Set.Ioc t₀ t) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact hz2.1.not_ge hz1
  have hreal : Q.real (Set.Iic t) = Q.real (Set.Iic t₀) + Q.real (Set.Ioc t₀ t) := by
    rw [hunion, measureReal_union hdisj measurableSet_Ioc]
  rw [← cdf_eq_real, ← cdf_eq_real] at hreal
  have h0 : Q.real (Set.Ioc t₀ t) = 0 := le_antisymm (by linarith) measureReal_nonneg
  rw [measureReal_def] at h0
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top Q _)

private lemma measure_plateau_tail_eq_zero {Q : Measure ℝ} [IsProbabilityMeasure Q] (t₀ : ℝ) :
    Q {t : ℝ | t₀ < t ∧ cdf Q t ≤ cdf Q t₀} = 0 := by
  let S : Set ℝ := {t : ℝ | t₀ < t ∧ cdf Q t ≤ cdf Q t₀}
  change Q S = 0
  by_cases hmax : ∃ m ∈ S, ∀ t ∈ S, t ≤ m
  · obtain ⟨m, hm, hle⟩ := hmax
    have hsub : S ⊆ Set.Ioc t₀ m := fun t ht ↦ ⟨ht.1, hle t ht⟩
    exact measure_mono_null hsub (measure_Ioc_eq_zero_of_cdf_le hm.1.le hm.2)
  · have hsub : S ⊆ ⋃ q : {q : ℚ // (q : ℝ) ∈ S}, Set.Ioc t₀ (q : ℝ) := by
      intro t ht
      have hnot : ¬ ∀ t' ∈ S, t' ≤ t := fun h ↦ hmax ⟨t, ht, h⟩
      push Not at hnot
      obtain ⟨t', ht', htt'⟩ := hnot
      obtain ⟨q, htq, hqt'⟩ := exists_rat_btwn htt'
      have hqS : (q : ℝ) ∈ S :=
        ⟨ht.1.trans htq, (monotone_cdf Q hqt'.le).trans ht'.2⟩
      exact Set.mem_iUnion.mpr ⟨⟨q, hqS⟩, ⟨ht.1, htq.le⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q ↦ ?_)
    exact measure_Ioc_eq_zero_of_cdf_le q.2.1.le q.2.2

private lemma isContinuousPolicy_of_ac {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ ν : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) :
    IsContinuousPolicy r ν x := by
  obtain ⟨_, hr, hnull⟩ := (isContinuousPolicy_iff r μ x).mp hc
  rw [isContinuousPolicy_iff]
  refine ⟨inferInstance, hr, ⟨fun t ↦ ?_⟩⟩
  rw [Measure.map_apply hr (measurableSet_singleton t)]
  refine hνμ ?_
  rw [← Measure.map_apply hr (measurableSet_singleton t)]
  exact measure_singleton t

private lemma calibratedReward_eq_measureReal_le_of_ac {X Y : Type*} [MeasurableSpace Y]
    {r : X → Y → ℝ} {μ ν : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (y : Y) :
    calibratedReward r ν x y =
      ν.real {z | calibratedReward r μ x z ≤ calibratedReward r μ x y} := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hcν := isContinuousPolicy_of_ac hc hνμ
  have hcdf := calibratedReward_eq_cdf_of_continuous hcν y
  rw [cdf_eq_real, map_measureReal_apply hr measurableSet_Iic] at hcdf
  let A : Set Y := {z | r x z ≤ r x y}
  let B : Set Y := {z | calibratedReward r μ x z ≤ calibratedReward r μ x y}
  have hAB : A ⊆ B := fun z hz ↦ calibratedReward_monotone hr μ hz
  have hBA_null : ν (B \ A) = 0 := by
    let S : Set ℝ := {t : ℝ | r x y < t ∧ cdf (μ.map (r x)) t ≤ cdf (μ.map (r x)) (r x y)}
    have hBA_eq : B \ A = (r x) ⁻¹' S := by
      ext z
      simp only [Set.mem_sdiff, B, A, Set.mem_ofPred_eq, not_le, Set.mem_preimage, S]
      rw [← calibratedReward_eq_cdf_of_continuous hc z,
        ← calibratedReward_eq_cdf_of_continuous hc y, and_comm]
    have hS_meas : MeasurableSet S :=
      measurableSet_Ioi.inter ((cdf (μ.map (r x))).mono.measurable measurableSet_Iic)
    have hμ_null : μ (B \ A) = 0 := by
      rw [hBA_eq, ← Measure.map_apply hr hS_meas]
      exact measure_plateau_tail_eq_zero (r x y)
    exact hνμ hμ_null
  have hν_eq : ν A = ν B := by
    refine le_antisymm (measure_mono hAB) ?_
    have hsub : B ⊆ A ∪ (B \ A) := fun z hz ↦ by
      by_cases hza : z ∈ A
      · exact Or.inl hza
      · exact Or.inr ⟨hz, hza⟩
    calc
      ν B ≤ ν (A ∪ (B \ A)) := measure_mono hsub
      _ ≤ ν A + ν (B \ A) := measure_union_le _ _
      _ = ν A := by rw [hBA_null, add_zero]
  rw [hcdf]
  change ν.real A = ν.real B
  simp [Measure.real, hν_eq]

private lemma ae_mem_Ioc_uniformMeasure_01 :
    ∀ᵐ u ∂(TauCeti.Probability.uniformMeasure 0 1), u ∈ Set.Ioc (0 : ℝ) 1 :=
  TauCeti.Probability.ae_mem_Ioc_uniformMeasure

private lemma uniformMeasure_01_eq_volume_restrict :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  simp

private lemma isContinuousPolicy_uniformMeasure_id :
    IsContinuousPolicy (fun (_ : Unit) (u : ℝ) ↦ u)
      (TauCeti.Probability.uniformMeasure 0 1) () := by
  rw [isContinuousPolicy_iff]
  refine ⟨inferInstance, measurable_id, ⟨fun t ↦ ?_⟩⟩
  rw [Measure.map_id', TauCeti.Probability.uniformMeasure_apply]
  exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_left (measure_singleton t))

private lemma measurable_tiltedDensity {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (β : ℝ) :
    Measurable (fun u ↦ Real.exp (Φ u / β) / ctrlPartition Φ β) :=
  ((hΦ.div_const β).exp).div_const _

private lemma ae_nonneg_tiltedDensity {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    0 ≤ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      (fun u ↦ Real.exp (Φ u / β) / ctrlPartition Φ β) :=
  Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le (ctrlPartition_pos hexp).le

end MeasureHelpers

section CTRLPolicyAndKL

variable {X Y : Type*} [MeasurableSpace Y]

/-- Under a continuous policy `μ_ref`, the Gibbs partition function of `Φ ∘ C_{r, μ_ref}` equals
`ctrlPartition Φ β` (`app_proof.tex:161`). -/
theorem gibbsPartition_ctrl_eq {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (β : ℝ) :
    gibbsPartition μ_ref (fun x' y ↦ Φ (calibratedReward r μ_ref x' y)) β x =
      ctrlPartition Φ β := by
  rw [gibbsPartition_def, ctrlPartition_def]
  exact integral_comp_calibratedReward_eq hc ((hΦ.div_const β).exp)

/-- Integrability of `exp (Φ (C_{r, μ_ref}(x, y)) / β)` under `μ_ref`. -/
theorem integrable_exp_ctrl {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    Integrable (fun y ↦ Real.exp (Φ (calibratedReward r μ_ref x y) / β)) μ_ref :=
  (integrable_comp_calibratedReward_iff hc ((hΦ.div_const β).exp)).mpr hexp

/-- The CTRL policy `ctrlPolicy μ_ref Φ r β x` is a probability measure. -/
theorem isProbabilityMeasure_ctrlPolicy {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    IsProbabilityMeasure (ctrlPolicy μ_ref Φ r β x) := by
  obtain ⟨_, _, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  rw [ctrlPolicy_def]
  exact isProbabilityMeasure_gibbsPolicy (integrable_exp_ctrl hc hΦ hexp)

/-- The CTRL policy is absolutely continuous with respect to the base policy `μ_ref`. -/
theorem ctrlPolicy_absolutelyContinuous {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    ctrlPolicy μ_ref Φ r β x ≪ μ_ref := by
  obtain ⟨_, _, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  rw [ctrlPolicy_def]
  exact gibbsPolicy_absolutelyContinuous (integrable_exp_ctrl hc hΦ hexp)

/-- The CTRL policy preserves continuity (`IsContinuousPolicy`) of the language model. -/
theorem isContinuousPolicy_ctrlPolicy {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    IsContinuousPolicy r (ctrlPolicy μ_ref Φ r β x) x := by
  have := isProbabilityMeasure_ctrlPolicy hc hΦ hexp
  exact isContinuousPolicy_of_ac hc (ctrlPolicy_absolutelyContinuous hc hΦ hexp)

/-- Pushforward distribution of the base calibrated reward `C_{r, μ_ref}(x, ·)` under `ctrlPolicy`
(`app_proof.tex:161`). -/
theorem map_calibratedReward_ctrlPolicy {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    (ctrlPolicy μ_ref Φ r β x).map (calibratedReward r μ_ref x) =
      (TauCeti.Probability.uniformMeasure 0 1).withDensity
        (fun u ↦ ENNReal.ofReal (Real.exp (Φ u / β) / ctrlPartition Φ β)) := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  have hZ : 0 < gibbsPartition μ_ref (fun x' y ↦ Φ (calibratedReward r μ_ref x' y)) β x := by
    rw [gibbsPartition_ctrl_eq hc hΦ β]
    exact ctrlPartition_pos hexp
  rw [ctrlPolicy_def, gibbsPolicy_eq_withDensity hZ, gibbsPartition_ctrl_eq hc hΦ β]
  have hU : Measurable (calibratedReward r μ_ref x) := measurable_calibratedReward hr μ_ref
  have hw : Measurable (fun u ↦ ENNReal.ofReal (Real.exp (Φ u / β) / ctrlPartition Φ β)) :=
    (((hΦ.div_const β).exp).div_const _).ennreal_ofReal
  rw [map_withDensity_comp hU hw, lem_reward_uniform hc]

/-- Tail probability of `C_{r, μ_ref}(x, ·)` under `ctrlPolicy` equals `ctrlTiltedCDF`
(`app_proof.tex:180`). -/
theorem measureReal_calibratedReward_le_ctrlPolicy {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (ctrlPolicy μ_ref Φ r β x).real {z | calibratedReward r μ_ref x z ≤ u} =
      ctrlTiltedCDF Φ β u := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  have hU : Measurable (calibratedReward r μ_ref x) := measurable_calibratedReward hr μ_ref
  have hpre : {z | calibratedReward r μ_ref x z ≤ u} =
      (calibratedReward r μ_ref x) ⁻¹' Set.Iic u := rfl
  rw [hpre, ← map_measureReal_apply hU measurableSet_Iic,
    map_calibratedReward_ctrlPolicy hc hΦ hexp]
  let w : ℝ → ℝ := fun t ↦ Real.exp (Φ t / β) / ctrlPartition Φ β
  have hw_nn : 0 ≤ᵐ[(TauCeti.Probability.uniformMeasure 0 1).restrict (Set.Iic u)] w :=
    Eventually.of_forall fun t ↦ div_nonneg (Real.exp_pos _).le (ctrlPartition_pos hexp).le
  have hw_int : IntegrableOn w (Set.Iic u) (TauCeti.Probability.uniformMeasure 0 1) := by
    refine (TauCeti.Probability.integrable_uniformMeasure ?_).integrableOn
    exact hexp.div_const _
  have hwd_real :
      ((TauCeti.Probability.uniformMeasure 0 1).withDensity
          (fun t ↦ ENNReal.ofReal (w t))).real (Set.Iic u) =
        ∫ t in Set.Iic u, w t ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    rw [Measure.real, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nn,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦
        div_nonneg (Real.exp_pos _).le (ctrlPartition_pos hexp).le)]
  rw [hwd_real, uniformMeasure_01_eq_volume_restrict, Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic u ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) u := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨ht1, ht0, _⟩ ↦ ⟨ht0, ht1⟩, fun ⟨ht0, ht1⟩ ↦ ⟨ht1, ht0, ht1.trans hu.2⟩⟩
  rw [hinter, ← intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_div,
    ctrlTiltedCDF_def]

/-- Exact calibrated reward formula under the CTRL-aligned policy (`app_proof.tex:180`):
`C_{r, ctrlPolicy}(x, y) = F_{Φ, β}(C_{r, μ_ref}(x, y))`. -/
theorem calibratedReward_ctrlPolicy_eq_ctrlTiltedCDF {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) (y : Y) :
    calibratedReward r (ctrlPolicy μ_ref Φ r β x) x y =
      ctrlTiltedCDF Φ β (calibratedReward r μ_ref x y) := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  have := isProbabilityMeasure_ctrlPolicy hc hΦ hexp
  have hac := ctrlPolicy_absolutelyContinuous hc hΦ hexp
  rw [calibratedReward_eq_measureReal_le_of_ac hc hac y]
  exact measureReal_calibratedReward_le_ctrlPolicy hc hΦ hexp
    (calibratedReward_mem_Icc hr μ_ref y)

/-- Integrability of `Φ (C_{r, μ_ref}(x, y))` under `ctrlPolicy`. -/
theorem integrable_transformedReward_ctrlPolicy {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    Integrable (fun y ↦ Φ (calibratedReward r μ_ref x y)) (ctrlPolicy μ_ref Φ r β x) := by
  obtain ⟨hprob, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  have hU : Measurable (calibratedReward r μ_ref x) := measurable_calibratedReward hr μ_ref
  change Integrable (Φ ∘ calibratedReward r μ_ref x) (ctrlPolicy μ_ref Φ r β x)
  rw [← integrable_map_measure hΦ.aestronglyMeasurable hU.aemeasurable,
    map_calibratedReward_ctrlPolicy hc hΦ hexp,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_tiltedDensity hΦ β).aemeasurable (ae_nonneg_tiltedDensity hexp)]
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  have hfun : (fun u ↦ (Real.exp (Φ u / β) / ctrlPartition Φ β) • Φ u) =
      fun u ↦ (ctrlPartition Φ β)⁻¹ * (Φ u * Real.exp (Φ u / β)) := by
    ext u
    rw [smul_eq_mul]
    ring
  rw [hfun]
  exact hΦexp.const_mul _

/-- `ctrlPolicy` is a maximizer of the KL-regularized RL objective for `ctrlTransformedReward`. -/
theorem isKLRegRLMaximizer_ctrlPolicy {π_ref : X → Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r (π_ref x) x) {Φ : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    IsKLRegRLMaximizer (π_ref x) (ctrlTransformedReward Φ r π_ref) β x
      (ctrlPolicy (π_ref x) Φ r β x) := by
  obtain ⟨_, _, _⟩ := (isContinuousPolicy_iff r (π_ref x) x).mp hc
  have hexp' : Integrable (fun y ↦ Real.exp (ctrlTransformedReward Φ r π_ref x y / β))
      (π_ref x) := by
    simpa [ctrlTransformedReward_def] using integrable_exp_ctrl hc hΦ hexp
  have hfun : ctrlTransformedReward Φ r π_ref x =
      fun y ↦ Φ (calibratedReward r (π_ref x) x y) := by
    ext y
    exact ctrlTransformedReward_def Φ r π_ref x y
  have hint' : Integrable (ctrlTransformedReward Φ r π_ref x)
      (gibbsPolicy (π_ref x) (ctrlTransformedReward Φ r π_ref) β x) := by
    rw [hfun, ← ctrlPolicy_eq_gibbsPolicy_ctrlTransformedReward]
    exact integrable_transformedReward_ctrlPolicy hc hΦ hexp hΦexp
  rw [ctrlPolicy_eq_gibbsPolicy_ctrlTransformedReward]
  exact klRegRL_gibbs_maximizer hβ hexp' hint'

/-- Any KL-regularized RL maximizer for `ctrlTransformedReward` equals `ctrlPolicy`. -/
theorem eq_ctrlPolicy_of_isKLRegRLMaximizer {π_ref : X → Measure Y} {μStar : Measure Y}
    {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r (π_ref x) x) {Φ : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hmax : IsKLRegRLMaximizer (π_ref x) (ctrlTransformedReward Φ r π_ref) β x μStar) :
    μStar = ctrlPolicy (π_ref x) Φ r β x := by
  obtain ⟨_, _, _⟩ := (isContinuousPolicy_iff r (π_ref x) x).mp hc
  have hexp' : Integrable (fun y ↦ Real.exp (ctrlTransformedReward Φ r π_ref x y / β))
      (π_ref x) := by
    simpa [ctrlTransformedReward_def] using integrable_exp_ctrl hc hΦ hexp
  have hfun : ctrlTransformedReward Φ r π_ref x =
      fun y ↦ Φ (calibratedReward r (π_ref x) x y) := by
    ext y
    exact ctrlTransformedReward_def Φ r π_ref x y
  have hint' : Integrable (ctrlTransformedReward Φ r π_ref x)
      (gibbsPolicy (π_ref x) (ctrlTransformedReward Φ r π_ref) β x) := by
    rw [hfun, ← ctrlPolicy_eq_gibbsPolicy_ctrlTransformedReward]
    exact integrable_transformedReward_ctrlPolicy hc hΦ hexp hΦexp
  rw [ctrlPolicy_eq_gibbsPolicy_ctrlTransformedReward]
  exact klRegRL_gibbs_unique hβ hexp' hint' hmax

/-- Finiteness of `klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref`. -/
theorem klDiv_ctrlPolicy_ne_top {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref ≠ ⊤ := by
  obtain ⟨_, _, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  rw [ctrlPolicy_def]
  exact klDiv_gibbsPolicy_self_ne_top (integrable_exp_ctrl hc hΦ hexp)
    (integrable_transformedReward_ctrlPolicy hc hΦ hexp hΦexp)

/-- Exact closed-form formula for the KL divergence of the CTRL policy from `μ_ref`
(`app_proof.tex:147-148`, `167-171`). -/
theorem klDiv_ctrlPolicy_eq {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    (klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref).toReal = ctrlKLDivFormula Φ β := by
  obtain ⟨_, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  have hobj := klRegRLObj_gibbsPolicy hβ (integrable_exp_ctrl hc hΦ hexp)
    (integrable_transformedReward_ctrlPolicy hc hΦ hexp hΦexp)
  rw [← ctrlPolicy_def, gibbsPartition_ctrl_eq hc hΦ β, klRegRLObj_def] at hobj
  have hU : Measurable (calibratedReward r μ_ref x) := measurable_calibratedReward hr μ_ref
  have hint_eq : ∫ y, Φ (calibratedReward r μ_ref x y) ∂(ctrlPolicy μ_ref Φ r β x) =
      (∫ u in (0 : ℝ)..1, Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β := by
    calc
      ∫ y, Φ (calibratedReward r μ_ref x y) ∂(ctrlPolicy μ_ref Φ r β x)
        = ∫ u, Φ u ∂((ctrlPolicy μ_ref Φ r β x).map (calibratedReward r μ_ref x)) :=
            (integral_map hU.aemeasurable hΦ.aestronglyMeasurable).symm
      _ = ∫ u, (Real.exp (Φ u / β) / ctrlPartition Φ β) * Φ u
            ∂(TauCeti.Probability.uniformMeasure 0 1) := by
            rw [map_calibratedReward_ctrlPolicy hc hΦ hexp,
              TauCeti.Probability.integral_withDensity_ofReal
                (measurable_tiltedDensity hΦ β).aemeasurable (ae_nonneg_tiltedDensity hexp)]
            simp [smul_eq_mul]
      _ = ∫ u in (0 : ℝ)..1, (Real.exp (Φ u / β) / ctrlPartition Φ β) * Φ u := by
            rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
            simp
      _ = (∫ u in (0 : ℝ)..1, Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β := by
            rw [← intervalIntegral.integral_div]
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            ring
  rw [hint_eq] at hobj
  have hβ0 : β ≠ 0 := hβ.ne'
  rw [ctrlKLDivFormula_def]
  have hsub : β * (klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref).toReal =
      (∫ u in (0 : ℝ)..1, Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β -
        β * Real.log (ctrlPartition Φ β) := by
    linarith
  calc
    (klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref).toReal
      = (β * (klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref).toReal) / β := by field_simp
    _ = ((∫ u in (0 : ℝ)..1, Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β -
          β * Real.log (ctrlPartition Φ β)) / β := by rw [hsub]
    _ = (1 / β) * ((∫ u in (0 : ℝ)..1, Φ u * Real.exp (Φ u / β)) / ctrlPartition Φ β) -
          Real.log (ctrlPartition Φ β) := by
          rw [sub_div, mul_div_cancel_left₀ _ hβ0]
          ring

/-- `ENNReal`-valued KL divergence formula for the CTRL policy from `μ_ref`. -/
theorem klDiv_ctrlPolicy_eq_ofReal {μ_ref : Measure Y} {r : X → Y → ℝ} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {Φ : ℝ → ℝ} {β : ℝ}
    (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref = ENNReal.ofReal (ctrlKLDivFormula Φ β) := by
  rw [← klDiv_ctrlPolicy_eq hc hβ hΦ hexp hΦexp,
    ENNReal.ofReal_toReal (klDiv_ctrlPolicy_ne_top hc hΦ hexp hΦexp)]

end CTRLPolicyAndKL

section CalibratedProcedureIdentities

private noncomputable def tiltedUniformMeasure (Φ : ℝ → ℝ) (β : ℝ) : Measure ℝ :=
  (TauCeti.Probability.uniformMeasure 0 1).withDensity
    (fun u ↦ ENNReal.ofReal (Real.exp (Φ u / β) / ctrlPartition Φ β))

private lemma map_ctrlTiltedCDF_tiltedUniformMeasure {Φ : ℝ → ℝ} {β : ℝ}
    (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    (tiltedUniformMeasure Φ β).map (ctrlTiltedCDF Φ β) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let r₀ : Unit → ℝ → ℝ := fun _ u ↦ u
  have hc₀ : IsContinuousPolicy r₀ μ₀ () := isContinuousPolicy_uniformMeasure_id
  let ctrl₀ : Measure ℝ := ctrlPolicy μ₀ Φ r₀ β ()
  have hc_ctrl₀ : IsContinuousPolicy r₀ ctrl₀ () := isContinuousPolicy_ctrlPolicy hc₀ hΦ hexp
  have hcal₀ : ∀ᵐ u ∂ctrl₀, calibratedReward r₀ μ₀ () u = u := by
    have hac₀ : ctrl₀ ≪ μ₀ := ctrlPolicy_absolutelyContinuous hc₀ hΦ hexp
    have hmap0 : Measure.map (r₀ ()) μ₀ = μ₀ := Measure.map_id'
    filter_upwards [hac₀ ae_mem_Ioc_uniformMeasure_01] with u hu
    rw [calibratedReward_eq_cdf_of_continuous hc₀ u, hmap0,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    dsimp only [r₀]
    by_cases h1 : 1 ≤ u
    · have hu1 : u = 1 := le_antisymm hu.2 h1
      simp [hu1]
    · have hnot1 : ¬ u ≤ 0 := not_le.mpr hu.1
      simp [hnot1, h1]
  have hcal_ctrl₀ : ∀ᵐ u ∂ctrl₀, calibratedReward r₀ ctrl₀ () u = ctrlTiltedCDF Φ β u := by
    filter_upwards [hcal₀] with u hu
    rw [calibratedReward_ctrlPolicy_eq_ctrlTiltedCDF hc₀ hΦ hexp u, hu]
  have hctrl₀_eq : ctrl₀ = tiltedUniformMeasure Φ β := by
    have hmap : ctrl₀.map (calibratedReward r₀ μ₀ ()) = tiltedUniformMeasure Φ β :=
      map_calibratedReward_ctrlPolicy hc₀ hΦ hexp
    have hcomp : calibratedReward r₀ μ₀ () =ᵐ[ctrl₀] id := hcal₀
    rwa [Measure.map_congr hcomp, Measure.map_id] at hmap
  have h1 : ctrl₀.map (calibratedReward r₀ ctrl₀ ()) = μ₀ := lem_reward_uniform hc_ctrl₀
  rw [Measure.map_congr hcal_ctrl₀, hctrl₀_eq] at h1
  exact h1

private lemma aemeasurable_ctrlTiltedCDF_tiltedUniformMeasure {Φ : ℝ → ℝ} {β : ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    AEMeasurable (ctrlTiltedCDF Φ β) (tiltedUniformMeasure Φ β) := by
  have hac : tiltedUniformMeasure Φ β ≪ TauCeti.Probability.uniformMeasure 0 1 :=
    withDensity_absolutelyContinuous _ _
  have hae : clampedTiltedCDF Φ β =ᵐ[tiltedUniformMeasure Φ β] ctrlTiltedCDF Φ β := by
    filter_upwards [hac ae_mem_Ioc_uniformMeasure_01] with u hu
    exact clampedTiltedCDF_eq_of_mem_Icc ⟨hu.1.le, hu.2⟩
  exact (measurable_clampedTiltedCDF hexp).aemeasurable.congr hae

/-- Change of variables under `ctrlTiltedCDF Φ β` (`app_proof.tex:184-192`):
`∫ u in 0..1, exp (Φ u / β) * g (ctrlTiltedCDF Φ β u) = ctrlPartition Φ β * ∫ u in 0..1, g u`. -/
theorem integral_exp_mul_g_comp_ctrlTiltedCDF {g Φ : ℝ → ℝ} {β : ℝ}
    (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hg_meas : Measurable g) :
    ∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u) =
      ctrlPartition Φ β * ∫ u in (0 : ℝ)..1, g u := by
  let ν := tiltedUniformMeasure Φ β
  have hF_meas := aemeasurable_ctrlTiltedCDF_tiltedUniformMeasure hexp
  have hmap := map_ctrlTiltedCDF_tiltedUniformMeasure hΦ hexp
  have hlhs : ∫ u, g (ctrlTiltedCDF Φ β u) ∂ν = ∫ v in (0 : ℝ)..1, g v := by
    calc
      ∫ u, g (ctrlTiltedCDF Φ β u) ∂ν
        = ∫ v, g v ∂(ν.map (ctrlTiltedCDF Φ β)) :=
            (integral_map hF_meas hg_meas.aestronglyMeasurable).symm
      _ = ∫ v, g v ∂(TauCeti.Probability.uniformMeasure 0 1) := by rw [hmap]
      _ = ∫ v in (0 : ℝ)..1, g v := by
            rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
            simp
  have hrhs : ∫ u, g (ctrlTiltedCDF Φ β u) ∂ν =
      (∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) / ctrlPartition Φ β := by
    calc
      ∫ u, g (ctrlTiltedCDF Φ β u) ∂ν
        = ∫ u, (Real.exp (Φ u / β) / ctrlPartition Φ β) * g (ctrlTiltedCDF Φ β u)
            ∂(TauCeti.Probability.uniformMeasure 0 1) := by
            dsimp only [ν, tiltedUniformMeasure]
            rw [TauCeti.Probability.integral_withDensity_ofReal
              (measurable_tiltedDensity hΦ β).aemeasurable (ae_nonneg_tiltedDensity hexp)]
            simp [smul_eq_mul]
      _ = ∫ u in (0 : ℝ)..1, (Real.exp (Φ u / β) / ctrlPartition Φ β) * g (ctrlTiltedCDF Φ β u) :=
            by rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]; simp
      _ = (∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) /
            ctrlPartition Φ β := by
            rw [← intervalIntegral.integral_div]
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            ring
  have hZpos : ctrlPartition Φ β ≠ 0 := (ctrlPartition_pos hexp).ne'
  have heq : (∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) /
      ctrlPartition Φ β = ∫ v in (0 : ℝ)..1, g v := hrhs.symm.trans hlhs
  exact (div_eq_iff hZpos).mp heq |>.trans (mul_comm _ _)

/-- Integrability of `exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)` on `(0, 1]`. -/
theorem integrableOn_exp_mul_g_comp_ctrlTiltedCDF {g Φ : ℝ → ℝ} {β : ℝ}
    (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hg_meas : Measurable g) (hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) 1)) :
    IntegrableOn (fun u ↦ Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) (Set.Ioc (0 : ℝ) 1) := by
  let ν := tiltedUniformMeasure Φ β
  have hF_meas := aemeasurable_ctrlTiltedCDF_tiltedUniformMeasure hexp
  have hmap := map_ctrlTiltedCDF_tiltedUniformMeasure hΦ hexp
  have hg_unif : Integrable g (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.integrable_uniformMeasure hg_int
  have hcomp_nu : Integrable (fun u ↦ g (ctrlTiltedCDF Φ β u)) ν := by
    change Integrable (g ∘ ctrlTiltedCDF Φ β) ν
    rw [← integrable_map_measure hg_meas.aestronglyMeasurable hF_meas, hmap]
    exact hg_unif
  dsimp only [ν, tiltedUniformMeasure] at hcomp_nu
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_tiltedDensity hΦ β).aemeasurable (ae_nonneg_tiltedDensity hexp)] at hcomp_nu
  have hscaled : Integrable (fun u ↦ Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u))
      (TauCeti.Probability.uniformMeasure 0 1) := by
    have hfun : (fun u ↦ Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) =
        fun u ↦ ctrlPartition Φ β * ((Real.exp (Φ u / β) / ctrlPartition Φ β) •
          g (ctrlTiltedCDF Φ β u)) := by
      ext u
      rw [smul_eq_mul]
      have hZ0 : ctrlPartition Φ β ≠ 0 := (ctrlPartition_pos hexp).ne'
      field_simp
    rw [hfun]
    exact hcomp_nu.const_mul _
  rwa [IntegrableOn, ← uniformMeasure_01_eq_volume_restrict]

/-- Any calibrated inference-time procedure maps a continuous policy `μ` to a probability
measure `T x μ` that is absolutely continuous with respect to `μ`. -/
theorem isProbabilityMeasure_and_ac_of_isCalibratedProcedure {X Y : Type*} [MeasurableSpace Y]
    {T : X → Measure Y → Measure Y} {r : X → Y → ℝ} {g : ℝ → ℝ}
    (hT : IsCalibratedProcedure T r g) {μ : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) :
    IsProbabilityMeasure (T x μ) ∧ T x μ ≪ μ := by
  obtain ⟨hg_meas, hg_nn, hg_int, hg_pos, hform⟩ := (isCalibratedProcedure_iff T r g).mp hT
  obtain ⟨_, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  have hT_eq := hform x μ hc
  have hZ : ∫ y, g (calibratedReward r μ x y) ∂μ = ∫ u in Set.Ioc (0 : ℝ) 1, g u :=
    integral_comp_calibratedReward_eq_setIntegral hc hg_meas
  have hgU_nn : ∀ y, 0 ≤ g (calibratedReward r μ x y) := fun y ↦
    hg_nn _ (calibratedReward_mem_Icc hr μ y)
  have hgU_int : Integrable (fun y ↦ g (calibratedReward r μ x y)) μ :=
    (integrable_comp_calibratedReward_iff hc hg_meas).mpr hg_int
  have hprob : IsProbabilityMeasure (T x μ) := by
    constructor
    rw [hT_eq, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hgU_int
        (Eventually.of_forall hgU_nn), hZ]
    have hpos : 0 < ∫ u in Set.Ioc (0 : ℝ) 1, g u := hg_pos
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
  have hac : T x μ ≪ μ := by
    intro s hs
    rw [hT_eq, smul_apply, smul_eq_mul]
    have hwd : μ.withDensity (fun y ↦ ENNReal.ofReal (g (calibratedReward r μ x y))) s = 0 :=
      withDensity_absolutelyContinuous _ _ hs
    rw [hwd, mul_zero]
  exact ⟨hprob, hac⟩

/-- Any calibrated inference-time procedure preserves continuity (`IsContinuousPolicy`). -/
theorem isContinuousPolicy_apply_of_isCalibratedProcedure {X Y : Type*} [MeasurableSpace Y]
    {T : X → Measure Y → Measure Y} {r : X → Y → ℝ} {g : ℝ → ℝ}
    (hT : IsCalibratedProcedure T r g) {μ : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) :
    IsContinuousPolicy r (T x μ) x := by
  obtain ⟨_, hac⟩ := isProbabilityMeasure_and_ac_of_isCalibratedProcedure hT hc
  exact isContinuousPolicy_of_ac hc hac

/-- Under a calibrated procedure `T` with mapping function `g`, the calibrated reward against
`T x μ` is given by the normalized integral of `g` (`app_proof.tex:175`). -/
theorem calibratedReward_apply_of_isCalibratedProcedure {X Y : Type*} [MeasurableSpace Y]
    {T : X → Measure Y → Measure Y} {r : X → Y → ℝ} {g : ℝ → ℝ}
    (hT : IsCalibratedProcedure T r g) {μ : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ x) (y : Y) :
    calibratedReward r (T x μ) x y =
      (∫ t in (0 : ℝ)..(calibratedReward r μ x y), g t) / ∫ u in (0 : ℝ)..1, g u := by
  obtain ⟨hg_meas, hg_nn, hg_int, hg_pos, hform⟩ := (isCalibratedProcedure_iff T r g).mp hT
  obtain ⟨_, hr, _⟩ := (isContinuousPolicy_iff r μ x).mp hc
  obtain ⟨hprob, hac⟩ := isProbabilityMeasure_and_ac_of_isCalibratedProcedure hT hc
  have hU : Measurable (calibratedReward r μ x) := measurable_calibratedReward hr μ
  let u₀ := calibratedReward r μ x y
  have hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1 := calibratedReward_mem_Icc hr μ y
  rw [calibratedReward_eq_measureReal_le_of_ac hc hac y]
  change (T x μ).real {z | calibratedReward r μ x z ≤ u₀} = _
  have hpre : {z | calibratedReward r μ x z ≤ u₀} =
      (calibratedReward r μ x) ⁻¹' Set.Iic u₀ := rfl
  rw [hpre, ← map_measureReal_apply hU measurableSet_Iic, hform x μ hc]
  have hZ : ∫ z, g (calibratedReward r μ x z) ∂μ = ∫ u in Set.Ioc (0 : ℝ) 1, g u :=
    integral_comp_calibratedReward_eq_setIntegral hc hg_meas
  rw [hZ, Measure.map_smul _ hU.aemeasurable]
  let Zg := ∫ u in Set.Ioc (0 : ℝ) 1, g u
  change ((ENNReal.ofReal Zg)⁻¹ •
      (μ.withDensity (fun z ↦ ENNReal.ofReal (g (calibratedReward r μ x z)))).map
        (calibratedReward r μ x)).real (Set.Iic u₀) = _
  let g_cl : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (0 : ℝ) 1 then g t else 0
  have hg_cl_meas : Measurable g_cl := hg_meas.ite measurableSet_Icc measurable_const
  have hcomp_eq : (fun z ↦ ENNReal.ofReal (g (calibratedReward r μ x z))) =
      fun z ↦ ENNReal.ofReal (g_cl (calibratedReward r μ x z)) := by
    ext z
    dsimp only [g_cl]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (calibratedReward_mem_Icc hr μ z) h]
  rw [hcomp_eq, map_withDensity_comp hU (hg_cl_meas.ennreal_ofReal), lem_reward_uniform hc]
  have hg_cl_nn : 0 ≤ᵐ[(TauCeti.Probability.uniformMeasure 0 1).restrict (Set.Iic u₀)] g_cl :=
    Eventually.of_forall fun t ↦ by
      dsimp only [g_cl]
      split_ifs with ht
      · exact hg_nn t ht
      · exact le_rfl
  have hg_cl_int : IntegrableOn g_cl (Set.Iic u₀) (TauCeti.Probability.uniformMeasure 0 1) := by
    refine (TauCeti.Probability.integrable_uniformMeasure ?_).integrableOn
    refine hg_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only [g_cl]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1.le, ht.2⟩ h).symm
  have hreal_smul :
      ((ENNReal.ofReal Zg)⁻¹ • (TauCeti.Probability.uniformMeasure 0 1).withDensity
          (fun t ↦ ENNReal.ofReal (g_cl t))).real (Set.Iic u₀) =
        Zg⁻¹ * ((TauCeti.Probability.uniformMeasure 0 1).withDensity
          (fun t ↦ ENNReal.ofReal (g_cl t))).real (Set.Iic u₀) := by
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hg_pos.le]
    rfl
  have hwd_real :
      ((TauCeti.Probability.uniformMeasure 0 1).withDensity
          (fun t ↦ ENNReal.ofReal (g_cl t))).real (Set.Iic u₀) =
        ∫ t in Set.Iic u₀, g_cl t ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    rw [Measure.real, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hg_cl_int hg_cl_nn,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ by
        dsimp only [g_cl]
        split_ifs with ht
        · exact hg_nn t ht
        · exact le_rfl)]
  rw [hreal_smul, hwd_real, uniformMeasure_01_eq_volume_restrict,
    Measure.restrict_restrict measurableSet_Iic]
  have hinter : Set.Iic u₀ ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) u₀ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨ht1, ht0, _⟩ ↦ ⟨ht0, ht1⟩, fun ⟨ht0, ht1⟩ ↦ ⟨ht1, ht0, ht1.trans hu₀.2⟩⟩
  rw [hinter]
  have hcongr : ∫ t in Set.Ioc (0 : ℝ) u₀, g_cl t = ∫ t in Set.Ioc (0 : ℝ) u₀, g t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [g_cl]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1.le, ht.2.trans hu₀.2⟩ h
  rw [hcongr, ← intervalIntegral.integral_of_le hu₀.1]
  dsimp only [Zg]
  rw [← intervalIntegral.integral_of_le zero_le_one, inv_mul_eq_div]

/-- Pushforward distribution of `C_{r, μ_ref}(x, ·)` under `T x (ctrlPolicy μ_ref Φ r β x)`
(`app_proof.tex:184`). -/
theorem map_calibratedReward_apply_ctrlPolicy {X Y : Type*} [MeasurableSpace Y]
    {T : X → Measure Y → Measure Y} {r : X → Y → ℝ} {g Φ : ℝ → ℝ}
    (hT : IsCalibratedProcedure T r g) {μ_ref : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    (T x (ctrlPolicy μ_ref Φ r β x)).map (calibratedReward r μ_ref x) =
      (ENNReal.ofReal
          (∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)))⁻¹ •
        (TauCeti.Probability.uniformMeasure 0 1).withDensity
          (fun u ↦ ENNReal.ofReal (Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u))) := by
  obtain ⟨hg_meas, hg_nn, hg_int, hg_pos, hform⟩ := (isCalibratedProcedure_iff T r g).mp hT
  obtain ⟨_, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  let ctrl := ctrlPolicy μ_ref Φ r β x
  have hc_ctrl : IsContinuousPolicy r ctrl x := isContinuousPolicy_ctrlPolicy hc hΦ hexp
  have hU : Measurable (calibratedReward r μ_ref x) := measurable_calibratedReward hr μ_ref
  have hZ : ∫ y, g (calibratedReward r ctrl x y) ∂ctrl = ∫ u in (0 : ℝ)..1, g u := by
    rw [integral_comp_calibratedReward_eq_setIntegral hc_ctrl hg_meas,
      intervalIntegral.integral_of_le zero_le_one]
  rw [hform x ctrl hc_ctrl, hZ, Measure.map_smul _ hU.aemeasurable]
  let Fc := clampedTiltedCDF Φ β
  have hcomp_eq : (fun y ↦ ENNReal.ofReal (g (calibratedReward r ctrl x y))) =
      fun y ↦ ENNReal.ofReal (g (Fc (calibratedReward r μ_ref x y))) := by
    ext y
    dsimp only [Fc]
    rw [calibratedReward_ctrlPolicy_eq_ctrlTiltedCDF hc hΦ hexp y,
      clampedTiltedCDF_eq_of_mem_Icc (calibratedReward_mem_Icc hr μ_ref y)]
  have hw_meas : Measurable (fun u ↦ ENNReal.ofReal (g (Fc u))) :=
    (hg_meas.comp (measurable_clampedTiltedCDF hexp)).ennreal_ofReal
  rw [hcomp_eq, map_withDensity_comp hU hw_meas, map_calibratedReward_ctrlPolicy hc hΦ hexp]
  have hdens_meas :
      Measurable (fun u ↦ ENNReal.ofReal (Real.exp (Φ u / β) / ctrlPartition Φ β)) :=
    (((hΦ.div_const β).exp).div_const _).ennreal_ofReal
  rw [← withDensity_mul _ hdens_meas hw_meas]
  let Z := ctrlPartition Φ β
  let Zg := ∫ u in (0 : ℝ)..1, g u
  let I := ∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)
  have hZ_pos : 0 < Z := ctrlPartition_pos hexp
  have hZg_pos : 0 < Zg := by
    rw [show Zg = ∫ u in Set.Ioc (0 : ℝ) 1, g u from intervalIntegral.integral_of_le zero_le_one]
    exact hg_pos
  have hI_eq : I = Z * Zg := integral_exp_mul_g_comp_ctrlTiltedCDF hΦ hexp hg_meas
  have hI_pos : 0 < I := hI_eq ▸ mul_pos hZ_pos hZg_pos
  have hI_top : (ENNReal.ofReal I)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hI_pos).ne'
  rw [← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZg_pos).ne'),
    ← withDensity_smul' _ _ hI_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_mem_Ioc_uniformMeasure_01] with u hu
  have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
  have hFc_eq : Fc u = ctrlTiltedCDF Φ β u := clampedTiltedCDF_eq_of_mem_Icc huIcc
  have hF_mem : ctrlTiltedCDF Φ β u ∈ Set.Icc (0 : ℝ) 1 := ctrlTiltedCDF_mem_Icc hexp huIcc
  have hg_u : 0 ≤ g (ctrlTiltedCDF Φ β u) := hg_nn _ hF_mem
  have hexp_u : 0 ≤ Real.exp (Φ u / β) / Z := div_nonneg (Real.exp_pos _).le hZ_pos.le
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hFc_eq]
  rw [← ENNReal.ofReal_mul hexp_u, ← ENNReal.ofReal_inv_of_pos hZg_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZg_pos.le), ← ENNReal.ofReal_inv_of_pos hI_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hI_pos.le)]
  congr 1
  rw [hI_eq]
  field_simp

/-- Expectation of any measurable function of the base calibrated reward `C_{r, μ_ref}(x, ·)`
under the post-inference CTRL policy `T x (ctrlPolicy μ_ref Φ r β x)`. -/
theorem integral_comp_calibratedReward_apply_ctrlPolicy {X Y : Type*} [MeasurableSpace Y]
    {T : X → Measure Y → Measure Y} {r : X → Y → ℝ} {g Φ : ℝ → ℝ}
    (hT : IsCalibratedProcedure T r g) {μ_ref : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (calibratedReward r μ_ref x y) ∂(T x (ctrlPolicy μ_ref Φ r β x)) =
      (∫ u in (0 : ℝ)..1, f u * Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) /
        (∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) := by
  obtain ⟨hg_meas, hg_nn, hg_int, hg_pos, _⟩ := (isCalibratedProcedure_iff T r g).mp hT
  obtain ⟨_, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  have hU : Measurable (calibratedReward r μ_ref x) := measurable_calibratedReward hr μ_ref
  let I := ∫ u in (0 : ℝ)..1, Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)
  let Z := ctrlPartition Φ β
  let Zg := ∫ u in (0 : ℝ)..1, g u
  have hZ_pos : 0 < Z := ctrlPartition_pos hexp
  have hZg_pos : 0 < Zg := by
    rw [show Zg = ∫ u in Set.Ioc (0 : ℝ) 1, g u from intervalIntegral.integral_of_le zero_le_one]
    exact hg_pos
  have hI_eq : I = Z * Zg := integral_exp_mul_g_comp_ctrlTiltedCDF hΦ hexp hg_meas
  have hI_pos : 0 < I := hI_eq ▸ mul_pos hZ_pos hZg_pos
  let w : ℝ → ℝ := fun u ↦ Real.exp (Φ u / β) * g (clampedTiltedCDF Φ β u)
  have hw_meas : Measurable w :=
    ((hΦ.div_const β).exp).mul (hg_meas.comp (measurable_clampedTiltedCDF hexp))
  have hw_ae_eq : w =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      fun u ↦ Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u) := by
    filter_upwards [ae_mem_Ioc_uniformMeasure_01] with u hu
    rw [show w u = Real.exp (Φ u / β) * g (clampedTiltedCDF Φ β u) from rfl,
      clampedTiltedCDF_eq_of_mem_Icc ⟨hu.1.le, hu.2⟩]
  have hw_nn : 0 ≤ᵐ[TauCeti.Probability.uniformMeasure 0 1] w := by
    filter_upwards [ae_mem_Ioc_uniformMeasure_01] with u hu
    have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hmem : ctrlTiltedCDF Φ β u ∈ Set.Icc (0 : ℝ) 1 := ctrlTiltedCDF_mem_Icc hexp huIcc
    exact mul_nonneg (Real.exp_pos _).le
      (by rw [clampedTiltedCDF_eq_of_mem_Icc huIcc]; exact hg_nn _ hmem)
  have hwd_congr :
      (TauCeti.Probability.uniformMeasure 0 1).withDensity
          (fun u ↦ ENNReal.ofReal (Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u))) =
        (TauCeti.Probability.uniformMeasure 0 1).withDensity (fun u ↦ ENNReal.ofReal (w u)) :=
    withDensity_congr_ae (hw_ae_eq.symm.mono fun u hu ↦ by dsimp only at hu ⊢; rw [hu])
  calc
    ∫ y, f (calibratedReward r μ_ref x y) ∂(T x (ctrlPolicy μ_ref Φ r β x))
      = ∫ u, f u ∂((T x (ctrlPolicy μ_ref Φ r β x)).map (calibratedReward r μ_ref x)) :=
          (integral_map hU.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ u, f u ∂((ENNReal.ofReal I)⁻¹ •
          (TauCeti.Probability.uniformMeasure 0 1).withDensity
            (fun u ↦ ENNReal.ofReal (w u))) := by
          rw [map_calibratedReward_apply_ctrlPolicy hT hc hΦ hexp, hwd_congr]
    _ = ((ENNReal.ofReal I)⁻¹).toReal •
          ∫ u, f u ∂((TauCeti.Probability.uniformMeasure 0 1).withDensity
            (fun u ↦ ENNReal.ofReal (w u))) := integral_smul_measure _ _
    _ = I⁻¹ * ∫ u, w u * f u ∂(TauCeti.Probability.uniformMeasure 0 1) := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hI_pos.le, smul_eq_mul,
            TauCeti.Probability.integral_withDensity_ofReal hw_meas.aemeasurable hw_nn]
          simp [smul_eq_mul]
    _ = (∫ u in (0 : ℝ)..1, w u * f u) / I := by
          rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
          simp [inv_mul_eq_div]
    _ = (∫ u in (0 : ℝ)..1, f u * Real.exp (Φ u / β) * g (ctrlTiltedCDF Φ β u)) / I := by
          congr 1
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hu
          dsimp [w]
          rw [clampedTiltedCDF_eq_of_mem_Icc huIcc]
          ring

end CalibratedProcedureIdentities

section MainTheorems

/-- Exact model-independent win-rate formula for a calibrated inference-time procedure under the
CTRL-aligned policy (`app_proof.tex:146`, `186-195`). -/
theorem inferenceWinRate_ctrlPolicy_eq {X Y : Type*} [MeasurableSpace Y]
    {T : X → Measure Y → Measure Y} {r : X → Y → ℝ} {g Φ : ℝ → ℝ}
    (hT : IsCalibratedProcedure T r g) {μ_ref : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {β : ℝ} (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    inferenceWinRate T r (ctrlPolicy μ_ref Φ r β x) μ_ref x = ctrlWinRateFormula g Φ β := by
  obtain ⟨hg_meas, hg_nn, hg_int, _, _⟩ := (isCalibratedProcedure_iff T r g).mp hT
  obtain ⟨_, hr, _⟩ := (isContinuousPolicy_iff r μ_ref x).mp hc
  have hc_ctrl := isContinuousPolicy_ctrlPolicy hc hΦ hexp
  obtain ⟨_, _⟩ := isProbabilityMeasure_and_ac_of_isCalibratedProcedure hT hc
  obtain ⟨_, _⟩ := isProbabilityMeasure_and_ac_of_isCalibratedProcedure hT hc_ctrl
  rw [inferenceWinRate_eq_integral_calibratedReward T hr _ μ_ref]
  have hcal_eq : ∀ y, calibratedReward r (T x μ_ref) x y =
      clampedGIntegral g (calibratedReward r μ_ref x y) / ∫ u in (0 : ℝ)..1, g u := fun y ↦ by
    rw [calibratedReward_apply_of_isCalibratedProcedure hT hc y,
      clampedGIntegral_eq_of_mem_Icc g (calibratedReward_mem_Icc hr μ_ref y)]
  simp_rw [hcal_eq, integral_div]
  rw [integral_comp_calibratedReward_apply_ctrlPolicy hT hc hΦ hexp
    (measurable_clampedGIntegral hg_nn hg_int), ctrlWinRateFormula_def, div_div]
  refine congrArg (· / _) (intervalIntegral.integral_congr fun u hu ↦ ?_)
  have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hu
  rw [clampedGIntegral_eq_of_mem_Icc g huIcc]
  ring

/-- **Model-independent formulas for calibrated procedures under CTRL**
(`thm:calibrated_procedure_extended`, `app_proof.tex:144-151`): for any calibrated inference-time
procedure `T` with mapping function `g`, any continuous language model `(r, μ_ref)` at prompt
`x`, any `β > 0`, and any measurable reward transformation `Φ` such that `exp (Φ u / β)` and
`Φ u * exp (Φ u / β)` are integrable on `(0, 1]`, both the inference-time win rate and the KL
divergence of the CTRL-aligned policy are given by the model-independent formulas
`ctrlWinRateFormula g Φ β` and `ctrlKLDivFormula Φ β`. -/
theorem thm_calibrated_procedure_extended {X Y : Type*} [MeasurableSpace Y]
    {T : X → Measure Y → Measure Y} {r : X → Y → ℝ} {g Φ : ℝ → ℝ}
    (hT : IsCalibratedProcedure T r g) {μ_ref : Measure Y} {x : X}
    (hc : IsContinuousPolicy r μ_ref x) {β : ℝ} (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    inferenceWinRate T r (ctrlPolicy μ_ref Φ r β x) μ_ref x = ctrlWinRateFormula g Φ β ∧
      (klDiv (ctrlPolicy μ_ref Φ r β x) μ_ref).toReal = ctrlKLDivFormula Φ β :=
  ⟨inferenceWinRate_ctrlPolicy_eq hT hc hΦ hexp, klDiv_ctrlPolicy_eq hc hβ hΦ hexp hΦexp⟩

/-- **Model-agnostic property of calibrated inference-time procedures**
(`thm:calibrated_procedure`, `ctrl_new.tex:149-151`): for any two continuous language models
`(X₁, Y₁, r₁, μ₁, x₁)` and `(X₂, Y₂, r₂, μ₂, x₂)` equipped with calibrated inference-time
procedures `T₁` and `T₂` sharing the same mapping function `g`, and any `β > 0` and measurable
`Φ` satisfying the exponential integrability conditions on `(0, 1]`, both the inference-time
win rate and the KL divergence of the CTRL-aligned policy are identical, hence independent of the
reward model and base policy. -/
theorem thm_calibrated_procedure_model_agnostic
    {X₁ Y₁ X₂ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {T₁ : X₁ → Measure Y₁ → Measure Y₁} {T₂ : X₂ → Measure Y₂ → Measure Y₂}
    {r₁ : X₁ → Y₁ → ℝ} {r₂ : X₂ → Y₂ → ℝ} {g Φ : ℝ → ℝ}
    {μ₁ : Measure Y₁} {μ₂ : Measure Y₂} {x₁ : X₁} {x₂ : X₂} {β : ℝ}
    (hT₁ : IsCalibratedProcedure T₁ r₁ g) (hT₂ : IsCalibratedProcedure T₂ r₂ g)
    (hc₁ : IsContinuousPolicy r₁ μ₁ x₁) (hc₂ : IsContinuousPolicy r₂ μ₂ x₂)
    (hβ : 0 < β) (hΦ : Measurable Φ)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1))
    (hΦexp : IntegrableOn (fun u ↦ Φ u * Real.exp (Φ u / β)) (Set.Ioc (0 : ℝ) 1)) :
    inferenceWinRate T₁ r₁ (ctrlPolicy μ₁ Φ r₁ β x₁) μ₁ x₁ =
        inferenceWinRate T₂ r₂ (ctrlPolicy μ₂ Φ r₂ β x₂) μ₂ x₂ ∧
      (klDiv (ctrlPolicy μ₁ Φ r₁ β x₁) μ₁).toReal =
        (klDiv (ctrlPolicy μ₂ Φ r₂ β x₂) μ₂).toReal := by
  have h1 := thm_calibrated_procedure_extended hT₁ hc₁ hβ hΦ hexp hΦexp
  have h2 := thm_calibrated_procedure_extended hT₂ hc₂ hβ hΦ hexp hΦexp
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

end MainTheorems

end Papers.arxiv_2412_19792

end
