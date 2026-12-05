module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Optimal recovery of
   linear operators from information of random functions", arXiv:2405.11363v1,
   https://arxiv.org/abs/2405.11363v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11363.LowerBound
public import Papers.arxiv_2405_11363.UpperBound

/-!
# General Optimal Recovery Theorem

Formalizes the proof and statement of the general optimal recovery theorem (`\label{T1}`,
equation `\eqref{TE}`, Section 2, lines 65–110 and 396–412) of K. Yu. Osipenko's
*Optimal recovery of linear operators from information of random functions*
(`main.tex`), combining the continuous even antitone lower bound
from `Papers/arxiv-2405.11363/LowerBound.lean` with the cutoff multiplier upper bound from
`Papers/arxiv-2405.11363/UpperBound.lean` via a bounded truncation extremizer pinch.

## Main declarations

* `Papers.arxiv_2405_11363.cutoffWeight_integral_le_optimalRecoveryErrorSq`
* `Papers.arxiv_2405_11363.optimalRecoveryErrorSq_eq_of_cutoff`
* `Papers.arxiv_2405_11363.methodErrorSq_eq_optimalRecoveryErrorSq_of_cutoff`
* `Papers.arxiv_2405_11363.optimalRecoveryError_eq_of_cutoff`
* `Papers.arxiv_2405_11363.methodError_eq_optimalRecoveryError_of_cutoff`
* `Papers.arxiv_2405_11363.optimalRecovery_theorem`
* `Papers.arxiv_2405_11363.optimalRecovery_section2_joint_witness`

## Source correspondence

Read against `main.tex` (Section 2, lines 65–110 and 396–412):

* Truncated extremizer lower bound pinch for $\widetilde{x}$ (lines 396–408):
  `Papers.arxiv_2405_11363.cutoffWeight_integral_le_optimalRecoveryErrorSq`.
* Fixed-cutoff optimal recovery error and optimality (lines 99–108, 403–409):
  `Papers.arxiv_2405_11363.optimalRecoveryErrorSq_eq_of_cutoff`,
  `Papers.arxiv_2405_11363.methodErrorSq_eq_optimalRecoveryErrorSq_of_cutoff`,
  `Papers.arxiv_2405_11363.optimalRecoveryError_eq_of_cutoff`,
  `Papers.arxiv_2405_11363.methodError_eq_optimalRecoveryError_of_cutoff`.
* General optimal recovery theorem `\label{T1}` and `\eqref{TE}` (lines 99–109):
  `Papers.arxiv_2405_11363.optimalRecovery_theorem`.
* Joint intended-domain non-vacuity witness for the Section 2 hypotheses:
  `Papers.arxiv_2405_11363.optimalRecovery_section2_joint_witness`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2405_11363

attribute [local instance] RandomL2Fun.instMeas RandomL2Fun.instProb

section Helpers

private theorem continuous_nonneg_of_ae_pos {ν : ℝ → ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (t : ℝ) : 0 ≤ ν t := by
  by_contra hlt
  push Not at hlt
  exact ((isOpen_lt hν_cont continuous_const).measure_pos volume ⟨t, hlt⟩).ne'
    (measure_mono_null (fun s (hs : ν s < 0) ↦ not_lt.mpr hs.le) (ae_iff.mp hν_pos))

private theorem ae_even_eval {α : Type*} {f : ℝ → α} (hf : Function.Even f) (t : ℝ) :
    f |t| = f t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, hf t]

private theorem ae_ne_zero : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)

private def extremizerAmplitude (μ : ℝ → ℂ) (ν : ℝ → ℝ) (δ t_δ t : ℝ) : ℝ :=
  δ * Real.sqrt (max (Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t‖ / Real.sqrt (ν t)) - 1) 0)

private def extremizerFun (μ : ℝ → ℂ) (ν : ℝ → ℝ) (δ t_δ t : ℝ) : ℂ :=
  if t ∈ Set.Icc (-t_δ) t_δ then ((extremizerAmplitude μ ν δ t_δ t : ℝ) : ℂ) else 0

private def truncExtremizer (μ : ℝ → ℂ) (ν : ℝ → ℝ) (δ t_δ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (((if t = 0 then (n : ℝ) else min ‖extremizerFun μ ν δ t_δ t‖ (n : ℝ)) : ℝ) : ℂ)

private theorem extremizerAmplitude_nonneg {μ : ℝ → ℂ} {ν : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (t_δ t : ℝ) : 0 ≤ extremizerAmplitude μ ν δ t_δ t :=
  mul_nonneg hδ.le (Real.sqrt_nonneg _)

private theorem extremizerAmplitude_even {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_even : Function.Even ν) (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (δ t_δ t : ℝ) :
    extremizerAmplitude μ ν δ t_δ (-t) = extremizerAmplitude μ ν δ t_δ t := by
  simp only [extremizerAmplitude, hν_even t, hμ_even t]

private theorem norm_extremizerFun_even {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_even : Function.Even ν) (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (δ t_δ t : ℝ) :
    ‖extremizerFun μ ν δ t_δ (-t)‖ = ‖extremizerFun μ ν δ t_δ t‖ := by
  have hmem : (-t ∈ Set.Icc (-t_δ) t_δ) ↔ (t ∈ Set.Icc (-t_δ) t_δ) := by
    simp only [Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [extremizerFun, hmem, extremizerAmplitude_even hν_even hμ_even]

private theorem norm_extremizerFun_eq_amplitude_of_ne_zero {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_even : Function.Even ν) (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {δ t_δ t : ℝ} (hδ : 0 < δ) (ht_δ : 0 < t_δ) (hν_tδ : 0 < ν t_δ) (hμ_tδ : 0 < ‖μ t_δ‖)
    (ht0 : t ≠ 0) :
    ‖extremizerFun μ ν δ t_δ t‖ = extremizerAmplitude μ ν δ t_δ t := by
  by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
  · simp only [extremizerFun, ht, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (extremizerAmplitude_nonneg hδ t_δ t)]
  · simp only [extremizerFun, ht, ↓reduceIte, norm_zero]
    have habs : t_δ ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl hgt.le)
    have hle : ‖μ t‖ / Real.sqrt (ν t) ≤ ‖μ t_δ‖ / Real.sqrt (ν t_δ) := by
      simpa [ae_even_eval hμ_even t, ae_even_eval hν_even t] using
        hratio_anti ht_δ (abs_pos.mpr ht0) habs
    have hprod : Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t‖ / Real.sqrt (ν t)) ≤ 1 := by
      calc
        Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t‖ / Real.sqrt (ν t))
          ≤ Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        _ = 1 := by field_simp [(Real.sqrt_pos.mpr hν_tδ).ne', hμ_tδ.ne']
    rw [extremizerAmplitude, max_eq_right (sub_nonpos.mpr hprod), Real.sqrt_zero, mul_zero]

private theorem ratio_prod_ge_one_of_mem_Icc {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_even : Function.Even ν) (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {t_δ t : ℝ} (ht_δ : 0 < t_δ) (hν_tδ : 0 < ν t_δ) (hμ_tδ : 0 < ‖μ t_δ‖)
    (ht0 : t ≠ 0) (ht : t ∈ Set.Icc (-t_δ) t_δ) :
    1 ≤ Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t‖ / Real.sqrt (ν t)) := by
  have hle : ‖μ t_δ‖ / Real.sqrt (ν t_δ) ≤ ‖μ t‖ / Real.sqrt (ν t) := by
    simpa [ae_even_eval hμ_even t, ae_even_eval hν_even t] using
      hratio_anti (abs_pos.mpr ht0) ht_δ (abs_le.mpr ht)
  calc
    (1 : ℝ) = Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) := by
      field_simp [(Real.sqrt_pos.mpr hν_tδ).ne', hμ_tδ.ne']
    _ ≤ Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t‖ / Real.sqrt (ν t)) :=
      mul_le_mul_of_nonneg_left hle (div_pos (Real.sqrt_pos.mpr hν_tδ) hμ_tδ).le

private theorem weighted_extremizerFun_ae_eq {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {δ t_δ : ℝ} (hδ : 0 < δ) (ht_δ : 0 < t_δ) :
    (fun t ↦ ν t * ‖extremizerFun μ ν δ t_δ t‖ ^ 2) =ᵐ[volume]
      (Set.Icc (-t_δ) t_δ).indicator (fun t ↦ δ ^ 2 * cutoffIntegrand μ ν t_δ t) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  obtain ⟨hν_tδ, hμ_tδ⟩ := hpos t_δ ht_δ.ne'
  filter_upwards [ae_ne_zero] with t ht0
  by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
  · rw [Set.indicator_of_mem ht,
      norm_extremizerFun_eq_amplitude_of_ne_zero hν_even hμ_even hratio_anti hδ ht_δ
        hν_tδ hμ_tδ ht0]
    have hge := ratio_prod_ge_one_of_mem_Icc hν_even hμ_even hratio_anti ht_δ hν_tδ hμ_tδ ht0 ht
    have hsub : 0 ≤ Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t‖ / Real.sqrt (ν t)) - 1 :=
      sub_nonneg.mpr hge
    rw [extremizerAmplitude, max_eq_left hsub, mul_pow, Real.sq_sqrt hsub, cutoffIntegrand_def]
    ring
  · simp only [Set.indicator_of_notMem ht, extremizerFun, ht, ↓reduceIte, norm_zero, sq,
      mul_zero]

private theorem integrable_weighted_extremizerFun {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {δ t_δ : ℝ} (hδ : 0 < δ) (ht_δ : 0 < t_δ) :
    Integrable (fun t ↦ ν t * ‖extremizerFun μ ν δ t_δ t‖ ^ 2) volume :=
  (IntegrableOn.integrable_indicator
    ((integrableOn_cutoffIntegrand hν_cont hν_pos hμ_cont t_δ (-t_δ) t_δ).const_mul (δ ^ 2))
    measurableSet_Icc).congr
    (weighted_extremizerFun_ae_eq hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      hδ ht_δ).symm

private theorem integral_weighted_extremizerFun {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {δ t_δ : ℝ} (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    ∫ t : ℝ, ν t * ‖extremizerFun μ ν δ t_δ t‖ ^ 2 = 1 := by
  rw [integral_congr_ae (weighted_extremizerFun_ae_eq hν_cont hν_pos hν_even hμ_cont hμ_pos
      hμ_even hratio_anti hδ ht_δ),
    integral_indicator measurableSet_Icc, integral_const_mul, ← cutoffObjective_def, ht_eq,
    mul_inv_cancel₀ (pow_ne_zero 2 hδ.ne')]

private theorem norm_truncExtremizer_eq (μ : ℝ → ℂ) (ν : ℝ → ℝ) (δ t_δ : ℝ) (n : ℕ) (t : ℝ) :
    ‖truncExtremizer μ ν δ t_δ n t‖ =
      if t = 0 then (n : ℝ) else min ‖extremizerFun μ ν δ t_δ t‖ (n : ℝ) := by
  have hnn : 0 ≤ if t = 0 then (n : ℝ) else min ‖extremizerFun μ ν δ t_δ t‖ (n : ℝ) := by
    split_ifs
    · exact Nat.cast_nonneg n
    · exact le_min (norm_nonneg _) (Nat.cast_nonneg n)
  rw [truncExtremizer, Complex.norm_real, Real.norm_of_nonneg hnn]

private theorem norm_truncExtremizer_le_nat (μ : ℝ → ℂ) (ν : ℝ → ℝ) (δ t_δ : ℝ) (n : ℕ)
    (t : ℝ) : ‖truncExtremizer μ ν δ t_δ n t‖ ≤ n := by
  rw [norm_truncExtremizer_eq]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

private theorem truncExtremizer_eq_zero_of_notMem_Icc (μ : ℝ → ℂ) (ν : ℝ → ℝ) (δ : ℝ)
    {t_δ : ℝ} (ht_δ : 0 < t_δ) (n : ℕ) {t : ℝ} (ht : t ∉ Set.Icc (-t_δ) t_δ) :
    truncExtremizer μ ν δ t_δ n t = 0 := by
  have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ ⟨by linarith, ht_δ.le⟩)
  simp [truncExtremizer, ht0, extremizerFun, ht]

private theorem measurable_truncExtremizer {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hμ_cont : Continuous μ) (δ t_δ : ℝ) (n : ℕ) :
    Measurable (truncExtremizer μ ν δ t_δ n) := by
  have hm_amp : Measurable (extremizerAmplitude μ ν δ t_δ) :=
    measurable_const.mul
      (((measurable_const.mul
        ((continuous_norm.comp hμ_cont).measurable.div hν_cont.sqrt.measurable)).sub
          measurable_const).max measurable_const).sqrt
  have hm_x0 : Measurable (extremizerFun μ ν δ t_δ) :=
    Measurable.ite measurableSet_Icc (Complex.continuous_ofReal.measurable.comp hm_amp)
      measurable_const
  exact Complex.continuous_ofReal.measurable.comp
    (Measurable.ite (measurableSet_singleton 0) measurable_const
      (hm_x0.norm.min measurable_const))

private theorem memLp_truncExtremizer {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hμ_cont : Continuous μ) (δ : ℝ) {t_δ : ℝ} (ht_δ : 0 < t_δ)
    (n : ℕ) : MemLp (truncExtremizer μ ν δ t_δ n) 2 volume := by
  have hmeas : AEStronglyMeasurable (truncExtremizer μ ν δ t_δ n) volume :=
    (measurable_truncExtremizer hν_cont hμ_cont δ t_δ n).aestronglyMeasurable
  have hvol : volume (Set.Icc (-t_δ) t_δ) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hdom : Integrable ((Set.Icc (-t_δ) t_δ).indicator (fun _ : ℝ ↦ (n : ℝ) ^ 2)) volume :=
    (integrableOn_const (hs := hvol)).integrable_indicator measurableSet_Icc
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
    (hdom.mono' (hmeas.norm.pow 2) (.of_forall fun t ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
  · rw [Set.indicator_of_mem ht]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncExtremizer_le_nat μ ν δ t_δ n t) 2
  · rw [Set.indicator_of_notMem ht, truncExtremizer_eq_zero_of_notMem_Icc μ ν δ ht_δ n ht,
      norm_zero, sq, mul_zero]

private theorem continuousOn_norm_truncExtremizer_Ioi {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {δ t_δ : ℝ} (hδ : 0 < δ) (ht_δ : 0 < t_δ) (n : ℕ) :
    ContinuousOn (fun t ↦ ‖truncExtremizer μ ν δ t_δ n t‖) (Set.Ioi 0) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  obtain ⟨hν_tδ, hμ_tδ⟩ := hpos t_δ ht_δ.ne'
  have hratio := continuousOn_ratio_Ioi hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  have hmax : ContinuousOn
      (fun t ↦ max (Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t‖ / Real.sqrt (ν t)) - 1) 0)
      (Set.Ioi 0) :=
    continuous_max.comp_continuousOn
      (((continuousOn_const.mul hratio).sub continuousOn_const).prodMk continuousOn_const)
  have hamp : ContinuousOn (fun t ↦ min (extremizerAmplitude μ ν δ t_δ t) (n : ℝ)) (Set.Ioi 0) :=
    continuous_min.comp_continuousOn
      ((continuousOn_const.mul hmax.sqrt).prodMk continuousOn_const)
  refine hamp.congr fun t ht ↦ ?_
  simp only [norm_truncExtremizer_eq, ht.out.ne', ↓reduceIte,
    norm_extremizerFun_eq_amplitude_of_ne_zero hν_even hμ_even hratio_anti hδ ht_δ hν_tδ hμ_tδ
      ht.out.ne']

private theorem even_norm_truncExtremizer {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_even : Function.Even ν) (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (δ t_δ : ℝ) (n : ℕ) :
    Function.Even (fun t ↦ ‖truncExtremizer μ ν δ t_δ n t‖) := by
  intro t
  dsimp only
  rw [norm_truncExtremizer_eq, norm_truncExtremizer_eq]
  by_cases ht : t = 0
  · subst ht
    simp
  · simp [ht, neg_ne_zero.mpr ht, norm_extremizerFun_even hν_even hμ_even]

private theorem antitoneOn_norm_truncExtremizer_Ioi {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {δ t_δ : ℝ} (hδ : 0 < δ) (ht_δ : 0 < t_δ) (n : ℕ) :
    AntitoneOn (fun t ↦ ‖truncExtremizer μ ν δ t_δ n t‖) (Set.Ioi 0) := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  obtain ⟨hν_tδ, hμ_tδ⟩ := hpos t_δ ht_δ.ne'
  intro s hs t ht hst
  dsimp only
  simp only [norm_truncExtremizer_eq, hs.out.ne', ht.out.ne', ↓reduceIte,
    norm_extremizerFun_eq_amplitude_of_ne_zero hν_even hμ_even hratio_anti hδ ht_δ hν_tδ hμ_tδ
      hs.out.ne',
    norm_extremizerFun_eq_amplitude_of_ne_zero hν_even hμ_even hratio_anti hδ ht_δ hν_tδ hμ_tδ
      ht.out.ne']
  refine min_le_min ?_ le_rfl
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (max_le_max ?_ le_rfl)) hδ.le
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left (hratio_anti hs ht hst) ?_) 1
  exact div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem truncExtremizer_lowerBound {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    {δ t_δ : ℝ} (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹)
    (n : ℕ) :
    ENNReal.ofReal
        (∫ t : ℝ, δ ^ 2 / (δ ^ 2 + ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2) *
          ‖μ t‖ ^ 2 * ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
  have hx_bdd : BddAbove (Set.range fun t ↦ ‖truncExtremizer μ ν δ t_δ n t‖) :=
    ⟨(n : ℝ), fun _ ⟨t, ht⟩ ↦ ht ▸ norm_truncExtremizer_le_nat μ ν δ t_δ n t⟩
  have hmeas_n : AEStronglyMeasurable
      (fun t ↦ ν t * ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2) volume :=
    (hν_cont.measurable.mul
      ((measurable_truncExtremizer hν_cont hμ_cont δ t_δ n).norm.pow_const 2)).aestronglyMeasurable
  have hle_ae : ∀ᵐ t ∂volume,
      ‖ν t * ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2‖ ≤ ν t * ‖extremizerFun μ ν δ t_δ t‖ ^ 2 := by
    filter_upwards [ae_ne_zero] with t ht0
    have hνt : 0 ≤ ν t := continuous_nonneg_of_ae_pos hν_cont hν_pos t
    simp only [Real.norm_of_nonneg (mul_nonneg hνt (sq_nonneg _)), norm_truncExtremizer_eq,
      ht0, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min (norm_nonneg _) (Nat.cast_nonneg n)) (min_le_left _ _) 2) hνt
  have hnu_int : Integrable (fun t ↦ ν t * ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2) volume :=
    (integrable_weighted_extremizerFun hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      hδ ht_δ).mono' hmeas_n hle_ae
  have hnu_le : ∫ t : ℝ, ν t * ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2 ≤ 1 := by
    have hmono : ∫ t : ℝ, ν t * ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2 ≤
        ∫ t : ℝ, ν t * ‖extremizerFun μ ν δ t_δ t‖ ^ 2 := by
      refine integral_mono_ae hnu_int
        (integrable_weighted_extremizerFun hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
          hratio_anti hδ ht_δ) ?_
      filter_upwards [hle_ae] with t ht
      exact (le_abs_self _).trans ht
    exact hmono.trans_eq
      (integral_weighted_extremizerFun hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
        hδ ht_δ ht_eq)
  exact lowerBound_continuousOn_Ioi_le_one hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
    hratio_anti hδ
    (continuousOn_norm_truncExtremizer_Ioi hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti hδ ht_δ n)
    (even_norm_truncExtremizer hν_even hμ_even δ t_δ n)
    (antitoneOn_norm_truncExtremizer_Ioi hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti hδ ht_δ n)
    hx_bdd (memLp_truncExtremizer hν_cont hμ_cont δ ht_δ n) hnu_int hnu_le

end Helpers

section GeneralTheorem

/-- Under Section 2 hypotheses with cutoff parameter `t_δ > 0` solving
`cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`, the optimal multiplier integral bounds
`optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ` from below. -/
theorem cutoffWeight_integral_le_optimalRecoveryErrorSq {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    ENNReal.ofReal
        (δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) ≤
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ := by
  have hpos := pos_of_ae_pos_of_antitoneOn hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
  obtain ⟨hν_tδ, hμ_tδ⟩ := hpos t_δ ht_δ.ne'
  let F : ℕ → ℝ → ℝ := fun n t ↦
    δ ^ 2 / (δ ^ 2 + ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2) *
      ‖μ t‖ ^ 2 * ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2
  let f : ℝ → ℝ := (Set.Icc (-t_δ) t_δ).indicator
    (fun t ↦ δ ^ 2 * ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t)
  let bound : ℝ → ℝ := (Set.Icc (-t_δ) t_δ).indicator (fun t ↦ δ ^ 2 * ‖μ t‖ ^ 2)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
    have hm_x := measurable_truncExtremizer hν_cont hμ_cont δ t_δ n
    exact (((measurable_const.div (measurable_const.add (hm_x.norm.pow_const 2))).mul
      ((continuous_norm.comp hμ_cont).measurable.pow_const 2)).mul
        (hm_x.norm.pow_const 2)).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    ((continuous_const.mul
      ((continuous_norm.comp hμ_cont).pow 2)).integrableOn_Icc).integrable_indicator
        measurableSet_Icc
  have hbound : ∀ n : ℕ, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := fun n ↦ .of_forall fun t ↦ by
    by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
    · dsimp [F, bound]
      rw [Set.indicator_of_mem ht, abs_of_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (sq_nonneg _) (by positivity)) (sq_nonneg _)) (sq_nonneg _))]
      have hden : 0 < δ ^ 2 + ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2 := by positivity
      have hfrac : ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2 /
          (δ ^ 2 + ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2) ≤ 1 := by
        rw [div_le_one hden]
        linarith [sq_nonneg δ]
      calc
        δ ^ 2 / (δ ^ 2 + ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2) * ‖μ t‖ ^ 2 *
            ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2
          = δ ^ 2 * ‖μ t‖ ^ 2 * (‖truncExtremizer μ ν δ t_δ n t‖ ^ 2 /
              (δ ^ 2 + ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2)) := by ring
        _ ≤ δ ^ 2 * ‖μ t‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hfrac (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = δ ^ 2 * ‖μ t‖ ^ 2 := mul_one _
    · dsimp [F, bound]
      rw [Set.indicator_of_notMem ht, truncExtremizer_eq_zero_of_notMem_Icc μ ν δ ht_δ n ht]
      simp
  have hlim : ∀ᵐ t ∂volume, Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_ne_zero] with t ht0
    by_cases ht : t ∈ Set.Icc (-t_δ) t_δ
    · refine tendsto_const_nhds.congr' ?_
      refine eventually_atTop.mpr ⟨Nat.ceil ‖extremizerFun μ ν δ t_δ t‖, fun n hn ↦ ?_⟩
      have hn_ge : ‖extremizerFun μ ν δ t_δ t‖ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hnorm_n : ‖truncExtremizer μ ν δ t_δ n t‖ = extremizerAmplitude μ ν δ t_δ t := by
        simp only [norm_truncExtremizer_eq, ht0, ↓reduceIte]
        rw [min_eq_left hn_ge,
          norm_extremizerFun_eq_amplitude_of_ne_zero hν_even hμ_even hratio_anti hδ ht_δ
            hν_tδ hμ_tδ ht0]
      obtain ⟨hνt, hμt⟩ := hpos t ht0
      let r : ℝ := Real.sqrt (ν t_δ) / ‖μ t_δ‖ * (‖μ t‖ / Real.sqrt (ν t))
      have hr_ge : 1 ≤ r :=
        ratio_prod_ge_one_of_mem_Icc hν_even hμ_even hratio_anti ht_δ hν_tδ hμ_tδ ht0 ht
      have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
      have hsq_n : ‖truncExtremizer μ ν δ t_δ n t‖ ^ 2 = δ ^ 2 * (r - 1) := by
        rw [hnorm_n, extremizerAmplitude, max_eq_left (sub_nonneg.mpr hr_ge), mul_pow,
          Real.sq_sqrt (sub_nonneg.mpr hr_ge)]
      have hinv_r : Real.sqrt (ν t) / ‖μ t‖ * (‖μ t_δ‖ / Real.sqrt (ν t_δ)) = r⁻¹ := by
        dsimp [r]
        field_simp [(Real.sqrt_pos.mpr hνt).ne', hμt.ne', (Real.sqrt_pos.mpr hν_tδ).ne', hμ_tδ.ne']
      have hw : optimalMultiplierWeight μ ν t_δ t = 1 - r⁻¹ := by
        rw [optimalMultiplierWeight_def, hinv_r,
          max_eq_left (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr_ge))]
      have hden : δ ^ 2 + δ ^ 2 * (r - 1) = δ ^ 2 * r := by ring
      dsimp [F, f]
      rw [Set.indicator_of_mem ht, hw, hsq_n, hden]
      field_simp [hδ.ne', hr_pos.ne']
    · have hzero : ∀ n : ℕ, F n t = 0 := fun n ↦ by
        dsimp [F]
        rw [truncExtremizer_eq_zero_of_notMem_Icc μ ν δ ht_δ n ht]
        simp
      have hf0 : f t = 0 := by
        dsimp [f]
        rw [Set.indicator_of_notMem ht]
      simp_rw [hzero, hf0]
      exact tendsto_const_nhds
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, F n t) atTop (𝓝 (∫ t : ℝ, f t)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hbound hlim
  have hf_int : ∫ t : ℝ, f t =
      δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t := by
    dsimp [f]
    rw [integral_indicator measurableSet_Icc]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  rw [hf_int] at htend_int
  exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_int)
    (.of_forall fun n ↦ truncExtremizer_lowerBound hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti hδ ht_δ ht_eq n)

/-- Exact squared optimal recovery error formula for a fixed cutoff `t_δ > 0` solving
`cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`. -/
theorem optimalRecoveryErrorSq_eq_of_cutoff {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ =
      ENNReal.ofReal
        (δ ^ 2 * ∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) :=
  le_antisymm
    ((optimalRecoveryErrorSq_le μ (weightedL2Ellipsoid ν) δ
      (optimalMultiplierMethod μ ν t_δ)).trans
      (methodErrorSq_optimalMultiplierMethod_le hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
        hratio_anti hδ ht_δ ht_eq))
    (cutoffWeight_integral_le_optimalRecoveryErrorSq hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti hδ ht_δ ht_eq)

/-- Optimality of `optimalMultiplierMethod μ ν t_δ` at the squared error level for a fixed
cutoff `t_δ > 0` solving `cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`. -/
theorem methodErrorSq_eq_optimalRecoveryErrorSq_of_cutoff {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    methodErrorSq μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ) =
      optimalRecoveryErrorSq μ (weightedL2Ellipsoid ν) δ :=
  le_antisymm
    ((methodErrorSq_optimalMultiplierMethod_le hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
        hratio_anti hδ ht_δ ht_eq).trans_eq
      (optimalRecoveryErrorSq_eq_of_cutoff hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
        hratio_anti hδ ht_δ ht_eq).symm)
    (optimalRecoveryErrorSq_le μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ))

/-- Exact real-valued optimal recovery error formula for a fixed cutoff `t_δ > 0` solving
`cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`. -/
theorem optimalRecoveryError_eq_of_cutoff {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    optimalRecoveryError μ (weightedL2Ellipsoid ν) δ =
      δ * Real.sqrt
        (∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) := by
  have hI := integral_cutoffWeight_mul_norm_sq_nonneg μ ν t_δ
  rw [optimalRecoveryError_eq_of_sq_eq (mul_nonneg (sq_nonneg δ) hI)
      (optimalRecoveryErrorSq_eq_of_cutoff hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
        hratio_anti hδ ht_δ ht_eq),
    Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]

/-- Optimality of `optimalMultiplierMethod μ ν t_δ` at the real-valued error level for a fixed
cutoff `t_δ > 0` solving `cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`. -/
theorem methodError_eq_optimalRecoveryError_of_cutoff {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ t_δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (hδ : 0 < δ) (ht_δ : 0 < t_δ) (ht_eq : cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹) :
    methodError μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ) =
      optimalRecoveryError μ (weightedL2Ellipsoid ν) δ := by
  rw [methodError_def, optimalRecoveryError_def,
    methodErrorSq_eq_optimalRecoveryErrorSq_of_cutoff hν_cont hν_pos hν_even hμ_cont hμ_pos
      hμ_even hratio_anti hδ ht_δ ht_eq]

/-- General optimal recovery theorem (`\label{T1}`, equation `\eqref{TE}`): under the Section 2
regularity, symmetry, and ratio-monotonicity hypotheses with `cutoffObjective μ ν → ∞`, for
every `δ > 0` there exists `t_δ > 0` solving `cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹`, the optimal
recovery error equals
`δ * Real.sqrt (∫ t in Set.Icc (-t_δ) t_δ, ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t)`,
and `optimalMultiplierMethod μ ν t_δ` attains this optimal error. -/
theorem optimalRecovery_theorem {ν : ℝ → ℝ} {μ : ℝ → ℂ} {δ : ℝ}
    (hν_cont : Continuous ν) (hν_pos : ∀ᵐ t ∂volume, 0 < ν t) (hν_even : Function.Even ν)
    (hμ_cont : Continuous μ) (hμ_pos : ∀ᵐ t ∂volume, 0 < ‖μ t‖)
    (hμ_even : Function.Even (fun t ↦ ‖μ t‖))
    (hratio_anti : AntitoneOn (fun t ↦ ‖μ t‖ / Real.sqrt (ν t)) (Set.Ioi 0))
    (htend : Tendsto (cutoffObjective μ ν) atTop atTop) (hδ : 0 < δ) :
    ∃ t_δ > 0, cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹ ∧
      optimalRecoveryError μ (weightedL2Ellipsoid ν) δ =
        δ * Real.sqrt
          (∫ t in Set.Icc (-t_δ) t_δ,
            ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) ∧
      methodError μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ) =
        optimalRecoveryError μ (weightedL2Ellipsoid ν) δ := by
  obtain ⟨t_δ, ht_δ, ht_eq⟩ := exists_cutoffObjective_eq_inv_sq hν_cont hν_pos hν_even hμ_cont
    hμ_pos hμ_even hratio_anti htend hδ
  exact ⟨t_δ, ht_δ, ht_eq,
    optimalRecoveryError_eq_of_cutoff hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti
      hδ ht_δ ht_eq,
    methodError_eq_optimalRecoveryError_of_cutoff hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even
      hratio_anti hδ ht_δ ht_eq⟩

/-- Joint intended-domain non-vacuity witness for `OptimalRecovery.optimalRecovery_theorem`:
for `μ(t) = 1`, `ν(t) = t ^ 2 + 1`, and `δ = 1`, `optimalRecovery_theorem` produces a cutoff
`t_δ > 0`, exact recovery error equality, and optimality of `optimalMultiplierMethod μ ν t_δ`,
jointly with a nonzero ellipsoid element `x ∈ weightedL2Ellipsoid ν` and an admissible observation
`rademacherShiftRandomL2Fun x δ` of positive variance on `Set.Icc (-1) 1`. -/
theorem optimalRecovery_section2_joint_witness :
    let μ : ℝ → ℂ := fun _ ↦ 1
    let ν : ℝ → ℝ := fun t ↦ t ^ 2 + 1
    let δ : ℝ := 1
    ∃ t_δ > 0, cutoffObjective μ ν t_δ = (δ ^ 2)⁻¹ ∧
      optimalRecoveryError μ (weightedL2Ellipsoid ν) δ =
        δ * Real.sqrt
          (∫ t in Set.Icc (-t_δ) t_δ,
            ‖μ t‖ ^ 2 * optimalMultiplierWeight μ ν t_δ t) ∧
      methodError μ (weightedL2Ellipsoid ν) δ (optimalMultiplierMethod μ ν t_δ) =
        optimalRecoveryError μ (weightedL2Ellipsoid ν) δ ∧
      (∃ x ∈ weightedL2Ellipsoid ν, x ≠ 0 ∧
        rademacherShiftRandomL2Fun x δ ∈ admissibleRandomL2Funs x δ ∧
        ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          (0 : ℝ≥0∞) < ∫⁻ ω,
            ‖(rademacherShiftRandomL2Fun x δ).eval ω t - (x : ℝ → ℂ) t‖ₑ ^ 2
              ∂(rademacherShiftRandomL2Fun x δ).prob) := by
  dsimp only
  obtain ⟨hν_cont, hν_pos, hν_even, hμ_cont, hμ_pos, hμ_even, hratio_anti, htend, hδ, _, hx⟩ :=
    exists_section2_joint_witness
  obtain ⟨t_δ, ht_δ, ht_eq, hE, hm⟩ :=
    optimalRecovery_theorem hν_cont hν_pos hν_even hμ_cont hμ_pos hμ_even hratio_anti htend hδ
  exact ⟨t_δ, ht_δ, ht_eq, hE, hm, hx⟩

end GeneralTheorem

end Papers.arxiv_2405_11363
