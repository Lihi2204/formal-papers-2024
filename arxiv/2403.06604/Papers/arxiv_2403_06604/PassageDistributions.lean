module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyuan Zhou, Roland R. Netz, Benjamin A.
   Dalton, "Rapid state-recrossing kinetics in non-Markovian systems", arXiv:2403.06604 (v1),
   https://arxiv.org/abs/2403.06604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06604.Basic
public import PaperLib.Probability.Renewal.IntegratedTail.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Density

/-!
# Trajectory Passage-Time Relations and Appendix B Heaviside Mapping

Formalizes the trajectory-level ordering between first-to-first passage (`ffp`), all-to-first
passage (`afp`), and transition-path (`tp`) durations (`Fig. 1(b)`) and the Appendix B integral
mapping between `P_{\mathrm{ffp}}(\tau)` and `P_{\mathrm{afp}}(\tau)` for Zhou, Netz, and
Dalton, *"Rapid state-recrossing kinetics in non-Markovian systems"* (`arXiv:2403.06604v1`).

## Main declarations

* `ffpDuration`, `tpDuration`, `afpDuration`, `afpDuration_zero_eq_ffpDuration`,
  `afpDuration_lt_ffpDuration_of_ne_zero`, `tpDuration_le_afpDuration`,
  `afpDuration_le_ffpDuration`, `tpDuration_eq_ffpDuration_iff`: trajectory crossing-time
  relations (`Fig. 1(b)`).
* `heavisideTailTransform`, `afpFromFfp`, `heavisideTailTransform_eq_setIntegral_Ioi`,
  `setIntegral_heavisideTailTransform_Ioi`, `afpFromFfp_eq_const_mul_heavisideTailTransform`,
  `setIntegral_afpFromFfp_Ioi`: Appendix B Heaviside transform and unit normalization.
* `afpFromFfp_eq_integratedTailDensity`: bridge to `MeasureTheory.Measure.integratedTailDensity`.
* `mean_afpFromFfp_eq_second_moment_div`, `mean_afpFromFfp_eq_inspection_paradox`: first moment
  of `P_{\mathrm{afp}}` and renewal inspection-paradox identity.

## Source correspondence

* Section *Results* (`Article.tex:85-90, 99-103, 117`):
  `Fig. 1(b)` crossing-time relations, Eq. `Dist_Rel_main`, and unit normalization.
* Appendix B (`Article.tex:205-275`):
  Heaviside kernel mapping and normalization constant `C` (Eqs. `PP_Rel_1`, `C_Norm`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2403_06604

/-! ### Trajectory Crossing-Time Relations (Fig. 1(b)) -/

/-- First-to-first passage duration
`\tau^{\mathrm{ffp}}_n = t_{\mathrm{arr}} - t_{\mathrm{cross}}(0)` from initial
reactant-minimum entry `tCross 0` to product arrival `tArr` (`Fig. 1(b)`). -/
noncomputable def ffpDuration {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ) : ℝ := tArr - tCross 0

/-- Function-level unfolding of `ffpDuration`. -/
theorem ffpDuration_def {k : ℕ} (tCross : Fin (k + 1) → ℝ) :
    ffpDuration tCross = fun tArr ↦ tArr - tCross 0 := by rfl

/-- Pointwise evaluation of `ffpDuration`. -/
@[simp, grind =]
theorem ffpDuration_apply {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ) :
    ffpDuration tCross tArr = tArr - tCross 0 := by rfl

/-- Transition-path duration `\tau^{\mathrm{tp}}_n = t_{\mathrm{arr}} - t_{\mathrm{cross}}(k)`
from the final reactant-minimum crossing `tCross (Fin.last k)` to `tArr` (`Fig. 1(b)`). -/
noncomputable def tpDuration {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ) : ℝ :=
  tArr - tCross (Fin.last k)

/-- Function-level unfolding of `tpDuration`. -/
theorem tpDuration_def {k : ℕ} (tCross : Fin (k + 1) → ℝ) :
    tpDuration tCross = fun tArr ↦ tArr - tCross (Fin.last k) := by rfl

/-- Pointwise evaluation of `tpDuration`. -/
@[simp, grind =]
theorem tpDuration_apply {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ) :
    tpDuration tCross tArr = tArr - tCross (Fin.last k) := by rfl

/-- All-to-first passage duration
`\tau^{\mathrm{afp}}_{n,i} = t_{\mathrm{arr}} - t_{\mathrm{cross}}(i)` for the `i`-th
reactant-minimum crossing (`Fig. 1(b)`). -/
noncomputable def afpDuration {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ)
    (i : Fin (k + 1)) : ℝ := tArr - tCross i

/-- Function-level unfolding of `afpDuration`. -/
theorem afpDuration_def {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ) :
    afpDuration tCross tArr = fun i ↦ tArr - tCross i := by rfl

/-- Pointwise evaluation of `afpDuration`. -/
@[simp, grind =]
theorem afpDuration_apply {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ) (i : Fin (k + 1)) :
    afpDuration tCross tArr i = tArr - tCross i := by rfl

/-- The initial all-to-first passage duration (`i = 0`) equals `\tau^{\mathrm{ffp}}_n`. -/
theorem afpDuration_zero_eq_ffpDuration {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ) :
    afpDuration tCross tArr 0 = ffpDuration tCross tArr := by rfl

/-- The final all-to-first passage duration (`i = Fin.last k`) equals `\tau^{\mathrm{tp}}_n`. -/
theorem afpDuration_last_eq_tpDuration {k : ℕ} (tCross : Fin (k + 1) → ℝ) (tArr : ℝ) :
    afpDuration tCross tArr (Fin.last k) = tpDuration tCross tArr := by rfl

/-- Strictly increasing crossing times yield strictly decreasing all-to-first passage
durations `i \mapsto \tau^{\mathrm{afp}}_{n,i}`. -/
theorem afpDuration_strictAnti {k : ℕ} {tCross : Fin (k + 1) → ℝ} (hMono : StrictMono tCross)
    (tArr : ℝ) : StrictAnti (afpDuration tCross tArr) :=
  fun _ _ hij ↦ sub_lt_sub_left (hMono hij) tArr

/-- Every subsequent crossing `i \ne 0` yields a strictly shorter all-to-first passage
duration `\tau^{\mathrm{afp}}_{n,i} < \tau^{\mathrm{ffp}}_n`. -/
theorem afpDuration_lt_ffpDuration_of_ne_zero {k : ℕ} {tCross : Fin (k + 1) → ℝ}
    (hMono : StrictMono tCross) (tArr : ℝ) {i : Fin (k + 1)} (hi : i ≠ 0) :
    afpDuration tCross tArr i < ffpDuration tCross tArr :=
  afpDuration_strictAnti hMono tArr (Fin.pos_iff_ne_zero.mpr hi)

/-- Lower bound `\tau^{\mathrm{tp}}_n \le \tau^{\mathrm{afp}}_{n,i}`. -/
theorem tpDuration_le_afpDuration {k : ℕ} {tCross : Fin (k + 1) → ℝ}
    (hMono : StrictMono tCross) (tArr : ℝ) (i : Fin (k + 1)) :
    tpDuration tCross tArr ≤ afpDuration tCross tArr i :=
  (afpDuration_strictAnti hMono tArr).antitone (Fin.le_last i)

/-- Upper bound `\tau^{\mathrm{afp}}_{n,i} \le \tau^{\mathrm{ffp}}_n`. -/
theorem afpDuration_le_ffpDuration {k : ℕ} {tCross : Fin (k + 1) → ℝ}
    (hMono : StrictMono tCross) (tArr : ℝ) (i : Fin (k + 1)) :
    afpDuration tCross tArr i ≤ ffpDuration tCross tArr :=
  (afpDuration_strictAnti hMono tArr).antitone (Fin.zero_le i)

/-- Ordering `\tau^{\mathrm{tp}}_n \le \tau^{\mathrm{ffp}}_n`. -/
theorem tpDuration_le_ffpDuration {k : ℕ} {tCross : Fin (k + 1) → ℝ}
    (hMono : StrictMono tCross) (tArr : ℝ) :
    tpDuration tCross tArr ≤ ffpDuration tCross tArr :=
  tpDuration_le_afpDuration hMono tArr 0

/-- Positivity of `\tau^{\mathrm{tp}}_n` when `tCross (Fin.last k) < tArr`. -/
theorem tpDuration_pos {k : ℕ} {tCross : Fin (k + 1) → ℝ} {tArr : ℝ}
    (hArr : tCross (Fin.last k) < tArr) : 0 < tpDuration tCross tArr :=
  sub_pos.mpr hArr

/-- Positivity of `\tau^{\mathrm{afp}}_{n,i}` when `StrictMono tCross` and
`tCross (Fin.last k) < tArr`. -/
theorem afpDuration_pos {k : ℕ} {tCross : Fin (k + 1) → ℝ} (hMono : StrictMono tCross)
    {tArr : ℝ} (hArr : tCross (Fin.last k) < tArr) (i : Fin (k + 1)) :
    0 < afpDuration tCross tArr i :=
  (tpDuration_pos hArr).trans_le (tpDuration_le_afpDuration hMono tArr i)

/-- Positivity of `\tau^{\mathrm{ffp}}_n` when `StrictMono tCross` and
`tCross (Fin.last k) < tArr`. -/
theorem ffpDuration_pos {k : ℕ} {tCross : Fin (k + 1) → ℝ} (hMono : StrictMono tCross)
    {tArr : ℝ} (hArr : tCross (Fin.last k) < tArr) :
    0 < ffpDuration tCross tArr :=
  afpDuration_pos hMono hArr 0

/-- `\tau^{\mathrm{tp}}_n = \tau^{\mathrm{ffp}}_n \iff k = 0` (no state-recrossing oscillations). -/
theorem tpDuration_eq_ffpDuration_iff {k : ℕ} {tCross : Fin (k + 1) → ℝ}
    (hMono : StrictMono tCross) (tArr : ℝ) :
    tpDuration tCross tArr = ffpDuration tCross tArr ↔ k = 0 := by
  rw [tpDuration_apply, ffpDuration_apply, sub_right_inj, hMono.injective.eq_iff, Fin.ext_iff]
  rfl

/-! ### Heaviside Tail Transform and Appendix B Mapping -/

/-- Unnormalized Heaviside kernel transform
`\int_0^\infty P_{\mathrm{ffp}}(\tau') H(\tau' - \tau)\,d\tau'` (Appendix B, Eq. `PP_Rel_1`). -/
noncomputable def heavisideTailTransform (pFfp : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ τ' in Ioi (0 : ℝ), pFfp τ' * heavisideStep (τ' - τ)

/-- Function-level unfolding of `heavisideTailTransform`. -/
theorem heavisideTailTransform_def (pFfp : ℝ → ℝ) :
    heavisideTailTransform pFfp =
      fun τ ↦ ∫ τ' in Ioi (0 : ℝ), pFfp τ' * heavisideStep (τ' - τ) := by rfl

/-- Pointwise evaluation of `heavisideTailTransform`. -/
@[simp, grind =]
theorem heavisideTailTransform_apply (pFfp : ℝ → ℝ) (τ : ℝ) :
    heavisideTailTransform pFfp τ =
      ∫ τ' in Ioi (0 : ℝ), pFfp τ' * heavisideStep (τ' - τ) := by rfl

/-- Normalized all-to-first passage-time density
`P_{\mathrm{afp}}(\tau) = (\int_\tau^\infty P_{\mathrm{ffp}}(\tau')\,d\tau') /
(\int_0^\infty P_{\mathrm{ffp}}(\tau') \tau'\,d\tau')` (Eq. `Dist_Rel_main`). -/
noncomputable def afpFromFfp (pFfp : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ τ' in Ioi τ, pFfp τ') / (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ')

/-- Function-level unfolding of `afpFromFfp`. -/
theorem afpFromFfp_def (pFfp : ℝ → ℝ) :
    afpFromFfp pFfp =
      fun τ ↦ (∫ τ' in Ioi τ, pFfp τ') / (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ') := by rfl

/-- Pointwise evaluation of `afpFromFfp`. -/
@[simp, grind =]
theorem afpFromFfp_apply (pFfp : ℝ → ℝ) (τ : ℝ) :
    afpFromFfp pFfp τ =
      (∫ τ' in Ioi τ, pFfp τ') / (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ') := by rfl

private lemma measurable_heavisideStep : Measurable heavisideStep := by
  rw [heavisideStep_def]
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma lintegral_Ioi_ofReal_mul_heavisideStep (pFfp : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫⁻ τ' in Ioi (0 : ℝ), ENNReal.ofReal (pFfp τ' * heavisideStep (τ' - τ))) =
      ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ') := by
  have hae : (fun τ' ↦ ENNReal.ofReal (pFfp τ' * heavisideStep (τ' - τ))) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))]
      (Ioi τ).indicator (fun τ' ↦ ENNReal.ofReal (pFfp τ')) := by
    have hne : ∀ᵐ τ' : ℝ ∂volume.restrict (Ioi (0 : ℝ)), τ' ≠ τ := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with τ' hneτ
    rcases lt_or_gt_of_ne hneτ with hlt | hgt
    · rw [heavisideStep_of_neg (sub_neg.mpr hlt), mul_zero, ENNReal.ofReal_zero,
        Set.indicator_of_notMem (not_lt.mpr hlt.le)]
    · rw [heavisideStep_of_nonneg (sub_nonneg.mpr hgt.le), mul_one, Set.indicator_of_mem hgt]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hτ)]

private lemma lintegral_Ioi_ofReal_weighted_heavisideStep (w : ℝ → ℝ) (τ' : ℝ) :
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (w τ * heavisideStep (τ' - τ))) =
      ∫⁻ τ in Ioc 0 τ', ENNReal.ofReal (w τ) := by
  have heq : EqOn (fun τ ↦ ENNReal.ofReal (w τ * heavisideStep (τ' - τ)))
      ((Ioc 0 τ').indicator (fun τ ↦ ENNReal.ofReal (w τ))) (Ioi (0 : ℝ)) := by
    intro τ hτ
    dsimp only
    by_cases hle : τ ≤ τ'
    · rw [heavisideStep_of_nonneg (sub_nonneg.mpr hle), mul_one,
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hτ, hle⟩)]
    · rw [heavisideStep_of_neg (sub_neg.mpr (not_le.mp hle)), mul_zero, ENNReal.ofReal_zero,
        Set.indicator_of_notMem fun h ↦ hle (Set.mem_Ioc.mp h).2]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

private lemma lintegral_swap_weighted_heavisideStep {pFfp w : ℝ → ℝ}
    (hp_meas : Measurable pFfp) (hp_nonneg : ∀ τ', 0 ≤ pFfp τ')
    (hw_meas : Measurable w) (hw_nonneg : ∀ τ, 0 ≤ w τ) :
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (w τ) * ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ')) =
      ∫⁻ τ' in Ioi (0 : ℝ),
        ENNReal.ofReal (pFfp τ') * ∫⁻ τ in Ioc 0 τ', ENNReal.ofReal (w τ) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hf_meas : Measurable (Function.uncurry
      fun τ τ' : ℝ ↦ ENNReal.ofReal (w τ * (pFfp τ' * heavisideStep (τ' - τ)))) :=
    ((hw_meas.comp measurable_fst).mul ((hp_meas.comp measurable_snd).mul
      (measurable_heavisideStep.comp (measurable_snd.sub measurable_fst)))).ennreal_ofReal
  have hswap := lintegral_lintegral_swap (μ := μ₀) (ν := μ₀) hf_meas.aemeasurable
  have hlhs : (∫⁻ τ, (∫⁻ τ', ENNReal.ofReal (w τ * (pFfp τ' * heavisideStep (τ' - τ))) ∂μ₀) ∂μ₀) =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (w τ) * ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ') := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hmul : (fun τ' ↦ ENNReal.ofReal (w τ * (pFfp τ' * heavisideStep (τ' - τ)))) =
        fun τ' ↦ ENNReal.ofReal (w τ) * ENNReal.ofReal (pFfp τ' * heavisideStep (τ' - τ)) := by
      ext τ'; exact ENNReal.ofReal_mul (hw_nonneg τ)
    have hmeas1 : Measurable fun τ' ↦ ENNReal.ofReal (pFfp τ' * heavisideStep (τ' - τ)) :=
      (hp_meas.mul
        (measurable_heavisideStep.comp (measurable_id.sub measurable_const))).ennreal_ofReal
    rw [hmul, lintegral_const_mul _ hmeas1,
      lintegral_Ioi_ofReal_mul_heavisideStep pFfp (le_of_lt hτ)]
  have hrhs : (∫⁻ τ', (∫⁻ τ, ENNReal.ofReal (w τ * (pFfp τ' * heavisideStep (τ' - τ))) ∂μ₀) ∂μ₀) =
      ∫⁻ τ' in Ioi (0 : ℝ),
        ENNReal.ofReal (pFfp τ') * ∫⁻ τ in Ioc 0 τ', ENNReal.ofReal (w τ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ' _ ↦ ?_
    have hmul : (fun τ ↦ ENNReal.ofReal (w τ * (pFfp τ' * heavisideStep (τ' - τ)))) =
        fun τ ↦ ENNReal.ofReal (pFfp τ') * ENNReal.ofReal (w τ * heavisideStep (τ' - τ)) := by
      ext τ
      rw [← mul_assoc, mul_comm (w τ) (pFfp τ'), mul_assoc, ENNReal.ofReal_mul (hp_nonneg τ')]
    have hmeas2 : Measurable fun τ ↦ ENNReal.ofReal (w τ * heavisideStep (τ' - τ)) :=
      (hw_meas.mul
        (measurable_heavisideStep.comp (measurable_const.sub measurable_id))).ennreal_ofReal
    rw [hmul, lintegral_const_mul _ hmeas2, lintegral_Ioi_ofReal_weighted_heavisideStep w τ']
  rw [← hlhs, hswap, hrhs]

private lemma lintegral_swap_heavisideStep {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ') :
    (∫⁻ τ in Ioi (0 : ℝ), ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ')) =
      ∫⁻ τ' in Ioi (0 : ℝ), ENNReal.ofReal (pFfp τ' * τ') := by
  have h := lintegral_swap_weighted_heavisideStep hp_meas hp_nonneg
    (w := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one)
  simp only [ENNReal.ofReal_one, one_mul, setLIntegral_const, Real.volume_Ioc, sub_zero] at h
  refine h.trans (setLIntegral_congr_fun measurableSet_Ioi fun τ' _ ↦ ?_)
  exact (ENNReal.ofReal_mul (hp_nonneg τ')).symm

private lemma integrableOn_Ioi_of_pos {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ')
    (hp_int : IntegrableOn (fun τ' ↦ pFfp τ' * τ') (Ioi (0 : ℝ))) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn pFfp (Ioi τ) := by
  have hlt_top : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ τ' in Ioi s, ENNReal.ofReal (pFfp τ')) < ⊤ := by
    rw [lintegral_swap_heavisideStep hp_meas hp_nonneg]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun τ' ↦ pFfp τ' * τ' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ' hτ'
      exact mul_nonneg (hp_nonneg τ') (le_of_lt hτ')
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int hnn]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫⁻ τ' in Ioi s, ENNReal.ofReal (pFfp τ')) < ⊤ :=
    ae_lt_top (Antitone.measurable fun _ _ h ↦ lintegral_mono_set (Ioi_subset_Ioi h)) hlt_top.ne
  have hpos_meas : (volume.restrict (Ioi (0 : ℝ))) (Ioo 0 τ) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
      Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hτ)).ne'
  have hex : ∃ s ∈ Ioo 0 τ, (∫⁻ τ' in Ioi s, ENNReal.ofReal (pFfp τ')) < ⊤ := by
    by_contra! hall
    have hsub : Ioo 0 τ ⊆ {s | ¬ (∫⁻ τ' in Ioi s, ENNReal.ofReal (pFfp τ')) < ⊤} :=
      fun s hs hlt ↦ (hall s hs).not_gt hlt
    exact hpos_meas (measure_mono_null hsub (ae_iff.mp hae_fin))
  obtain ⟨s, hs_mem, hs_fin⟩ := hex
  refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have henorm : (∫⁻ τ' in Ioi τ, ‖pFfp τ'‖ₑ) = ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ') := by
    refine lintegral_congr fun τ' ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hp_nonneg τ')]
  rw [henorm]
  exact (lintegral_mono_set (Ioi_subset_Ioi hs_mem.2.le)).trans_lt hs_fin

/-- For every `\tau \ge 0`, the Heaviside tail transform restricts the domain of integration from
`(0, \infty)` to `(\tau, \infty)` (Appendix B, Eqs. `B7`–`B8`). -/
theorem heavisideTailTransform_eq_setIntegral_Ioi (pFfp : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    heavisideTailTransform pFfp τ = ∫ τ' in Ioi τ, pFfp τ' := by
  rw [heavisideTailTransform_apply]
  have hae : (fun τ' ↦ pFfp τ' * heavisideStep (τ' - τ)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioi τ).indicator pFfp := by
    have hne : ∀ᵐ τ' : ℝ ∂volume.restrict (Ioi (0 : ℝ)), τ' ≠ τ := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with τ' hneτ
    rcases lt_or_gt_of_ne hneτ with hlt | hgt
    · rw [heavisideStep_of_neg (sub_neg.mpr hlt), mul_zero,
        Set.indicator_of_notMem (not_lt.mpr hlt.le)]
    · rw [heavisideStep_of_nonneg (sub_nonneg.mpr hgt.le), mul_one, Set.indicator_of_mem hgt]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hτ)]

private lemma heavisideTailTransform_nonneg {pFfp : ℝ → ℝ} (hp_nonneg : ∀ τ', 0 ≤ pFfp τ')
    {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ heavisideTailTransform pFfp τ := by
  rw [heavisideTailTransform_eq_setIntegral_Ioi pFfp hτ]
  exact setIntegral_nonneg measurableSet_Ioi fun τ' _ ↦ hp_nonneg τ'

private lemma ofReal_heavisideTailTransform_eq {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ')
    (hp_int : IntegrableOn (fun τ' ↦ pFfp τ' * τ') (Ioi (0 : ℝ))) {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal (heavisideTailTransform pFfp τ) =
      ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ') := by
  rw [heavisideTailTransform_eq_setIntegral_Ioi pFfp (le_of_lt hτ),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_of_pos hp_meas hp_nonneg hp_int hτ)
      (ae_of_all _ hp_nonneg)]

/-- Integrability of `heavisideTailTransform pFfp` on `(0, \infty)`. -/
theorem integrableOn_heavisideTailTransform_Ioi {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ')
    (hp_int : IntegrableOn (fun τ' ↦ pFfp τ' * τ') (Ioi (0 : ℝ))) :
    IntegrableOn (heavisideTailTransform pFfp) (Ioi (0 : ℝ)) := by
  have hae_eq : heavisideTailTransform pFfp =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun τ ↦ (∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ')).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [← ofReal_heavisideTailTransform_eq hp_meas hp_nonneg hp_int hτ,
      ENNReal.toReal_ofReal (heavisideTailTransform_nonneg hp_nonneg (le_of_lt hτ))]
  have hmeas_rhs : Measurable fun τ : ℝ ↦ (∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ')).toReal :=
    (Antitone.measurable fun _ _ h ↦ lintegral_mono_set (Ioi_subset_Ioi h)).ennreal_toReal
  refine ⟨hmeas_rhs.aestronglyMeasurable.congr hae_eq.symm, ?_⟩
  rw [hasFiniteIntegral_def]
  have henorm : (∫⁻ τ in Ioi (0 : ℝ), ‖heavisideTailTransform pFfp τ‖ₑ) =
      ∫⁻ τ' in Ioi (0 : ℝ), ENNReal.ofReal (pFfp τ' * τ') := by
    rw [← lintegral_swap_heavisideStep hp_meas hp_nonneg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (heavisideTailTransform_nonneg hp_nonneg (le_of_lt hτ)),
      ofReal_heavisideTailTransform_eq hp_meas hp_nonneg hp_int hτ]
  rw [henorm]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun τ' ↦ pFfp τ' * τ' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ' hτ'
    exact mul_nonneg (hp_nonneg τ') (le_of_lt hτ')
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int hnn]
  exact ENNReal.ofReal_lt_top

/-- Tonelli / Fubini integral identity for the Heaviside tail transform:
`\int_0^\infty \int_0^\infty P_{\mathrm{ffp}}(\tau') H(\tau' - \tau)\,d\tau'\,d\tau =
\int_0^\infty P_{\mathrm{ffp}}(\tau') \tau'\,d\tau'` (Appendix B, Eqs. `B3`–`B5`). -/
theorem setIntegral_heavisideTailTransform_Ioi {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ')
    (hp_int : IntegrableOn (fun τ' ↦ pFfp τ' * τ') (Ioi (0 : ℝ))) :
    ∫ τ in Ioi (0 : ℝ), heavisideTailTransform pFfp τ =
      ∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ' := by
  have hint_lhs := integrableOn_heavisideTailTransform_Ioi hp_meas hp_nonneg hp_int
  have hnonneg_lhs : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] heavisideTailTransform pFfp := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact heavisideTailTransform_nonneg hp_nonneg (le_of_lt hτ)
  have hnonneg_rhs : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun τ' ↦ pFfp τ' * τ' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ' hτ'
    exact mul_nonneg (hp_nonneg τ') (le_of_lt hτ')
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_lhs hint_lhs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnonneg_rhs hp_int.aestronglyMeasurable]
  congr 1
  rw [← lintegral_swap_heavisideStep hp_meas hp_nonneg]
  exact setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦
    ofReal_heavisideTailTransform_eq hp_meas hp_nonneg hp_int hτ

/-- Equivalence between `afpFromFfp pFfp \tau` and `C * heavisideTailTransform pFfp \tau` with
normalization constant `C = (\int_0^\infty P_{\mathrm{ffp}}(\tau') \tau'\,d\tau')^{-1}` for
`\tau \ge 0` (Appendix B, Eqs. `PP_Rel_1`, `C_Norm`). -/
theorem afpFromFfp_eq_const_mul_heavisideTailTransform (pFfp : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    afpFromFfp pFfp τ =
      (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ')⁻¹ * heavisideTailTransform pFfp τ := by
  rw [afpFromFfp_apply, heavisideTailTransform_eq_setIntegral_Ioi pFfp hτ, div_eq_inv_mul]

/-- Unit normalization `\int_0^\infty P_{\mathrm{afp}}(\tau)\,d\tau = 1` of the all-to-first
passage density (`Article.tex:117` and Appendix B). -/
theorem setIntegral_afpFromFfp_Ioi {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ')
    (hp_int : IntegrableOn (fun τ' ↦ pFfp τ' * τ') (Ioi (0 : ℝ)))
    (hp_pos : 0 < ∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ') :
    ∫ τ in Ioi (0 : ℝ), afpFromFfp pFfp τ = 1 := by
  have hae : afpFromFfp pFfp =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun τ ↦ (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ')⁻¹ * heavisideTailTransform pFfp τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact afpFromFfp_eq_const_mul_heavisideTailTransform pFfp (le_of_lt hτ)
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_heavisideTailTransform_Ioi hp_meas hp_nonneg hp_int, inv_mul_cancel₀ hp_pos.ne']

/-! ### Bridge to `PaperLib` Integrated-Tail Equilibrium Density -/

private lemma integrableOn_of_setIntegral_eq_one {pFfp : ℝ → ℝ}
    (hp_norm : ∫ τ' in Ioi (0 : ℝ), pFfp τ' = 1) :
    IntegrableOn pFfp (Ioi (0 : ℝ)) := by
  by_contra hnot
  rw [integral_undef hnot] at hp_norm
  exact zero_ne_one hp_norm

/-- The Borel measure on `\mathbb{R}` with Lebesgue density `pFfp \cdot \mathbf{1}_{(0,\infty)}`
is a probability measure whenever `pFfp` is nonnegative and integrates to `1` over `(0, \infty)`. -/
theorem isProbabilityMeasure_withDensity_of_pos_norm {pFfp : ℝ → ℝ}
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ') (hp_norm : ∫ τ' in Ioi (0 : ℝ), pFfp τ' = 1) :
    IsProbabilityMeasure
      (volume.withDensity fun τ' ↦ ENNReal.ofReal (if 0 < τ' then pFfp τ' else 0)) := by
  let f : ℝ → ℝ := fun τ' ↦ if 0 < τ' then pFfp τ' else 0
  have hf_eq : f = (Ioi (0 : ℝ)).indicator pFfp := by ext τ'; simp [f, Set.indicator]
  have hf_int : Integrable f volume := by
    rw [hf_eq]
    exact (integrableOn_of_setIntegral_eq_one hp_norm).integrable_indicator measurableSet_Ioi
  have hf_nn : ∀ τ', 0 ≤ f τ' := fun τ' ↦ by
    dsimp [f]; split_ifs <;> [exact hp_nonneg τ'; exact le_rfl]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_eq,
    integral_indicator measurableSet_Ioi, hp_norm, ENNReal.ofReal_one]

/-- Renewal integrated-tail bridge: for `\mu = \mathrm{volume}.\mathrm{withDensity}(\tau' \mapsto
\mathrm{ofReal}(P_{\mathrm{ffp}}(\tau')\,\mathbf{1}_{(0,\infty)}(\tau')))`,
`MeasureTheory.Measure.integratedTailDensity` equals `afpFromFfp pFfp` at every `\tau > 0`. -/
theorem afpFromFfp_eq_integratedTailDensity {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ') (hp_norm : ∫ τ' in Ioi (0 : ℝ), pFfp τ' = 1)
    (hp_pos : 0 < ∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ') {τ : ℝ} (hτ : 0 < τ) :
    PaperLib.MeasureTheory.Measure.integratedTailDensity
      (volume.withDensity fun τ' ↦ ENNReal.ofReal (if 0 < τ' then pFfp τ' else 0)) τ =
      afpFromFfp pFfp τ := by
  let f : ℝ → ℝ := fun τ' ↦ if 0 < τ' then pFfp τ' else 0
  let μ : Measure ℝ := volume.withDensity fun τ' ↦ ENNReal.ofReal (f τ')
  have hf_eq : f = (Ioi (0 : ℝ)).indicator pFfp := by ext τ'; simp [f, Set.indicator]
  have hf_meas : Measurable f := Measurable.ite measurableSet_Ioi hp_meas measurable_const
  have hf_nn : ∀ τ', 0 ≤ f τ' := fun τ' ↦ by
    dsimp [f]; split_ifs <;> [exact hp_nonneg τ'; exact le_rfl]
  have hf_int : Integrable f volume := by
    rw [hf_eq]
    exact (integrableOn_of_setIntegral_eq_one hp_norm).integrable_indicator measurableSet_Ioi
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_of_pos_norm hp_nonneg hp_norm
  have htail_real : μ.real (Ioi τ) = ∫ τ' in Ioi τ, pFfp τ' := by
    have hμ : μ.real (Ioi τ) = (μ (Ioi τ)).toReal := rfl
    rw [hμ, withDensity_apply _ measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hf_nn _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ' hτ' ↦ ?_
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hτ.trans hτ') hnot
  have hmean : ∫ y, y ∂μ = ∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ' := by
    rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable
      (ae_of_all _ hf_nn) (fun y ↦ y)]
    have hmul_eq : (fun y ↦ f y • y) = (Ioi (0 : ℝ)).indicator (fun y ↦ pFfp y * y) := by
      ext y; by_cases hy : 0 < y <;> simp [f, hy, smul_eq_mul]
    rw [hmul_eq, integral_indicator measurableSet_Ioi]
  rw [PaperLib.MeasureTheory.Measure.integratedTailDensity_of_pos hτ (measure_lt_top μ _)
    (by rw [hmean]; exact hp_pos), htail_real, hmean, afpFromFfp_apply]

/-! ### Second-Moment Ratio and Renewal Inspection Paradox -/

private lemma lintegral_swap_id_mul_heavisideStep {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ') :
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ')) =
      ∫⁻ τ' in Ioi (0 : ℝ), ENNReal.ofReal (pFfp τ' * (τ' ^ 2 / 2)) := by
  have h := lintegral_swap_weighted_heavisideStep hp_meas hp_nonneg
    (w := fun τ : ℝ ↦ max τ 0) (measurable_id.max measurable_const) (fun _ ↦ le_max_right _ _)
  have hlhs : (∫⁻ τ in Ioi (0 : ℝ),
      ENNReal.ofReal (max τ 0) * ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ')) =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * ∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ') :=
    setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by rw [max_eq_left (le_of_lt hτ)]
  rw [← hlhs, h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ' hτ' ↦ ?_
  have hnn_id : 0 ≤ᵐ[volume.restrict (Ioc 0 τ')] fun τ : ℝ ↦ τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ; exact le_of_lt hτ.1
  have hcongr : (∫⁻ τ in Ioc 0 τ', ENNReal.ofReal (max τ 0)) =
      ∫⁻ τ in Ioc 0 τ', ENNReal.ofReal τ :=
    setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by rw [max_eq_left (le_of_lt hτ.1)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal intervalIntegral.intervalIntegrable_id.1
    hnn_id, ← intervalIntegral.integral_of_le hτ'.le, integral_id, zero_pow two_ne_zero,
    sub_zero, ← ENNReal.ofReal_mul (hp_nonneg τ')]

/-- First moment of `P_{\mathrm{afp}}` in terms of the first and second moments of
`P_{\mathrm{ffp}}`:
`\int_0^\infty \tau P_{\mathrm{afp}}(\tau)\,d\tau =
(\int_0^\infty P_{\mathrm{ffp}}(\tau') \tau'^2\,d\tau') /
(2 \int_0^\infty P_{\mathrm{ffp}}(\tau') \tau'\,d\tau')`. -/
theorem mean_afpFromFfp_eq_second_moment_div {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ')
    (hp_int₁ : IntegrableOn (fun τ' ↦ pFfp τ' * τ') (Ioi (0 : ℝ)))
    (hp_int₂ : IntegrableOn (fun τ' ↦ pFfp τ' * τ' ^ 2) (Ioi (0 : ℝ)))
    (hp_pos : 0 < ∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ') :
    ∫ τ in Ioi (0 : ℝ), τ * afpFromFfp pFfp τ =
      (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ' ^ 2) / (2 * ∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ') := by
  have hhalf_fn : (fun τ' ↦ pFfp τ' * (τ' ^ 2 / 2)) = fun τ' ↦ (pFfp τ' * τ' ^ 2) / 2 := by
    ext τ'; ring
  have hint_half : IntegrableOn (fun τ' ↦ pFfp τ' * (τ' ^ 2 / 2)) (Ioi (0 : ℝ)) :=
    hhalf_fn ▸ hp_int₂.div_const 2
  have hmeas_ht : AEStronglyMeasurable (fun τ ↦ τ * heavisideTailTransform pFfp τ)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hae_eq : (fun τ ↦ τ * heavisideTailTransform pFfp τ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun τ ↦ τ * (∫⁻ τ' in Ioi τ, ENNReal.ofReal (pFfp τ')).toReal := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [← ofReal_heavisideTailTransform_eq hp_meas hp_nonneg hp_int₁ hτ,
        ENNReal.toReal_ofReal (heavisideTailTransform_nonneg hp_nonneg (le_of_lt hτ))]
    exact (measurable_id.mul ((Antitone.measurable fun _ _ h ↦
      lintegral_mono_set (Ioi_subset_Ioi h)).ennreal_toReal)).aestronglyMeasurable.congr hae_eq.symm
  have hlint : (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ * heavisideTailTransform pFfp τ)) =
      ∫⁻ τ' in Ioi (0 : ℝ), ENNReal.ofReal (pFfp τ' * (τ' ^ 2 / 2)) := by
    rw [← lintegral_swap_id_mul_heavisideStep hp_meas hp_nonneg]
    exact setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
      rw [ENNReal.ofReal_mul (le_of_lt hτ),
        ofReal_heavisideTailTransform_eq hp_meas hp_nonneg hp_int₁ hτ]
  have hnn_rhs : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun τ' ↦ pFfp τ' * (τ' ^ 2 / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ' _
    exact mul_nonneg (hp_nonneg τ') (div_nonneg (sq_nonneg τ') zero_le_two)
  have hnonneg_lhs : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun τ ↦ τ * heavisideTailTransform pFfp τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact mul_nonneg (le_of_lt hτ) (heavisideTailTransform_nonneg hp_nonneg (le_of_lt hτ))
  have hint_ht : IntegrableOn (fun τ ↦ τ * heavisideTailTransform pFfp τ) (Ioi (0 : ℝ)) := by
    refine ⟨hmeas_ht, ?_⟩
    rw [hasFiniteIntegral_def]
    have henorm : (∫⁻ τ in Ioi (0 : ℝ), ‖τ * heavisideTailTransform pFfp τ‖ₑ) =
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ * heavisideTailTransform pFfp τ) :=
      setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
          (mul_nonneg (le_of_lt hτ) (heavisideTailTransform_nonneg hp_nonneg (le_of_lt hτ)))]
    rw [henorm, hlint, ← ofReal_integral_eq_lintegral_ofReal hint_half hnn_rhs]
    exact ENNReal.ofReal_lt_top
  have hmean_ht : ∫ τ in Ioi (0 : ℝ), τ * heavisideTailTransform pFfp τ =
      (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ' ^ 2) / 2 := by
    rw [← integral_div, ← hhalf_fn,
      integral_eq_lintegral_of_nonneg_ae hnonneg_lhs hint_ht.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hnn_rhs hint_half.aestronglyMeasurable, hlint]
  have hae_afp : (fun τ ↦ τ * afpFromFfp pFfp τ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun τ ↦ (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ')⁻¹ * (τ * heavisideTailTransform pFfp τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [afpFromFfp_eq_const_mul_heavisideTailTransform pFfp (le_of_lt hτ)]; ring
  rw [integral_congr_ae hae_afp, integral_const_mul, hmean_ht]
  field_simp [hp_pos.ne']

/-- Renewal inspection-paradox identity: for a unit-normalized `P_{\mathrm{ffp}}` with mean
`\tau_{\mathrm{ffp}} = \int_0^\infty P_{\mathrm{ffp}}(\tau')\tau'\,d\tau' > 0` and variance
`\sigma_{\mathrm{ffp}}^2 =
\int_0^\infty P_{\mathrm{ffp}}(\tau')(\tau' - \tau_{\mathrm{ffp}})^2\,d\tau'`,
`\tau_{\mathrm{afp}} =
\tau_{\mathrm{ffp}} / 2 + \sigma_{\mathrm{ffp}}^2 / (2 \tau_{\mathrm{ffp}})`. -/
theorem mean_afpFromFfp_eq_inspection_paradox {pFfp : ℝ → ℝ} (hp_meas : Measurable pFfp)
    (hp_nonneg : ∀ τ', 0 ≤ pFfp τ') (hp_norm : ∫ τ' in Ioi (0 : ℝ), pFfp τ' = 1)
    (hp_int₁ : IntegrableOn (fun τ' ↦ pFfp τ' * τ') (Ioi (0 : ℝ)))
    (hp_int₂ : IntegrableOn (fun τ' ↦ pFfp τ' * τ' ^ 2) (Ioi (0 : ℝ)))
    (hp_pos : 0 < ∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ') :
    let τFfp := ∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ'
    let σSq := ∫ τ' in Ioi (0 : ℝ), pFfp τ' * (τ' - τFfp) ^ 2
    ∫ τ in Ioi (0 : ℝ), τ * afpFromFfp pFfp τ = τFfp / 2 + σSq / (2 * τFfp) := by
  intro τFfp σSq
  have hp_int₀ : IntegrableOn pFfp (Ioi (0 : ℝ)) := integrableOn_of_setIntegral_eq_one hp_norm
  have hsub_int : IntegrableOn
      (fun τ' ↦ pFfp τ' * τ' ^ 2 - 2 * τFfp * (pFfp τ' * τ')) (Ioi (0 : ℝ)) :=
    hp_int₂.sub (hp_int₁.const_mul (2 * τFfp))
  have hvar : σSq = (∫ τ' in Ioi (0 : ℝ), pFfp τ' * τ' ^ 2) - τFfp ^ 2 := by
    have hexp : (fun τ' ↦ pFfp τ' * (τ' - τFfp) ^ 2) =
        fun τ' ↦ (pFfp τ' * τ' ^ 2 - 2 * τFfp * (pFfp τ' * τ')) + τFfp ^ 2 * pFfp τ' := by
      ext τ'; ring
    change ∫ τ' in Ioi (0 : ℝ), pFfp τ' * (τ' - τFfp) ^ 2 = _
    rw [hexp, integral_add hsub_int (hp_int₀.const_mul (τFfp ^ 2)),
      integral_sub hp_int₂ (hp_int₁.const_mul (2 * τFfp)),
      integral_const_mul, integral_const_mul, hp_norm]
    dsimp only [τFfp]; ring
  rw [mean_afpFromFfp_eq_second_moment_div hp_meas hp_nonneg hp_int₁ hp_int₂ hp_pos, hvar]
  dsimp only [τFfp]; field_simp [hp_pos.ne']; ring

end Papers.arxiv_2403_06604
