module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import TauCeti.MeasureTheory.Function.L2Space

/-!
# Piecewise-Linear Time Cutoff and Endpoint-Averaging Limits

Formalizes the piecewise-linear temporal cutoff `η_σ` and its weak time derivative `η_σ'` on
`(0, T)` (`main.tex`, `arXiv:2407.10134`), establishing boundedness,
continuity, compact support in `[σ, T - σ]`, `HasWeakLineDerivOn` regularity, and exact averaging
limits as `σ → 0⁺`.

## Main declarations

* `Papers.«arxiv-2407.10134».timeCutoff`, `Papers.«arxiv-2407.10134».timeCutoffDeriv`:
  piecewise-linear temporal cutoff supported in `[σ, T - σ]` and its weak derivative on `(0, T)`.
* `Papers.«arxiv-2407.10134».hasWeakLineDerivOn_timeCutoff`,
  `Papers.«arxiv-2407.10134».tendsto_timeCutoff_ae`,
  `Papers.«arxiv-2407.10134».integral_timeCutoffDeriv_smul`,
  `Papers.«arxiv-2407.10134».integral_timeCutoffDeriv_mul_continuous`,
  `Papers.«arxiv-2407.10134».integral_timeCutoffDeriv_mul_inner_of_memLp`,
  `Papers.«arxiv-2407.10134».tendsto_integral_timeCutoffDeriv_mul_of_continuousOn`:
  weak differentiability, pointwise convergence to `1` on `(0, T)`, and derivative-averaging
  limits as `σ → 0⁺`.

## Source correspondence (`main.tex`)

* `\label{cut-off}` (lines 195--200) — `timeCutoff`, `timeCutoffDeriv`,
  `hasWeakLineDerivOn_timeCutoff`, `integral_timeCutoffDeriv_mul_continuous`,
  `tendsto_integral_timeCutoffDeriv_mul_of_continuousOn`, `tendsto_timeCutoff_ae`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Topology

/-! ### Piecewise-linear time cutoff and its weak derivative -/

section TimeCutoff

/-- Piecewise-linear temporal cutoff `η_σ` vanishing outside `(σ, T - σ)` and equal to `1` on
`[2 * σ, T - 2 * σ]` when `0 < σ < T / 4`. -/
def timeCutoff (T σ t : ℝ) : ℝ :=
  if σ ≤ t ∧ t < 2 * σ then (t - σ) / σ
  else if 2 * σ ≤ t ∧ t ≤ T - 2 * σ then 1
  else if T - 2 * σ < t ∧ t ≤ T - σ then (T - t - σ) / σ
  else 0

/-- Unfolding equality for `timeCutoff`. -/
theorem timeCutoff_def (T σ t : ℝ) : timeCutoff T σ t =
    if σ ≤ t ∧ t < 2 * σ then (t - σ) / σ
    else if 2 * σ ≤ t ∧ t ≤ T - 2 * σ then 1
    else if T - 2 * σ < t ∧ t ≤ T - σ then (T - t - σ) / σ
    else 0 := by
  rw [timeCutoff]

/-- Weak time derivative `η_σ'` of `timeCutoff`. -/
def timeCutoffDeriv (T σ t : ℝ) : ℝ :=
  if σ ≤ t ∧ t < 2 * σ then σ⁻¹
  else if T - 2 * σ < t ∧ t ≤ T - σ then -σ⁻¹
  else 0

/-- Unfolding equality for `timeCutoffDeriv`. -/
theorem timeCutoffDeriv_def (T σ t : ℝ) : timeCutoffDeriv T σ t =
    if σ ≤ t ∧ t < 2 * σ then σ⁻¹
    else if T - 2 * σ < t ∧ t ≤ T - σ then -σ⁻¹
    else 0 := by
  rw [timeCutoffDeriv]

private lemma timeCutoff_eq_max_min {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) (t : ℝ) :
    timeCutoff T σ t = max 0 (min 1 (min ((t - σ) / σ) ((T - t - σ) / σ))) := by
  rw [timeCutoff_def]
  have h4 : 4 * σ < T := by linarith
  by_cases h1 : σ ≤ t ∧ t < 2 * σ
  · have hlt : (t - σ) / σ < 1 := (div_lt_one hσ).2 (by linarith)
    have hgt : 1 < (T - t - σ) / σ := (one_lt_div hσ).2 (by linarith)
    have hnn : 0 ≤ (t - σ) / σ := div_nonneg (by linarith) hσ.le
    rw [ite_eq_left h1, min_eq_left (hlt.le.trans hgt.le), min_eq_right hlt.le, max_eq_right hnn]
  · rw [ite_eq_right h1]
    by_cases h2 : 2 * σ ≤ t ∧ t ≤ T - 2 * σ
    · have ha : 1 ≤ (t - σ) / σ := (one_le_div hσ).2 (by linarith)
      have hb : 1 ≤ (T - t - σ) / σ := (one_le_div hσ).2 (by linarith)
      rw [ite_eq_left h2, min_eq_left (le_min ha hb), max_eq_right zero_le_one]
    · rw [ite_eq_right h2]
      by_cases h3 : T - 2 * σ < t ∧ t ≤ T - σ
      · have hlt : (T - t - σ) / σ < 1 := (div_lt_one hσ).2 (by linarith)
        have hgt : 1 < (t - σ) / σ := (one_lt_div hσ).2 (by linarith)
        have hnn : 0 ≤ (T - t - σ) / σ := div_nonneg (by linarith) hσ.le
        rw [ite_eq_left h3, min_eq_right (hlt.le.trans hgt.le), min_eq_right hlt.le,
          max_eq_right hnn]
      · rw [ite_eq_right h3]
        have hmin : min ((t - σ) / σ) ((T - t - σ) / σ) ≤ 0 := by
          rcases le_or_gt t σ with hle | hgt
          · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)
          · have hge : T - σ < t := by
              by_contra hle'
              push Not at hle'
              rcases lt_or_ge t (2 * σ) with ha | ha
              · exact h1 ⟨hgt.le, ha⟩
              · rcases le_or_gt t (T - 2 * σ) with hb | hb
                · exact h2 ⟨ha, hb⟩
                · exact h3 ⟨hb, hle'⟩
            exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)
        exact (max_eq_left ((min_le_right _ _).trans hmin)).symm

/-- Nonnegativity of `timeCutoff` for `0 < σ < T / 4`. -/
theorem timeCutoff_nonneg {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) (t : ℝ) :
    0 ≤ timeCutoff T σ t := by
  rw [timeCutoff_eq_max_min hσ hσT]
  exact le_max_left _ _

/-- Upper bound `timeCutoff T σ t ≤ 1` for `0 < σ < T / 4`. -/
theorem timeCutoff_le_one {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) (t : ℝ) :
    timeCutoff T σ t ≤ 1 := by
  rw [timeCutoff_eq_max_min hσ hσT]
  exact max_le zero_le_one (min_le_left _ _)

/-- Absolute bound `|timeCutoff T σ t| ≤ 1` for `0 < σ < T / 4`. -/
theorem abs_timeCutoff_le_one {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) (t : ℝ) :
    |timeCutoff T σ t| ≤ 1 :=
  abs_le.2 ⟨by linarith [timeCutoff_nonneg hσ hσT t], timeCutoff_le_one hσ hσT t⟩

/-- Continuity of `timeCutoff` on `ℝ` for `0 < σ < T / 4`. -/
theorem continuous_timeCutoff {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) :
    Continuous (timeCutoff T σ) := by
  have heq : timeCutoff T σ =
      fun t ↦ max 0 (min 1 (min ((t - σ) / σ) ((T - t - σ) / σ))) :=
    funext (timeCutoff_eq_max_min hσ hσT)
  rw [heq]
  fun_prop

/-- `timeCutoff` vanishes for `t ≤ σ`. -/
theorem timeCutoff_eq_zero_of_le {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) {t : ℝ}
    (ht : t ≤ σ) : timeCutoff T σ t = 0 := by
  rw [timeCutoff_eq_max_min hσ hσT]
  have hle : (t - σ) / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hle))

/-- `timeCutoff` vanishes for `T - σ ≤ t`. -/
theorem timeCutoff_eq_zero_of_ge {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) {t : ℝ}
    (ht : T - σ ≤ t) : timeCutoff T σ t = 0 := by
  rw [timeCutoff_eq_max_min hσ hσT]
  have hle : (T - t - σ) / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hle))

/-- `timeCutoff` vanishes at `t = 0` for `0 < σ < T / 4`. -/
@[simp]
theorem timeCutoff_zero_left {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) :
    timeCutoff T σ 0 = 0 :=
  timeCutoff_eq_zero_of_le hσ hσT hσ.le

/-- `timeCutoff` vanishes at `t = T` for `0 < σ < T / 4`. -/
@[simp]
theorem timeCutoff_right_end {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) :
    timeCutoff T σ T = 0 :=
  timeCutoff_eq_zero_of_ge hσ hσT (by linarith)

/-- `timeCutoff` equals `1` on `[2 * σ, T - 2 * σ]`. -/
theorem timeCutoff_eq_one_of_mem {T σ t : ℝ} (ht : t ∈ Icc (2 * σ) (T - 2 * σ)) :
    timeCutoff T σ t = 1 := by
  rw [timeCutoff_def]
  rw [ite_eq_right (fun h ↦ not_lt.2 ht.1 h.2), ite_eq_left ⟨ht.1, ht.2⟩]

/-- Left ramp formula for `timeCutoff` on `[σ, 2 * σ]`. -/
theorem timeCutoff_eq_left {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) {t : ℝ}
    (ht : t ∈ Icc σ (2 * σ)) : timeCutoff T σ t = (t - σ) / σ := by
  rw [timeCutoff_def]
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [ite_eq_right (fun h ↦ lt_irrefl _ h.2), ite_eq_left ⟨le_rfl, by linarith⟩]
    field_simp
    ring
  · exact ite_eq_left ⟨ht.1, hlt⟩

/-- Right ramp formula for `timeCutoff` on `[T - 2 * σ, T - σ]`. -/
theorem timeCutoff_eq_right {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) {t : ℝ}
    (ht : t ∈ Icc (T - 2 * σ) (T - σ)) : timeCutoff T σ t = (T - t - σ) / σ := by
  rw [timeCutoff_def]
  rw [ite_eq_right (fun h ↦ by linarith [ht.1])]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [ite_eq_left ⟨by linarith, le_rfl⟩]
    field_simp
    ring
  · rw [ite_eq_right (fun h ↦ not_lt.2 h.2 hgt), ite_eq_left ⟨hgt, ht.2⟩]

/-- The topological support of `timeCutoff T σ` lies in `[σ, T - σ]`. -/
theorem tsupport_timeCutoff_subset {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) :
    tsupport (timeCutoff T σ) ⊆ Icc σ (T - σ) := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  by_contra hmem
  rw [mem_Icc, not_and_or, not_le, not_le] at hmem
  rcases hmem with hlt | hgt
  · exact ht (timeCutoff_eq_zero_of_le hσ hσT hlt.le)
  · exact ht (timeCutoff_eq_zero_of_ge hσ hσT hgt.le)

private lemma timeCutoffDeriv_eq_indicator {T σ : ℝ} (hσT : σ < T / 4) (t : ℝ) :
    timeCutoffDeriv T σ t =
      (Ico σ (2 * σ)).indicator (fun _ ↦ σ⁻¹) t +
        (Ioc (T - 2 * σ) (T - σ)).indicator (fun _ ↦ -σ⁻¹) t := by
  rw [timeCutoffDeriv_def]
  by_cases h1 : t ∈ Ico σ (2 * σ)
  · have h2 : t ∉ Ioc (T - 2 * σ) (T - σ) := fun h ↦ by linarith [h.1, h1.2]
    rw [ite_eq_left ⟨h1.1, h1.2⟩, indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  · rw [ite_eq_right (fun h : σ ≤ t ∧ t < 2 * σ ↦ h1 h), indicator_of_notMem h1, zero_add]
    by_cases h2 : t ∈ Ioc (T - 2 * σ) (T - σ)
    · rw [ite_eq_left ⟨h2.1, h2.2⟩, indicator_of_mem h2]
    · rw [ite_eq_right (fun h : T - 2 * σ < t ∧ t ≤ T - σ ↦ h2 h), indicator_of_notMem h2]

private lemma measurable_timeCutoffDeriv (T σ : ℝ) : Measurable (timeCutoffDeriv T σ) := by
  have heq : timeCutoffDeriv T σ = fun t ↦
      if σ ≤ t ∧ t < 2 * σ then σ⁻¹
      else if T - 2 * σ < t ∧ t ≤ T - σ then -σ⁻¹
      else 0 := funext (timeCutoffDeriv_def T σ)
  rw [heq]
  exact Measurable.ite measurableSet_Ico measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

/-- `timeCutoff` lies in `Lᵖ(0, T)` for every `p : ℝ≥0∞` when `0 < σ < T / 4`. -/
theorem memLp_timeCutoff {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) (p : ℝ≥0∞) :
    MemLp (timeCutoff T σ) p (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  exact MemLp.of_bound (continuous_timeCutoff hσ hσT).aestronglyMeasurable 1
    (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using abs_timeCutoff_le_one hσ hσT t)

/-- `timeCutoffDeriv` lies in `Lᵖ(0, T)` for every `p : ℝ≥0∞` when `0 < σ`. -/
theorem memLp_timeCutoffDeriv {T σ : ℝ} (hσ : 0 < σ) (p : ℝ≥0∞) :
    MemLp (timeCutoffDeriv T σ) p (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine MemLp.of_bound (measurable_timeCutoffDeriv T σ).aestronglyMeasurable σ⁻¹
    (.of_forall fun t ↦ ?_)
  rw [timeCutoffDeriv_def]
  split_ifs <;> simp [abs_of_pos hσ, inv_nonneg.2 hσ.le]

private lemma intervalIntegral_indicator_Ioc_const {a b t c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (Ioc a b).indicator (fun _ ↦ c) s = (min t b - min t a) * c := by
  rw [intervalIntegral.integral_of_le ht, setIntegral_indicator measurableSet_Ioc]
  have hinter : Ioc 0 t ∩ Ioc a b = Ioc a (min t b) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨_, hxt⟩, hax, hxb⟩
      exact ⟨hax, le_min hxt hxb⟩
    · rintro ⟨hax, hx⟩
      exact ⟨⟨ha.trans_lt hax, hx.trans (min_le_left _ _)⟩, hax, hx.trans (min_le_right _ _)⟩
  rw [hinter, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
  congr 1
  rcases le_or_gt t a with hta | hat
  · rw [min_eq_left (hta.trans hab), min_eq_left hta, sub_self, max_eq_right (sub_nonpos.2 hta)]
  · rw [min_eq_right hat.le, max_eq_left (sub_nonneg.2 (le_min hat.le hab))]

private lemma intervalIntegral_indicator_Ico_const {a b t c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (Ico a b).indicator (fun _ ↦ c) s = (min t b - min t a) * c := by
  have heq : ∫ s in (0 : ℝ)..t, (Ico a b).indicator (fun _ ↦ c) s =
      ∫ s in (0 : ℝ)..t, (Ioc a b).indicator (fun _ ↦ c) s := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ioc,
      inter_comm (Ioc 0 t) (Ico a b), inter_comm (Ioc 0 t) (Ioc a b),
      ← setIntegral_indicator measurableSet_Ioc, ← setIntegral_indicator measurableSet_Ioc,
      integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  rw [heq, intervalIntegral_indicator_Ioc_const ha hab ht]

private lemma integral_timeCutoffDeriv_eq_timeCutoff {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∫ s in (0 : ℝ)..t, timeCutoffDeriv T σ s = timeCutoff T σ t := by
  have h1 : IntervalIntegrable (fun s ↦ (Ico σ (2 * σ)).indicator (fun _ ↦ σ⁻¹) s) volume 0 t :=
    ((integrableOn_const (C := σ⁻¹) measure_Ico_lt_top.ne).integrable_indicator
      measurableSet_Ico).intervalIntegrable
  have h2 : IntervalIntegrable
      (fun s ↦ (Ioc (T - 2 * σ) (T - σ)).indicator (fun _ ↦ -σ⁻¹) s) volume 0 t :=
    ((integrableOn_const (C := -σ⁻¹) measure_Ioc_lt_top.ne).integrable_indicator
      measurableSet_Ioc).intervalIntegrable
  have hsum : ∫ s in (0 : ℝ)..t, timeCutoffDeriv T σ s =
      (∫ s in (0 : ℝ)..t, (Ico σ (2 * σ)).indicator (fun _ ↦ σ⁻¹) s) +
        ∫ s in (0 : ℝ)..t, (Ioc (T - 2 * σ) (T - σ)).indicator (fun _ ↦ -σ⁻¹) s := by
    rw [← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun s _ ↦ timeCutoffDeriv_eq_indicator hσT s
  rw [hsum, intervalIntegral_indicator_Ico_const hσ.le (by linarith) ht.1.le,
    intervalIntegral_indicator_Ioc_const (by linarith) (by linarith) ht.1.le,
    timeCutoff_eq_max_min hσ hσT]
  rcases le_or_gt t σ with hle1 | hgt1
  · have hmax : max 0 (min 1 (min ((t - σ) / σ) ((T - t - σ) / σ))) = 0 :=
      max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)))
    rw [hmax, min_eq_left hle1, min_eq_left (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith)]
    ring
  · rcases le_or_gt t (2 * σ) with hle2 | hgt2
    · have ha : 0 ≤ (t - σ) / σ := div_nonneg (by linarith) hσ.le
      have hb : (t - σ) / σ ≤ 1 := (div_le_one hσ).2 (by linarith)
      have hc : (t - σ) / σ ≤ (T - t - σ) / σ := by gcongr; linarith
      rw [min_eq_left hc, min_eq_right hb, max_eq_right ha, min_eq_left hle2,
        min_eq_right hgt1.le, min_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rcases le_or_gt t (T - 2 * σ) with hle3 | hgt3
      · have ha : 1 ≤ (t - σ) / σ := (one_le_div hσ).2 (by linarith)
        have hb : 1 ≤ (T - t - σ) / σ := (one_le_div hσ).2 (by linarith)
        rw [min_eq_left (le_min ha hb), max_eq_right zero_le_one, min_eq_right hgt2.le,
          min_eq_right (by linarith), min_eq_left hle3, min_eq_left (by linarith)]
        field_simp
        ring
      · rcases le_or_gt t (T - σ) with hle4 | hgt4
        · have ha : 0 ≤ (T - t - σ) / σ := div_nonneg (by linarith) hσ.le
          have hb : (T - t - σ) / σ ≤ 1 := (div_le_one hσ).2 (by linarith)
          have hc : (T - t - σ) / σ ≤ (t - σ) / σ := by gcongr; linarith
          rw [min_eq_right hc, min_eq_right hb, max_eq_right ha, min_eq_right (by linarith),
            min_eq_right (by linarith), min_eq_right hgt3.le, min_eq_left hle4]
          field_simp
          ring
        · have hmax : max 0 (min 1 (min ((t - σ) / σ) ((T - t - σ) / σ))) = 0 :=
            max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)))
          rw [hmax, min_eq_right (by linarith), min_eq_right (by linarith),
            min_eq_right (by linarith), min_eq_right (by linarith)]
          field_simp
          ring

/-- On `(0, T)` with `0 < σ < T / 4`, `timeCutoffDeriv T σ` is the weak time derivative of
`timeCutoff T σ`. -/
theorem hasWeakLineDerivOn_timeCutoff {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (timeCutoff T σ) (timeCutoffDeriv T σ) 1 := by
  refine (hasWeakLineDerivOn_intervalIntegral_left
    ((memLp_timeCutoffDeriv hσ 1).integrable le_rfl)).congr_ae ?_
  exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun _ ht ↦
    integral_timeCutoffDeriv_eq_timeCutoff hσ hσT ht)

/-- For every `t ∈ (0, T)`, `timeCutoff T σ t` converges to `1` (in fact is eventually `1`) as
`σ → 0⁺`. -/
theorem tendsto_timeCutoff_ae (T : ℝ) :
    ∀ t ∈ Ioo 0 T, Tendsto (fun σ ↦ timeCutoff T σ t) (𝓝[>] 0) (𝓝 1) := by
  intro t ht
  refine tendsto_const_nhds.congr' ?_
  have hδ : 0 < min (t / 2) ((T - t) / 2) :=
    lt_min (half_pos ht.1) (half_pos (sub_pos.2 ht.2))
  filter_upwards [Ioo_mem_nhdsGT hδ] with σ hσ
  have h1 : 2 * σ ≤ t := by linarith [hσ.2.trans_le (min_le_left _ _)]
  have h2 : t ≤ T - 2 * σ := by linarith [hσ.2.trans_le (min_le_right _ _)]
  exact (timeCutoff_eq_one_of_mem ⟨h1, h2⟩).symm

/-- Exact averaging formula for `timeCutoffDeriv T σ t • g t` against any `g ∈ L¹(0, T; F)`. -/
theorem integral_timeCutoffDeriv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) {g : ℝ → F} (hg : IntegrableOn g (Ioo 0 T)) :
    ∫ t in Ioo 0 T, timeCutoffDeriv T σ t • g t =
      (σ⁻¹ • ∫ t in Ioo σ (2 * σ), g t) - σ⁻¹ • ∫ t in Ioo (T - 2 * σ) (T - σ), g t := by
  have hsub1 : Ico σ (2 * σ) ⊆ Ioo 0 T := fun t ht ↦ ⟨hσ.trans_le ht.1, by linarith [ht.2]⟩
  have hsub2 : Ioc (T - 2 * σ) (T - σ) ⊆ Ioo 0 T :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : IntegrableOn (fun t ↦ (Ico σ (2 * σ)).indicator (fun s ↦ σ⁻¹ • g s) t) (Ioo 0 T) :=
    ((integrable_indicator_iff measurableSet_Ico).2 ((hg.mono_set hsub1).smul σ⁻¹)).integrableOn
  have h2 : IntegrableOn
      (fun t ↦ (Ioc (T - 2 * σ) (T - σ)).indicator (fun s ↦ (-σ⁻¹) • g s) t) (Ioo 0 T) :=
    ((integrable_indicator_iff measurableSet_Ioc).2
      ((hg.mono_set hsub2).smul (-σ⁻¹))).integrableOn
  have heq : (fun t ↦ timeCutoffDeriv T σ t • g t) =
      fun t ↦ (Ico σ (2 * σ)).indicator (fun s ↦ σ⁻¹ • g s) t +
        (Ioc (T - 2 * σ) (T - σ)).indicator (fun s ↦ (-σ⁻¹) • g s) t := by
    ext t
    rw [timeCutoffDeriv_eq_indicator hσT, add_smul]
    congr 1
    · by_cases ht : t ∈ Ico σ (2 * σ) <;> simp [ht]
    · by_cases ht : t ∈ Ioc (T - 2 * σ) (T - σ) <;> simp [ht]
  rw [heq, integral_add h1 h2, setIntegral_indicator measurableSet_Ico,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 hsub1, inter_eq_right.2 hsub2,
    integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, integral_smul, integral_smul,
    neg_smul, ← sub_eq_add_neg]

/-- Exact averaging formula for `timeCutoffDeriv T σ t • g t` against `g` continuous on `[0, T]`. -/
theorem integral_timeCutoffDeriv_smul_continuous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) {g : ℝ → F}
    (hg : ContinuousOn g (Icc 0 T)) :
    ∫ t in Ioo 0 T, timeCutoffDeriv T σ t • g t =
      (σ⁻¹ • ∫ t in Ioo σ (2 * σ), g t) - σ⁻¹ • ∫ t in Ioo (T - 2 * σ) (T - σ), g t :=
  integral_timeCutoffDeriv_smul hσ hσT (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Exact scalar averaging formula for `timeCutoffDeriv T σ t * g t` when `g ∈ L¹(0, T)`. -/
theorem integral_timeCutoffDeriv_mul_of_integrableOn {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T)) :
    ∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g t =
      (σ⁻¹ * ∫ t in Ioo σ (2 * σ), g t) - σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), g t := by
  simpa only [smul_eq_mul] using integral_timeCutoffDeriv_smul hσ hσT hg

/-- Exact scalar averaging formula for `timeCutoffDeriv T σ t * g t` when `g` is continuous on
`[0, T]`. -/
theorem integral_timeCutoffDeriv_mul_continuous {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g t =
      (σ⁻¹ * ∫ t in Ioo σ (2 * σ), g t) - σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), g t :=
  integral_timeCutoffDeriv_mul_of_integrableOn hσ hσT
    (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Inner-product averaging formula for `timeCutoffDeriv T σ` against two `L²(0, T; H)` maps. -/
theorem integral_timeCutoffDeriv_mul_inner_of_memLp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T σ : ℝ} (hσ : 0 < σ) (hσT : σ < T / 4) {v w : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 T)))
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T))) :
    ∫ t in Ioo 0 T, timeCutoffDeriv T σ t * ⟪v t, w t⟫_ℝ =
      (σ⁻¹ * ∫ t in Ioo σ (2 * σ), ⟪v t, w t⟫_ℝ) -
        σ⁻¹ * ∫ t in Ioo (T - 2 * σ) (T - σ), ⟪v t, w t⟫_ℝ :=
  integral_timeCutoffDeriv_mul_of_integrableOn hσ hσT (hv.integrable_inner hw)

private lemma tendsto_inv_smul_integral_Ioo_of_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : ℝ → F} {a b : ℝ → ℝ} {y : F}
    (hlen : ∀ᶠ σ in 𝓝[>] 0, a σ ≤ b σ ∧ b σ - a σ = σ)
    (hint : ∀ᶠ σ in 𝓝[>] 0, IntegrableOn g (Ioo (a σ) (b σ)))
    (hclose : ∀ ε > 0, ∀ᶠ σ in 𝓝[>] 0, ∀ t ∈ Ioo (a σ) (b σ), ‖g t - y‖ ≤ ε) :
    Tendsto (fun σ ↦ σ⁻¹ • ∫ t in Ioo (a σ) (b σ), g t) (𝓝[>] 0) (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hlen, hint, hclose (ε / 2) (half_pos hε)] with
    σ (hσ : 0 < σ) ⟨hle, hsub⟩ hint_σ hbd
  have hvol : volume.real (Ioo (a σ) (b σ)) = σ := by
    rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.2 hle), hsub]
  have hconst : σ⁻¹ • ∫ _ in Ioo (a σ) (b σ), y = y := by
    rw [setIntegral_const, hvol, inv_smul_smul₀ hσ.ne']
  have hint_c : IntegrableOn (fun _ ↦ y) (Ioo (a σ) (b σ)) :=
    integrableOn_const measure_Ioo_lt_top.ne
  rw [dist_eq_norm, ← hconst, ← smul_sub, ← integral_sub hint_σ hint_c, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ)]
  calc σ⁻¹ * ‖∫ t in Ioo (a σ) (b σ), (g t - y)‖
      ≤ σ⁻¹ * ∫ _ in Ioo (a σ) (b σ), (ε / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ.le)
          have : IsFiniteMeasure (volume.restrict (Ioo (a σ) (b σ))) :=
            isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
          exact norm_integral_le_of_norm_le (integrableOn_const measure_Ioo_lt_top.ne)
            ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hbd))
    _ = ε / 2 := by
          rw [setIntegral_const, hvol, smul_eq_mul, inv_mul_cancel_left₀ hσ.ne']
    _ < ε := half_lt_self hε

/-- Left endpoint limit `(1 / σ) ∫_{(σ, 2σ)} g → g(0)` as `σ → 0⁺` for `g` continuous on
`[0, T]`. -/
theorem tendsto_inv_smul_integral_Ioo_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : ℝ} (hT : 0 < T) {g : ℝ → F} (hg : ContinuousOn g (Icc 0 T)) :
    Tendsto (fun σ ↦ σ⁻¹ • ∫ t in Ioo σ (2 * σ), g t) (𝓝[>] 0) (𝓝 (g 0)) := by
  refine tendsto_inv_smul_integral_Ioo_of_sub ?_ ?_ fun ε hε ↦ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    exact ⟨by linarith, by ring⟩
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < T / 4)] with σ hσ
    exact hg.integrableOn_Icc.mono_set fun t ht ↦
      ⟨(hσ.1.trans ht.1).le, by linarith [ht.2, hσ.2]⟩
  · obtain ⟨δ, hδ, hδg⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 (hg 0 (left_mem_Icc.2 hT.le)).tendsto ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity : 0 < T / 4) (half_pos hδ))] with
      σ hσ t ht
    have hmem : t ∈ Icc 0 T :=
      ⟨(hσ.1.trans ht.1).le, by linarith [ht.2, hσ.2, min_le_left (T / 4) (δ / 2)]⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hσ.1.trans ht.1)]
      linarith [ht.2, hσ.2, min_le_right (T / 4) (δ / 2)]
    rw [← dist_eq_norm]
    exact (hδg hmem hdist).le

/-- Right endpoint limit `(1 / σ) ∫_{(T - 2σ, T - σ)} g → g(T)` as `σ → 0⁺` for `g` continuous
on `[0, T]`. -/
theorem tendsto_inv_smul_integral_Ioo_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : ℝ} (hT : 0 < T) {g : ℝ → F} (hg : ContinuousOn g (Icc 0 T)) :
    Tendsto (fun σ ↦ σ⁻¹ • ∫ t in Ioo (T - 2 * σ) (T - σ), g t) (𝓝[>] 0) (𝓝 (g T)) := by
  refine tendsto_inv_smul_integral_Ioo_of_sub ?_ ?_ fun ε hε ↦ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    exact ⟨by linarith, by ring⟩
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < T / 4)] with σ hσ
    exact hg.integrableOn_Icc.mono_set fun t ht ↦
      ⟨by linarith [ht.1, hσ.2], by linarith [ht.2, hσ.1]⟩
  · obtain ⟨δ, hδ, hδg⟩ :=
      Metric.tendsto_nhdsWithin_nhds.1 (hg T (right_mem_Icc.2 hT.le)).tendsto ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity : 0 < T / 4) (half_pos hδ))] with
      σ hσ t ht
    have hmem : t ∈ Icc 0 T :=
      ⟨by linarith [ht.1, hσ.2, min_le_left (T / 4) (δ / 2)], by linarith [ht.2, hσ.1]⟩
    have hdist : dist t T < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [ht.2, hσ.1])]
      linarith [ht.1, hσ.2, min_le_right (T / 4) (δ / 2)]
    rw [← dist_eq_norm]
    exact (hδg hmem hdist).le

/-- Cutoff-derivative limit `∫_{(0, T)} η_σ'(t) • g(t) dt → g(0) - g(T)` as `σ → 0⁺` for
`g` continuous on `[0, T]`. -/
theorem tendsto_integral_timeCutoffDeriv_smul_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {T : ℝ} (hT : 0 < T) {g : ℝ → F}
    (hg : ContinuousOn g (Icc 0 T)) :
    Tendsto (fun σ ↦ ∫ t in Ioo 0 T, timeCutoffDeriv T σ t • g t) (𝓝[>] 0) (𝓝 (g 0 - g T)) := by
  refine ((tendsto_inv_smul_integral_Ioo_left hT hg).sub
    (tendsto_inv_smul_integral_Ioo_right hT hg)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < T / 4)] with σ hσ
  exact (integral_timeCutoffDeriv_smul_continuous hσ.1 hσ.2 hg).symm

/-- Scalar cutoff-derivative limit `∫_{(0, T)} η_σ'(t) g(t) dt → g(0) - g(T)` as `σ → 0⁺` for
`g` continuous on `[0, T]`. -/
theorem tendsto_integral_timeCutoffDeriv_mul_of_continuousOn {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    Tendsto (fun σ ↦ ∫ t in Ioo 0 T, timeCutoffDeriv T σ t * g t) (𝓝[>] 0) (𝓝 (g 0 - g T)) := by
  simpa only [smul_eq_mul] using tendsto_integral_timeCutoffDeriv_smul_of_continuousOn hT hg

end TimeCutoff

end Papers.arxiv_2407_10134
