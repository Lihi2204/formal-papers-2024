module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Thompson, "Density estimates and the
   fractional Sobolev inequality for sets of zero $s$-mean curvature", arXiv:2406.04618v2,
   https://arxiv.org/abs/2406.04618, DOI: https://doi.org/10.1007/s00526-025-03137-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.GagliardoWsp

/-!
# Direct Fractional Poincaré–Wirtinger Inequality on a Ball

This module establishes the direct fractional Poincaré–Wirtinger inequality on open balls in a
finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` equipped with
Lebesgue measure `volume`, using Hölder's inequality and the diameter bound `‖x - y‖ < 2 * r` on
`Metric.ball (0 : E) r`. In particular, it proves Equation `\label{rmU2m8rh}` (`Final.tex` lines
392–394) with a positive constant depending only on `dim E` and uniform over `s ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2406_04618.setLIntegral_enorm_sub_setAverage_rpow_le`,
  `Papers.arxiv_2406_04618.setLIntegral_enorm_sub_setAverage_sq_le`: elementary `L^p` and `L^2`
  double-integral variance bounds on sets of positive finite measure.
* `Papers.arxiv_2406_04618.fractionalPoincareWirtinger_ball_rpow`,
  `Papers.arxiv_2406_04618.fractionalPoincareWirtinger_ball_sq`,
  `Papers.arxiv_2406_04618.exists_fractionalPoincareWirtinger_ball_two`: direct `L^p` and `L^2`
  fractional Poincaré–Wirtinger inequalities on balls, with a uniform constant over `s ∈ (0, 1)`
  on `Metric.ball (0 : E) 2`.

## Source correspondence

* `Final.tex` (`arXiv:2406.04618v2`):
  * Section 4, proof of Proposition 4.2, Equation `\label{rmU2m8rh}` (lines 392–394):
    `Papers.arxiv_2406_04618.fractionalPoincareWirtinger_ball_sq`,
    `Papers.arxiv_2406_04618.exists_fractionalPoincareWirtinger_ball_two`,
    `Papers.arxiv_2406_04618.fractionalPoincareWirtinger_ball_rpow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_04618

open Filter MeasureTheory Measure Metric Module Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Direct fractional Poincaré–Wirtinger inequalities -/

section FractionalPoincareWirtinger

private theorem enorm_le_mul_div_of_le {a b c : ℝ≥0∞} (hbc : b ≤ c) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    a ≤ c * (a / b) := by
  by_cases hb0 : b = 0
  · subst hb0
    by_cases ha0 : a = 0
    · simp [ha0]
    · rw [ENNReal.div_zero ha0, ENNReal.mul_top hc0]; exact le_top
  · have hbt : b ≠ ⊤ := ne_top_of_le_ne_top hct hbc
    exact (by rw [mul_comm, ENNReal.div_mul_cancel hb0 hbt] : a = b * (a / b)).trans_le
      (mul_le_mul_left hbc (a / b))

/-- Elementary `L^p` double-integral variance bound: for `1 ≤ p` and any integrable function `u`
on a set `Ω` of positive finite measure,
`∫⁻ x in Ω, ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ p ∂μ ≤ (μ Ω)⁻¹ * ∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p`.
-/
theorem setLIntegral_enorm_sub_setAverage_rpow_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hΩ0 : μ Ω ≠ 0) (hΩt : μ Ω ≠ ⊤)
    {p : ℝ} (hp : 1 ≤ p) {u : α → ℝ} (hu : IntegrableOn u Ω μ) :
    ∫⁻ x in Ω, ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ p ∂μ ≤
      (μ Ω)⁻¹ * ∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p ∂μ ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩt
  have hVpos : 0 < μ.real Ω := ENNReal.toReal_pos hΩ0 hΩt
  have hpt : ∀ x : α,
      ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ p ≤ (μ Ω)⁻¹ * ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p ∂μ := fun x ↦ by
    have hdiff_int : IntegrableOn (fun y ↦ u x - u y) Ω μ := (integrableOn_const hΩt).sub hu
    have hsub_eq : u x - ⨍ y in Ω, u y ∂μ = (μ.real Ω)⁻¹ * ∫ y in Ω, (u x - u y) ∂μ := by
      rw [setAverage_eq, smul_eq_mul, integral_sub (integrableOn_const hΩt) hu,
        setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hVpos.ne']
    have hnorm_le : ‖u x - ⨍ y in Ω, u y ∂μ‖ ≤ (μ.real Ω)⁻¹ * ∫ y in Ω, ‖u x - u y‖ ∂μ := by
      rw [hsub_eq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hVpos.le)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hVpos.le)
    have henorm_le : ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ≤ (μ Ω)⁻¹ * ∫⁻ y in Ω, ‖u x - u y‖ₑ ∂μ := by
      calc ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ
          = ENNReal.ofReal ‖u x - ⨍ y in Ω, u y ∂μ‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ((μ.real Ω)⁻¹ * ∫ y in Ω, ‖u x - u y‖ ∂μ) :=
            ENNReal.ofReal_le_ofReal hnorm_le
        _ = (μ Ω)⁻¹ * ∫⁻ y in Ω, ‖u x - u y‖ₑ ∂μ := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hVpos.le), ENNReal.ofReal_inv_of_pos hVpos,
              measureReal_def, ENNReal.ofReal_toReal hΩt,
              ofReal_integral_norm_eq_lintegral_eNorm hdiff_int]
    rcases eq_or_lt_of_le hp with rfl | hpgt
    · simpa only [ENNReal.rpow_one] using henorm_le
    · set q : ℝ := p / (p - 1)
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hpgt, ?_⟩
        have hpm : p - 1 ≠ 0 := (sub_pos.mpr hpgt).ne'
        simp only [q]
        field_simp [hp0.ne', hpm]
        ring
      have hholder :
          ∫⁻ y in Ω, ‖u x - u y‖ₑ ∂μ ≤
            (∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p ∂μ) ^ (1 / p) * (μ Ω) ^ (1 / q) := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict Ω) hpq
          hdiff_int.aestronglyMeasurable.eNorm (aemeasurable_const (b := (1 : ℝ≥0∞)))
        simpa only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
          Measure.restrict_apply_univ] using h
      have hprod :
          ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ≤
            ((μ Ω)⁻¹ * (μ Ω) ^ (1 / q)) * (∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p ∂μ) ^ (1 / p) := by
        calc ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ
            ≤ (μ Ω)⁻¹ * ((∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p ∂μ) ^ (1 / p) * (μ Ω) ^ (1 / q)) :=
              henorm_le.trans (mul_le_mul_right hholder _)
          _ = ((μ Ω)⁻¹ * (μ Ω) ^ (1 / q)) * (∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p ∂μ) ^ (1 / p) := by
              ring
      have hVpow : ((μ Ω)⁻¹ * (μ Ω) ^ (1 / q)) ^ p = (μ Ω)⁻¹ := by
        have h1 : (μ Ω)⁻¹ * (μ Ω) ^ (1 / q) = (μ Ω) ^ (-(1 / p)) := by
          rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hΩ0 hΩt]
          congr 1; have hinv := hpq.inv_add_inv_eq_one; simp only [one_div] at hinv ⊢; linarith
        rw [h1, ← ENNReal.rpow_mul, neg_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_neg_one]
      refine (ENNReal.rpow_le_rpow hprod hp0.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hVpow, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  exact (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hΩ0))

/-- Elementary `L^2` double-integral variance bound on a set `Ω` of positive finite measure. -/
theorem setLIntegral_enorm_sub_setAverage_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Ω : Set α} (hΩ0 : μ Ω ≠ 0) (hΩt : μ Ω ≠ ⊤)
    {u : α → ℝ} (hu : IntegrableOn u Ω μ) :
    ∫⁻ x in Ω, ‖u x - ⨍ y in Ω, u y ∂μ‖ₑ ^ 2 ∂μ ≤
      (μ Ω)⁻¹ * ∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ 2 ∂μ ∂μ := by
  simpa only [ENNReal.rpow_two] using
    setLIntegral_enorm_sub_setAverage_rpow_le hΩ0 hΩt (by norm_num : (1 : ℝ) ≤ 2) hu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Direct `L^p` fractional Poincaré–Wirtinger inequality on a ball `Metric.ball (0 : E) r` for
`r > 0`, `1 ≤ p`, and `0 ≤ α`, relating the `L^p` oscillation about the ball average directly to
`TauCeti.gagliardoEnergy p α (Metric.ball 0 r) u`. -/
theorem fractionalPoincareWirtinger_ball_rpow {r p α : ℝ} (hr : 0 < r) (hp : 1 ≤ p) (hα : 0 ≤ α)
    {u : E → ℝ} (hu : IntegrableOn u (Metric.ball (0 : E) r) volume) :
    ∫⁻ x in Metric.ball (0 : E) r,
        ‖u x - ⨍ y in Metric.ball (0 : E) r, u y ∂volume‖ₑ ^ p ∂volume ≤
      ((volume : Measure E) (Metric.ball (0 : E) r))⁻¹ *
        ENNReal.ofReal ((2 * r) ^ ((Module.finrank ℝ E : ℝ) + p * α)) *
        TauCeti.gagliardoEnergy p α (Metric.ball (0 : E) r) u := by
  have hB0 : (volume : Measure E) (Metric.ball (0 : E) r) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 hr).ne'
  have hBt : (volume : Measure E) (Metric.ball (0 : E) r) ≠ ⊤ :=
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  set β : ℝ := (Module.finrank ℝ E : ℝ) + p * α
  have hβ : 0 ≤ β := by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 * r) ^ β)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) β)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdouble :
      ∫⁻ x in Metric.ball (0 : E) r, ∫⁻ y in Metric.ball (0 : E) r, ‖u x - u y‖ₑ ^ p ∂volume ∂volume
        ≤ c * TauCeti.gagliardoEnergy p α (Metric.ball (0 : E) r) u := by
    rw [TauCeti.gagliardoEnergy_def, ← lintegral_const_mul' _ _ hct]
    refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun x hx ↦ ?_)
    rw [← lintegral_const_mul' _ _ hct]
    refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun y hy ↦ ?_)
    have hxy : ‖x - y‖ ≤ 2 * r := by
      have hx' : ‖x‖ < r := by simpa [mem_ball_zero_iff] using hx
      have hy' : ‖y‖ < r := by simpa [mem_ball_zero_iff] using hy
      exact (norm_sub_le x y).trans (by linarith)
    have hpow : ‖x - y‖ₑ ^ β ≤ c := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hβ]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxy hβ)
    exact enorm_le_mul_div_of_le hpow hc0 hct
  refine ((setLIntegral_enorm_sub_setAverage_rpow_le hB0 hBt hp hu).trans
    (mul_le_mul_right hdouble _)).trans_eq (by ring)

/-- Direct `L^2` fractional Poincaré–Wirtinger inequality on a ball `Metric.ball (0 : E) r` for
`r > 0` and `0 ≤ s`. -/
theorem fractionalPoincareWirtinger_ball_sq {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    {u : E → ℝ} (hu : IntegrableOn u (Metric.ball (0 : E) r) volume) :
    ∫⁻ x in Metric.ball (0 : E) r,
        ‖u x - ⨍ y in Metric.ball (0 : E) r, u y ∂volume‖ₑ ^ 2 ∂volume ≤
      ((volume : Measure E) (Metric.ball (0 : E) r))⁻¹ *
        ENNReal.ofReal ((2 * r) ^ ((Module.finrank ℝ E : ℝ) + s)) *
        ∫⁻ x in Metric.ball (0 : E) r, ∫⁻ y in Metric.ball (0 : E) r,
          ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s) ∂volume ∂volume := by
  have h := fractionalPoincareWirtinger_ball_rpow (E := E) hr (by norm_num : (1 : ℝ) ≤ 2)
    (by positivity : 0 ≤ s / 2) hu
  have h2s : (2 : ℝ) * (s / 2) = s := by ring
  rw [TauCeti.gagliardoEnergy_def, h2s] at h
  simpa only [ENNReal.rpow_two] using h

/-- Direct fractional Poincaré–Wirtinger inequality on `Metric.ball (0 : E) 2` for zero-mean
integrable functions, with a positive constant `C` depending only on `E` (and independent of
`s ∈ (0, 1)`). -/
theorem exists_fractionalPoincareWirtinger_ball_two :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ u : E → ℝ,
      IntegrableOn u (Metric.ball (0 : E) 2) volume →
      (∫ x in Metric.ball (0 : E) 2, u x ∂volume) = 0 →
      ∫⁻ x in Metric.ball (0 : E) 2, ‖u x‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal C *
          ∫⁻ x in Metric.ball (0 : E) 2, ∫⁻ y in Metric.ball (0 : E) 2,
            ‖u x - u y‖ₑ ^ 2 / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s) ∂volume ∂volume := by
  have hB0 : (volume : Measure E) (Metric.ball (0 : E) 2) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
  have hBt : (volume : Measure E) (Metric.ball (0 : E) 2) ≠ ⊤ :=
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hVpos : 0 < (volume : Measure E).real (Metric.ball (0 : E) 2) :=
    ENNReal.toReal_pos hB0 hBt
  refine ⟨((volume : Measure E).real (Metric.ball (0 : E) 2))⁻¹ *
      (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + 1), by positivity, fun s hs u hu hint ↦ ?_⟩
  have havg : ⨍ y in Metric.ball (0 : E) 2, u y ∂volume = 0 := by
    rw [setAverage_eq, hint, smul_zero]
  have hbd := fractionalPoincareWirtinger_ball_sq (E := E) (by norm_num : (0 : ℝ) < 2) hs.1.le hu
  simp only [havg, sub_zero] at hbd
  have hconst :
      ((volume : Measure E) (Metric.ball (0 : E) 2))⁻¹ *
          ENNReal.ofReal ((2 * 2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + s)) ≤
        ENNReal.ofReal (((volume : Measure E).real (Metric.ball (0 : E) 2))⁻¹ *
          (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + 1)) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hVpos.le), ENNReal.ofReal_inv_of_pos hVpos,
      measureReal_def, ENNReal.ofReal_toReal hBt]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [show (2 * 2 : ℝ) = 4 by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.2])
  exact hbd.trans (mul_le_mul_left hconst _)

end FractionalPoincareWirtinger

end Papers.arxiv_2406_04618

end
