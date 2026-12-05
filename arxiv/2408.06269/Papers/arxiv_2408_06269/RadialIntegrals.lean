module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.RadialProfile

import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Density

/-!
# Polar-Coordinate Integrals and Missed-Detection Formulas

This module derives polar-coordinate integration on `EuclideanSpace ℝ (Fin n)`, establishes the
exact normalization of the radial Cauchy integrand $(1 + r^2)^{-(n+1)/2} r^{n-1}$, and proves the
exact radial and inverse-radius formulas for the missed-detection probability $1 - P_D$ from Section
4.2 of Fahs, Abou-Faycal, and Issa (`arXiv:2408.06269v1`).

## Main declarations

* `Papers.«arxiv-2408.06269».integral_radial_euclideanSpace`: polar integration formula on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2408.06269».cauchy_radial_integrableOn`,
  `Papers.«arxiv-2408.06269».integral_Ioi_cauchy_radial`: integrability and exact normalization
  of $(1 + r^2)^{-(n+1)/2} r^{n-1}$ on $(0, \infty)$.
* `Papers.«arxiv-2408.06269».pMiss_eq_radial_integral`,
  `Papers.«arxiv-2408.06269».pMiss_eq_inv_sq_integral`: exact formulas `\eqref{eq:pddfR2}` and
  `\eqref{eq:1-pd}` for $1 - P_D$.

## Source correspondence

* `Arxiv.tex`:
  - Section 4.2 (`\label{sec:or}`), Eq. `\eqref{eq:pddfR2}` and `\eqref{eq:1-pd}`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open scoped NNReal ENNReal Interval

namespace Papers.arxiv_2408_06269

/-! ### Polar integration on `EuclideanSpace ℝ (Fin n)` -/

private lemma toSphere_volume_apply_univ_euclideanSpace (n : ℕ) (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) := by
  have : NeZero n := ⟨by omega⟩
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]

private lemma toSphere_real_univ_euclideanSpace (n : ℕ) (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ =
      2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have h0 : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by positivity
  rw [measureReal_def, toSphere_volume_apply_univ_euclideanSpace n hn, ENNReal.toReal_ofReal h0]

/-- Polar integration of a radial function `y ↦ f ‖y‖` on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_radial_euclideanSpace {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * f r) (Ioi 0) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n), f ‖y‖ =
        (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
          ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f r := by
  have : NeZero n := ⟨by omega⟩
  have haes : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖) volume :=
    (hf_meas.comp continuous_norm.measurable).aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖) volume := by
    rw [HasFiniteIntegral]
    have hmeas_en :
        Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal ‖(f ‖y‖)‖) :=
      ENNReal.measurable_ofReal.comp (hf_meas.comp continuous_norm.measurable).norm
    have hcongr : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖(f ‖y‖)‖ₑ) =
        fun y ↦ ENNReal.ofReal ‖(f ‖y‖)‖ := by
      ext y; exact (ofReal_norm _).symm
    rw [hcongr, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_en]
    have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ
          (EuclideanSpace ℝ (Fin n)) - 1)) * ENNReal.ofReal ‖(f ‖r • (u : EuclideanSpace ℝ
          (Fin n))‖)‖) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ‖r ^ (n - 1) * f r‖ := by
      intro u
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hru : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      rw [finrank_euclideanSpace_fin, hru, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), norm_mul,
        Real.norm_of_nonneg (pow_nonneg hr.le _)]
    simp_rw [hinner]
    rw [lintegral_const, toSphere_volume_apply_univ_euclideanSpace n hn]
    have h1 : ENNReal.ofReal (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) < ⊤ :=
      ENNReal.ofReal_lt_top
    have h2 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ‖r ^ (n - 1) * f r‖) < ⊤ := by
      have h2' := hf_int.2
      rw [HasFiniteIntegral] at h2'
      simpa only [ofReal_norm] using h2'
    rw [mul_comm]
    exact ENNReal.mul_lt_top h1 h2
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖) volume := ⟨haes, hfin⟩
  refine ⟨hint, ?_⟩
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint]
  have hcongr_r : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ‖r • (u : EuclideanSpace ℝ (Fin n))‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (fun r : ℝ ↦ (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        (r ^ (n - 1) * f r)) (Ioi 0) := by
    intro r hr
    dsimp only
    have hru : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    simp_rw [hru]
    rw [finrank_euclideanSpace_fin, integral_const, smul_eq_mul, smul_eq_mul,
      toSphere_real_univ_euclideanSpace n hn]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r, integral_const_mul]

/-- Polar integration of a radial function over an annulus `{y | a ≤ ‖y‖ ∧ ‖y‖ ≤ b}`. -/
lemma setIntegral_radial_Icc {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_cont : ContinuousOn g (Icc a b)) :
    ∫ y in {y : EuclideanSpace ℝ (Fin n) | a ≤ ‖y‖ ∧ ‖y‖ ≤ b}, g ‖y‖ =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ r in a..b, r ^ (n - 1) * g r := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y | a ≤ ‖y‖ ∧ ‖y‖ ≤ b}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  let f : ℝ → ℝ := (Icc a b).indicator g
  have hf_meas : Measurable f := hg_meas.indicator measurableSet_Icc
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Icc a b) :=
    ((continuous_pow (n - 1)).continuousOn).mul hg_cont
  have hf_int_Icc : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Icc a b) volume :=
    hcont.integrableOn_Icc
  have hf_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * f r) (Ioi 0) volume := by
    have heq : (fun r : ℝ ↦ r ^ (n - 1) * f r) =
        (Icc a b).indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
      ext r; simp [f, Set.indicator_apply]
    rw [heq]
    exact (hf_int_Icc.integrable_indicator measurableSet_Icc).integrableOn
  have hrad := (integral_radial_euclideanSpace hn hf_meas hf_int).2
  have hleft : ∫ y : EuclideanSpace ℝ (Fin n), f ‖y‖ = ∫ y in S, g ‖y‖ := by
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [f, S, Set.indicator_apply]
  have hright : (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * f r) = ∫ r in a..b, r ^ (n - 1) * g r := by
    have heq : (fun r : ℝ ↦ r ^ (n - 1) * f r) =
        (Icc a b).indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
      ext r; simp [f, Set.indicator_apply]
    rw [heq, setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab]
    by_cases ha0 : a = 0
    · subst ha0
      have hinter : Ioi (0 : ℝ) ∩ Icc 0 b = Ioc 0 b := by
        ext r; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.le, h.2⟩⟩
      rw [hinter]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hinter : Ioi (0 : ℝ) ∩ Icc a b = Icc a b :=
        inter_eq_right.mpr fun r hr ↦ lt_of_lt_of_le ha_pos hr.1
      rw [hinter, integral_Icc_eq_integral_Ioc]
  rw [← hleft, hrad, hright]

/-! ### Exact radial integrability and normalization of the Cauchy density -/

/-- Radial Cauchy integrand `r^(n - 1) (1 + r²)^(-(n + 1)/2)` is integrable on `(0, ∞)`. -/
theorem cauchy_radial_integrableOn {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)))
      (Ioi 0) volume := by
  have : NeZero n := ⟨by omega⟩
  have hprob := isProbabilityMeasure_cauchyLaw n zero_lt_one
  have huniv : ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (cauchyPDF n 1 y) = 1 := by
    have hm : cauchyLaw n 1 univ = 1 := measure_univ
    rw [cauchyLaw_eq_withDensity n zero_lt_one, withDensity_apply _ MeasurableSet.univ] at hm
    simpa [Measure.restrict_univ] using hm
  have hmeas_en :
      Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (cauchyPDF n 1 y)) :=
    ENNReal.measurable_ofReal.comp (measurable_cauchyPDF n 1)
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_en] at huniv
  have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin n)) - 1)) * ENNReal.ofReal (cauchyPDF n 1 (r • (u : EuclideanSpace ℝ
        (Fin n))))) =
      ENNReal.ofReal (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) *
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal ‖r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))‖ := by
    intro u
    have hcongr : EqOn (fun r : ℝ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ
          (EuclideanSpace ℝ (Fin n)) - 1)) *
          ENNReal.ofReal (cauchyPDF n 1 (r • (u : EuclideanSpace ℝ (Fin n)))))
        (fun r : ℝ ↦ ENNReal.ofReal (Real.Gamma (((n : ℝ) + 1) / 2) /
            Real.pi ^ (((n : ℝ) + 1) / 2)) *
          ENNReal.ofReal ‖r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))‖) (Ioi 0) := by
      intro r hr
      dsimp only
      have hru : ‖r • (u : EuclideanSpace ℝ (Fin n))‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      rw [finrank_euclideanSpace_fin, cauchyPDF_one_eq, hru]
      have hnn1 : 0 ≤ Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) := by
        have : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
        positivity
      have hnn2 : 0 ≤ r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) :=
        mul_nonneg (pow_nonneg hr.le _) (Real.rpow_nonneg (by positivity) _)
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← ENNReal.ofReal_mul hnn1,
        Real.norm_of_nonneg hnn2]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
      (continuous_norm.measurable.comp (by fun_prop)))
  simp_rw [hinner, lintegral_const, toSphere_volume_apply_univ_euclideanSpace n hn] at huniv
  have hgn_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hgn1_pos : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hc1 :
      (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hc2 : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.Gamma (((n : ℝ) + 1) / 2) /
      Real.pi ^ (((n : ℝ) + 1) / 2)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hlt : (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal ‖r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))‖) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc2.ne', ENNReal.top_mul hc1.ne'] at huniv
    exact absurd huniv.symm ENNReal.one_ne_top
  refine ⟨(by fun_prop : Measurable fun r : ℝ ↦
      r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [ofReal_norm] using hlt

/-- Exact integral of `r^(n - 1) (1 + r²)^(-(n + 1)/2)` over `(0, ∞)`. -/
theorem integral_Ioi_cauchy_radial {n : ℕ} (hn : 1 ≤ n) :
    ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) =
      Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2) / (2 * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  have hprob := isProbabilityMeasure_cauchyLaw n zero_lt_one
  let c : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)
  have hint_r : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * (c * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))))
      (Ioi 0) volume := by
    have heq : (fun r : ℝ ↦ r ^ (n - 1) * (c * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)))) =
        fun r ↦ c * (r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))) := by ext r; ring
    rw [heq]
    exact (cauchy_radial_integrableOn hn).const_mul c
  have hrad := integral_radial_euclideanSpace hn (by fun_prop) hint_r
  have heq_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
      c * (1 + ‖y‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2))) = cauchyPDF n 1 := by
    ext y; exact (cauchyPDF_one_eq n y).symm
  have h1 : ∫ y : EuclideanSpace ℝ (Fin n), cauchyPDF n 1 y = 1 := by
    have hr := TauCeti.Probability.measureReal_withDensity_ofReal
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (s := univ) (ae_of_all _ fun y ↦ cauchyPDF_nonneg n 1 y) MeasurableSet.univ
      (measurable_cauchyPDF n 1).aemeasurable
    rw [← cauchyLaw_eq_withDensity n zero_lt_one, probReal_univ, setIntegral_univ] at hr
    exact hr.symm
  have hrad2 := hrad.2
  rw [heq_y, h1] at hrad2
  have heq_int : (∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * (c * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)))) =
      c * ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  rw [heq_int] at hrad2
  have hpi : Real.pi ^ (((n : ℝ) + 1) / 2) / Real.pi ^ ((n : ℝ) / 2) = Real.sqrt Real.pi := by
    rw [← Real.rpow_sub Real.pi_pos, Real.sqrt_eq_rpow]
    congr 1
    ring
  have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgn1 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpin : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have hpin1 : Real.pi ^ (((n : ℝ) + 1) / 2) ≠ 0 := by positivity
  have hprod : (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * c =
      2 * Real.Gamma (((n : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2)) := by
    dsimp [c]
    rw [← hpi]
    field_simp [hgn, hgn1, hpin, hpin1]
  rw [← mul_assoc, hprod] at hrad2
  have hne : 2 * Real.Gamma (((n : ℝ) + 1) / 2) /
      (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2)) ≠ 0 := by
    have : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  calc
    ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))
      = 1 / (2 * Real.Gamma (((n : ℝ) + 1) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2))) :=
        eq_div_of_mul_eq hne (by rw [mul_comm]; exact hrad2.symm)
    _ = Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2) / (2 * Real.Gamma (((n : ℝ) + 1) / 2)) := by
        rw [one_div_div]

/-! ### Helper identities for squared radial thresholds -/

private lemma le_sq_iff_sqrt_max_le {a r : ℝ} (hr : 0 ≤ r) :
    a ≤ r ^ 2 ↔ Real.sqrt (max 0 a) ≤ r := by
  have hmax : max 0 a ≤ r ^ 2 ↔ a ≤ r ^ 2 := ⟨fun h ↦ (le_max_right _ _).trans h,
    fun h ↦ max_le (sq_nonneg r) h⟩
  rw [← hmax, ← Real.sqrt_le_sqrt_iff (sq_nonneg r), Real.sqrt_sq hr]

private lemma sq_le_iff_le_sqrt {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    r ^ 2 ≤ b ↔ r ≤ Real.sqrt b := by
  rw [← Real.sqrt_le_sqrt_iff hb, Real.sqrt_sq hr]

/-- Scaled acceptance region equals the radial annulus `[√(max 0 r₁²), √(max 0 r₂²)]`. -/
lemma lrtAcceptGaussian_scaled_eq_annulus (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ)
    (hη₀ : 0 < η) (hη : η ≤ etaMax n ξ) (hr2 : 0 ≤ rootR2Sq n ξ η) :
    lrtAcceptGaussian n (ξ / Real.sqrt 2) 1 η =
      {y | Real.sqrt (max 0 (rootR1Sq n ξ η)) ≤ ‖y‖ ∧
        ‖y‖ ≤ Real.sqrt (max 0 (rootR2Sq n ξ η))} := by
  have hσs : 0 < ξ / Real.sqrt 2 := by positivity
  have hxi : xiParam (ξ / Real.sqrt 2) 1 = ξ := by
    rw [xiParam_apply, div_one, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hη' : η ≤ etaMax n (xiParam (ξ / Real.sqrt 2) 1) := by rw [hxi]; exact hη
  ext y
  have h := mem_lrtAcceptGaussian_iff_rootR1Sq_rootR2Sq n hσs zero_lt_one hη₀ hη' y
  simp only [hxi, inv_one, one_smul] at h
  rw [h, mem_ofPred_eq, max_eq_right hr2]
  exact and_congr (le_sq_iff_sqrt_max_le (norm_nonneg y)) (sq_le_iff_le_sqrt hr2 (norm_nonneg y))

/-- When `r₂² < 0`, the scaled acceptance region is empty. -/
lemma lrtAcceptGaussian_scaled_eq_empty_of_neg (n : ℕ) {ξ η : ℝ} (hξ : 0 < ξ)
    (hη₀ : 0 < η) (hη : η ≤ etaMax n ξ) (hr2 : rootR2Sq n ξ η < 0) :
    lrtAcceptGaussian n (ξ / Real.sqrt 2) 1 η = ∅ := by
  have hσs : 0 < ξ / Real.sqrt 2 := by positivity
  have hxi : xiParam (ξ / Real.sqrt 2) 1 = ξ := by
    rw [xiParam_apply, div_one, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hη' : η ≤ etaMax n (xiParam (ξ / Real.sqrt 2) 1) := by rw [hxi]; exact hη
  ext y
  have h := mem_lrtAcceptGaussian_iff_rootR1Sq_rootR2Sq n hσs zero_lt_one hη₀ hη' y
  simp only [hxi, inv_one, one_smul] at h
  rw [h]
  simp only [mem_empty_iff_false, iff_false, not_and, not_le]
  intro _; exact lt_of_lt_of_le hr2 (sq_nonneg _)

/-! ### Exact radial and inverse-radius formulas for `1 - P_D` -/

/-- Radial integral formula `\eqref{eq:pddfR2}` for `pMiss = 1 - P_D` when `0 < η ≤ η_max`. -/
theorem pMiss_eq_radial_integral {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ)) :
    pMiss n σ γ η =
      (2 / Real.sqrt Real.pi) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ r in Real.sqrt (max 0 (rootR1Sq n (xiParam σ γ) η))..
            Real.sqrt (max 0 (rootR2Sq n (xiParam σ γ) η)),
          (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  rw [pMiss_eq_scaled n hσ hγ η, pMiss_def]
  by_cases hr2 : rootR2Sq n ξ η < 0
  · have hr1 : rootR1Sq n ξ η < 0 := lt_of_le_of_lt (rootR1Sq_le_rootR2Sq n hξ hη₀ hη) hr2
    rw [lrtAcceptGaussian_scaled_eq_empty_of_neg n hξ hη₀ hη hr2, measureReal_empty,
      max_eq_left hr1.le, max_eq_left hr2.le, Real.sqrt_zero,
      intervalIntegral.integral_same, mul_zero]
  · push Not at hr2
    let a := Real.sqrt (max 0 (rootR1Sq n ξ η))
    let b := Real.sqrt (max 0 (rootR2Sq n ξ η))
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hab : a ≤ b := Real.sqrt_le_sqrt (max_le (le_max_left 0 _)
      ((rootR1Sq_le_rootR2Sq n hξ hη₀ hη).trans (le_max_right 0 _)))
    have hprob := isProbabilityMeasure_cauchyLaw n zero_lt_one
    have hdens := cauchyLaw_eq_withDensity n zero_lt_one
    have hS := lrtAcceptGaussian_scaled_eq_annulus n hξ hη₀ hη hr2
    have hS_meas : MeasurableSet (lrtAcceptGaussian n (ξ / Real.sqrt 2) 1 η) :=
      measurableSet_lrtAcceptGaussian n _ 1 η
    rw [hdens, TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun y ↦ cauchyPDF_nonneg n 1 y) hS_meas
        (measurable_cauchyPDF n 1).aemeasurable, hS]
    let c : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)
    have hg_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ cauchyPDF n 1 y) =
        fun y ↦ c * (1 + ‖y‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
      ext y; exact cauchyPDF_one_eq n y
    rw [hg_eq]
    have hg_meas : Measurable (fun r : ℝ ↦ c * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2))) := by
      fun_prop
    have hg_cont : ContinuousOn (fun r : ℝ ↦ c * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)))
        (Icc a b) :=
      ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_pow 2)) fun r _ ↦
          Or.inl (by positivity))
    rw [setIntegral_radial_Icc hn ha hab hg_meas hg_cont]
    have hpi : Real.pi ^ (((n : ℝ) + 1) / 2) / Real.pi ^ ((n : ℝ) / 2) = Real.sqrt Real.pi := by
      rw [← Real.rpow_sub Real.pi_pos, Real.sqrt_eq_rpow]
      congr 1
      ring
    have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgn1 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpin : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
    have hpin1 : Real.pi ^ (((n : ℝ) + 1) / 2) ≠ 0 := by positivity
    have hint_eq : (∫ r in a..b, r ^ (n - 1) * (c * (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)))) =
        c * ∫ r in a..b, (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hint_eq, ← mul_assoc]
    congr 1
    dsimp [c]
    rw [← hpi]
    field_simp [hgn, hgn1, hpin, hpin1]

/-- Inverse-radius integral formula `\eqref{eq:1-pd}` for `1 - P_D` when `0 < r₁²`. -/
theorem pMiss_eq_inv_sq_integral {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hr1 : 0 < rootR1Sq n (xiParam σ γ) η) (hη₀ : 0 < η)
    (hη : η ≤ etaMax n (xiParam σ γ)) :
    pMiss n σ γ η =
      (1 / Real.sqrt Real.pi) *
        (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ u in (rootR2Sq n (xiParam σ γ) η)⁻¹..(rootR1Sq n (xiParam σ γ) η)⁻¹,
          (1 + u) ^ (-(((n : ℝ) + 1) / 2)) * u ^ (-(1 / 2 : ℝ)) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hr2 : 0 < rootR2Sq n ξ η := lt_of_lt_of_le hr1 (rootR1Sq_le_rootR2Sq n hξ hη₀ hη)
  rw [pMiss_eq_radial_integral hn hσ hγ hη₀ hη, max_eq_right hr1.le, max_eq_right hr2.le]
  let a := Real.sqrt (rootR1Sq n ξ η)
  let b := Real.sqrt (rootR2Sq n ξ η)
  have ha : 0 < a := Real.sqrt_pos.mpr hr1
  have hab : a ≤ b := Real.sqrt_le_sqrt (rootR1Sq_le_rootR2Sq n hξ hη₀ hη)
  have huIcc : [[a, b]] = Icc a b := uIcc_of_le hab
  have hpos : ∀ r ∈ [[a, b]], 0 < r := fun r hr ↦ by
    rw [huIcc] at hr; exact lt_of_lt_of_le ha hr.1
  let f : ℝ → ℝ := fun r ↦ r ^ (-2 : ℝ)
  let f' : ℝ → ℝ := fun r ↦ -2 * r ^ (-3 : ℝ)
  let g : ℝ → ℝ := fun u ↦ (1 + u) ^ (-(((n : ℝ) + 1) / 2)) * u ^ (-(1 / 2 : ℝ))
  have hf_deriv : ∀ r ∈ [[a, b]], HasDerivAt f (f' r) r := fun r hr ↦ by
    have hne : r ≠ 0 := (hpos r hr).ne'
    exact (Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hne)).congr_deriv
      (by dsimp [f']; ring)
  have hf'_cont : ContinuousOn f' [[a, b]] := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hpos r hr).ne'
  have hg_cont : ContinuousOn g (f '' [[a, b]]) := by
    refine ContinuousOn.mono ?_ ?_ (s := Ioi 0)
    · refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun u hu ↦
          Or.inl (by linarith [mem_Ioi.mp hu])
      · exact ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne'
    · rintro u ⟨r, hr, rfl⟩
      exact Real.rpow_pos_of_pos (hpos r hr) _
  have hsub := intervalIntegral.integral_deriv_smul_comp' hf_deriv hf'_cont hg_cont
  have heq_integrand : EqOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1))
      (fun r ↦ -(1 / 2 : ℝ) * (f' r • (g ∘ f) r)) [[a, b]] := by
    intro r hr
    have hr_pos : 0 < r := hpos r hr
    dsimp [f, f', g, Function.comp]
    have h1u : 1 + r ^ (-2 : ℝ) = (1 + r ^ 2) * r ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_two]; field_simp [hr_pos.ne']; ring
    have hpow1 : (1 + r ^ (-2 : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) =
        (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ ((n : ℝ) + 1) := by
      rw [h1u, Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hr_pos _).le,
        ← Real.rpow_mul hr_pos.le]
      congr 2
      ring
    have hpow2 : (r ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = r := by
      rw [← Real.rpow_mul hr_pos.le]
      norm_num
    have hpow3 : r ^ ((n : ℝ) + 1) * r * r ^ (-3 : ℝ) = r ^ (n - 1) := by
      have hr1 : r ^ (1 : ℝ) = r := Real.rpow_one r
      calc
        r ^ ((n : ℝ) + 1) * r * r ^ (-3 : ℝ)
          = r ^ ((n : ℝ) + 1) * r ^ (1 : ℝ) * r ^ (-3 : ℝ) := by rw [hr1]
        _ = r ^ (((n : ℝ) + 1) + 1 + (-3 : ℝ)) := by
            rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
        _ = r ^ ((n - 1 : ℕ) : ℝ) := by
            congr 1; rw [Nat.cast_pred hn]; ring
        _ = r ^ (n - 1) := Real.rpow_natCast r (n - 1)
    rw [hpow1, hpow2]
    calc
      (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ (n - 1)
        = (1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * (r ^ ((n : ℝ) + 1) * r * r ^ (-3 : ℝ)) := by
            rw [hpow3]
      _ = -(1 / 2 : ℝ) * (-2 * r ^ (-3 : ℝ) *
            ((1 + r ^ 2) ^ (-(((n : ℝ) + 1) / 2)) * r ^ ((n : ℝ) + 1) * r)) := by ring
  rw [intervalIntegral.integral_congr heq_integrand, intervalIntegral.integral_const_mul, hsub,
    intervalIntegral.integral_symm (f b) (f a)]
  have hfa : f a = (rootR1Sq n ξ η)⁻¹ := by
    dsimp [f, a]; rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hr1.le]
  have hfb : f b = (rootR2Sq n ξ η)⁻¹ := by
    dsimp [f, b]; rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hr2.le]
  rw [hfa, hfb]
  ring

end Papers.arxiv_2408_06269
