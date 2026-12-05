module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.BondiGeometryAndMass
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# `C¹` Regularity and Derivative Bounds of the Bondi Metric Coefficients

Proves joint `C¹` regularity on `[0, ∞) × [0, ∞)` and quantitative `u`- and `r`-derivative decay
bounds for the Bondi–Sachs metric coefficients `metricG h` and `metricQ h` whenever
`h ∈ InSpaceX ε` solves `IsReducedESFSolution h` (`0 < ε < 1`), inside
`Papers.«arxiv-2404.19493»`.

## Main declarations

- `metricLowerBound`, `metricLowerBound_pos`, `metricG_and_metricQ_bounds`
- `partialUR_hasDerivWithinAt_and_continuousOn`, `contDiffOn_uncurry_radialAvg`
- `metricG_and_metricQ_radial_bounds`, `contDiffOn_metricG_and_metricQ`

## Source correspondence

Formalizes the metric regularity and derivative estimates used in Section 3 (lines 856–861) of
Chuxiao Liu and Xiao Zhang, *Spherically symmetric Einstein-scalar-field equations for slowly
particle-like decaying null infinity*, `sesf-lz241221-final.tex`
(`arXiv:2404.19493v1`, `CC0 1.0`). All results hold under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval unitInterval

/-- Uniform positive lower bound `k = exp(-2π c² ‖h‖_X² / ε)` for `metricG h` and `metricQ h`. -/
noncomputable def metricLowerBound (ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / ε)

/-- Unconditional defining equation for `metricLowerBound`. -/
theorem metricLowerBound_def (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    metricLowerBound ε h =
      Real.exp (-2 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / ε) := by rfl

/-- Positivity of `metricLowerBound`. -/
theorem metricLowerBound_pos (ε : ℝ) (h : ℝ → ℝ → ℝ) : 0 < metricLowerBound ε h :=
  Real.exp_pos _

private lemma integral_Ioi_rpow_neg_reg {a p : ℝ} (ha : 0 < a) (hp : 1 < p) (r : ℝ) (hr : 0 ≤ r) :
    IntegrableOn (fun s : ℝ ↦ (a + s) ^ (-p)) (Ioi r) ∧
      (∫ s in Ioi r, (a + s) ^ (-p)) = 1 / ((p - 1) * (a + r) ^ (p - 1)) := by
  let F : ℝ → ℝ := fun s ↦ -(a + s) ^ (1 - p) / (p - 1); have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hderiv : ∀ s ∈ Ici r, HasDerivAt F ((a + s) ^ (-p)) s := fun s hs ↦ by
    have has : 0 < a + s := by linarith [mem_Ici.mp hs]
    refine ((((hasDerivAt_id s).const_add a).rpow_const (Or.inl has.ne')
      (p := 1 - p)).neg.div_const (p - 1)).congr_deriv ?_
    simp only [id_eq, one_mul, show (1 - p) - 1 = -p from by ring]; field_simp [hp1.ne']; ring
  have hnonneg : ∀ s ∈ Ioi r, 0 ≤ (a + s) ^ (-p) :=
    fun s hs ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp hs]) _
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h2 := ((tendsto_rpow_neg_atTop hp1).comp
      (tendsto_atTop_add_const_left atTop a tendsto_id)).congr
      fun s ↦ congrArg ((a + s) ^ ·) (by ring : -(p - 1) = 1 - p)
    simpa [F, zero_div] using h2.neg.div_const (p - 1)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim, zero_sub]; simp only [F, neg_div,
    neg_neg]; rw [show 1 - p = -(p - 1) from by ring, Real.rpow_neg (by linarith)]
  field_simp [hp1.ne']

private lemma abs_radialAvg_le_reg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |radialAvg (h u) r| ≤ xNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hur : 0 < 1 + u + r := by linarith
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [radialAvg_zero]; exact (abs_apply_le_of_inSpaceX hh hu le_rfl).trans
      (div_le_div_of_nonneg_left hx0 (mul_pos h1e (Real.rpow_pos_of_pos hur _))
        (mul_le_of_le_one_left (Real.rpow_nonneg hur.le _) (by linarith)))
  · rw [radialAvg_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have hint_abs : IntervalIntegrable (fun s ↦ |h u s|) volume 0 r :=
      (((contDiffOn_slice_of_inSpaceX hh hu).continuousOn.mono
        Icc_subset_Ici_self).abs).intervalIntegrable_of_Icc hr
    have hint_maj : IntervalIntegrable (fun s ↦ xNorm ε h * (1 + u + s) ^ (-ε)) volume 0 r :=
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))).intervalIntegrable_of_Icc hr
    let G : ℝ → ℝ := fun s ↦ xNorm ε h * (1 + u + s) ^ (1 - ε) / (1 - ε)
    have hG : ∀ s ∈ uIcc 0 r, HasDerivAt G (xNorm ε h * (1 + u + s) ^ (-ε)) s := fun s hs ↦ by
      rw [uIcc_of_le hr] at hs; have hus : 0 < 1 + u + s := by linarith [hs.1]
      refine (((((hasDerivAt_id s).const_add (1 + u)).rpow_const (Or.inl hus.ne')
        (p := 1 - ε)).const_mul (xNorm ε h)).div_const (1 - ε)).congr_deriv ?_
      simp only [id_eq, one_mul, show (1 - ε) - 1 = -ε from by ring]; field_simp [h1e.ne']
    have hle : |∫ s in (0 : ℝ)..r, h u s| ≤ G r - G 0 :=
      (intervalIntegral.abs_integral_le_integral_abs hr).trans
        ((intervalIntegral.integral_mono_on hr hint_abs hint_maj fun s hs ↦ by
          rw [Real.rpow_neg (by linarith [hs.1]), ← div_eq_mul_inv]
          exact abs_apply_le_of_inSpaceX hh hu hs.1).trans_eq
          (intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_maj))
    have hp1 : (1 + u + r) ^ (1 - ε) * (1 + u + r) ^ ε = 1 + u + r := by
      rw [← Real.rpow_add hur, sub_add_cancel, Real.rpow_one]
    have hp2 : 1 + u ≤ (1 + u) ^ (1 - ε) * (1 + u + r) ^ ε := by
      have hu1 : (0 : ℝ) ≤ 1 + u := by linarith
      conv_lhs => rw [show (1 + u : ℝ) = (1 + u) ^ (1 - ε) * (1 + u) ^ ε from by
        rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one] ]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu1 (by linarith : 1 + u ≤ 1 + u + r) hε₀.le)
        (Real.rpow_nonneg hu1 _)
    calc |∫ s in (0 : ℝ)..r, h u s|
        ≤ xNorm ε h * ((1 + u + r) ^ (1 - ε) - (1 + u + 0) ^ (1 - ε)) / (1 - ε) :=
          hle.trans_eq (by simp only [G]; ring)
      _ ≤ xNorm ε h * (r / (1 + u + r) ^ ε) / (1 - ε) := by
          gcongr; refine (le_div_iff₀ (Real.rpow_pos_of_pos hur _)).mpr ?_
          rw [add_zero, sub_mul, hp1]; linarith
      _ = xNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) * r := by
          field_simp [h1e.ne', (Real.rpow_pos_of_pos hur ε).ne']

private lemma abs_sub_radialAvg_le_reg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |h u r - radialAvg (h u) r| ≤
      (5 / (ε * (1 - ε))) * xNorm ε h * r / (1 + u + r) ^ (1 + ε) := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hur : 0 < 1 + u + r := by linarith
  by_cases hreg : r ≤ 1 + u
  · have hslice := contDiffOn_slice_of_inSpaceX hh hu
    have hcomp_c : ContinuousOn (fun t ↦ h u (t * r)) (Icc 0 1) :=
      hslice.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
        fun _ ht ↦ mul_nonneg ht.1 hr
    rw [radialAvg_eq_integral_unit_of_nonneg hr (hslice.continuousOn.mono Icc_subset_Ici_self),
      show h u r - (∫ t in (0 : ℝ)..1, h u (t * r)) = ∫ t in (0 : ℝ)..1, (h u r - h u (t * r))
        from by rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hcomp_c.intervalIntegrable_of_Icc zero_le_one)]; simp]
    have hmvt : ∀ t ∈ Icc (0 : ℝ) 1, |h u r - h u (t * r)| ≤ xNorm ε h * r / (1 + u) ^ (1 + ε) :=
      fun t ht ↦ by
        have htr_le : t * r ≤ r := mul_le_of_le_one_left hr ht.2
        have htr_nn : 0 ≤ t * r := mul_nonneg ht.1 hr
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h u)
          (s := Icc (t * r) r) (f' := derivWithin (h u) (Ici 0))
          (C := xNorm ε h / (1 + u) ^ (1 + ε))
          (fun τ hτ ↦ ((hslice.differentiableOn one_ne_zero τ
            (htr_nn.trans hτ.1)).hasDerivWithinAt).mono fun _ hy ↦ htr_nn.trans hy.1)
          (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact (abs_derivWithin_le_of_inSpaceX hh hu
            (htr_nn.trans hτ.1)).trans (div_le_div_of_nonneg_left hx0
              (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow (by linarith) (by linarith [htr_nn, hτ.1]) (by linarith))))
          (convex_Icc (t * r) r) (left_mem_Icc.mpr htr_le) (right_mem_Icc.mpr htr_le)
        simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htr_le)] at hmv
        exact hmv.trans ((mul_le_mul_of_nonneg_left (by linarith : r - t * r ≤ r)
          (div_nonneg hx0 (Real.rpow_nonneg (by linarith) _))).trans_eq (by ring))
    have h1 : |∫ t in (0 : ℝ)..1, (h u r - h u (t * r))| ≤ xNorm ε h * r / (1 + u) ^ (1 + ε) :=
      ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        (intervalIntegral.integral_mono_on zero_le_one
          (((continuousOn_const.sub hcomp_c).abs).intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const hmvt)).trans_eq (by simp)
    have h2pow : (1 + u + r) ^ (1 + ε) ≤ 4 * (1 + u) ^ (1 + ε) :=
      (Real.rpow_le_rpow hur.le (by linarith : 1 + u + r ≤ 2 * (1 + u)) (by linarith)).trans
        ((Real.mul_rpow zero_le_two (by linarith)).trans_le ((mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 + ε ≤ 2))
          (Real.rpow_nonneg (by linarith) _)).trans_eq (by norm_num)))
    have hc4 : 4 ≤ 5 / (ε * (1 - ε)) := by rw [le_div_iff₀ (mul_pos hε₀ h1e)]; nlinarith
    exact ((h1.trans_eq (by field_simp : _ = 4 * xNorm ε h * r / (4 * (1 + u) ^ (1 + ε)))).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hur _) h2pow)).trans
      (by gcongr)
  · push Not at hreg
    have h1 : |h u r - radialAvg (h u) r| ≤
        ((2 - ε) / (1 - ε)) * xNorm ε h * (1 + u + r) / (1 + u + r) ^ (1 + ε) :=
      ((abs_sub _ _).trans (add_le_add (abs_apply_le_of_inSpaceX hh hu hr)
        (abs_radialAvg_le_reg hε₀ hε₁ hh hu hr))).trans_eq (by
          rw [Real.rpow_add hur, Real.rpow_one]
          field_simp [h1e.ne', (Real.rpow_pos_of_pos hur ε).ne', hur.ne']; ring)
    have hfac : (2 - ε) / (1 - ε) * 2 ≤ 5 / (ε * (1 - ε)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h1e (mul_pos hε₀ h1e)]
      linarith [mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (ε - 1)] : (2 - ε) * 2 * ε ≤ 5) h1e.le]
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hur.le _))
    exact ((mul_le_mul_of_nonneg_left (by linarith : 1 + u + r ≤ 2 * r)
      (mul_nonneg (div_nonneg (by linarith) h1e.le) hx0)).trans_eq
      (by ring : _ = ((2 - ε) / (1 - ε) * 2) * xNorm ε h * r)).trans (by gcongr)

private lemma metricIntegrand_le_reg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    metricIntegrand h u r ≤
      (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) ^ (-(1 + 2 * ε)) := by
  rw [metricIntegrand_def, divRadius_of_ne_zero hr.ne']; have hur : 0 < 1 + u + r := by linarith
  have hsq : (h u r - radialAvg (h u) r) ^ 2 ≤
      ((5 / (ε * (1 - ε))) * xNorm ε h * r / (1 + u + r) ^ (1 + ε)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub_radialAvg_le_reg hε₀ hε₁ hh hu hr.le) 2
  calc (h u r - radialAvg (h u) r) ^ 2 / r
      ≤ (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * r / (1 + u + r) ^ (2 + 2 * ε) :=
        (div_le_div_of_nonneg_right hsq hr.le).trans_eq (by
          rw [show (2 + 2 * ε : ℝ) = (1 + ε) * 2 from by ring, Real.rpow_mul hur.le, Real.rpow_two]
          field_simp [hr.ne'])
    _ ≤ (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) / (1 + u + r) ^ (2 + 2 * ε) := by
        gcongr; linarith
    _ = (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) ^ (-(1 + 2 * ε)) := by
        rw [Real.rpow_neg hur.le, show (2 + 2 * ε : ℝ) = 1 + (1 + 2 * ε) from by ring,
          Real.rpow_add hur, Real.rpow_one]
        field_simp [hur.ne', (Real.rpow_pos_of_pos hur (1 + 2 * ε)).ne']

/-- Uniform positive lower and upper bounds `metricLowerBound ε h ≤ metricG h u r ≤ 1` and
`metricLowerBound ε h ≤ metricQ h u r ≤ 1` on `[0, ∞) × [0, ∞)`. -/
theorem metricG_and_metricQ_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    metricLowerBound ε h ≤ metricG h u r ∧ metricG h u r ≤ 1 ∧
      metricLowerBound ε h ≤ metricQ h u r ∧ metricQ h u r ≤ 1 := by
  have hg_lb : ∀ r' ≥ 0, metricLowerBound ε h ≤ metricG h u r' := fun r' hr' ↦ by
    have hint := integrableOn_and_integral_metricIntegrand_le hε₀ hε₁ hh hu hr'
    have hur1 : 1 ≤ (1 + u + r') ^ (2 * ε) := Real.one_le_rpow (by linarith) (by positivity)
    rw [metricLowerBound_def, metricG_def]; refine Real.exp_le_exp.mpr ?_
    have h1 : (∫ s in Ioi r', metricIntegrand h u s) ≤
        (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / (2 * ε) :=
      hint.2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by simpa using mul_le_mul_of_nonneg_left hur1 (by positivity : 0 ≤ 2 * ε)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.pi)
    linarith [show -2 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / ε =
      -(4 * Real.pi * ((5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / (2 * ε))) from by ring]
  have hint0 := (integrableOn_and_integral_metricIntegrand_le hε₀ hε₁ hh hu le_rfl).1
  have hg1 : metricG h u r ≤ 1 := metricG_le_one h u hr
  refine ⟨hg_lb r hr, hg1, ?_, (metricQ_le_metricG hint0 hr).trans hg1⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [metricQ_def, radialAvg_zero]; exact hg_lb 0 le_rfl
  · rw [metricQ_def, radialAvg_of_ne_zero hr_pos.ne', le_div_iff₀ hr_pos,
      show metricLowerBound ε h * r = ∫ _s in (0 : ℝ)..r, metricLowerBound ε h from by
        simp [mul_comm] ]
    exact intervalIntegral.integral_mono_on hr intervalIntegrable_const
      (((continuousOn_metricG_Ici hε₀ hε₁ hh hu).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc hr)
      fun s hs ↦ (hg_lb 0 le_rfl).trans (monotoneOn_metricG hint0 self_mem_Ici hs.1 hs.1)

/-- Existence and joint continuity of partial right-hand derivatives of a `C¹` function on
`[0, ∞) × [0, ∞)`. -/
theorem partialUR_hasDerivWithinAt_and_continuousOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ici 0 ×ˢ Ici 0)) :
    (∀ u ≥ 0, ∀ r ≥ 0, HasDerivWithinAt (fun u' ↦ f u' r)
      (derivWithin (fun u' ↦ f u' r) (Ici 0) u) (Ici 0) u) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun u' ↦ f u' p.2) (Ici 0) p.1)
      (Ici 0 ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (f p.1) (Ici 0) p.2) (Ici 0 ×ˢ Ici 0) := by
  have hS_ud : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
  have hfd_u : ∀ u ≥ 0, ∀ r ≥ 0, HasDerivWithinAt (fun u' ↦ f u' r)
      (fderivWithin ℝ (Function.uncurry f) (Ici 0 ×ˢ Ici 0) (u, r) (1, 0)) (Ici 0) u :=
    fun u hu r hr ↦ (HasFDerivWithinAt.comp (g := Function.uncurry f) (t := Ici 0 ×ˢ Ici 0) u
      (hf.differentiableOn one_ne_zero (u, r) ⟨hu, hr⟩).hasFDerivWithinAt
      ((hasFDerivAt_prodMk_left (𝕜 := ℝ) u r).hasFDerivWithinAt (s := Ici 0))
      fun _ hx ↦ ⟨hx, hr⟩).hasDerivWithinAt
  have hfd_r : ∀ u ≥ 0, ∀ r ≥ 0, HasDerivWithinAt (f u)
      (fderivWithin ℝ (Function.uncurry f) (Ici 0 ×ˢ Ici 0) (u, r) (0, 1)) (Ici 0) r :=
    fun u hu r hr ↦ (HasFDerivWithinAt.comp (g := Function.uncurry f) (t := Ici 0 ×ˢ Ici 0) r
      (hf.differentiableOn one_ne_zero (u, r) ⟨hu, hr⟩).hasFDerivWithinAt
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) u r).hasFDerivWithinAt (s := Ici 0))
      fun _ hx ↦ ⟨hu, hx⟩).hasDerivWithinAt
  have hfd_cont := (hf.fderivWithin hS_ud (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  refine ⟨fun u hu r hr ↦ (hfd_u u hu r hr).congr_deriv
    ((hfd_u u hu r hr).derivWithin (uniqueDiffOn_Ici 0 u hu)).symm, ?_, ?_⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ (1, (0 : ℝ))).continuous.comp_continuousOn
      hfd_cont).congr fun p hp ↦ (hfd_u p.1 hp.1 p.2 hp.2).derivWithin (uniqueDiffOn_Ici 0 p.1 hp.1)
  · exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1)).continuous.comp_continuousOn
      hfd_cont).congr fun p hp ↦ (hfd_r p.1 hp.1 p.2 hp.2).derivWithin (uniqueDiffOn_Ici 0 p.2 hp.2)

private lemma contDiffOn_uncurry_radialAvg {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ici 0 ×ˢ Ici 0)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ radialAvg (f p.1) p.2) (Ici 0 ×ˢ Ici 0) ∧
      ∀ u ≥ 0, ∀ r ≥ 0, HasDerivWithinAt (fun u' ↦ radialAvg (f u') r)
        (∫ t : unitInterval, derivWithin (fun u' ↦ f u' (r * t)) (Ici 0) u) (Ici 0) u := by
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  have hS_conv : Convex ℝ S := (convex_Ici 0).prod (convex_Ici 0)
  have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
  have hF : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry f (q.1.1, q.1.2 * q.2))
      (S ×ˢ Ici 0) :=
    hf.comp ((contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)).of_le le_top).contDiffOn
      fun q hq ↦ ⟨hq.1.1, mul_nonneg hq.1.2 hq.2⟩
  have hc := hS_conv.contDiffOn_integral_smul_of_contDiffOn
    (integrable_const (μ := (volume : Measure unitInterval)) 1) continuous_subtype_val
    hS_ud (hS_ud.prod (uniqueDiffOn_Ici 0)) hF fun p hp t ↦ ⟨hp, unitInterval.nonneg t⟩
  have heq : EqOn (fun p : ℝ × ℝ ↦ radialAvg (f p.1) p.2)
      (fun p : ℝ × ℝ ↦ ∫ t : unitInterval, (1 : ℝ) • Function.uncurry f (p.1, p.2 * t)) S := by
    intro p hp; dsimp only
    have hslice : ContinuousOn (f p.1) (Ici 0) := hf.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hp.1, hs⟩
    rw [radialAvg_eq_integral_unit_of_nonneg hp.2 (hslice.mono Icc_subset_Ici_self),
      intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← integral_subtype_comap measurableSet_Icc]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [Function.uncurry, mul_comm])
  refine ⟨hc.congr heq, fun u hu r hr ↦ ?_⟩
  have hFr : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Function.uncurry f (q.1, r * q.2)) S :=
    hf.comp ((contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).of_le le_top).contDiffOn
      fun q hq ↦ ⟨hq.1, mul_nonneg hr hq.2⟩
  have hd := ((convex_Ici 0).hasFDerivWithinAt_integral_smul_of_contDiffOn (W := S)
    (F := fun q : ℝ × ℝ ↦ Function.uncurry f (q.1, r * q.2))
    (integrable_const (μ := (volume : Measure unitInterval)) 1) continuous_subtype_val
    hS_ud hFr (fun x hx t ↦ ⟨hx, unitInterval.nonneg t⟩) hu
    (uniqueDiffOn_Ici 0 u hu)).hasDerivWithinAt
  have hint_part := TauCeti.integrable_smul_of_continuousOn (W := S)
    (F := fun p : ℝ × ℝ ↦
      (fderivWithin ℝ (fun q : ℝ × ℝ ↦ Function.uncurry f (q.1, r * q.2)) S p).comp (.inl ℝ ℝ ℝ))
    (integrable_const (μ := (volume : Measure unitInterval)) 1) continuous_subtype_val
    ((ContinuousLinearMap.precomp ℝ (.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
      (hFr.fderivWithin hS_ud (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn)
    fun t ↦ ⟨hu, unitInterval.nonneg t⟩
  have hint_fd : Integrable (fun t : unitInterval ↦
      (1 : ℝ) • fderivWithin ℝ (fun u' ↦ f u' (r * t)) (Ici 0) u) :=
    hint_part.congr (ae_of_all _ fun t ↦ by
      have hcomp := HasFDerivWithinAt.comp
        (g := fun q : ℝ × ℝ ↦ Function.uncurry f (q.1, r * q.2)) (t := S) u
        (hFr.differentiableOn one_ne_zero (u, (t : ℝ))
          ⟨hu, unitInterval.nonneg t⟩).hasFDerivWithinAt
        ((hasFDerivAt_prodMk_left (𝕜 := ℝ) u (t : ℝ)).hasFDerivWithinAt (s := Ici 0))
        fun _ hx ↦ ⟨hx, unitInterval.nonneg t⟩
      exact congrArg ((1 : ℝ) • ·) (hcomp.fderivWithin (uniqueDiffOn_Ici 0 u hu)).symm)
  dsimp only [Function.uncurry] at hd
  rw [ContinuousLinearMap.integral_apply hint_fd, show (∫ t : unitInterval,
      ((1 : ℝ) • fderivWithin ℝ (fun u' ↦ f u' (r * t)) (Ici 0) u) 1) =
      ∫ t : unitInterval, derivWithin (fun u' ↦ f u' (r * t)) (Ici 0) u from
      integral_congr_ae (ae_of_all _ fun t ↦ by simp [fderivWithin_derivWithin])] at hd
  exact hd.congr (fun u' hu' ↦ heq (⟨hu', hr⟩ : (u', r) ∈ S)) (heq (⟨hu, hr⟩ : (u, r) ∈ S))

private lemma hasDerivAt_metricG_of_pos_reg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    HasDerivAt (metricG h u)
      (4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 / r * metricG h u r) r := by
  have hcont_f := continuousOn_metricIntegrand_Ici (contDiffOn_slice_of_inSpaceX hh hu)
  have hprim : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, metricIntegrand h u s)
      (metricIntegrand h u r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hr.le (hcont_f.mono Icc_subset_Ici_self))
      ((hcont_f.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).stronglyMeasurableAtFilter
        isOpen_Ioo r ⟨hr, lt_add_one r⟩) (hcont_f.continuousAt (Ici_mem_nhds hr))
  have htail : HasDerivAt (fun x ↦ -4 * Real.pi * ∫ s in Ioi x, metricIntegrand h u s)
      (4 * Real.pi * metricIntegrand h u r) r := by
    refine ((((hasDerivAt_const r (∫ s in Ioi (0 : ℝ), metricIntegrand h u s)).sub
      hprim).const_mul (-4 * Real.pi)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact congrArg (-4 * Real.pi * ·)
      (split_tail_integral_metricIntegrand hε₀ hε₁ hh hu (mem_Ioi.mp hx).le)
  refine (htail.exp.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (metricG_def h u x).symm)).congr_deriv ?_
  rw [← metricG_def h u r, metricIntegrand_def, divRadius_of_ne_zero hr.ne']; ring

/-- Radial monotonicity, difference estimates, and `∂_r g`, `∂_r q` decay bounds. -/
theorem metricG_and_metricQ_radial_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    let C_gr := 4 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2
    (∀ ρ ∈ Icc (0 : ℝ) r, 0 ≤ metricG h u r - metricG h u ρ ∧
      metricG h u r - metricG h u ρ ≤ C_gr * r / (1 + u) ^ (1 + 2 * ε) ∧
      metricG h u r - metricG h u ρ ≤ C_gr * r ^ 2) ∧
    0 ≤ metricG h u r - metricQ h u r ∧ metricG h u r - metricQ h u r ≤ C_gr * r ^ 2 ∧
    0 ≤ derivWithin (metricG h u) (Ici 0) r ∧
    derivWithin (metricG h u) (Ici 0) r ≤ C_gr * metricG h u r / (1 + u) ^ (1 + 2 * ε) ∧
    derivWithin (metricG h u) (Ici 0) r ≤ C_gr * r ∧
    0 ≤ derivWithin (metricQ h u) (Ici 0) r ∧
    derivWithin (metricQ h u) (Ici 0) r ≤ C_gr / (1 + u) ^ (1 + 2 * ε) ∧
    derivWithin (metricQ h u) (Ici 0) r ≤ C_gr * r := by
  intro C_gr; let c := 5 / (ε * (1 - ε))
  have hc_pos : 0 < c := div_pos (by norm_num) (mul_pos hε₀ (sub_pos.mpr hε₁))
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hint0 := (integrableOn_and_integral_metricIntegrand_le hε₀ hε₁ hh hu le_rfl).1
  have hu1 : 0 < 1 + u := by linarith
  have hmi_pt : ∀ s ≥ (0 : ℝ), 0 ≤ metricIntegrand h u s ∧
      metricIntegrand h u s ≤ c ^ 2 * xNorm ε h ^ 2 * s ∧
      metricIntegrand h u s ≤ c ^ 2 * xNorm ε h ^ 2 / (1 + u) ^ (1 + 2 * ε) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp only [metricIntegrand_def, divRadius_zero, mul_zero, le_rfl, true_and]
      exact div_nonneg (by positivity) (Real.rpow_nonneg hu1.le _)
    · have hsub : |h u s - radialAvg (h u) s| ≤ c * xNorm ε h * s :=
        (abs_sub_radialAvg_le_reg hε₀ hε₁ hh hu hs).trans
          ((div_le_div_of_nonneg_left (by positivity) zero_lt_one
            (Real.one_le_rpow (by linarith) (by linarith))).trans_eq (div_one _))
      have hsq : (h u s - radialAvg (h u) s) ^ 2 ≤ (c * xNorm ε h * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
      refine ⟨?_, ?_, (metricIntegrand_le_reg hε₀ hε₁ hh hu hs_pos).trans ?_⟩
      · rw [metricIntegrand_def, divRadius_of_ne_zero hs_pos.ne']
        exact div_nonneg (sq_nonneg _) hs
      · rw [metricIntegrand_def, divRadius_of_ne_zero hs_pos.ne']
        exact (div_le_div_of_nonneg_right hsq hs).trans_eq (by field_simp [hs_pos.ne'])
      · rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu1 _)
          (Real.rpow_le_rpow hu1.le (by linarith) (by linarith))
  have hmi_c := continuousOn_metricIntegrand_Ici (contDiffOn_slice_of_inSpaceX hh hu)
  have hgr_hd : ∀ s ≥ (0 : ℝ), HasDerivWithinAt (metricG h u)
      (4 * Real.pi * metricIntegrand h u s * metricG h u s) (Ici 0) s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have hprim : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, metricIntegrand h u τ)
          0 (Ici 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (h := fun x ↦ c ^ 2 * xNorm ε h ^ 2 * x)
          (by
            simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul
              (c ^ 2 * xNorm ε h ^ 2))
          ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simp only [slope_def_field, intervalIntegral.integral_same, sub_zero]
          exact div_nonneg (intervalIntegral.integral_nonneg hx.1 fun τ hτ ↦ (hmi_pt τ hτ.1).1)
            hx.1
        · filter_upwards [self_mem_nhdsWithin] with x hx
          have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
          simp only [slope_def_field, intervalIntegral.integral_same, sub_zero]
          rw [div_le_iff₀ hx_pos]
          exact (intervalIntegral.integral_mono_on hx.1
            ((hmi_c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hx.1)
            intervalIntegrable_const fun τ hτ ↦ (hmi_pt τ hτ.1).2.1.trans
              (mul_le_mul_of_nonneg_left hτ.2 (by positivity))).trans_eq (by simp; ring)
      have htail := ((((hasDerivWithinAt_const (0 : ℝ) (Ici 0)
        (∫ τ in Ioi (0 : ℝ), metricIntegrand h u τ)).sub hprim).const_mul (-4 * Real.pi)).exp).congr
        (fun x hx ↦ (metricG_def h u x).trans
          (by rw [split_tail_integral_metricIntegrand hε₀ hε₁ hh hu hx]; rfl))
        (by rw [metricG_def]; simp)
      exact htail.congr_deriv (by simp [metricIntegrand_def])
    · exact ((hasDerivAt_metricG_of_pos_reg hε₀ hε₁ hh hu hs_pos).hasDerivWithinAt).congr_deriv
        (by rw [metricIntegrand_def, divRadius_of_ne_zero hs_pos.ne']; ring)
  have hdiff : ∀ ρ ∈ Icc (0 : ℝ) r, 0 ≤ metricG h u r - metricG h u ρ ∧
      metricG h u r - metricG h u ρ ≤ C_gr * r / (1 + u) ^ (1 + 2 * ε) ∧
      metricG h u r - metricG h u ρ ≤ C_gr * r ^ 2 := fun ρ hρ ↦ by
    have hnn_g : 0 ≤ metricG h u r - metricG h u ρ :=
      sub_nonneg.mpr (monotoneOn_metricG hint0 hρ.1 hr hρ.2)
    have hmvt (M : ℝ) (hM : 0 ≤ M)
        (hpt : ∀ s ∈ Icc ρ r, 4 * Real.pi * metricIntegrand h u s * metricG h u s ≤ M) :
        metricG h u r - metricG h u ρ ≤ M * r := by
      have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := metricG h u)
        (f' := fun s ↦ 4 * Real.pi * metricIntegrand h u s * metricG h u s) (s := Icc ρ r)
        (fun s hs ↦ (hgr_hd s (hρ.1.trans hs.1)).mono fun _ hy ↦ hρ.1.trans hy.1)
        (fun s hs ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (hmi_pt s (hρ.1.trans hs.1)).1) (metricG_pos h u s).le)]
          exact hpt s hs)
        (convex_Icc ρ r) (left_mem_Icc.mpr hρ.2) (right_mem_Icc.mpr hρ.2)
      rw [Real.norm_of_nonneg hnn_g, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hρ.2)] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hρ.1]) hM)
    refine ⟨hnn_g, (hmvt (C_gr / (1 + u) ^ (1 + 2 * ε))
      (div_nonneg (by dsimp only [C_gr]; positivity) (Real.rpow_nonneg hu1.le _)) fun s hs ↦
        (mul_le_of_le_one_right (mul_nonneg (by positivity) (hmi_pt s (hρ.1.trans hs.1)).1)
          (metricG_le_one h u (hρ.1.trans hs.1))).trans
          ((mul_le_mul_of_nonneg_left (hmi_pt s (hρ.1.trans hs.1)).2.2 (by positivity)).trans_eq
            (by dsimp only [C_gr, c]; ring))).trans_eq (div_mul_eq_mul_div _ _ _),
      (hmvt (C_gr * r) (by dsimp only [C_gr]; positivity) fun s hs ↦
        (mul_le_of_le_one_right (mul_nonneg (by positivity) (hmi_pt s (hρ.1.trans hs.1)).1)
          (metricG_le_one h u (hρ.1.trans hs.1))).trans
          ((mul_le_mul_of_nonneg_left ((hmi_pt s (hρ.1.trans hs.1)).2.1.trans
            (mul_le_mul_of_nonneg_left hs.2 (by positivity))) (by positivity)).trans_eq
            (by dsimp only [C_gr, c]; ring))).trans_eq (by ring)⟩
  have hg_cont := continuousOn_metricG_Ici hε₀ hε₁ hh hu
  have hg_c1_slice : ContDiffOn ℝ 1 (metricG h u) (Ici 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun s hs ↦ (hgr_hd s hs).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]; exact (((continuousOn_const (c := 4 * Real.pi)).mul hmi_c).mul
      hg_cont).congr fun s hs ↦ (hgr_hd s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
  have hgq_nn : 0 ≤ metricG h u r - metricQ h u r := sub_nonneg.mpr (metricQ_le_metricG hint0 hr)
  have hgq_bd : ∀ B : ℝ, (∀ ρ ∈ Icc (0 : ℝ) r, metricG h u r - metricG h u ρ ≤ B) →
      metricG h u r - metricQ h u r ≤ B := fun B hB ↦ by
    have hcomp : ContinuousOn (fun t ↦ metricG h u (t * r)) (Icc 0 1) :=
      hg_cont.comp (continuous_id.mul continuous_const).continuousOn fun _ ht ↦ mul_nonneg ht.1 hr
    rw [metricQ_def, radialAvg_eq_integral_unit_of_nonneg hr (hg_cont.mono Icc_subset_Ici_self),
      show metricG h u r - ∫ t in (0 : ℝ)..1, metricG h u (t * r) =
        ∫ t in (0 : ℝ)..1, (metricG h u r - metricG h u (t * r)) from by
          rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hcomp.intervalIntegrable_of_Icc zero_le_one)]; simp]
    exact (intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_const.sub hcomp).intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const fun t ht ↦
        hB (t * r) ⟨mul_nonneg ht.1 hr, mul_le_of_le_one_left hr ht.2⟩).trans_eq (by simp)
  have hgq_r2 : metricG h u r - metricQ h u r ≤ C_gr * r ^ 2 :=
    hgq_bd _ fun ρ hρ ↦ (hdiff ρ hρ).2.2
  have hgq_u : metricG h u r - metricQ h u r ≤ C_gr * r / (1 + u) ^ (1 + 2 * ε) :=
    hgq_bd _ fun ρ hρ ↦ (hdiff ρ hρ).2.1
  rw [(hgr_hd r hr).derivWithin (uniqueDiffOn_Ici 0 r hr),
    ((hasDerivWithinAt_radialAvg_Ici hg_c1_slice hr).congr
      (fun x _ ↦ metricQ_def h u x) (metricQ_def h u r)).derivWithin (uniqueDiffOn_Ici 0 r hr)]
  have hgr_nn : 0 ≤ 4 * Real.pi * metricIntegrand h u r * metricG h u r :=
    mul_nonneg (mul_nonneg (by positivity) (hmi_pt r hr).1) (metricG_pos h u r).le
  have hgr_u : 4 * Real.pi * metricIntegrand h u r * metricG h u r ≤
      C_gr * metricG h u r / (1 + u) ^ (1 + 2 * ε) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmi_pt r hr).2.2 (by positivity))
      (metricG_pos h u r).le).trans_eq (by dsimp only [C_gr, c]; ring)
  have hgr_r : 4 * Real.pi * metricIntegrand h u r * metricG h u r ≤ C_gr * r :=
    (mul_le_of_le_one_right (mul_nonneg (by positivity) (hmi_pt r hr).1)
      (metricG_le_one h u hr)).trans
      ((mul_le_mul_of_nonneg_left (hmi_pt r hr).2.1 (by positivity)).trans_eq
        (by dsimp only [C_gr, c]; ring))
  refine ⟨hdiff, hgq_nn, hgq_r2, hgr_nn, hgr_u, hgr_r, ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [↓reduceIte, (hgr_hd 0 le_rfl).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl),
      metricIntegrand_def, divRadius_zero, mul_zero, zero_mul, zero_div, le_rfl]
    exact ⟨trivial,
      div_nonneg (by dsimp only [C_gr]; positivity) (Real.rpow_nonneg hu1.le _), trivial⟩
  · simp only [hr_pos.ne', ↓reduceIte, ← metricQ_def h u r]
    refine ⟨div_nonneg hgq_nn hr, ?_, ?_⟩
    · exact (div_le_div_of_nonneg_right hgq_u hr).trans_eq
        (by field_simp [hr_pos.ne', (Real.rpow_pos_of_pos hu1 (1 + 2 * ε)).ne'])
    · exact (div_le_div_of_nonneg_right hgq_r2 hr).trans_eq (by field_simp [hr_pos.ne'])

private lemma du_h_and_du_delta_bounds {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h) :
    let c := 5 / (ε * (1 - ε))
    let C_Δ := (1 + c) * xNorm ε h / 2 * (1 + 2 / ε)
    let Δ := fun u r ↦ h u r - radialAvg (h u) r
    ∀ u ≥ 0, ∀ s ≥ 0,
      |derivWithin (fun u' ↦ Δ u' s) (Ici 0) u| ≤ C_Δ / ((1 + u) ^ ε * (1 + u + s)) := by
  intro c C_Δ Δ u hu s hs
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hc_pos : 0 < c := div_pos (by norm_num) (mul_pos hε₀ h1e)
  rw [isReducedESFSolution_iff] at hsol; obtain ⟨hh_c1, _, hpde⟩ := hsol
  have hbar_c1 := contDiffOn_uncurry_radialAvg hh_c1
  let Ch : ℝ := (1 + c) * xNorm ε h / 2; have hCh_nn : 0 ≤ Ch := by dsimp only [Ch]; positivity
  have hdu_h : ∀ u ≥ 0, ∀ s ≥ 0,
      |derivWithin (fun u' ↦ h u' s) (Ici 0) u| ≤ Ch / (1 + u + s) ^ (1 + ε) := fun u hu s hs ↦ by
    have hus : 0 < 1 + u + s := by linarith
    have heq := hpde u hu s hs; rw [incomingDeriv_def] at heq
    rw [show derivWithin (fun u' ↦ h u' s) (Ici 0) u =
      (metricQ h u s / 2) * derivWithin (h u) (Ici 0) s +
        (divRadius (fun τ ↦ metricG h u τ - metricQ h u τ) s / 2) * Δ u s from by linarith]
    have hq_bd := metricG_and_metricQ_bounds hε₀ hε₁ hh hu hs
    have hk_pos := metricLowerBound_pos ε h
    have ht1 : |(metricQ h u s / 2) * derivWithin (h u) (Ici 0) s| ≤
        (xNorm ε h / 2) / (1 + u + s) ^ (1 + ε) := by
      have hq2_nn : 0 ≤ metricQ h u s / 2 := by linarith [hq_bd.2.2.1, hk_pos]
      have hq2_le : metricQ h u s / 2 ≤ 1 / 2 := by linarith [hq_bd.2.2.2]
      rw [abs_mul, abs_of_nonneg hq2_nn]
      exact (mul_le_mul hq2_le (abs_derivWithin_le_of_inSpaceX hh hu hs)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |(divRadius (fun τ ↦ metricG h u τ - metricQ h u τ) s / 2) * Δ u s| ≤
        (c * xNorm ε h / 2) / (1 + u + s) ^ (1 + ε) := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [divRadius_zero, zero_div, zero_mul, abs_zero]
        exact div_nonneg (by positivity) (Real.rpow_nonneg hus.le _)
      · rw [divRadius_of_ne_zero hs_pos.ne', div_div, abs_mul, abs_div,
          abs_of_pos (mul_pos hs_pos two_pos)]
        have hdiff_le : |metricG h u s - metricQ h u s| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr (metricQ_le_metricG
            (integrableOn_and_integral_metricIntegrand_le hε₀ hε₁ hh hu le_rfl).1 hs))]
          linarith [hq_bd.2.1, hq_bd.2.2.1, hk_pos]
        exact (mul_le_mul (div_le_div_of_nonneg_right hdiff_le (mul_pos hs_pos two_pos).le)
          (abs_sub_radialAvg_le_reg hε₀ hε₁ hh hu hs) (abs_nonneg _) (by positivity)).trans_eq
          (by dsimp only [c]; field_simp [hs_pos.ne', hε₀.ne', h1e.ne'])
    exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [Ch]; ring)
  have hh_pu := partialUR_hasDerivWithinAt_and_continuousOn hh_c1
  rw [((hh_pu.1 u hu s hs).fun_sub (hbar_c1.2 u hu s hs)).derivWithin (uniqueDiffOn_Ici 0 u hu)]
  have ht1 : |derivWithin (fun u' ↦ h u' s) (Ici 0) u| ≤ Ch / ((1 + u) ^ ε * (1 + u + s)) :=
    (hdu_h u hu s hs).trans (div_le_div_of_nonneg_left hCh_nn
      (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)) (by
        rw [add_comm 1 ε, Real.rpow_add (by linarith), Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by linarith) (by linarith) hε₀.le) (by linarith)))
  have ht2 : |∫ t : unitInterval, derivWithin (fun u' ↦ h u' (s * t)) (Ici 0) u| ≤
      (2 * Ch / ε) / ((1 + u) ^ ε * (1 + u + s)) := by
    have hcont_du : ContinuousOn (fun τ ↦ derivWithin (fun u' ↦ h u' τ) (Ici 0) u) (Ici 0) :=
      hh_pu.2.1.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨hu, hτ⟩
    by_cases hreg : s ≤ 1 + u
    · have hint_le := norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval))
        (C := Ch / (1 + u) ^ (1 + ε)) (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs]; exact (hdu_h u hu (s * t)
            (mul_nonneg hs (unitInterval.nonneg t))).trans (div_le_div_of_nonneg_left hCh_nn
              (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow (by linarith)
                (by linarith [mul_nonneg hs (unitInterval.nonneg t)]) (by linarith))))
      simp only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
        at hint_le
      refine hint_le.trans ?_; rw [add_comm 1 ε, Real.rpow_add (by linarith), Real.rpow_one]
      exact ((by field_simp : Ch / ((1 + u) ^ ε * (1 + u)) =
        (2 * Ch) / ((1 + u) ^ ε * (2 * (1 + u)))).trans_le (div_le_div_of_nonneg_left
          (by positivity) (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by linarith) _)))).trans
        (div_le_div_of_nonneg_right ((le_div_iff₀ hε₀).mpr
          (mul_le_of_le_one_right (by positivity) hε₁.le)) (by positivity))
    · push Not at hreg; have hs_pos : 0 < s := by linarith
      have heq_avg : (∫ t : unitInterval, derivWithin (fun u' ↦ h u' (s * t)) (Ici 0) u) =
          (∫ τ in (0 : ℝ)..s, derivWithin (fun u' ↦ h u' τ) (Ici 0) u) / s := by
        rw [← radialAvg_of_ne_zero hs_pos.ne',
          radialAvg_eq_integral_unit hs_pos (hcont_du.mono Icc_subset_Ici_self),
          intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← integral_subtype_comap measurableSet_Icc]
        exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])
      rw [heq_avg, abs_div, abs_of_pos hs_pos]
      have hpow := integral_Ioi_rpow_neg_reg (a := 1 + u) (p := 1 + ε) (by linarith) (by linarith)
        0 le_rfl
      have hint_abs :=
        ((hcont_du.mono Icc_subset_Ici_self).abs).intervalIntegrable_of_Icc (μ := volume) hs_pos.le
      have hint_maj : IntervalIntegrable (fun τ ↦ Ch * (1 + u + τ) ^ (-(1 + ε))) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs_pos.le).mpr
          (IntegrableOn.mono_set (hpow.1.const_mul Ch) Ioc_subset_Ioi_self)
      have hle_int : |∫ τ in (0 : ℝ)..s, derivWithin (fun u' ↦ h u' τ) (Ici 0) u| ≤
          Ch / (ε * (1 + u) ^ ε) :=
        (((intervalIntegral.abs_integral_le_integral_abs hs_pos.le).trans
          (intervalIntegral.integral_mono_on hs_pos.le hint_abs hint_maj fun τ hτ ↦ by
            rw [Real.rpow_neg (by linarith [hτ.1]), ← div_eq_mul_inv]
            exact hdu_h u hu τ hτ.1)).trans_eq (intervalIntegral.integral_of_le hs_pos.le)).trans
          ((setIntegral_mono_set (hpow.1.const_mul Ch)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ mul_nonneg hCh_nn
              (Real.rpow_nonneg (by linarith [mem_Ioi.mp hτ]) _))
            (Eventually.of_forall fun _ hτ ↦ Ioc_subset_Ioi_self hτ)).trans_eq (by
              rw [integral_const_mul, hpow.2, add_zero, show 1 + ε - 1 = ε from by ring]; ring))
      exact ((div_le_div_of_nonneg_right hle_int hs_pos.le).trans_eq
        (by field_simp [hs_pos.ne', hε₀.ne'] :
          _ = (2 * Ch / ε) / ((1 + u) ^ ε * (2 * s)))).trans (div_le_div_of_nonneg_left
          (by positivity) (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by linarith) _)))
  exact ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq (by dsimp [C_Δ, Ch]; ring)

/-- Joint `C¹` regularity and `u`-derivative decay/Lipschitz bounds for `metricG h` and
`metricQ h` when `h ∈ InSpaceX ε` solves `IsReducedESFSolution h`. -/
theorem contDiffOn_metricG_and_metricQ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h) :
    let c := 5 / (ε * (1 - ε))
    let C_Δ := (1 + c) * xNorm ε h / 2 * (1 + 2 / ε)
    let C_gu := 8 * Real.pi * c * xNorm ε h * C_Δ / (1 + ε)
    ContDiffOn ℝ 1 (Function.uncurry (metricG h)) (Ici 0 ×ˢ Ici 0) ∧
      ContDiffOn ℝ 1 (Function.uncurry (metricQ h)) (Ici 0 ×ˢ Ici 0) ∧
      (∀ u ≥ 0, ∀ r ≥ 0,
        |derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u| ≤
          C_gu * metricG h u r / (1 + u) ^ (1 + 2 * ε) ∧
        |derivWithin (fun u' ↦ metricQ h u' r) (Ici 0) u| ≤
          C_gu / (1 + u) ^ (1 + 2 * ε)) ∧
      ∃ L_gu > 0, ∀ u ≥ 0, ∀ r ≥ 0,
        |derivWithin (fun u' ↦ metricQ h u' r) (Ici 0) u -
          derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u| ≤ L_gu * r := by
  intro c C_Δ C_gu; have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hc_pos : 0 < c := div_pos (by norm_num) (mul_pos hε₀ h1e)
  have hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Ici 0) :=
    (isReducedESFSolution_iff h).mp hsol |>.1
  have hbar_c1 := contDiffOn_uncurry_radialAvg hh_c1
  let Δ : ℝ → ℝ → ℝ := fun u r ↦ h u r - radialAvg (h u) r
  have hΔ_c1 : ContDiffOn ℝ 1 (Function.uncurry Δ) (Ici 0 ×ˢ Ici 0) := hh_c1.sub hbar_c1.1
  have hdu_Δ := du_h_and_du_delta_bounds hε₀ hε₁ hh hsol
  have hΔ_pu := partialUR_hasDerivWithinAt_and_continuousOn hΔ_c1
  let J : ℝ → ℝ → ℝ := fun u s ↦ 2 * divRadius (Δ u) s * derivWithin (fun u' ↦ Δ u' s) (Ici 0) u
  have hJ_bd : ∀ u ≥ 0, ∀ s > 0,
      |J u s| ≤ 2 * c * xNorm ε h * C_Δ * (1 + u + s) ^ (-(2 + ε)) / (1 + u) ^ ε := by
    intro u hu s hs; have hus : 0 < 1 + u + s := by linarith
    dsimp only [J]
    rw [divRadius_of_ne_zero hs.ne', abs_mul, abs_mul, abs_of_pos two_pos, abs_div, abs_of_pos hs]
    have h1 : |Δ u s| / s ≤ c * xNorm ε h / (1 + u + s) ^ (1 + ε) :=
      (div_le_div_of_nonneg_right (abs_sub_radialAvg_le_reg hε₀ hε₁ hh hu hs.le) hs.le).trans_eq
        (by dsimp [c]; field_simp [hs.ne'])
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) (hdu_Δ u hu s hs.le)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hus.le, show (2 + ε : ℝ) = (1 + ε) + 1 from by ring,
      Real.rpow_add hus ((1 + ε) : ℝ) 1, Real.rpow_one]
    dsimp only [c, C_Δ]
    field_simp [hus.ne', hε₀.ne', h1e.ne', (Real.rpow_pos_of_pos hus (1 + ε)).ne',
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + u) ε).ne']
  let M_J : ℝ := 2 * c * xNorm ε h * C_Δ; have hMJ_nn : 0 ≤ M_J := by dsimp [M_J, C_Δ]; positivity
  have hJ_maj : ∀ u ≥ 0, ∀ s > 0, |J u s| ≤ M_J * (1 + s) ^ (-(2 + ε)) := fun u hu s hs ↦
    ((hJ_bd u hu s hs).trans (div_le_div_of_nonneg_left
      (mul_nonneg hMJ_nn (Real.rpow_nonneg (by linarith) _)) zero_lt_one
      (Real.one_le_rpow (by linarith) hε₀.le))).trans (by
        rw [div_one, Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))) hMJ_nn)
  have hJ_cont : ContinuousOn (Function.uncurry J) (Ici 0 ×ˢ Ioi 0) := by
    have hsub : Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆ Ici 0 ×ˢ Ici 0 :=
      prod_mono Subset.rfl Ioi_subset_Ici_self
    exact ((((continuousOn_const (c := (2 : ℝ))).mul ((hΔ_c1.continuousOn.mono hsub).div
      continuousOn_snd fun p hp ↦ (mem_Ioi.mp hp.2).ne')).mul (hΔ_pu.2.1.mono hsub))).congr
      fun p hp ↦ by
        simp only [Function.uncurry, J, Pi.mul_apply, Pi.div_apply]
        rw [divRadius_of_ne_zero (mem_Ioi.mp hp.2).ne']
  have hmi_cont : ContinuousOn (Function.uncurry (metricIntegrand h)) (Ici 0 ×ˢ Ici 0) := by
    intro p hp; rcases eq_or_lt_of_le hp.2 with hs0 | hs_pos
    · rw [ContinuousWithinAt, show Function.uncurry (metricIntegrand h) p = 0 from by
        simp [Function.uncurry, ← hs0, metricIntegrand_def] ]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun q : ℝ × ℝ ↦ c ^ 2 * xNorm ε h ^ 2 * q.2)
        (by simpa [← hs0] using ((continuous_snd.continuousAt (x := p)).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul (c ^ 2 * xNorm ε h ^ 2)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq; dsimp only [Function.uncurry]
        by_cases hq2 : q.2 = 0
        · simp [hq2, metricIntegrand_def]
        · rw [metricIntegrand_def, divRadius_of_ne_zero hq2]; exact div_nonneg (sq_nonneg _) hq.2
      · filter_upwards [self_mem_nhdsWithin] with q hq; dsimp only [Function.uncurry]
        rcases eq_or_lt_of_le hq.2 with hq0 | hq_pos
        · simp [← hq0, metricIntegrand_def]
        · have hq1 : 0 ≤ q.1 := hq.1
          have hsub : |h q.1 q.2 - radialAvg (h q.1) q.2| ≤ c * xNorm ε h * q.2 :=
            (abs_sub_radialAvg_le_reg hε₀ hε₁ hh hq1 hq_pos.le).trans
              ((div_le_div_of_nonneg_left (by positivity) zero_lt_one
                (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 1 + q.1 + q.2)
                  (by linarith))).trans_eq (div_one _))
          rw [metricIntegrand_def, divRadius_of_ne_zero hq_pos.ne']
          have hsq : (h q.1 q.2 - radialAvg (h q.1) q.2) ^ 2 ≤ (c * xNorm ε h * q.2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
          exact (div_le_div_of_nonneg_right hsq hq_pos.le).trans_eq (by field_simp [hq_pos.ne'])
    · have hsub : Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆ Ici 0 ×ˢ Ici 0 :=
        prod_mono Subset.rfl Ioi_subset_Ici_self
      exact ((((hΔ_c1.continuousOn.mono hsub).pow 2).div continuousOn_snd
        fun q hq ↦ (mem_Ioi.mp hq.2).ne').congr (fun q hq ↦ by
          simp [Δ, Function.uncurry, metricIntegrand_def,
            divRadius_of_ne_zero (mem_Ioi.mp hq.2).ne'])
        p ⟨hp.1, hs_pos⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨univ ×ˢ Ioi 0, isOpen_univ.prod isOpen_Ioi, ⟨trivial, hs_pos⟩,
            fun _ hq ↦ ⟨hq.2.1, hq.1.2⟩⟩)
  have hmi_u_deriv : ∀ s > 0, ∀ u ≥ 0,
      HasDerivWithinAt (fun u' ↦ metricIntegrand h u' s) (J u s) (Ici 0) u := fun s hs u hu ↦
    ((((hΔ_pu.1 u hu s hs.le).fun_pow 2).div_const s).congr_deriv
      (by dsimp only [J]; rw [divRadius_of_ne_zero hs.ne']; ring)).congr
      (fun _ _ ↦ by dsimp only [Δ]; rw [metricIntegrand_def, divRadius_of_ne_zero hs.ne'])
      (by dsimp only [Δ]; rw [metricIntegrand_def, divRadius_of_ne_zero hs.ne'])
  have hmaj_Ioi0 : IntegrableOn (fun s ↦ M_J * (1 + s) ^ (-(2 + ε))) (Ioi 0) :=
    (integral_Ioi_rpow_neg_reg zero_lt_one (by linarith) 0 le_rfl).1.const_mul M_J
  have hI_du : ∀ u₀ ≥ 0, ∀ r₀ ≥ 0,
      HasDerivWithinAt (fun u ↦ ∫ s in Ioi r₀, metricIntegrand h u s)
        (∫ s in Ioi r₀, J u₀ s) (Ici 0) u₀ := fun u₀ hu₀ r₀ hr₀ ↦ by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioi r₀)) (l := 𝓝[Ici 0 \ {u₀}] u₀)
      (F := fun u s ↦ slope (fun w ↦ metricIntegrand h w s) u₀ u)
      (f := J u₀) (bound := fun s ↦ M_J * (1 + s) ^ (-(2 + ε))) ?_ ?_
      (hmaj_Ioi0.mono_set (Ioi_subset_Ioi hr₀)) ?_
    · refine hdom.congr' ?_; filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [slope_def_field]
      rw [← integral_sub (integrableOn_and_integral_metricIntegrand_le hε₀ hε₁ hh hu.1 hr₀).1
        (integrableOn_and_integral_metricIntegrand_le hε₀ hε₁ hh hu₀ hr₀).1, ← integral_div]
    · filter_upwards [self_mem_nhdsWithin] with u hu; simp only [slope_def_field]
      exact ((((continuousOn_metricIntegrand_Ici (contDiffOn_slice_of_inSpaceX hh hu.1)).mono
        ((Ioi_subset_Ioi hr₀).trans Ioi_subset_Ici_self)).sub
        ((continuousOn_metricIntegrand_Ici (contDiffOn_slice_of_inSpaceX hh hu₀)).mono
        ((Ioi_subset_Ioi hr₀).trans Ioi_subset_Ici_self))).div_const _).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with u hu
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := hr₀.trans_lt hs; simp only [slope_def_field, Real.norm_eq_abs, abs_div]
      rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hu.2))]
      have hsub_Icc : uIcc u₀ u ⊆ Ici 0 := fun _ hx ↦ (le_inf hu₀ hu.1).trans hx.1
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w ↦ metricIntegrand h w s) (f' := fun w ↦ J w s) (s := uIcc u₀ u)
        (fun w hw ↦ (hmi_u_deriv s hs0 w (hsub_Icc hw)).mono hsub_Icc)
        (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hJ_maj w (hsub_Icc hw) s hs0)
        (convex_uIcc u₀ u) left_mem_uIcc right_mem_uIcc
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        hasDerivWithinAt_iff_tendsto_slope.mp (hmi_u_deriv s (hr₀.trans_lt hs) u₀ hu₀)
  let I_fn : ℝ × ℝ → ℝ := fun p ↦ ∫ s in Ioi p.2, metricIntegrand h p.1 s
  let L_fn : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    (∫ s in Ioi p.2, J p.1 s) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (metricIntegrand h p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hI_fd : ∀ p₀ ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ),
      HasFDerivWithinAt I_fn (L_fn p₀) (Ici 0 ×ˢ Ici 0) p₀ := by
    rintro ⟨u₀, r₀⟩ ⟨hu₀, hr₀⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro η hη
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hasDerivWithinAt_iff_isLittleO.mp (hI_du u₀ hu₀ r₀ hr₀)).bound (half_pos hη))
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hmi_cont (u₀, r₀) ⟨hu₀, hr₀⟩)
      (η / 2) (half_pos hη)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (u₀, r₀) (lt_min hδ₁ hδ₂))]
      with ⟨u, r⟩ ⟨hu, hr⟩ hball
    rw [Metric.mem_ball, Prod.dist_eq] at hball
    have hdu_lt : |u - u₀| < min δ₁ δ₂ := (le_max_left _ _).trans_lt hball
    have hdr_lt : |r - r₀| < min δ₁ δ₂ := (le_max_right _ _).trans_lt hball
    have hp1 : |I_fn (u, r₀) - I_fn (u₀, r₀) - (∫ s in Ioi r₀, J u₀ s) * (u - u₀)| ≤
        (η / 2) * |u - u₀| := by
      simpa [I_fn, Real.norm_eq_abs, smul_eq_mul, mul_comm] using
        hb₁ ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hdu_lt.trans_le (min_le_left _ _), hu⟩
    have hmi_u := continuousOn_metricIntegrand_Ici (contDiffOn_slice_of_inSpaceX hh hu)
    have hsub_0r0 : uIcc 0 r₀ ⊆ Ici 0 := fun _ hx ↦ (le_inf le_rfl hr₀).trans hx.1
    have hsub_r0r : uIcc r₀ r ⊆ Ici 0 := fun _ hx ↦ (le_inf hr₀ hr).trans hx.1
    have hsplit_ur : I_fn (u, r) - I_fn (u, r₀) = -∫ s in r₀..r, metricIntegrand h u s := by
      dsimp only [I_fn]; rw [split_tail_integral_metricIntegrand hε₀ hε₁ hh hu hr,
        split_tail_integral_metricIntegrand hε₀ hε₁ hh hu hr₀]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        ((hmi_u.mono hsub_0r0).intervalIntegrable (μ := volume))
        ((hmi_u.mono hsub_r0r).intervalIntegrable (μ := volume))]
    have hp2 : |(∫ s in r₀..r, metricIntegrand h u s) - metricIntegrand h u₀ r₀ * (r - r₀)| ≤
        (η / 2) * |r - r₀| := by
      rw [show metricIntegrand h u₀ r₀ * (r - r₀) = ∫ _s in r₀..r, metricIntegrand h u₀ r₀ from by
          simp [mul_comm],
        ← intervalIntegral.integral_sub ((hmi_u.mono hsub_r0r).intervalIntegrable (μ := volume))
          intervalIntegrable_const]
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ metricIntegrand h u s - metricIntegrand h u₀ r₀) (C := η / 2) fun s hs ↦ by
          have hs_dist : |s - r₀| < δ₂ := by
            have h1 : |s - r₀| ≤ |r - r₀| := by
              rcases le_total r₀ r with hle | hle
              · rw [uIoc_of_le hle] at hs; rw [abs_of_nonneg (by linarith [hs.1]),
                  abs_of_nonneg (by linarith)]; linarith [hs.2]
              · rw [uIoc_of_ge hle] at hs; rw [abs_sub_comm, abs_sub_comm r r₀,
                  abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg (by linarith)]; linarith [hs.1]
            exact h1.trans_lt (hdr_lt.trans_le (min_le_right _ _))
          rw [Real.norm_eq_abs]
          exact (@hb₂ (u, s) ⟨hu, hsub_r0r (uIoc_subset_uIcc hs)⟩
            (by rw [Prod.dist_eq]; exact max_lt (hdu_lt.trans_le (min_le_right _ _)) hs_dist)).le
    rw [Real.norm_eq_abs]
    change |I_fn (u, r) - I_fn (u₀, r₀) -
        ((∫ s in Ioi r₀, J u₀ s) * (u - u₀) - metricIntegrand h u₀ r₀ * (r - r₀))| ≤
      η * ‖(u, r) - (u₀, r₀)‖
    rw [show I_fn (u, r) - I_fn (u₀, r₀) -
        ((∫ s in Ioi r₀, J u₀ s) * (u - u₀) - metricIntegrand h u₀ r₀ * (r - r₀)) =
        (I_fn (u, r₀) - I_fn (u₀, r₀) - (∫ s in Ioi r₀, J u₀ s) * (u - u₀)) -
          ((∫ s in r₀..r, metricIntegrand h u s) - metricIntegrand h u₀ r₀ * (r - r₀)) from by
      linarith [hsplit_ur] ]
    rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact (((abs_sub _ _).trans (add_le_add hp1 hp2)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left |u - u₀| |r - r₀|) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_right |u - u₀| |r - r₀|) (by positivity)))).trans_eq
      (by ring)
  have hJ_int_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in Ioi p.2, J p.1 s) (Ici 0 ×ˢ Ici 0) := by
    rintro ⟨u₀, r₀⟩ ⟨hu₀, hr₀⟩; rw [ContinuousWithinAt]
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := 𝓝[Ici 0 ×ˢ Ici 0] (u₀, r₀))
      (F := fun p s ↦ (Ioi p.2).indicator (J p.1) s) (f := (Ioi r₀).indicator (J u₀))
      (bound := (Ioi (0 : ℝ)).indicator (fun s ↦ M_J * (1 + s) ^ (-(2 + ε)))) ?_ ?_
      ((integrable_indicator_iff measurableSet_Ioi).mpr hmaj_Ioi0) ?_
    · simpa only [integral_indicator measurableSet_Ioi] using hdom
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
        ((hJ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hp.1, hp.2.trans_lt hs⟩).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [self_mem_nhdsWithin] with p hp; refine ae_of_all _ fun s ↦ ?_
      by_cases hs : s ∈ Ioi p.2
      · have hs0 : s ∈ Ioi (0 : ℝ) := hp.2.trans_lt hs
        simp only [indicator_of_mem hs, indicator_of_mem hs0, Real.norm_eq_abs]
        exact hJ_maj p.1 hp.1 s hs0
      · simp only [indicator_of_notMem hs, norm_zero]
        by_cases hs0 : s ∈ Ioi (0 : ℝ)
        · simp only [indicator_of_mem hs0]
          exact mul_nonneg hMJ_nn (Real.rpow_nonneg (by linarith [mem_Ioi.mp hs0]) _)
        · simp [indicator_of_notMem hs0]
    · filter_upwards [show ∀ᵐ s ∂volume, s ≠ r₀ from by rw [ae_iff]; simp] with s hs_ne
      rcases lt_or_gt_of_ne hs_ne with hslt | hsgt
      · rw [indicator_of_notMem (not_lt.mpr hslt.le)]; refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds
          ((isOpen_univ.prod (isOpen_Ioi (a := s))).mem_nhds ⟨trivial, hslt⟩)] with p hp
        exact (indicator_of_notMem (s := Ioi p.2) (not_lt.mpr (mem_Ioi.mp hp.2).le) (J p.1)).symm
      · have hs0 : 0 < s := hr₀.trans_lt hsgt; rw [indicator_of_mem hsgt]
        refine ((hJ_cont.comp ((continuous_fst.prodMk continuous_const).continuousOn
          (s := Ici 0 ×ˢ Ici 0)) fun p hp ↦ ⟨hp.1, hs0⟩) (u₀, r₀) ⟨hu₀, hr₀⟩).tendsto.congr' ?_
        filter_upwards [nhdsWithin_le_nhds
          ((isOpen_univ.prod (isOpen_Iio (a := s))).mem_nhds ⟨trivial, hsgt⟩)] with p hp
        exact (indicator_of_mem (s := Ioi p.2) (mem_Iio.mp hp.2) (J p.1)).symm
  have hS_ud : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
  have hI_c1 : ContDiffOn ℝ 1 I_fn (Ici 0 ×ˢ Ici 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin hS_ud]
    refine ⟨fun p hp ↦ (hI_fd p hp).differentiableWithinAt, fun htop ↦ absurd htop (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact ((hJ_int_cont.smul continuousOn_const).sub (hmi_cont.smul continuousOn_const)).congr
      fun p hp ↦ (hI_fd p hp).fderivWithin (hS_ud p hp)
  have hg_c1 : ContDiffOn ℝ 1 (Function.uncurry (metricG h)) (Ici 0 ×ˢ Ici 0) :=
    ((Real.contDiff_exp.of_le le_top).comp_contDiffOn (contDiffOn_const.mul hI_c1)).congr
      fun p _ ↦ metricG_def h p.1 p.2
  have hq_c1_pair := contDiffOn_uncurry_radialAvg hg_c1
  have hq_c1 : ContDiffOn ℝ 1 (Function.uncurry (metricQ h)) (Ici 0 ×ˢ Ici 0) :=
    hq_c1_pair.1.congr fun p _ ↦ metricQ_def h p.1 p.2
  have hgu_eq : ∀ u ≥ 0, ∀ r ≥ 0, derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u =
      -4 * Real.pi * (∫ s in Ioi r, J u s) * metricG h u r := fun u hu r hr ↦ by
    have hd := (((hI_du u hu r hr).const_mul (-4 * Real.pi)).exp).congr
      (fun u' _ ↦ metricG_def h u' r) (metricG_def h u r)
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 u hu), ← metricG_def h u r]; ring
  have hint_J_on : ∀ u ≥ 0, ∀ ρ ≥ 0, IntegrableOn (J u) (Ioi ρ) := fun u hu ρ hρ ↦
    (hmaj_Ioi0.mono_set (Ioi_subset_Ioi hρ)).mono'
      ((hJ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hu, hρ.trans_lt hs⟩).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hJ_maj u hu s (hρ.trans_lt hs))
  have hJ_tail_bd : ∀ u ≥ 0, ∀ r ≥ 0,
      |∫ s in Ioi r, J u s| ≤ M_J / ((1 + ε) * (1 + u) ^ (1 + 2 * ε)) := fun u hu r hr ↦ by
    have hpow := integral_Ioi_rpow_neg_reg (a := 1 + u) (p := 2 + ε)
      (by linarith) (by linarith) r hr
    have hmaj_ur := hpow.1.const_mul (M_J / (1 + u) ^ ε)
    have h1 : |∫ s in Ioi r, J u s| ≤
        ∫ s in Ioi r, (M_J / (1 + u) ^ ε) * (1 + u + s) ^ (-(2 + ε)) := by
      rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm (J u)).trans
        (setIntegral_mono_on (hint_J_on u hu r hr).norm hmaj_ur measurableSet_Ioi fun s hs ↦ ?_)
      rw [Real.norm_eq_abs]; exact (hJ_bd u hu s (hr.trans_lt hs)).trans_eq (by ring)
    refine h1.trans ?_; rw [integral_const_mul, hpow.2, show 2 + ε - 1 = 1 + ε from by ring]
    have hu_pos : 0 < 1 + u := by linarith
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_pos.le (by linarith) (by linarith))
        (by linarith))) (div_nonneg hMJ_nn (Real.rpow_nonneg hu_pos.le _))).trans_eq (by
          rw [show (1 + 2 * ε : ℝ) = ε + (1 + ε) from by ring, Real.rpow_add hu_pos ε (1 + ε)]
          field_simp [(Real.rpow_pos_of_pos hu_pos ε).ne',
            (Real.rpow_pos_of_pos hu_pos (1 + ε)).ne', (by linarith : 1 + ε ≠ 0)])
  have habs_4pi : |-4 * Real.pi| = 4 * Real.pi := by
    rw [abs_mul, show |(-4 : ℝ)| = 4 from by norm_num, abs_of_pos Real.pi_pos]
  have hCgu_nn : 0 ≤ C_gu := by dsimp only [C_gu, C_Δ]; positivity
  have hgu_qu_bd : ∀ u ≥ 0, ∀ r ≥ 0,
      |derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u| ≤
        C_gu * metricG h u r / (1 + u) ^ (1 + 2 * ε) ∧
      |derivWithin (fun u' ↦ metricQ h u' r) (Ici 0) u| ≤
        C_gu / (1 + u) ^ (1 + 2 * ε) := fun u hu r hr ↦ by
    have hgu_b : ∀ ρ ≥ 0, |derivWithin (fun u' ↦ metricG h u' ρ) (Ici 0) u| ≤
        C_gu * metricG h u ρ / (1 + u) ^ (1 + 2 * ε) := fun ρ hρ ↦ by
      rw [hgu_eq u hu ρ hρ, abs_mul, abs_mul, habs_4pi, abs_of_pos (metricG_pos h u ρ)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hJ_tail_bd u hu ρ hρ) (by positivity))
        (metricG_pos h u ρ).le).trans_eq (by
          dsimp only [C_gu, M_J]; field_simp [(by linarith : 1 + ε ≠ 0),
            (Real.rpow_pos_of_pos (by linarith : 0 < 1 + u) (1 + 2 * ε)).ne']; ring)
    refine ⟨hgu_b r hr, ?_⟩
    rw [((hq_c1_pair.2 u hu r hr).congr (fun u' _ ↦ metricQ_def h u' r)
      (metricQ_def h u r)).derivWithin (uniqueDiffOn_Ici 0 u hu), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval))
      (C := C_gu / (1 + u) ^ (1 + 2 * ε)) (Eventually.of_forall fun t ↦ ?_)).trans_eq
      (by simp [Measure.real])
    have hrt : 0 ≤ r * t := mul_nonneg hr (unitInterval.nonneg t); rw [Real.norm_eq_abs]
    exact (hgu_b (r * t) hrt).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hCgu_nn (metricG_le_one h u hrt))
      (Real.rpow_nonneg (by linarith) _))
  let L_gu : ℝ := 4 * Real.pi * M_J + C_gu * (4 * Real.pi * c ^ 2 * xNorm ε h ^ 2) + 1
  refine ⟨hg_c1, hq_c1, hgu_qu_bd, L_gu, by dsimp only [L_gu]; positivity, fun u hu r hr ↦ ?_⟩
  have hrad := (metricG_and_metricQ_radial_bounds hε₀ hε₁ hh hu hr).1
  have hgu_lip : ∀ ρ ∈ Icc (0 : ℝ) r,
      |derivWithin (fun u' ↦ metricG h u' ρ) (Ici 0) u -
        derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u| ≤ L_gu * r := fun ρ hρ ↦ by
    rw [hgu_eq u hu ρ hρ.1, hgu_eq u hu r hr]
    have hsplit_J : (∫ s in Ioi ρ, J u s) - (∫ s in Ioi r, J u s) = ∫ s in Ioc ρ r, J u s := by
      have hdisj : Disjoint (Ioc ρ r) (Ioi r) :=
        disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge hy1.2 (mem_Ioi.mp hy2)
      have hunion := setIntegral_union hdisj measurableSet_Ioi
        ((hint_J_on u hu ρ hρ.1).mono_set Ioc_subset_Ioi_self)
        ((hint_J_on u hu ρ hρ.1).mono_set (Ioi_subset_Ioi hρ.2))
      rw [Ioc_union_Ioi_eq_Ioi hρ.2] at hunion; linarith
    have hJ_diff : |(∫ s in Ioi ρ, J u s) - (∫ s in Ioi r, J u s)| ≤ M_J * r := by
      rw [hsplit_J, ← intervalIntegral.integral_of_le hρ.2]
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_J) fun s hs ↦ by
        rw [uIoc_of_le hρ.2] at hs; rw [Real.norm_eq_abs]
        refine (hJ_maj u hu s (hρ.1.trans_lt hs.1)).trans (mul_le_of_le_one_right hMJ_nn ?_)
        rw [Real.rpow_neg (by linarith [hρ.1, hs.1])]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hρ.1, hs.1]) (by linarith))
      simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hρ.2)] at hint_le
      exact hint_le.trans (mul_le_mul_of_nonneg_left (by linarith [hρ.1] : r - ρ ≤ r) hMJ_nn)
    have hg_diff : |metricG h u ρ - metricG h u r| ≤ (4 * Real.pi * c ^ 2 * xNorm ε h ^ 2) * r := by
      rw [abs_sub_comm, abs_of_nonneg (hrad ρ hρ).1]
      exact ((hrad ρ hρ).2.1.trans ((div_le_div_of_nonneg_left (by positivity)
        zero_lt_one (Real.one_le_rpow (by linarith) (by positivity))).trans_eq (div_one _)))
    rw [show -4 * Real.pi * (∫ s in Ioi ρ, J u s) * metricG h u ρ -
        (-4 * Real.pi * (∫ s in Ioi r, J u s) * metricG h u r) =
        -4 * Real.pi * ((∫ s in Ioi ρ, J u s) - (∫ s in Ioi r, J u s)) * metricG h u ρ +
          (-4 * Real.pi * ∫ s in Ioi r, J u s) * (metricG h u ρ - metricG h u r) from by ring]
    have ht1 : |-4 * Real.pi * ((∫ s in Ioi ρ, J u s) - (∫ s in Ioi r, J u s)) * metricG h u ρ| ≤
        4 * Real.pi * M_J * r := by
      rw [abs_mul, abs_mul, habs_4pi, abs_of_pos (metricG_pos h u ρ)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hJ_diff (by positivity))
        (metricG_le_one h u hρ.1) (metricG_pos h u ρ).le (by positivity)).trans_eq (by ring)
    have ht2 : |(-4 * Real.pi * ∫ s in Ioi r, J u s) * (metricG h u ρ - metricG h u r)| ≤
        C_gu * (4 * Real.pi * c ^ 2 * xNorm ε h ^ 2) * r := by
      rw [abs_mul, abs_mul, habs_4pi]
      have hJr : 4 * Real.pi * |∫ s in Ioi r, J u s| ≤ C_gu :=
        (mul_le_mul_of_nonneg_left (hJ_tail_bd u hu r hr) (by positivity)).trans
          ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hMJ_nn (by positivity)
            (mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith) (by positivity))
              (by linarith))) (by positivity)).trans_eq
            (by dsimp only [C_gu, M_J]; field_simp [(by linarith : 1 + ε ≠ 0)]; ring))
      exact (mul_le_mul hJr hg_diff (abs_nonneg _) hCgu_nn).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans (by dsimp only [L_gu]; linarith)
  have hint_gu_t : Integrable (fun t : unitInterval ↦
      derivWithin (fun u' ↦ metricG h u' (r * t)) (Ici 0) u) volume :=
    ((partialUR_hasDerivWithinAt_and_continuousOn hg_c1).2.1.comp_continuous
      (continuous_const.prodMk (continuous_const.mul continuous_subtype_val))
      fun t ↦ ⟨hu, mul_nonneg hr (unitInterval.nonneg t)⟩).integrable_of_hasCompactSupport
      (μ := (volume : Measure unitInterval)) (HasCompactSupport.of_compactSpace _)
  rw [((hq_c1_pair.2 u hu r hr).congr (fun u' _ ↦ metricQ_def h u' r)
    (metricQ_def h u r)).derivWithin (uniqueDiffOn_Ici 0 u hu),
    show derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u =
      ∫ _t : unitInterval, derivWithin (fun u' ↦ metricG h u' r) (Ici 0) u from by
        simp [Measure.real], ← integral_sub hint_gu_t (integrable_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := (volume : Measure unitInterval)) (C := L_gu * r)
    (Eventually.of_forall fun t ↦ ?_)).trans_eq (by simp [Measure.real])
  rw [Real.norm_eq_abs]
  exact hgu_lip (r * t) ⟨mul_nonneg hr (unitInterval.nonneg t),
    mul_le_of_le_one_right hr (unitInterval.le_one t)⟩

end Papers.arxiv_2404_19493
