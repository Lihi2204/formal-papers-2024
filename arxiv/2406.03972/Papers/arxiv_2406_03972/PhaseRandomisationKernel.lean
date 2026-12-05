module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Analytical Kernel and Gagliardo `H^{1/2}` Integral for Proposition 1

This helper module establishes the exact window function `winF` and its `L²` and Gagliardo
`H^{1/2}` integrals used in `PhaseRandomisation.lean` to construct the Proposition 1 probability
measure with exact expected cost `2.32132 / Δ` unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2406_03972.winF`: Compactly supported window function
  `f(y) = √(1 - y²) (11/10 - 2/5 y²)` on `[-1, 1]` (zero outside).

## Main results

* `Papers.arxiv_2406_03972.ofReal_abs_two_pi_mul_eq_lintegral`: Exact identity
  `|2π ξ| = (2π)⁻¹ ∫ |e^{-2π i ξ h} - 1|² / h² dh`.
* `Papers.arxiv_2406_03972.integral_winF_sq`: `∫ (winF y)² dy = 3667 / 2625`.
* `Papers.arxiv_2406_03972.lintegral_total_gagliardo`:
  `∬ (winF y - winF z)² / (y - z)² dy dz = 103 / 100 * π²`.
-/

open scoped BigOperators ENNReal NNReal Pointwise
open MeasureTheory Filter Topology Real

namespace Papers.arxiv_2406_03972

section ElementaryIntegrals

/-- Elementary antiderivative identity for `∫_0^u sin² v dv`. -/
private lemma integral_sin_sq (u : ℝ) :
    ∫ v in (0 : ℝ)..u, Real.sin v ^ 2 = u / 2 - Real.sin u * Real.cos u / 2 := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun x => x / 2 - Real.sin x * Real.cos x / 2) (Real.sin v ^ 2) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) v := (hasDerivAt_id' v).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x / 2)
        ((Real.cos v * Real.cos v + Real.sin v * (-Real.sin v)) / 2) v :=
      ((Real.hasDerivAt_sin v).fun_mul (Real.hasDerivAt_cos v)).div_const 2
    convert h1.fun_sub h2 using 1
    have hsc := Real.sin_sq_add_cos_sq v
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
  simp

/-- Elementary antiderivative identity for `∫_0^u sin⁴ v dv`. -/
private lemma integral_sin_pow_four (u : ℝ) :
    ∫ v in (0 : ℝ)..u, Real.sin v ^ 4 =
      3 / 8 * u - 3 / 8 * Real.sin u * Real.cos u - 1 / 4 * Real.sin u ^ 3 * Real.cos u := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt
        (fun x => 3 / 8 * x - 3 / 8 * Real.sin x * Real.cos x -
          1 / 4 * Real.sin x ^ 3 * Real.cos x)
        (Real.sin v ^ 4) v := by
    intro v _
    have h1 := (hasDerivAt_id' v).const_mul (3 / 8 : ℝ)
    have h2 := ((Real.hasDerivAt_sin v).const_mul (3 / 8 : ℝ)).fun_mul (Real.hasDerivAt_cos v)
    have h3s := (Real.hasDerivAt_sin v).fun_pow 3
    have h3 := (h3s.const_mul (1 / 4 : ℝ)).fun_mul (Real.hasDerivAt_cos v)
    convert (h1.fun_sub h2).fun_sub h3 using 1
    have hsc : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
    have h4 : Real.sin v ^ 4 = 3 / 8 - 3 / 8 * Real.cos v ^ 2 + 3 / 8 * Real.sin v ^ 2 -
        3 / 4 * Real.sin v ^ 2 * Real.cos v ^ 2 + 1 / 4 * Real.sin v ^ 4 := by
      rw [hsc]; ring
    linarith [h4]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.pow 4).intervalIntegrable _ _)]
  simp

/-- Elementary antiderivative identity for `∫_0^u sin⁶ v dv`. -/
private lemma integral_sin_pow_six (u : ℝ) :
    ∫ v in (0 : ℝ)..u, Real.sin v ^ 6 =
      5 / 16 * u - 5 / 16 * Real.sin u * Real.cos u - 5 / 24 * Real.sin u ^ 3 * Real.cos u -
        1 / 6 * Real.sin u ^ 5 * Real.cos u := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt
        (fun x => 5 / 16 * x - 5 / 16 * Real.sin x * Real.cos x -
          5 / 24 * Real.sin x ^ 3 * Real.cos x - 1 / 6 * Real.sin x ^ 5 * Real.cos x)
        (Real.sin v ^ 6) v := by
    intro v _
    have h1 := (hasDerivAt_id' v).const_mul (5 / 16 : ℝ)
    have h2 := ((Real.hasDerivAt_sin v).const_mul (5 / 16 : ℝ)).fun_mul (Real.hasDerivAt_cos v)
    have h3 := (((Real.hasDerivAt_sin v).fun_pow 3).const_mul (5 / 24 : ℝ)).fun_mul
      (Real.hasDerivAt_cos v)
    have h5 := (((Real.hasDerivAt_sin v).fun_pow 5).const_mul (1 / 6 : ℝ)).fun_mul
      (Real.hasDerivAt_cos v)
    convert ((h1.fun_sub h2).fun_sub h3).fun_sub h5 using 1
    have hsc : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
    have h6 : Real.sin v ^ 6 = 5 / 16 - 5 / 16 * Real.cos v ^ 2 + 5 / 16 * Real.sin v ^ 2 -
        5 / 8 * Real.sin v ^ 2 * Real.cos v ^ 2 + 5 / 24 * Real.sin v ^ 4 -
        5 / 6 * Real.sin v ^ 4 * Real.cos v ^ 2 + 1 / 6 * Real.sin v ^ 6 := by
      rw [hsc]; ring
    linarith [h6]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.pow 6).intervalIntegrable _ _)]
  simp

/-- Elementary inequality `1 - cos x ≤ x² / 2`. -/
private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h3 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2))]
  nlinarith

/-- For `a > 0`, `∫_{0}^∞ (1 - cos(a h)) / h² dh = π * a / 2`. -/
private lemma integral_Ioi_one_sub_cos_div_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun h : ℝ => (1 - Real.cos (a * h)) / h ^ 2) (Set.Ioi 0) volume ∧
      ∫ h in Set.Ioi (0 : ℝ), (1 - Real.cos (a * h)) / h ^ 2 = Real.pi * a / 2 := by
  let φ : ℝ → ℝ := fun h => (1 - Real.cos (a * h)) / h ^ 2
  have hφ_nonneg : ∀ h : ℝ, 0 ≤ φ h := fun h =>
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  have hφ_le : ∀ h : ℝ, φ h ≤ a ^ 2 / 2 := by
    intro h
    by_cases hh : h = 0
    · simp only [φ, hh, sq, mul_zero, div_zero]; positivity
    · rw [div_le_iff₀ (sq_pos_of_ne_zero hh)]
      linarith [one_sub_cos_le_sq_div_two (a * h)]
  have hφ_int_0R : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable φ volume 0 R := by
    intro R hR
    have hcont : ContinuousOn φ (Set.Ioi 0) := by
      refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
      · exact continuousOn_const.sub
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      · intro x hx; exact pow_ne_zero 2 (ne_of_gt (Set.mem_Ioi.mp hx))
    have hmeas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 R)) :=
      (hcont.mono (fun x (hx : x ∈ Set.Ioc 0 R) => Set.mem_Ioi.mpr hx.1)).aestronglyMeasurable
        measurableSet_Ioc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    refine Integrable.mono' (integrableOn_const (C := a ^ 2 / 2) (hs := measure_Ioc_lt_top.ne))
      hmeas ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hφ_nonneg x)]
    exact hφ_le x
  have hsin_int_0R : ∀ R : ℝ, 0 ≤ R →
      IntervalIntegrable (fun h : ℝ => Real.sin (a * h) / h) volume 0 R := by
    intro R hR
    have hcont : Continuous (fun h : ℝ => a * Real.sinc (a * h)) :=
      continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
    refine (hcont.intervalIntegrable 0 R).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with h hh
    have hpos : h ≠ 0 := by rw [Set.uIoc_of_le hR] at hh; exact ne_of_gt hh.1
    have hapos : a * h ≠ 0 := mul_ne_zero (ne_of_gt ha) hpos
    rw [Real.sinc, ite_eq_right_iff.mpr (fun h0 => (hapos h0).elim)]
    field_simp
  have hibp_eps : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      ∫ h in ε..R, φ h =
        a * (∫ h in ε..R, Real.sin (a * h) / h) +
          (1 - Real.cos (a * ε)) / ε - (1 - Real.cos (a * R)) / R := by
    intro ε R hε hεR
    have hderiv : ∀ h ∈ Set.uIcc ε R,
        HasDerivAt (fun x => -((1 - Real.cos (a * x)) / x))
          (φ h - a * (Real.sin (a * h) / h)) h := by
      intro h hh
      rw [Set.uIcc_of_le hεR] at hh
      have hh0 : h ≠ 0 := ne_of_gt (lt_of_lt_of_le hε hh.1)
      have hcos : HasDerivAt (fun x => Real.cos (a * x)) (-Real.sin (a * h) * (a * 1)) h :=
        (Real.hasDerivAt_cos (a * h)).comp h ((hasDerivAt_id' h).const_mul a)
      have hnum := (hasDerivAt_const h (1 : ℝ)).fun_sub hcos
      have hq := (hnum.fun_div (hasDerivAt_id' h) hh0).fun_neg
      convert hq using 1
      change (1 - Real.cos (a * h)) / h ^ 2 - a * (Real.sin (a * h) / h) = _
      field_simp [hh0]; ring
    have hcont_sub : ContinuousOn (fun h => φ h - a * (Real.sin (a * h) / h)) (Set.uIcc ε R) := by
      rw [Set.uIcc_of_le hεR]
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
        · exact continuousOn_const.sub
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
        · intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hε hx.1))
      · refine continuousOn_const.mul (ContinuousOn.div ?_ continuousOn_id ?_)
        · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
        · intro x hx; exact ne_of_gt (lt_of_lt_of_le hε hx.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_sub.intervalIntegrable
    have hsubI : Set.uIcc ε R ⊆ Set.uIcc 0 R := by
      rw [Set.uIcc_of_le hεR, Set.uIcc_of_le (le_trans (le_of_lt hε) hεR)]
      exact Set.Icc_subset_Icc_left (le_of_lt hε)
    have hφ_int := (hφ_int_0R R (le_trans (le_of_lt hε) hεR)).mono_set hsubI
    have hsin_int := ((hsin_int_0R R (le_trans (le_of_lt hε) hεR)).mono_set hsubI).const_mul a
    rw [intervalIntegral.integral_sub hφ_int hsin_int,
      intervalIntegral.integral_const_mul] at hftc
    linarith
  have hibp_0 : ∀ R : ℝ, 0 < R →
      ∫ h in (0 : ℝ)..R, φ h =
        a * (∫ h in (0 : ℝ)..R, Real.sin (a * h) / h) - (1 - Real.cos (a * R)) / R := by
    intro R hR
    have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 R] 0 := by
      rw [nhdsWithin_le_iff]
      exact mem_nhdsWithin.mpr ⟨Set.Iio R, isOpen_Iio, hR, fun x ⟨hxR, hx0⟩ =>
        ⟨le_of_lt hx0, le_of_lt hxR⟩⟩
    have hLHS : Tendsto (fun ε : ℝ => ∫ h in ε..R, φ h) (𝓝[>] 0) (𝓝 (∫ h in (0 : ℝ)..R, φ h)) := by
      have hcont_int := intervalIntegral.continuousOn_primitive_interval'
        (hφ_int_0R R (le_of_lt hR)) (Set.left_mem_uIcc (a := (0 : ℝ)) (b := R))
      have h0' : Tendsto (fun ε => ∫ h in (0 : ℝ)..ε, φ h) (𝓝[>] 0) (𝓝 0) := by
        have hmem : (0 : ℝ) ∈ Set.uIcc 0 R := Set.left_mem_uIcc
        rw [Set.uIcc_of_le (le_of_lt hR)] at hcont_int
        simpa using (hcont_int 0 ⟨le_refl 0, le_of_lt hR⟩).tendsto.mono_left hsub_nhds
      have hsub_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ h in ε..R, φ h = (∫ h in (0 : ℝ)..R, φ h) - ∫ h in (0 : ℝ)..ε, φ h := by
        filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        have h1 := hφ_int_0R ε (le_of_lt hε.1)
        have h2 := (hφ_int_0R R (le_of_lt hR)).mono_set
          (by rw [Set.uIcc_of_le (le_of_lt hε.2), Set.uIcc_of_le (le_of_lt hR)]
              exact Set.Icc_subset_Icc_left (le_of_lt hε.1))
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      simpa using (tendsto_const_nhds.sub h0').congr' (hsub_eq.mono fun _ h => h.symm)
    have hRHS1 : Tendsto (fun ε : ℝ => ∫ h in ε..R, Real.sin (a * h) / h) (𝓝[>] 0)
        (𝓝 (∫ h in (0 : ℝ)..R, Real.sin (a * h) / h)) := by
      have hcont_int := intervalIntegral.continuousOn_primitive_interval'
        (hsin_int_0R R (le_of_lt hR)) (Set.left_mem_uIcc (a := (0 : ℝ)) (b := R))
      have h0' : Tendsto (fun ε => ∫ h in (0 : ℝ)..ε, Real.sin (a * h) / h) (𝓝[>] 0) (𝓝 0) := by
        rw [Set.uIcc_of_le (le_of_lt hR)] at hcont_int
        simpa using (hcont_int 0 ⟨le_refl 0, le_of_lt hR⟩).tendsto.mono_left hsub_nhds
      have hsub_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∫ h in ε..R, Real.sin (a * h) / h =
            (∫ h in (0 : ℝ)..R, Real.sin (a * h) / h) -
              ∫ h in (0 : ℝ)..ε, Real.sin (a * h) / h := by
        filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
        have h1 := hsin_int_0R ε (le_of_lt hε.1)
        have h2 := (hsin_int_0R R (le_of_lt hR)).mono_set
          (by rw [Set.uIcc_of_le (le_of_lt hε.2), Set.uIcc_of_le (le_of_lt hR)]
              exact Set.Icc_subset_Icc_left (le_of_lt hε.1))
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      simpa using (tendsto_const_nhds.sub h0').congr' (hsub_eq.mono fun _ h => h.symm)
    have hRHS2 : Tendsto (fun ε : ℝ => (1 - Real.cos (a * ε)) / ε) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (continuous_const.mul continuous_id).continuousAt :
          Tendsto (fun ε : ℝ => a ^ 2 / 2 * ε) (𝓝[>] 0) (𝓝 (a ^ 2 / 2 * 0))))
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (le_of_lt hε)),
        div_le_iff₀ hε]
      linarith [one_sub_cos_le_sq_div_two (a * ε)]
    have hRHS : Tendsto (fun ε : ℝ =>
        a * (∫ h in ε..R, Real.sin (a * h) / h) + (1 - Real.cos (a * ε)) / ε -
          (1 - Real.cos (a * R)) / R) (𝓝[>] 0)
        (𝓝 (a * (∫ h in (0 : ℝ)..R, Real.sin (a * h) / h) - (1 - Real.cos (a * R)) / R)) := by
      simpa using ((hRHS1.const_mul a).add hRHS2).sub tendsto_const_nhds
    have hev : (fun ε => ∫ h in ε..R, φ h) =ᶠ[𝓝[>] 0]
        (fun ε => a * (∫ h in ε..R, Real.sin (a * h) / h) + (1 - Real.cos (a * ε)) / ε -
          (1 - Real.cos (a * R)) / R) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
      exact hibp_eps ε R hε.1 (le_of_lt hε.2)
    exact tendsto_nhds_unique (hLHS.congr' hev) hRHS
  have htend : Tendsto (fun R : ℝ => ∫ h in (0 : ℝ)..R, φ h) atTop (𝓝 (Real.pi * a / 2)) := by
    have h1 := (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha).const_mul a
    have h2 : Tendsto (fun R : ℝ => (1 - Real.cos (a * R)) / R) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (le_of_lt hR))]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hR)
      linarith [Real.neg_one_le_cos (a * R)]
    have h12 : Tendsto
        (fun R : ℝ => a * (∫ h in (0 : ℝ)..R, Real.sin (a * h) / h) - (1 - Real.cos (a * R)) / R)
        atTop (𝓝 (Real.pi * a / 2)) := by
      have hlim : a * (Real.pi / 2) - 0 = Real.pi * a / 2 := by ring
      simpa [hlim] using h1.sub h2
    refine h12.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hibp_0 R hR).symm
  have hnorm_tend : Tendsto (fun R : ℝ => ∫ h in (0 : ℝ)..R, ‖φ h‖) atTop
      (𝓝 (Real.pi * a / 2)) := by
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    refine intervalIntegral.integral_congr (fun h _ => (Real.norm_of_nonneg (hφ_nonneg h)).symm)
  have hint_Ioi : IntegrableOn φ (Set.Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (Real.pi * a / 2) 0
      (fun R : ℝ => ?_) tendsto_id hnorm_tend
    by_cases hR : 0 ≤ R
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (hφ_int_0R R hR)
    · rw [Set.Ioc_eq_empty (by simp only [id_eq]; push Not at hR; linarith)]
      exact integrableOn_empty
  exact ⟨hint_Ioi,
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id) htend⟩

/-- For all `a : ℝ`, `∫ h : ℝ, (1 - cos(a h)) / h² = π * |a|`. -/
private lemma integral_one_sub_cos_div_sq (a : ℝ) :
    Integrable (fun h : ℝ => (1 - Real.cos (a * h)) / h ^ 2) volume ∧
      ∫ h : ℝ, (1 - Real.cos (a * h)) / h ^ 2 = Real.pi * |a| := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have habs : 0 < |a| := abs_pos.mpr ha0
    have hcos_abs : ∀ h : ℝ, Real.cos (a * h) = Real.cos (|a| * h) := fun h => by
      rcases le_or_gt 0 a with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, neg_mul, Real.cos_neg]
    have hfun : (fun h : ℝ => (1 - Real.cos (a * h)) / h ^ 2) =
        (fun h : ℝ => (1 - Real.cos (|a| * h)) / h ^ 2) := funext fun h => by rw [hcos_abs h]
    rw [hfun]
    let φ : ℝ → ℝ := fun h => (1 - Real.cos (|a| * h)) / h ^ 2
    have hIoi := integral_Ioi_one_sub_cos_div_sq habs
    have heven : ∀ h : ℝ, φ (-h) = φ h := fun h => by simp [φ, mul_neg, Real.cos_neg]
    have hIic_int : IntegrableOn φ (Set.Iic 0) volume := by
      have h1 : IntegrableOn (fun h => φ (-h)) (Set.Ioi 0) volume := by
        simpa [heven] using hIoi.1
      have h2 := h1.comp_neg
      have hset : -Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
      rw [hset] at h2
      have h2' : IntegrableOn φ (Set.Iio 0) volume := by simpa using h2
      exact h2'.congr_set_ae Iio_ae_eq_Iic.symm
    have hIic_val : ∫ h in Set.Iic (0 : ℝ), φ h = Real.pi * |a| / 2 := by
      have h1 := _root_.integral_comp_neg_Ioi (0 : ℝ) φ
      simp only [neg_zero, heven] at h1
      rw [← h1, hIoi.2]
    have hunion : (Set.Iic (0 : ℝ) ∪ Set.Ioi 0) = Set.univ := Set.Iic_union_Ioi
    have hint : Integrable φ volume := by
      rw [← integrableOn_univ, ← hunion]
      exact hIic_int.union hIoi.1
    refine ⟨hint, ?_⟩
    have hval : ∫ h : ℝ, φ h = (∫ h in Set.Iic (0 : ℝ), φ h) + ∫ h in Set.Ioi (0 : ℝ), φ h := by
      rw [← setIntegral_univ, ← hunion,
        setIntegral_union (Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1 hx2)
          measurableSet_Ioi hIic_int hIoi.1]
    rw [hval, hIic_val, hIoi.2]
    ring

/-- The Fourier-multiplier representation of `|2π ξ|` via `lintegral`. -/
public theorem ofReal_abs_two_pi_mul_eq_lintegral (ξ : ℝ) :
    ENNReal.ofReal |2 * Real.pi * ξ| =
      ENNReal.ofReal (1 / (2 * Real.pi)) *
        ∫⁻ h : ℝ, ENNReal.ofReal (‖Complex.exp (-2 * Real.pi * Complex.I * ξ * h) - 1‖ ^ 2 /
          h ^ 2) := by
  have hnorm_sq : ∀ h : ℝ,
      ‖Complex.exp (-2 * Real.pi * Complex.I * ξ * h) - 1‖ ^ 2 =
        2 * (1 - Real.cos (2 * Real.pi * ξ * h)) := by
    intro h
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ξ * h) =
        ↑(Real.cos (2 * Real.pi * ξ * h)) - ↑(Real.sin (2 * Real.pi * ξ * h)) * Complex.I := by
      have harg : (-2 * Real.pi * Complex.I * ξ * h : ℂ) =
          (-((2 * Real.pi * ξ * h : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [hexp]
    have hre : (↑(Real.cos (2 * Real.pi * ξ * h)) -
        ↑(Real.sin (2 * Real.pi * ξ * h)) * Complex.I - 1).re =
        Real.cos (2 * Real.pi * ξ * h) - 1 := by
      rw [Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]; ring
    have him : (↑(Real.cos (2 * Real.pi * ξ * h)) -
        ↑(Real.sin (2 * Real.pi * ξ * h)) * Complex.I - 1).im =
        -Real.sin (2 * Real.pi * ξ * h) := by
      rw [Complex.sub_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * ξ * h)]
  have hfun : (fun h : ℝ => ENNReal.ofReal
        (‖Complex.exp (-2 * Real.pi * Complex.I * ξ * h) - 1‖ ^ 2 / h ^ 2)) =
      (fun h : ℝ => ENNReal.ofReal (2 * ((1 - Real.cos (2 * Real.pi * ξ * h)) / h ^ 2))) := by
    ext h; rw [hnorm_sq h]; ring_nf
  rw [hfun]
  have hint := integral_one_sub_cos_div_sq (2 * Real.pi * ξ)
  have hnonneg : ∀ h : ℝ, 0 ≤ 2 * ((1 - Real.cos (2 * Real.pi * ξ * h)) / h ^ 2) := fun h =>
    mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.1.const_mul 2) (ae_of_all _ hnonneg),
    integral_const_mul, hint.2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_ne_zero]

end ElementaryIntegrals

section WindowFunctionAndGagliardo

/-- Compactly supported window function `f(y) = √(1 - y²) (11/10 - 2/5 y²)` on `[-1, 1]`. -/
@[expose] public noncomputable def winF (y : ℝ) : ℝ :=
  if |y| ≤ 1 then Real.sqrt (1 - y ^ 2) * (11 / 10 - 2 / 5 * y ^ 2) else 0

public theorem winF_nonneg (y : ℝ) : 0 ≤ winF y := by
  unfold winF
  split_ifs with h
  · have hsq : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  · exact le_refl 0

public theorem winF_even (y : ℝ) : winF (-y) = winF y := by
  simp [winF, abs_neg]

public theorem winF_eq_zero_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) : winF y = 0 := by
  unfold winF
  by_cases h : |y| ≤ 1
  · have heq : |y| = 1 := le_antisymm h hy
    have hsq : y ^ 2 = 1 := by nlinarith [sq_abs y]
    simp [h, hsq]
  · simp [h]

public theorem winF_continuous : Continuous winF := by
  have heq : winF = fun y => Real.sqrt (1 - y ^ 2) * (11 / 10 - 2 / 5 * y ^ 2) := by
    ext y
    unfold winF
    split_ifs with h
    · rfl
    · have hgt : 1 < |y| := not_le.mp h
      have hle : 1 - y ^ 2 ≤ 0 := by nlinarith [sq_abs y]
      rw [Real.sqrt_eq_zero_of_nonpos hle, zero_mul]
  rw [heq]
  fun_prop

private lemma winF_sq_of_mem {y : ℝ} (hy : |y| ≤ 1) :
    winF y ^ 2 = (1 - y ^ 2) * (11 / 10 - 2 / 5 * y ^ 2) ^ 2 := by
  have h1 : 0 ≤ 1 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  unfold winF
  rw [ite_eq_left_iff.mpr (fun h => (h hy).elim), mul_pow, Real.sq_sqrt h1]

private lemma winF_cos {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    winF (Real.cos θ) = Real.sin θ - 1 / 10 * Real.sin (3 * θ) := by
  have habs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      Real.sqrt_sq hsin]
  unfold winF
  rw [ite_eq_left_iff.mpr (fun h => (h habs).elim), hsqrt, Real.sin_three_mul,
    show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  ring

/-- Exact `L²` norm squared of `winF`: `∫ y, (winF y)² = 3667 / 2625`. -/
public theorem integral_winF_sq : ∫ y : ℝ, winF y ^ 2 = 3667 / 2625 := by
  have hsupp : Function.support (fun y => winF y ^ 2) ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro y hy
    by_contra hnot
    have hgt : 1 < |y| := by
      rw [Set.mem_Icc] at hnot; rw [lt_abs]; push Not at hnot
      by_cases h1 : -1 ≤ y
      · left; exact hnot h1
      · right; linarith
    exact hy (by simp [winF_eq_zero_of_one_le_abs (le_of_lt hgt)])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 : ℝ) 1)
    (fun y hy => by by_contra hne; exact hy (hsupp hne)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∫ y in (-1 : ℝ)..1, winF y ^ 2 =
      ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * (11 / 10 - 2 / 5 * y ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    exact winF_sq_of_mem (abs_le.mpr hy)
  rw [hcongr]
  have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt
        (fun x => 121 / 100 * x - 209 / 300 * x ^ 3 + 26 / 125 * x ^ 5 - 4 / 175 * x ^ 7)
        ((1 - y ^ 2) * (11 / 10 - 2 / 5 * y ^ 2) ^ 2) y := by
    intro y _
    have h1 := (hasDerivAt_id' y).const_mul (121 / 100 : ℝ)
    have h3 := (hasDerivAt_pow 3 y).const_mul (209 / 300 : ℝ)
    have h5 := (hasDerivAt_pow 5 y).const_mul (26 / 125 : ℝ)
    have h7 := (hasDerivAt_pow 7 y).const_mul (4 / 175 : ℝ)
    convert ((h1.fun_sub h3).fun_add h5).fun_sub h7 using 1; ring
  have hcont : Continuous (fun y : ℝ => (1 - y ^ 2) * (11 / 10 - 2 / 5 * y ^ 2) ^ 2) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  norm_num

/-- Right tail integral `∫⁻_{z ≥ 1} 1 / (y - z)² = 1 / (1 - y)` for `y < 1`. -/
private lemma lintegral_Ici_inv_sq {y : ℝ} (hy : y < 1) :
    ∫⁻ z in Set.Ici (1 : ℝ), ENNReal.ofReal (1 / (y - z) ^ 2) = ENNReal.ofReal (1 / (1 - y)) := by
  have hcont : ContinuousWithinAt (fun z : ℝ => (-1 : ℝ) / (z - y)) (Set.Ici 1) 1 := by
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by linarith)
  have hderiv : ∀ z ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (fun x : ℝ => (-1 : ℝ) / (x - y)) (1 / (y - z) ^ 2) z := by
    intro z hz
    have hne : z - y ≠ 0 := by linarith [Set.mem_Ioi.mp hz]
    have hne' : y - z ≠ 0 := by linarith [Set.mem_Ioi.mp hz]
    have h1 := (hasDerivAt_id' z).sub_const y
    convert (hasDerivAt_const z (-1 : ℝ)).fun_div h1 hne using 1
    field_simp [hne, hne']; ring
  have hnonneg : ∀ z ∈ Set.Ioi (1 : ℝ), 0 ≤ 1 / (y - z) ^ 2 := fun _ _ => by positivity
  have htend : Tendsto (fun z : ℝ => (-1 : ℝ) / (z - y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hint : IntegrableOn (fun z : ℝ => 1 / (y - z) ^ 2) (Set.Ioi 1) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg htend
  have hval : ∫ z in Set.Ioi (1 : ℝ), 1 / (y - z) ^ 2 = 1 / (1 - y) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend
    have hneg : -(-1 / (1 - y)) = 1 / (1 - y) := by ring
    linarith
  have hmeas_eq : (volume.restrict (Set.Ici (1 : ℝ))) = volume.restrict (Set.Ioi (1 : ℝ)) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  rw [hmeas_eq, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => by positivity), hval]

/-- Left tail integral `∫⁻_{z ≤ -1} 1 / (y - z)² = 1 / (1 + y)` for `-1 < y`. -/
private lemma lintegral_Iic_inv_sq {y : ℝ} (hy : -1 < y) :
    ∫⁻ z in Set.Iic (-1 : ℝ), ENNReal.ofReal (1 / (y - z) ^ 2) = ENNReal.ofReal (1 / (1 + y)) := by
  have himg : (fun z : ℝ => -z) '' Set.Ici (1 : ℝ) = Set.Iic (-1 : ℝ) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; simp only [Set.mem_Ici] at hw; simp only [Set.mem_Iic]; linarith
    · intro hz
      exact ⟨-z, by simp only [Set.mem_Iic] at hz; simp only [Set.mem_Ici]; linarith, neg_neg z⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (fun z _ => (hasDerivAt_neg z).hasDerivWithinAt) (neg_injective.injOn)]
  simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
  have hfun : (fun z : ℝ => ENNReal.ofReal (1 / (y - -z) ^ 2)) =
      (fun z : ℝ => ENNReal.ofReal (1 / ((-y) - z) ^ 2)) := by
    ext z; congr 2; ring
  rw [hfun, lintegral_Ici_inv_sq (by linarith : -y < 1)]
  congr 1; ring

/-- Outer Gagliardo integral over `y ∈ (-1, 1), z ∉ (-1, 1)` equals `1423 / 375`. -/
private lemma lintegral_outer_gagliardo :
    ∫⁻ y in Set.Ioo (-1 : ℝ) 1, ∫⁻ z in (Set.Ioo (-1 : ℝ) 1)ᶜ,
      ENNReal.ofReal ((winF y - winF z) ^ 2 / (y - z) ^ 2) = ENNReal.ofReal (1423 / 375) := by
  have hinner : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      ∫⁻ z in (Set.Ioo (-1 : ℝ) 1)ᶜ,
        ENNReal.ofReal ((winF y - winF z) ^ 2 / (y - z) ^ 2) =
        ENNReal.ofReal (2 * (11 / 10 - 2 / 5 * y ^ 2) ^ 2) := by
    intro y hy
    have hsplit : (Set.Ioo (-1 : ℝ) 1)ᶜ = Set.Iic (-1 : ℝ) ∪ Set.Ici (1 : ℝ) := by
      ext z; simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
      constructor
      · intro h; by_cases h1 : z ≤ -1; · exact Or.inl h1
        · exact Or.inr (le_of_not_gt fun h2 => h ⟨lt_of_not_ge h1, h2⟩)
      · rintro (h1 | h2) ⟨h3, h4⟩ <;> linarith
    have hcongr : ∀ z ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ,
        ENNReal.ofReal ((winF y - winF z) ^ 2 / (y - z) ^ 2) =
          ENNReal.ofReal (winF y ^ 2) * ENNReal.ofReal (1 / (y - z) ^ 2) := by
      intro z hz
      have habs : 1 ≤ |z| := by
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or] at hz
        rcases hz with h1 | h2 <;> rw [le_abs]
        · right; linarith
        · left; linarith
      rw [winF_eq_zero_of_one_le_abs habs, sub_zero, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo.compl hcongr, lintegral_const_mul' _ _ (by simp),
      hsplit, lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun z hz1 hz2 => by
        linarith [Set.mem_Iic.mp hz1, Set.mem_Ici.mp hz2]),
      lintegral_Iic_inv_sq hy.1, lintegral_Ici_inv_sq hy.2]
    have h1 : 0 ≤ 1 / (1 + y) := div_nonneg zero_le_one (by linarith [hy.1])
    have h2 : 0 ≤ 1 / (1 - y) := div_nonneg zero_le_one (by linarith [hy.2])
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_mul (sq_nonneg _),
      winF_sq_of_mem (abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩)]
    have hne1 : 1 + y ≠ 0 := by linarith [hy.1]
    have hne2 : 1 - y ≠ 0 := by linarith [hy.2]
    congr 1; field_simp [hne1, hne2]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hcont : Continuous (fun y : ℝ => 2 * (11 / 10 - 2 / 5 * y ^ 2) ^ 2) := by fun_prop
  have hint : IntegrableOn (fun y : ℝ => 2 * (11 / 10 - 2 / 5 * y ^ 2) ^ 2)
      (Set.Ioo (-1 : ℝ) 1) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x => 2 * (121 / 100 * x - 22 / 75 * x ^ 3 + 4 / 125 * x ^ 5))
        (2 * (11 / 10 - 2 / 5 * y ^ 2) ^ 2) y := by
    intro y _
    have h1 := (hasDerivAt_id' y).const_mul (121 / 100 : ℝ)
    have h3 := (hasDerivAt_pow 3 y).const_mul (22 / 75 : ℝ)
    have h5 := (hasDerivAt_pow 5 y).const_mul (4 / 125 : ℝ)
    convert ((h1.fun_sub h3).fun_add h5).const_mul 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  norm_num

/-- Closed-form inner Gagliardo integrand `I(u)` on `(0, π / 2]`. -/
private noncomputable def innerKernel (u : ℝ) : ℝ :=
  -101 / 200 * (u - Real.sin u * Real.cos u) / Real.sin u ^ 2 +
    u * (11 / 8 - 39 / 100 * Real.sin u ^ 2 - 12 / 25 * Real.sin u ^ 6) +
    Real.sin u * Real.cos u *
      (-427 / 600 + 121 / 150 * Real.sin u ^ 2 + 1 / 25 * Real.sin u ^ 4 -
        64 / 75 * Real.sin u ^ 6 + 16 / 75 * Real.sin u ^ 8)

/-- Explicit elementary antiderivative `F(u)` of `innerKernel` on `(0, π / 2]`. -/
private noncomputable def innerAntideriv (u : ℝ) : ℝ :=
  101 / 200 * u * Real.cos u / Real.sin u +
    103 / 200 * u ^ 2 +
    21 / 100 * u * Real.sin (2 * u) + 21 / 200 * Real.cos (2 * u) -
    9 / 400 * u * Real.sin (4 * u) - 9 / 1600 * Real.cos (4 * u) +
    1 / 400 * u * Real.sin (6 * u) + 1 / 2400 * Real.cos (6 * u) +
    1 / 2 * (-427 / 600 * Real.sin u ^ 2 + 121 / 300 * Real.sin u ^ 4 +
      1 / 75 * Real.sin u ^ 6 - 16 / 75 * Real.sin u ^ 8 + 16 / 375 * Real.sin u ^ 10)

/-- Exact evaluation of the inner `v`-integral in terms of `innerKernel u`. -/
private lemma integral_inner_v_eq {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    ∫ v in (0 : ℝ)..u,
      (Real.cos u - 3 / 10 * Real.cos (3 * u) + 2 / 5 * Real.cos (3 * u) * Real.sin v ^ 2) ^ 2 *
        (Real.sin u ^ 2 - Real.sin v ^ 2) =
      Real.sin u ^ 2 * innerKernel u := by
  let A : ℝ := Real.cos u - 3 / 10 * Real.cos (3 * u)
  let B : ℝ := 2 / 5 * Real.cos (3 * u)
  let s : ℝ := Real.sin u
  let c : ℝ := Real.cos u
  have hcongr : ∫ v in (0 : ℝ)..u, (A + B * Real.sin v ^ 2) ^ 2 * (s ^ 2 - Real.sin v ^ 2) =
      (A ^ 2 * s ^ 2) * (∫ v in (0 : ℝ)..u, (1 : ℝ)) +
      (2 * A * B * s ^ 2 - A ^ 2) * (∫ v in (0 : ℝ)..u, Real.sin v ^ 2) +
      (B ^ 2 * s ^ 2 - 2 * A * B) * (∫ v in (0 : ℝ)..u, Real.sin v ^ 4) +
      (-B ^ 2) * (∫ v in (0 : ℝ)..u, Real.sin v ^ 6) := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (A ^ 2 * s ^ 2) * (1 : ℝ)) volume 0 u :=
      continuous_const.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun v : ℝ => (2 * A * B * s ^ 2 - A ^ 2) * Real.sin v ^ 2)
        volume 0 u := (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun v : ℝ => (B ^ 2 * s ^ 2 - 2 * A * B) * Real.sin v ^ 4)
        volume 0 u := (continuous_const.mul (Real.continuous_sin.pow 4)).intervalIntegrable _ _
    have h6 : IntervalIntegrable (fun v : ℝ => (-B ^ 2) * Real.sin v ^ 6)
        volume 0 u := (continuous_const.mul (Real.continuous_sin.pow 6)).intervalIntegrable _ _
    calc
      ∫ v in (0 : ℝ)..u, (A + B * Real.sin v ^ 2) ^ 2 * (s ^ 2 - Real.sin v ^ 2)
          = ∫ v in (0 : ℝ)..u,
              ((A ^ 2 * s ^ 2) * 1 + (2 * A * B * s ^ 2 - A ^ 2) * Real.sin v ^ 2 +
                (B ^ 2 * s ^ 2 - 2 * A * B) * Real.sin v ^ 4 + (-B ^ 2) * Real.sin v ^ 6) :=
            intervalIntegral.integral_congr fun v _ => by ring
      _ = _ := by
            rw [intervalIntegral.integral_add ((h0.add h2).add h4) h6,
              intervalIntegral.integral_add (h0.add h2) h4,
              intervalIntegral.integral_add h0 h2]
            simp only [intervalIntegral.integral_const_mul]
  change ∫ v in (0 : ℝ)..u, (A + B * Real.sin v ^ 2) ^ 2 * (s ^ 2 - Real.sin v ^ 2) =
    s ^ 2 * innerKernel u
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_sin_sq, integral_sin_pow_four, integral_sin_pow_six]
  have hs_ne : s ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))
  have hsc : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  have hcos3 : Real.cos (3 * u) = c * (1 - 4 * s ^ 2) := by
    rw [Real.cos_three_mul]
    calc 4 * c ^ 3 - 3 * c = c * (4 * c ^ 2 - 3) := by ring
      _ = c * (4 * (1 - s ^ 2) - 3) := by rw [hsc]
      _ = c * (1 - 4 * s ^ 2) := by ring
  have hA : A = c * (7 / 10 + 6 / 5 * s ^ 2) := by dsimp only [A]; rw [hcos3]; ring
  have hB : B = c * (2 / 5 - 8 / 5 * s ^ 2) := by dsimp only [B]; rw [hcos3]; ring
  unfold innerKernel
  change (A ^ 2 * s ^ 2) * u +
      (2 * A * B * s ^ 2 - A ^ 2) * (u / 2 - s * c / 2) +
      (B ^ 2 * s ^ 2 - 2 * A * B) * (3 / 8 * u - 3 / 8 * s * c - 1 / 4 * s ^ 3 * c) +
      (-B ^ 2) * (5 / 16 * u - 5 / 16 * s * c - 5 / 24 * s ^ 3 * c - 1 / 6 * s ^ 5 * c) =
    s ^ 2 * (-101 / 200 * (u - s * c) / s ^ 2 +
      u * (11 / 8 - 39 / 100 * s ^ 2 - 12 / 25 * s ^ 6) +
      s * c * (-427 / 600 + 121 / 150 * s ^ 2 + 1 / 25 * s ^ 4 -
        64 / 75 * s ^ 6 + 16 / 75 * s ^ 8))
  rw [hA, hB]
  have hmul_div : s ^ 2 * (-101 / 200 * (u - s * c) / s ^ 2) = -101 / 200 * (u - s * c) := by
    field_simp [hs_ne]
  have hRHS : s ^ 2 * (-101 / 200 * (u - s * c) / s ^ 2 +
      u * (11 / 8 - 39 / 100 * s ^ 2 - 12 / 25 * s ^ 6) +
      s * c * (-427 / 600 + 121 / 150 * s ^ 2 + 1 / 25 * s ^ 4 -
        64 / 75 * s ^ 6 + 16 / 75 * s ^ 8)) =
      -101 / 200 * (u - s * c) +
      s ^ 2 * u * (11 / 8 - 39 / 100 * s ^ 2 - 12 / 25 * s ^ 6) +
      s ^ 3 * c * (-427 / 600 + 121 / 150 * s ^ 2 + 1 / 25 * s ^ 4 -
        64 / 75 * s ^ 6 + 16 / 75 * s ^ 8) := by
    rw [mul_add, mul_add, hmul_div]; ring
  rw [hRHS]
  have hLHS_c2 : ((c * (7 / 10 + 6 / 5 * s ^ 2)) ^ 2 * s ^ 2) * u +
      (2 * (c * (7 / 10 + 6 / 5 * s ^ 2)) * (c * (2 / 5 - 8 / 5 * s ^ 2)) * s ^ 2 -
        (c * (7 / 10 + 6 / 5 * s ^ 2)) ^ 2) * (u / 2 - s * c / 2) +
      ((c * (2 / 5 - 8 / 5 * s ^ 2)) ^ 2 * s ^ 2 -
        2 * (c * (7 / 10 + 6 / 5 * s ^ 2)) * (c * (2 / 5 - 8 / 5 * s ^ 2))) *
        (3 / 8 * u - 3 / 8 * s * c - 1 / 4 * s ^ 3 * c) +
      (-(c * (2 / 5 - 8 / 5 * s ^ 2)) ^ 2) *
        (5 / 16 * u - 5 / 16 * s * c - 5 / 24 * s ^ 3 * c - 1 / 6 * s ^ 5 * c) =
      c ^ 2 * (u * ((7 / 10 + 6 / 5 * s ^ 2) ^ 2 * s ^ 2 +
          (2 * (7 / 10 + 6 / 5 * s ^ 2) * (2 / 5 - 8 / 5 * s ^ 2) * s ^ 2 -
            (7 / 10 + 6 / 5 * s ^ 2) ^ 2) * (1 / 2) +
          ((2 / 5 - 8 / 5 * s ^ 2) ^ 2 * s ^ 2 -
            2 * (7 / 10 + 6 / 5 * s ^ 2) * (2 / 5 - 8 / 5 * s ^ 2)) * (3 / 8) -
          (2 / 5 - 8 / 5 * s ^ 2) ^ 2 * (5 / 16)) +
        s * c * ((2 * (7 / 10 + 6 / 5 * s ^ 2) * (2 / 5 - 8 / 5 * s ^ 2) * s ^ 2 -
            (7 / 10 + 6 / 5 * s ^ 2) ^ 2) * (-1 / 2) +
          ((2 / 5 - 8 / 5 * s ^ 2) ^ 2 * s ^ 2 -
            2 * (7 / 10 + 6 / 5 * s ^ 2) * (2 / 5 - 8 / 5 * s ^ 2)) * (-3 / 8 - 1 / 4 * s ^ 2) -
          (2 / 5 - 8 / 5 * s ^ 2) ^ 2 * (-5 / 16 - 5 / 24 * s ^ 2 - 1 / 6 * s ^ 4))) := by ring
  rw [hLHS_c2, hsc]
  ring

/-- `innerKernel u ≥ 0` on `(0, π / 2)`. -/
private lemma innerKernel_nonneg {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    0 ≤ innerKernel u := by
  have hsq_pos : 0 < Real.sin u ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))
  have hmul : 0 ≤ Real.sin u ^ 2 * innerKernel u := by
    rw [← integral_inner_v_eq hu]
    refine intervalIntegral.integral_nonneg (le_of_lt hu.1) fun v hv => mul_nonneg (sq_nonneg _) ?_
    have hv_sin : 0 ≤ Real.sin v :=
      Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (by linarith [hv.2, hu.2, Real.pi_pos])
    have hv_le : Real.sin v ≤ Real.sin u :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hv.1, Real.pi_pos])
        (le_of_lt hu.2) hv.2
    nlinarith
  exact nonneg_of_mul_nonneg_right hmul hsq_pos

/-- Derivative of `innerAntideriv` equals `innerKernel` on `(0, π / 2]`. -/
private lemma hasDerivAt_innerAntideriv {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt innerAntideriv (innerKernel u) u := by
  have hs_ne : Real.sin u ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]))
  have h1 : HasDerivAt (fun x => 101 / 200 * x * Real.cos x / Real.sin x)
      (-101 / 200 * (u - Real.sin u * Real.cos u) / Real.sin u ^ 2) u := by
    have hnum := ((hasDerivAt_id' u).const_mul (101 / 200 : ℝ)).fun_mul (Real.hasDerivAt_cos u)
    convert hnum.fun_div (Real.hasDerivAt_sin u) hs_ne using 1
    have hsc : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    field_simp [hs_ne]
    calc
      -(u - Real.sin u * Real.cos u)
          = Real.sin u * Real.cos u - u * (Real.sin u ^ 2 + (1 - Real.sin u ^ 2)) := by ring
      _ = Real.sin u * Real.cos u - u * (Real.sin u ^ 2 + Real.cos u ^ 2) := by rw [← hsc]
      _ = _ := by ring
  have h2a := (hasDerivAt_pow 2 u).const_mul (103 / 200 : ℝ)
  have hsin2 : HasDerivAt (fun x => Real.sin (2 * x)) (Real.cos (2 * u) * (2 * 1)) u :=
    (Real.hasDerivAt_sin (2 * u)).comp u ((hasDerivAt_id' u).const_mul (2 : ℝ))
  have hcos2 : HasDerivAt (fun x => Real.cos (2 * x)) (-Real.sin (2 * u) * (2 * 1)) u :=
    (Real.hasDerivAt_cos (2 * u)).comp u ((hasDerivAt_id' u).const_mul (2 : ℝ))
  have hsin4 : HasDerivAt (fun x => Real.sin (4 * x)) (Real.cos (4 * u) * (4 * 1)) u :=
    (Real.hasDerivAt_sin (4 * u)).comp u ((hasDerivAt_id' u).const_mul (4 : ℝ))
  have hcos4 : HasDerivAt (fun x => Real.cos (4 * x)) (-Real.sin (4 * u) * (4 * 1)) u :=
    (Real.hasDerivAt_cos (4 * u)).comp u ((hasDerivAt_id' u).const_mul (4 : ℝ))
  have hsin6 : HasDerivAt (fun x => Real.sin (6 * x)) (Real.cos (6 * u) * (6 * 1)) u :=
    (Real.hasDerivAt_sin (6 * u)).comp u ((hasDerivAt_id' u).const_mul (6 : ℝ))
  have hcos6 : HasDerivAt (fun x => Real.cos (6 * x)) (-Real.sin (6 * u) * (6 * 1)) u :=
    (Real.hasDerivAt_cos (6 * u)).comp u ((hasDerivAt_id' u).const_mul (6 : ℝ))
  have h2b1 := ((hasDerivAt_id' u).const_mul (21 / 100 : ℝ)).fun_mul hsin2
  have h2b2 := hcos2.const_mul (21 / 200 : ℝ)
  have h2c1 := ((hasDerivAt_id' u).const_mul (9 / 400 : ℝ)).fun_mul hsin4
  have h2c2 := hcos4.const_mul (9 / 1600 : ℝ)
  have h2d1 := ((hasDerivAt_id' u).const_mul (1 / 400 : ℝ)).fun_mul hsin6
  have h2d2 := hcos6.const_mul (1 / 2400 : ℝ)
  have h3 := (((((((Real.hasDerivAt_sin u).fun_pow 2).const_mul (-427 / 600 : ℝ)).fun_add
    (((Real.hasDerivAt_sin u).fun_pow 4).const_mul (121 / 300 : ℝ))).fun_add
    (((Real.hasDerivAt_sin u).fun_pow 6).const_mul (1 / 75 : ℝ))).fun_sub
    (((Real.hasDerivAt_sin u).fun_pow 8).const_mul (16 / 75 : ℝ))).fun_add
    (((Real.hasDerivAt_sin u).fun_pow 10).const_mul (16 / 375 : ℝ))).const_mul (1 / 2 : ℝ)
  have hcomb := (((((((h1.fun_add h2a).fun_add h2b1).fun_add h2b2).fun_sub h2c1).fun_sub
    h2c2).fun_add h2d1).fun_add h2d2).fun_add h3
  have hfun_eq : innerAntideriv = fun x =>
      101 / 200 * x * Real.cos x / Real.sin x + 103 / 200 * x ^ 2 +
        21 / 100 * x * Real.sin (2 * x) + 21 / 200 * Real.cos (2 * x) -
        9 / 400 * x * Real.sin (4 * x) - 9 / 1600 * Real.cos (4 * x) +
        1 / 400 * x * Real.sin (6 * x) + 1 / 2400 * Real.cos (6 * x) +
        1 / 2 * (-427 / 600 * Real.sin x ^ 2 + 121 / 300 * Real.sin x ^ 4 +
          1 / 75 * Real.sin x ^ 6 - 16 / 75 * Real.sin x ^ 8 + 16 / 375 * Real.sin x ^ 10) := rfl
  rw [hfun_eq]
  convert hcomb using 1
  unfold innerKernel
  have hcos2 : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    linarith [Real.cos_two_mul' u, Real.sin_sq_add_cos_sq u]
  have hcos4 : Real.cos (4 * u) = 2 * Real.cos (2 * u) ^ 2 - 1 := by
    have h := Real.cos_two_mul (2 * u); rwa [show 2 * (2 * u) = 4 * u by ring] at h
  have hcos6 : Real.cos (6 * u) = 4 * Real.cos (2 * u) ^ 3 - 3 * Real.cos (2 * u) := by
    have h := Real.cos_three_mul (2 * u); rwa [show 3 * (2 * u) = 6 * u by ring] at h
  rw [hcos4, hcos6, hcos2]; ring

/-- Limit `innerAntideriv u → 2903 / 4800` as `u → 0⁺`. -/
private lemma tendsto_innerAntideriv_zero_right :
    Tendsto innerAntideriv (𝓝[>] (0 : ℝ)) (𝓝 (2903 / 4800 : ℝ)) := by
  have hcot : Tendsto (fun u : ℝ => 101 / 200 * u * Real.cos u / Real.sin u)
      (𝓝[>] 0) (𝓝 (101 / 200 : ℝ)) := by
    have hsinc : Tendsto (fun u : ℝ => 101 / 200 * Real.cos u / Real.sinc u)
        (𝓝[>] 0) (𝓝 (101 / 200 : ℝ)) := by
      have hc : ContinuousAt (fun u : ℝ => 101 / 200 * Real.cos u / Real.sinc u) 0 :=
        (continuous_const.mul Real.continuous_cos).continuousAt.div
          Real.continuous_sinc.continuousAt (by simp [Real.sinc_zero])
      have hval : 101 / 200 * Real.cos 0 / Real.sinc 0 = 101 / 200 := by simp [Real.sinc_zero]
      simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hsinc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hu0 : u ≠ 0 := ne_of_gt hu
    rw [Real.sinc, ite_eq_right_iff.mpr (fun h => (hu0 h).elim)]
    field_simp [hu0]
  let rest : ℝ → ℝ := fun u =>
    103 / 200 * u ^ 2 + 21 / 100 * u * Real.sin (2 * u) + 21 / 200 * Real.cos (2 * u) -
    9 / 400 * u * Real.sin (4 * u) - 9 / 1600 * Real.cos (4 * u) +
    1 / 400 * u * Real.sin (6 * u) + 1 / 2400 * Real.cos (6 * u) +
    1 / 2 * (-427 / 600 * Real.sin u ^ 2 + 121 / 300 * Real.sin u ^ 4 +
      1 / 75 * Real.sin u ^ 6 - 16 / 75 * Real.sin u ^ 8 + 16 / 375 * Real.sin u ^ 10)
  have hrest_cont : Continuous rest := by dsimp only [rest]; fun_prop
  have hrest0 : rest 0 = 21 / 200 - 9 / 1600 + 1 / 2400 := by simp [rest]
  have hrest : Tendsto rest (𝓝[>] 0) (𝓝 (21 / 200 - 9 / 1600 + 1 / 2400 : ℝ)) := by
    rw [← hrest0]; exact (hrest_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hcot.add hrest
  have hlim : (101 / 200 : ℝ) + (21 / 200 - 9 / 1600 + 1 / 2400) = 2903 / 4800 := by norm_num
  rw [hlim] at hsum
  exact hsum.congr fun u => by unfold innerAntideriv; dsimp only [rest]; ring

/-- Value of `innerAntideriv` at `π / 2`. -/
private lemma innerAntideriv_pi_div_two :
    innerAntideriv (Real.pi / 2) = 103 / 800 * Real.pi ^ 2 - 2751 / 8000 := by
  unfold innerAntideriv
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  have h4 : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
  have h6 : 6 * (Real.pi / 2) = 3 * Real.pi := by ring
  have hsin3 : Real.sin (3 * Real.pi) = 0 := by
    simpa [Nat.cast_ofNat] using Real.sin_nat_mul_pi 3
  have hcos3 : Real.cos (3 * Real.pi) = -1 := by
    have h := Real.cos_nat_mul_pi 3
    norm_num at h; exact h
  rw [h2, h4, h6, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi,
    Real.sin_two_pi, Real.cos_two_pi, hsin3, hcos3]
  ring

/-- Exact Lebesgue integral of `innerKernel` on `(0, π / 2)`. -/
private lemma lintegral_innerKernel :
    ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (innerKernel u) =
      ENNReal.ofReal (103 / 800 * Real.pi ^ 2 - 1423 / 1500) := by
  have hcont : ContinuousOn innerKernel (Set.Ioc (0 : ℝ) (Real.pi / 2)) := by
    unfold innerKernel
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · refine ContinuousOn.div ?_ (Real.continuous_sin.pow 2).continuousOn ?_
      · fun_prop
      · intro x hx
        exact pow_ne_zero 2
          (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])))
    · fun_prop
    · fun_prop
  have hftc : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      ∫⁻ u in Set.Ioc ε (Real.pi / 2), ENNReal.ofReal (innerKernel u) =
        ENNReal.ofReal (innerAntideriv (Real.pi / 2) - innerAntideriv ε) := by
    intro ε hε hεπ
    have hsub : Set.uIcc ε (Real.pi / 2) ⊆ Set.Ioc 0 (Real.pi / 2) := by
      rw [Set.uIcc_of_le (le_of_lt hεπ)]
      exact fun x hx => ⟨lt_of_lt_of_le hε hx.1, hx.2⟩
    have hInt : IntervalIntegrable innerKernel volume ε (Real.pi / 2) :=
      (hcont.mono hsub).intervalIntegrable
    have hIntOn := (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hεπ)).mp hInt
    have hderiv : ∀ u ∈ Set.uIcc ε (Real.pi / 2),
        HasDerivAt innerAntideriv (innerKernel u) u := fun u hu =>
      hasDerivAt_innerAntideriv (hsub hu)
    have hnonneg : ∀ᵐ u ∂(volume.restrict (Set.Ioc ε (Real.pi / 2))), 0 ≤ innerKernel u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      by_cases hlt : u < Real.pi / 2
      · exact innerKernel_nonneg ⟨lt_trans hε hu.1, hlt⟩
      · have heq : u = Real.pi / 2 := le_antisymm hu.2 (not_lt.mp hlt)
        subst heq; unfold innerKernel
        rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; linarith [Real.pi_pos]
    rw [← ofReal_integral_eq_lintegral_ofReal hIntOn hnonneg,
      ← intervalIntegral.integral_of_le (le_of_lt hεπ),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
  let a : ℕ → ℝ := fun n => (Real.pi / 2) / ((n : ℝ) + 2)
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => by dsimp only [a]; positivity
  have ha_lt : ∀ n : ℕ, a n < Real.pi / 2 := fun n => by
    dsimp only [a]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hπ : 0 < Real.pi / 2 := by positivity
    nlinarith
  have hcov : AECover (volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))) atTop
      (fun n => Set.Ioc (a n) (Real.pi / 2)) :=
    aecover_Ioo_of_Ioc (μ := volume) ha_tend tendsto_const_nhds
  have hmeas : AEMeasurable (fun u => ENNReal.ofReal (innerKernel u))
      (volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (hcont.mono Set.Ioo_subset_Ioc_self)).aemeasurable measurableSet_Ioo
  have hlim_val : innerAntideriv (Real.pi / 2) - 2903 / 4800 =
      103 / 800 * Real.pi ^ 2 - 1423 / 1500 := by
    rw [innerAntideriv_pi_div_two]; ring
  have htend : Tendsto (fun n : ℕ =>
      ∫⁻ u in Set.Ioc (a n) (Real.pi / 2), ENNReal.ofReal (innerKernel u)
        ∂(volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2)))) atTop
      (𝓝 (ENNReal.ofReal (103 / 800 * Real.pi ^ 2 - 1423 / 1500))) := by
    have ha_nhdsGT : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
        (Eventually.of_forall ha_pos)
    have hF_tend : Tendsto (fun n => ENNReal.ofReal (innerAntideriv (Real.pi / 2) -
        innerAntideriv (a n))) atTop
        (𝓝 (ENNReal.ofReal (innerAntideriv (Real.pi / 2) - 2903 / 4800))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.sub (tendsto_innerAntideriv_zero_right.comp ha_nhdsGT))
    rw [hlim_val] at hF_tend
    refine hF_tend.congr fun n => ?_
    rw [Measure.restrict_restrict measurableSet_Ioc]
    have hset : Set.Ioc (a n) (Real.pi / 2) ∩ Set.Ioo (0 : ℝ) (Real.pi / 2) =
        Set.Ioo (a n) (Real.pi / 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · intro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨h1, le_of_lt h2⟩, ⟨lt_trans (ha_pos n) h1, h2⟩⟩
    rw [hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc, hftc (a n) (ha_pos n) (ha_lt n)]
  exact hcov.lintegral_eq_of_tendsto _ hmeas htend

/-- Inner Gagliardo integral over `(-1, 1) × (-1, 1)` equals `103/100 π² - 2846/375`. -/
private lemma lintegral_inner_gagliardo :
    ∫⁻ y in Set.Ioo (-1 : ℝ) 1, ∫⁻ z in Set.Ioo (-1 : ℝ) 1,
      ENNReal.ofReal ((winF y - winF z) ^ 2 / (y - z) ^ 2) =
      ENNReal.ofReal (103 / 100 * Real.pi ^ 2 - 2846 / 375) := by
  have hcos_img : Real.cos '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-1 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h1 : Real.cos Real.pi < Real.cos a :=
        Real.strictAntiOn_cos ⟨le_of_lt ha.1, le_of_lt ha.2⟩
          ⟨le_of_lt Real.pi_pos, le_refl _⟩ ha.2
      have h2 : Real.cos a < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl _, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt ha.1, le_of_lt ha.2⟩ ha.1
      rw [Real.cos_pi] at h1; rw [Real.cos_zero] at h2
      exact ⟨h1, h2⟩
    · intro hy
      refine ⟨Real.arccos y, ?_, Real.cos_arccos (le_of_lt hy.1) (le_of_lt hy.2)⟩
      constructor
      · by_contra hle
        have h0 : Real.arccos y = 0 := le_antisymm (not_lt.mp hle) (Real.arccos_nonneg y)
        have : y = 1 := by
          rw [← Real.cos_arccos (le_of_lt hy.1) (le_of_lt hy.2), h0, Real.cos_zero]
        linarith [hy.2]
      · by_contra hle
        have hπ : Real.arccos y = Real.pi := le_antisymm (Real.arccos_le_pi y) (not_lt.mp hle)
        have : y = -1 := by
          rw [← Real.cos_arccos (le_of_lt hy.1) (le_of_lt hy.2), hπ, Real.cos_pi]
        linarith [hy.1]
  have hcos_inj : Set.InjOn Real.cos (Set.Ioo (0 : ℝ) Real.pi) :=
    Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self
  let K : ℝ → ℝ → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal ((winF (Real.cos a) - winF (Real.cos b)) ^ 2 /
      (Real.cos a - Real.cos b) ^ 2 * Real.sin a * Real.sin b)
  have hstep1 :
      ∫⁻ y in Set.Ioo (-1 : ℝ) 1, ∫⁻ z in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((winF y - winF z) ^ 2 / (y - z) ^ 2) =
      ∫⁻ a in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ b in Set.Ioo (0 : ℝ) Real.pi, K a b := by
    rw [← hcos_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun a _ => (Real.hasDerivAt_cos a).hasDerivWithinAt) hcos_inj]
    refine setLIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun b _ => (Real.hasDerivAt_cos b).hasDerivWithinAt) hcos_inj,
      ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
    have hsa : 0 ≤ Real.sin a := le_of_lt (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2)
    have hsb : 0 ≤ Real.sin b := le_of_lt (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
    rw [abs_neg, abs_neg, abs_of_nonneg hsa, abs_of_nonneg hsb]
    dsimp only [K]
    rw [← ENNReal.ofReal_mul hsb, ← ENNReal.ofReal_mul hsa]
    congr 1; ring
  rw [hstep1]
  have hK_meas : Measurable (Function.uncurry K) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    have hnum : Measurable (fun p : ℝ × ℝ => (winF (Real.cos p.1) - winF (Real.cos p.2)) ^ 2) :=
      ((winF_continuous.comp (Real.continuous_cos.comp continuous_fst)).sub
        (winF_continuous.comp (Real.continuous_cos.comp continuous_snd))).pow 2 |>.measurable
    have hden : Measurable (fun p : ℝ × ℝ => (Real.cos p.1 - Real.cos p.2) ^ 2) :=
      ((Real.continuous_cos.comp continuous_fst).sub
        (Real.continuous_cos.comp continuous_snd)).pow 2 |>.measurable
    exact ((hnum.div hden).mul (Real.continuous_sin.comp continuous_fst).measurable).mul
      (Real.continuous_sin.comp continuous_snd).measurable
  have hstep2 :
      ∫⁻ a in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ b in Set.Ioo (0 : ℝ) Real.pi, K a b =
      ∫⁻ s in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫⁻ a in Set.Ioo (max 0 (s - Real.pi)) (min Real.pi s), K a (s - a) := by
    have hinner_s : ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ b in Set.Ioo (0 : ℝ) Real.pi, K a b =
          ∫⁻ s in Set.Ioo (0 : ℝ) (2 * Real.pi),
            (Set.Ioo a (a + Real.pi)).indicator (fun s => K a (s - a)) s := by
      intro a ha
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Set.Ioo a (a + Real.pi) ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) =
          Set.Ioo a (a + Real.pi) := Set.inter_eq_left.mpr fun s hs =>
        ⟨lt_trans ha.1 hs.1, by linarith [ha.2, hs.2]⟩
      rw [hinter]
      have himg : (fun b : ℝ => b + a) '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo a (a + Real.pi) := by
        ext s; simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩; constructor <;> linarith
        · intro ⟨hs1, hs2⟩; exact ⟨s - a, ⟨by linarith, by linarith⟩, by ring⟩
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun b _ => ((hasDerivAt_id' b).add_const a).hasDerivWithinAt)
        ((add_left_injective a).injOn)]
      simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner_s]
    have hmeas_ind : Measurable (fun p : ℝ × ℝ =>
        (Set.Ioo p.1 (p.1 + Real.pi)).indicator (fun s => K p.1 (s - p.1)) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + Real.pi} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
      have heq : (fun p : ℝ × ℝ =>
          (Set.Ioo p.1 (p.1 + Real.pi)).indicator (fun s => K p.1 (s - p.1)) p.2) =
          {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < p.1 + Real.pi}.indicator
            (fun p => K p.1 (p.2 - p.1)) := by
        ext ⟨a, s⟩; simp [Set.indicator]
      rw [heq]
      exact (hK_meas.comp
        (measurable_fst.prodMk (measurable_snd.sub measurable_fst))).indicator hset
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    have heq_ind : ∀ a : ℝ,
        (Set.Ioo a (a + Real.pi)).indicator (fun s => K a (s - a)) s =
          (Set.Ioo (s - Real.pi) s).indicator (fun a => K a (s - a)) a := by
      intro a
      by_cases h : a < s ∧ s < a + Real.pi
      · have h' : s - Real.pi < a ∧ a < s := ⟨by linarith, h.1⟩
        simp [Set.indicator, h, h']
      · have h' : ¬(s - Real.pi < a ∧ a < s) := fun ⟨h1, h2⟩ => h ⟨h2, by linarith⟩
        simp [Set.indicator, h, h']
    simp_rw [heq_ind]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Set.Ioo (s - Real.pi) s ∩ Set.Ioo (0 : ℝ) Real.pi =
        Set.Ioo (max 0 (s - Real.pi)) (min Real.pi s) := by
      ext a; simp only [Set.mem_inter_iff, Set.mem_Ioo, max_lt_iff, lt_min_iff]; tauto
    rw [hinter]
  rw [hstep2]
  have hstep3 :
      ∫⁻ s in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫⁻ a in Set.Ioo (max 0 (s - Real.pi)) (min Real.pi s), K a (s - a) =
      2 * ∫⁻ u in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ v in Set.Ioo (-min u (Real.pi - u)) (min u (Real.pi - u)), K (u + v) (u - v) := by
    have himg : (fun u : ℝ => 2 * u) '' Set.Ioo (0 : ℝ) Real.pi =
        Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      ext s; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; constructor <;> linarith
      · intro ⟨hs1, hs2⟩; exact ⟨s / 2, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u _ => (by simpa using ((hasDerivAt_id' u).const_mul (2 : ℝ)).hasDerivWithinAt))
      (fun _ _ _ _ h => by linarith)]
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [lintegral_const_mul' _ _ (by simp)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
    have himg_v : (fun v : ℝ => u + v) ''
        Set.Ioo (-min u (Real.pi - u)) (min u (Real.pi - u)) =
        Set.Ioo (max 0 (2 * u - Real.pi)) (min Real.pi (2 * u)) := by
      ext a; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
        rw [neg_lt, lt_min_iff] at hv1; rw [lt_min_iff] at hv2
        exact ⟨max_lt_iff.mpr ⟨by linarith, by linarith⟩, lt_min_iff.mpr ⟨by linarith, by linarith⟩⟩
      · intro ⟨ha1, ha2⟩
        rw [max_lt_iff] at ha1; rw [lt_min_iff] at ha2
        refine ⟨a - u, ⟨?_, ?_⟩, by ring⟩
        · rw [neg_lt, lt_min_iff]; constructor <;> linarith
        · rw [lt_min_iff]; constructor <;> linarith
    rw [← himg_v, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun v _ => (by simpa using ((hasDerivAt_id' v).const_add u).hasDerivWithinAt))
      (fun _ _ _ _ h => by linarith)]
    simp only [abs_one, ENNReal.ofReal_one, one_mul]
    exact setLIntegral_congr_fun measurableSet_Ioo fun v _ => by congr 1; ring
  rw [hstep3]
  have hK_symm_u : ∀ u v : ℝ, K (Real.pi - u + v) (Real.pi - u - v) = K (u + v) (u - v) := by
    intro u v; dsimp only [K]
    rw [show Real.pi - u + v = Real.pi - (u - v) by ring,
      show Real.pi - u - v = Real.pi - (u + v) by ring,
      Real.cos_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_sub, winF_even, winF_even]
    congr 1; ring
  have hK_symm_v : ∀ u v : ℝ, K (u + (-v)) (u - (-v)) = K (u + v) (u - v) := by
    intro u v; dsimp only [K]
    rw [show u + -v = u - v by ring, show u - -v = u + v by ring]; congr 1; ring
  have hsplit_u :
      ∫⁻ u in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ v in Set.Ioo (-min u (Real.pi - u)) (min u (Real.pi - u)), K (u + v) (u - v) =
      2 * ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ∫⁻ v in Set.Ioo (-u) u, K (u + v) (u - v) := by
    let g : ℝ → ℝ≥0∞ := fun u =>
      ∫⁻ v in Set.Ioo (-min u (Real.pi - u)) (min u (Real.pi - u)), K (u + v) (u - v)
    have hunion : (Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi) =ᵐ[volume]
        Set.Ioo (0 : ℝ) Real.pi := by
      have hdiff : Set.Ioo (0 : ℝ) Real.pi \
          (Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi) = {Real.pi / 2} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          by_cases hx : x < Real.pi / 2
          · exact (hnot (Or.inl ⟨h1, hx⟩)).elim
          · exact le_antisymm (not_lt.mp fun hgt => hnot (Or.inr ⟨hgt, h2⟩)) (not_lt.mp hx)
        · rintro rfl; exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
      have hsub : Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi ⊆
          Set.Ioo (0 : ℝ) Real.pi := by
        rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), ?_⟩
      rw [hdiff, measure_singleton]
    have hright : ∫⁻ u in Set.Ioo (Real.pi / 2) Real.pi, g u =
        ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), g u := by
      have himg : (fun u : ℝ => Real.pi - u) '' Set.Ioo (0 : ℝ) (Real.pi / 2) =
          Set.Ioo (Real.pi / 2) Real.pi := by
        ext x; simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
        · intro ⟨h1, h2⟩; exact ⟨Real.pi - x, ⟨by linarith, by linarith⟩, by ring⟩
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun u _ => (by simpa using ((hasDerivAt_id' u).const_sub Real.pi).hasDerivWithinAt))
        (fun _ _ _ _ h => by linarith)]
      simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      dsimp only [g]
      rw [show min (Real.pi - u) (Real.pi - (Real.pi - u)) = min u (Real.pi - u) by
        rw [sub_sub_cancel, min_comm]]
      exact setLIntegral_congr_fun measurableSet_Ioo fun v _ => hK_symm_u u v
    calc
      ∫⁻ u in Set.Ioo (0 : ℝ) Real.pi, g u
          = ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) Real.pi, g u :=
            (setLIntegral_congr hunion).symm
      _ = (∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), g u) +
          (∫⁻ u in Set.Ioo (Real.pi / 2) Real.pi, g u) :=
            lintegral_union measurableSet_Ioo
              (Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1])
      _ = 2 * ∫⁻ u in Set.Ioo (0 : ℝ) (Real.pi / 2), g u := by rw [hright, two_mul]
      _ = _ := by
            congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
            dsimp only [g]; rw [min_eq_left (by linarith [hu.2])]
  rw [hsplit_u]
  have hsplit_v : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫⁻ v in Set.Ioo (-u) u, K (u + v) (u - v) =
        2 * ∫⁻ v in Set.Ioo (0 : ℝ) u, K (u + v) (u - v) := by
    intro u hu
    have hunion : (Set.Ioo (-u) 0 ∪ Set.Ioo (0 : ℝ) u) =ᵐ[volume] Set.Ioo (-u) u := by
      have hdiff : Set.Ioo (-u) u \ (Set.Ioo (-u) 0 ∪ Set.Ioo (0 : ℝ) u) = {0} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          by_cases hx : x < 0
          · exact (hnot (Or.inl ⟨h1, hx⟩)).elim
          · exact le_antisymm (not_lt.mp fun hgt => hnot (Or.inr ⟨hgt, h2⟩)) (not_lt.mp hx)
        · rintro rfl; exact ⟨⟨by linarith [hu.1], hu.1⟩, by simp⟩
      have hsub : Set.Ioo (-u) 0 ∪ Set.Ioo (0 : ℝ) u ⊆ Set.Ioo (-u) u := by
        rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith [hu.1], by linarith [hu.1]⟩
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset (by simp), ?_⟩
      rw [hdiff, measure_singleton]
    have hleft : ∫⁻ v in Set.Ioo (-u) 0, K (u + v) (u - v) =
        ∫⁻ v in Set.Ioo (0 : ℝ) u, K (u + v) (u - v) := by
      have himg : (fun v : ℝ => -v) '' Set.Ioo (0 : ℝ) u = Set.Ioo (-u) 0 := by
        ext x; simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
        · intro ⟨h1, h2⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun v _ => (hasDerivAt_neg v).hasDerivWithinAt) (neg_injective.injOn)]
      simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
      exact setLIntegral_congr_fun measurableSet_Ioo fun v _ => hK_symm_v u v
    calc
      ∫⁻ v in Set.Ioo (-u) u, K (u + v) (u - v)
          = ∫⁻ v in Set.Ioo (-u) 0 ∪ Set.Ioo (0 : ℝ) u, K (u + v) (u - v) :=
            (setLIntegral_congr hunion).symm
      _ = (∫⁻ v in Set.Ioo (-u) 0, K (u + v) (u - v)) +
          (∫⁻ v in Set.Ioo (0 : ℝ) u, K (u + v) (u - v)) :=
            lintegral_union measurableSet_Ioo
              (Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1])
      _ = 2 * ∫⁻ v in Set.Ioo (0 : ℝ) u, K (u + v) (u - v) := by rw [hleft, two_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioo hsplit_v, lintegral_const_mul' _ _ (by simp)]
  have hinner_eq : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ∫⁻ v in Set.Ioo (0 : ℝ) u, K (u + v) (u - v) = ENNReal.ofReal (innerKernel u) := by
    intro u hu
    have hsu_pos : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hcongr_v : ∀ v ∈ Set.Ioo (0 : ℝ) u,
        K (u + v) (u - v) = ENNReal.ofReal
          ((Real.cos u - 3 / 10 * Real.cos (3 * u) +
            2 / 5 * Real.cos (3 * u) * Real.sin v ^ 2) ^ 2 *
            (Real.sin u ^ 2 - Real.sin v ^ 2) / Real.sin u ^ 2) := by
      intro v hv
      have hsv_pos : 0 < Real.sin v :=
        Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hu.2, hv.2, Real.pi_pos])
      dsimp only [K]
      rw [winF_cos (by linarith [hu.1, hv.1]) (by linarith [hu.2, hv.2]),
        winF_cos (by linarith [hv.2]) (by linarith [hu.2, hv.1, Real.pi_pos])]
      have hdiff_sin : Real.sin (u + v) - Real.sin (u - v) = 2 * Real.cos u * Real.sin v := by
        rw [Real.sin_add, Real.sin_sub]; ring
      have hdiff_sin3 : Real.sin (3 * (u + v)) - Real.sin (3 * (u - v)) =
          2 * Real.cos (3 * u) * Real.sin (3 * v) := by
        rw [show 3 * (u + v) = 3 * u + 3 * v by ring,
          show 3 * (u - v) = 3 * u - 3 * v by ring, Real.sin_add, Real.sin_sub]; ring
      have hdiff_cos : Real.cos (u + v) - Real.cos (u - v) = -2 * Real.sin u * Real.sin v := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have hprod_sin : Real.sin (u + v) * Real.sin (u - v) = Real.sin u ^ 2 - Real.sin v ^ 2 := by
        rw [Real.sin_add, Real.sin_sub]
        have hsc1 : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
        have hsc2 : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
        calc
          (Real.sin u * Real.cos v + Real.cos u * Real.sin v) *
              (Real.sin u * Real.cos v - Real.cos u * Real.sin v)
              = Real.sin u ^ 2 * Real.cos v ^ 2 - Real.cos u ^ 2 * Real.sin v ^ 2 := by ring
          _ = Real.sin u ^ 2 * (1 - Real.sin v ^ 2) -
              (1 - Real.sin u ^ 2) * Real.sin v ^ 2 := by rw [hsc1, hsc2]
          _ = Real.sin u ^ 2 - Real.sin v ^ 2 := by ring
      have hnum : (Real.sin (u + v) - 1 / 10 * Real.sin (3 * (u + v))) -
          (Real.sin (u - v) - 1 / 10 * Real.sin (3 * (u - v))) =
          2 * Real.sin v * (Real.cos u - 3 / 10 * Real.cos (3 * u) +
            2 / 5 * Real.cos (3 * u) * Real.sin v ^ 2) := by
        calc
          (Real.sin (u + v) - 1 / 10 * Real.sin (3 * (u + v))) -
              (Real.sin (u - v) - 1 / 10 * Real.sin (3 * (u - v)))
              = (Real.sin (u + v) - Real.sin (u - v)) -
                1 / 10 * (Real.sin (3 * (u + v)) - Real.sin (3 * (u - v))) := by ring
          _ = 2 * Real.cos u * Real.sin v -
                1 / 10 * (2 * Real.cos (3 * u) * (3 * Real.sin v - 4 * Real.sin v ^ 3)) := by
                rw [hdiff_sin, hdiff_sin3, Real.sin_three_mul]
          _ = _ := by ring
      congr 1
      have h1 : (Real.sin (u + v) - 1 / 10 * Real.sin (3 * (u + v)) -
          (Real.sin (u - v) - 1 / 10 * Real.sin (3 * (u - v)))) ^ 2 /
          (Real.cos (u + v) - Real.cos (u - v)) ^ 2 *
          Real.sin (u + v) * Real.sin (u - v) =
          (Real.sin (u + v) - 1 / 10 * Real.sin (3 * (u + v)) -
          (Real.sin (u - v) - 1 / 10 * Real.sin (3 * (u - v)))) ^ 2 /
          (Real.cos (u + v) - Real.cos (u - v)) ^ 2 *
          (Real.sin (u + v) * Real.sin (u - v)) := by ring
      rw [h1, hnum, hdiff_cos, hprod_sin]
      field_simp [ne_of_gt hsv_pos, ne_of_gt hsu_pos]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_v]
    have hcont_v : Continuous (fun v : ℝ =>
        (Real.cos u - 3 / 10 * Real.cos (3 * u) +
          2 / 5 * Real.cos (3 * u) * Real.sin v ^ 2) ^ 2 *
          (Real.sin u ^ 2 - Real.sin v ^ 2) / Real.sin u ^ 2) := by fun_prop
    have hint_v : IntegrableOn (fun v : ℝ =>
        (Real.cos u - 3 / 10 * Real.cos (3 * u) +
          2 / 5 * Real.cos (3 * u) * Real.sin v ^ 2) ^ 2 *
          (Real.sin u ^ 2 - Real.sin v ^ 2) / Real.sin u ^ 2) (Set.Ioo 0 u) volume :=
      (hcont_v.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hnonneg_v : ∀ᵐ v ∂(volume.restrict (Set.Ioo (0 : ℝ) u)),
        0 ≤ (Real.cos u - 3 / 10 * Real.cos (3 * u) +
          2 / 5 * Real.cos (3 * u) * Real.sin v ^ 2) ^ 2 *
          (Real.sin u ^ 2 - Real.sin v ^ 2) / Real.sin u ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      refine div_nonneg (mul_nonneg (sq_nonneg _) ?_) (sq_nonneg _)
      have hv_sin : 0 ≤ Real.sin v :=
        Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hv.1) (by linarith [hv.2, hu.2, Real.pi_pos])
      have hv_le : Real.sin v ≤ Real.sin u :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hv.1, Real.pi_pos])
          (le_of_lt hu.2) (le_of_lt hv.2)
      nlinarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_v hnonneg_v,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hu.1),
      intervalIntegral.integral_div, integral_inner_v_eq hu]
    congr 1
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (ne_of_gt hsu_pos))
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_eq, lintegral_innerKernel]
  have h8 : (2 : ℝ≥0∞) * (2 * (2 * ENNReal.ofReal (103 / 800 * Real.pi ^ 2 - 1423 / 1500))) =
      ENNReal.ofReal 8 * ENNReal.ofReal (103 / 800 * Real.pi ^ 2 - 1423 / 1500) := by
    rw [← mul_assoc, ← mul_assoc]; norm_num
  rw [h8, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  congr 1; ring

/-- Total Gagliardo `H^{1/2}` seminorm squared of `winF`:
`∫⁻ y, ∫⁻ z, (winF y - winF z)² / (y - z)² = 103 / 100 * π²`. -/
public theorem lintegral_total_gagliardo :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((winF y - winF z) ^ 2 / (y - z) ^ 2) =
      ENNReal.ofReal (103 / 100 * Real.pi ^ 2) := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun y z => ENNReal.ofReal ((winF y - winF z) ^ 2 / (y - z) ^ 2)
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact (((winF_continuous.comp continuous_fst).sub
      (winF_continuous.comp continuous_snd)).pow 2).measurable.div
      (((continuous_fst.sub continuous_snd).pow 2).measurable)
  have hsplit_inner : ∀ y : ℝ, ∫⁻ z : ℝ, F y z =
      (∫⁻ z in Set.Ioo (-1 : ℝ) 1, F y z) + ∫⁻ z in (Set.Ioo (-1 : ℝ) 1)ᶜ, F y z := fun y =>
    (lintegral_add_compl (F y) measurableSet_Ioo).symm
  have hsplit_outer : ∫⁻ y : ℝ, ∫⁻ z : ℝ, F y z =
      (∫⁻ y in Set.Ioo (-1 : ℝ) 1, ∫⁻ z : ℝ, F y z) +
      ∫⁻ y in (Set.Ioo (-1 : ℝ) 1)ᶜ, ∫⁻ z : ℝ, F y z :=
    (lintegral_add_compl (fun y => ∫⁻ z : ℝ, F y z) measurableSet_Ioo).symm
  rw [hsplit_outer]
  simp_rw [hsplit_inner]
  have hmeas_in : Measurable (fun y : ℝ => ∫⁻ z in Set.Ioo (-1 : ℝ) 1, F y z) :=
    hF_meas.lintegral_prod_right'
  rw [lintegral_add_left hmeas_in, lintegral_add_left hmeas_in]
  have h4 : ∫⁻ y in (Set.Ioo (-1 : ℝ) 1)ᶜ, ∫⁻ z in (Set.Ioo (-1 : ℝ) 1)ᶜ, F y z = 0 := by
    have hzero : ∀ y ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ, ∀ z ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ, F y z = 0 := by
      intro y hy z hz
      have hy1 : 1 ≤ |y| := by
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or] at hy
        rcases hy with h | h <;> rw [le_abs]
        · right; linarith
        · left; linarith
      have hz1 : 1 ≤ |z| := by
        rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or] at hz
        rcases hz with h | h <;> rw [le_abs]
        · right; linarith
        · left; linarith
      simp [F, winF_eq_zero_of_one_le_abs hy1, winF_eq_zero_of_one_le_abs hz1]
    have hinner0 : ∀ y ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ,
        ∫⁻ z in (Set.Ioo (-1 : ℝ) 1)ᶜ, F y z = 0 := fun y hy => by
      rw [setLIntegral_congr_fun measurableSet_Ioo.compl (hzero y hy)]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioo.compl hinner0]; simp
  have h3 : ∫⁻ y in (Set.Ioo (-1 : ℝ) 1)ᶜ, ∫⁻ z in Set.Ioo (-1 : ℝ) 1, F y z =
      ENNReal.ofReal (1423 / 375) := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hsymm : ∀ z y : ℝ, F y z = F z y := fun z y => by dsimp only [F]; congr 1; ring
    simp_rw [hsymm]
    exact lintegral_outer_gagliardo
  rw [lintegral_inner_gagliardo, lintegral_outer_gagliardo, h3, h4, add_zero]
  have hpos1 : 0 ≤ 103 / 100 * Real.pi ^ 2 - 2846 / 375 := by nlinarith [Real.pi_gt_three]
  rw [← ENNReal.ofReal_add hpos1 (by norm_num),
    ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  congr 1; ring

end WindowFunctionAndGagliardo

end Papers.arxiv_2406_03972
