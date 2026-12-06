module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2405_11084.StationaryPhaseChangeOfVars
import Papers.arxiv_2405_11084.StationaryPhaseProfiles

/-!
# Gonek's Stationary-Phase Oscillatory Integral

This module formalizes Lemma 2.8 of `arXiv:2405.11084v2`, due to
Gonek (1984, Lemmas 2 and 3): the uniform stationary-phase asymptotic estimate for
`∫_a^b exp(-i t log(t / (u e))) (t / (2π))^{σ - 1/2} (log(t / (2π)))^m dt` for
`10 a ≥ b > a ≥ 10`, `σ ∈ [1/10, 10]`, `m ∈ {0, 1}`, and `u > 0`.

## Main declarations

* `Papers.arxiv_2405_11084.gonek_stationary_phase_integral`:
  Gonek's stationary-phase oscillatory integral estimate.

## Source correspondence

All references are to `arXiv:2405.11084v2`:

* `\label{lem:gonekLem8}`: `gonek_stationary_phase_integral`.

## Formalization Notes

None.
-/


@[expose] public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral
open scoped Real

namespace Papers.arxiv_2405_11084

private lemma tendsto_intervalIntegral_of_bound {a b' B : ℝ} {g : ℝ → ℂ} {p q : ℕ → ℝ} {p₀ q₀ : ℝ}
    (hint : MeasureTheory.IntegrableOn g (Icc a b') volume) (hB : 0 ≤ B)
    (hbd : ∀ t ∈ Icc a b', ‖g t‖ ≤ B)
    (hp_mem : ∀ n : ℕ, a ≤ p n ∧ p n ≤ q n ∧ q n ≤ b')
    (hp₀ : a ≤ p₀ ∧ p₀ ≤ q₀ ∧ q₀ ≤ b')
    (hp_lim : Tendsto p atTop (𝓝 p₀)) (hq_lim : Tendsto q atTop (𝓝 q₀))
    (hmono_p : ∀ n : ℕ, p₀ ≤ p n) (hmono_q : ∀ n : ℕ, q n ≤ q₀) :
    Tendsto (fun n : ℕ ↦ ∫ t in (p n)..(q n), g t) atTop (𝓝 (∫ t in p₀..q₀, g t)) := by
  have h1 : (fun n : ℕ ↦ ∫ t in (p n)..(q n), g t) =
      fun n : ℕ ↦ ∫ t in Ioc (p n) (q n), g t :=
    funext fun n ↦ intervalIntegral.integral_of_le (hp_mem n).2.1
  rw [h1, intervalIntegral.integral_of_le hp₀.2.1]
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := (Ioc p₀ q₀).indicator (fun _ ↦ B)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦
      (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
        (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (hp_mem n).1
          (hp_mem n).2.2))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun t ↦ ?_
    by_cases ht : t ∈ Ioc (p n) (q n)
    · have ht₀ : t ∈ Ioc p₀ q₀ := ⟨(hmono_p n).trans_lt ht.1, ht.2.trans (hmono_q n)⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht₀]
      exact hbd t ⟨hp₀.1.trans ht₀.1.le, ht₀.2.trans hp₀.2.2⟩
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hB) t
  · exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  · have hne_q0 : ∀ᵐ t : ℝ ∂volume, t ≠ q₀ := by rw [ae_iff]; simp
    filter_upwards [hne_q0] with t ht_ne
    by_cases ht : t ∈ Ioc p₀ q₀
    · rw [Set.indicator_of_mem ht]
      have ht_lt : t < q₀ := lt_of_le_of_ne ht.2 ht_ne
      have hev : ∀ᶠ n in atTop, t ∈ Ioc (p n) (q n) := by
        filter_upwards [hp_lim.eventually (Iio_mem_nhds ht.1),
          hq_lim.eventually (Ioi_mem_nhds ht_lt)] with n hpn hqn
        exact ⟨hpn, hqn.le⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn; rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem ht]
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only
      rw [Set.indicator_of_notMem (s := Ioc (p n) (q n))
        fun (h : t ∈ Ioc (p n) (q n)) ↦ ht ⟨(hmono_p n).trans_lt h.1, h.2.trans (hmono_q n)⟩]

private lemma norm_integral_gonekPhase_cov_sub {a u b' : ℝ}
    (ha : 10 ≤ a) (hau : a < u) (hu2 : u ≤ 20 * a) (hub' : u ≤ b') (hb'u : b' ≤ 2 * u) :
    ‖(∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
        ∫ η in (Real.sqrt u * signedSqrtProfile (a / u))..
          (Real.sqrt u * signedSqrtProfile (b' / u)),
          ((Real.sqrt (2 * u) : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) *
            Complex.exp (-I * (η : ℂ) ^ 2)‖ ≤ 2 * (10 : ℝ) ^ 19 := by
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  have hsqrtu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsqrtu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  let f : ℝ → ℝ := fun t ↦ Real.sqrt u * signedSqrtProfile (t / u)
  let f' : ℝ → ℝ := fun t ↦ (Real.sqrt u)⁻¹ / profileWeight (t / u)
  have hr_mem : ∀ {t : ℝ}, a ≤ t → t ≤ b' → t / u ∈ Icc (1 / 20 : ℝ) 2 := fun hat htb' ↦
    ⟨(le_div_iff₀ hu0).mpr (by linarith), (div_le_iff₀ hu0).mpr (by linarith)⟩
  have hdiv_cont : Continuous (fun t : ℝ ↦ t / u) := continuous_id.div_const u
  have hf_cont : ContinuousOn f (Icc a b') :=
    continuousOn_const.mul (continuousOn_signedSqrtProfile.comp hdiv_cont.continuousOn
      fun t ht ↦ hr_mem ht.1 ht.2)
  have hf_deriv : ∀ {t : ℝ}, a ≤ t → t ≤ b' → t ≠ u → HasDerivAt f (f' t) t := by
    intro t hat htb' htu
    have hr := hr_mem hat htb'
    have hr_ne : t / u ≠ 1 := fun h ↦ htu (by rw [div_eq_iff hu0.ne', one_mul] at h; exact h)
    have hd0 :=
      (hasDerivAt_signedSqrtProfile hr.1 hr.2 hr_ne).comp t ((hasDerivAt_id t).div_const u)
    refine ((hd0.const_mul (Real.sqrt u)).congr_deriv ?_)
    dsimp [f']; rw [profileWeight_def (t / u), ite_eq_right hr_ne]
    rw [one_div]
    calc Real.sqrt u * (Real.log (t / u) / (2 * signedSqrtProfile (t / u)) * u⁻¹)
        = Real.sqrt u * (Real.log (t / u) * (2 * signedSqrtProfile (t / u))⁻¹ *
            (Real.sqrt u ^ 2)⁻¹) := by rw [hsqrtu_sq, div_eq_mul_inv]
      _ = (Real.sqrt u)⁻¹ / (2 * signedSqrtProfile (t / u) / Real.log (t / u)) := by
          field_simp [hsqrtu.ne', hr_ne]
  have hf'_nn : ∀ {t : ℝ}, a ≤ t → t ≤ b' → 0 ≤ f' t := fun hat htb' ↦ by
    dsimp [f']; have := (profileWeight_bounds (hr_mem hat htb').1 (hr_mem hat htb').2).1; positivity
  have hf'_le : ∀ {t : ℝ}, a ≤ t → t ≤ b' → f' t ≤ 20 * (Real.sqrt u)⁻¹ := fun hat htb' ↦ by
    dsimp [f']
    have hw := (profileWeight_bounds (hr_mem hat htb').1 (hr_mem hat htb').2).1
    rw [div_eq_mul_inv, mul_comm, show (20 : ℝ) = (1 / 20 : ℝ)⁻¹ by norm_num]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hw) (inv_nonneg.mpr hsqrtu.le)
  have hphase_eq : ∀ {t : ℝ}, a ≤ t → t ≤ b' →
      Complex.exp (I * (gonekPhase u t : ℂ)) =
        Complex.exp ((u : ℂ) * I) * Complex.exp (-I * (f t : ℂ) ^ 2) := by
    intro t hat htb'
    have hr := hr_mem hat htb'
    have hsq : f t ^ 2 = t * Real.log (t / u) - t + u := by
      dsimp [f]; rw [mul_pow, hsqrtu_sq, signedSqrtProfile_sq hr.1 hr.2, phaseProfile_def]
      field_simp [hu0.ne']
    rw [← Complex.exp_add]; congr 1
    have hre : (u : ℂ) * I + -I * (f t : ℂ) ^ 2 = ((u - f t ^ 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [hre, mul_comm I, show u - f t ^ 2 = gonekPhase u t by dsimp [gonekPhase]; linarith]
  have hdecomp : ∀ {t : ℝ}, a ≤ t → t ≤ b' → t ≠ u →
      Complex.exp (I * (gonekPhase u t : ℂ)) =
        f' t • (((Real.sqrt (2 * u) : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) *
          Complex.exp (-I * (f t : ℂ) ^ 2)) +
        ((profileQuotient (t / u) : ℝ) : ℂ) *
          (((f' t * f t : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) *
            Complex.exp (-I * (f t : ℂ) ^ 2)) := by
    intro t hat htb' htu
    have hr := hr_mem hat htb'
    have hr_ne : t / u ≠ 1 := fun h ↦ htu (by rw [div_eq_iff hu0.ne', one_mul] at h; exact h)
    have hs_ne : signedSqrtProfile (t / u) ≠ 0 := fun h ↦ by
      have hsq := signedSqrtProfile_sq hr.1 hr.2; rw [h, zero_pow two_ne_zero] at hsq
      linarith [phaseProfile_pos_of_ne_one (div_pos (by linarith) hu0) hr_ne]
    have hw_ne : profileWeight (t / u) ≠ 0 := by linarith [(profileWeight_bounds hr.1 hr.2).1]
    have hsqrt2 : Real.sqrt (2 * u) = Real.sqrt u * Real.sqrt 2 := by
      rw [mul_comm 2 u, Real.sqrt_mul hu0.le]
    have hcoeff : f' t * Real.sqrt (2 * u) +
        profileQuotient (t / u) * (f' t * f t) = 1 := by
      dsimp [f', f]; rw [profileQuotient_def (t / u), ite_eq_right hr_ne, hsqrt2]
      field_simp [hsqrtu.ne', hw_ne, hs_ne]; ring
    rw [hphase_eq hat htb', Complex.real_smul, ← mul_one (Complex.exp ((u : ℂ) * I) *
      Complex.exp (-I * (f t : ℂ) ^ 2)), ← Complex.ofReal_one, ← hcoeff]
    push_cast; ring
  let g : ℝ → ℂ := fun η ↦ ((Real.sqrt (2 * u) : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) *
    Complex.exp (-I * (η : ℂ) ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hint_t : ContinuousOn (fun t : ℝ ↦ Complex.exp (I * (gonekPhase u t : ℂ))) (Icc a b') :=
    continuousOn_exp_gonekPhase hu0 ha0
  let rem : ℝ → ℂ := fun t ↦ ((profileQuotient (t / u) : ℝ) : ℂ) *
    (((f' t * f t : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) * Complex.exp (-I * (f t : ℂ) ^ 2))
  have hrem_bd : ∀ t ∈ Icc a b', ‖rem t‖ ≤ 25620000 := by
    intro t ht
    have hr := hr_mem ht.1 ht.2
    have hft_abs : |f t| ≤ 10 * Real.sqrt u := by
      dsimp [f]; rw [abs_mul, abs_of_pos hsqrtu]
      have hs := (signedSqrtProfile_bounds hr.1 hr.2).2
      have hru : |t / u - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
      nlinarith
    dsimp [rem]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf'_nn ht.1 ht.2),
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show -I * (f t : ℂ) ^ 2 = ((-(f t ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    calc |profileQuotient (t / u)| * (f' t * |f t|)
        ≤ 128100 * ((20 * (Real.sqrt u)⁻¹) * (10 * Real.sqrt u)) :=
          mul_le_mul (profileQuotient_bound hr.1 hr.2)
            (mul_le_mul (hf'_le ht.1 ht.2) hft_abs (abs_nonneg _) (by positivity))
            (mul_nonneg (hf'_nn ht.1 ht.2) (abs_nonneg _)) (by positivity : 0 ≤ (128100 : ℝ))
      _ = 25620000 := by field_simp [hsqrtu.ne']; ring
  have hne_off : ∀ t ∈ Icc a b' \ {u}, t / u ≠ 1 := fun t ht h ↦
    ht.2 (by rw [div_eq_iff hu0.ne', one_mul] at h; exact h)
  have hw_cont_off : ContinuousOn (fun t : ℝ ↦ profileWeight (t / u)) (Icc a b' \ {u}) := by
    refine ContinuousOn.congr ?_ (fun t ht ↦ by
      rw [profileWeight_def (t / u), ite_eq_right (hne_off t ht)])
    refine (continuousOn_const.mul (continuousOn_signedSqrtProfile.comp hdiv_cont.continuousOn
      fun t (ht : t ∈ Icc a b' \ {u}) ↦ hr_mem ht.1.1 ht.1.2)).div
      (Real.continuousOn_log.comp hdiv_cont.continuousOn fun t (ht : t ∈ Icc a b' \ {u}) ↦
        (div_pos (by linarith [ht.1.1]) hu0).ne') fun t ht h0 ↦ ?_
    have htu_pos : 0 < t / u := div_pos (by linarith [ht.1.1]) hu0
    exact hne_off t ht (((Real.log_eq_zero.mp h0).resolve_left htu_pos.ne').resolve_right
      (by linarith))
  have hf'_cont_off : ContinuousOn f' (Icc a b' \ {u}) :=
    continuousOn_const.div hw_cont_off fun t ht h0 ↦ by
      have := (profileWeight_bounds (hr_mem ht.1.1 ht.1.2).1 (hr_mem ht.1.1 ht.1.2).2).1; linarith
  have hrem_cont_off : ContinuousOn rem (Icc a b' \ {u}) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_profileQuotient_off_one.comp hdiv_cont.continuousOn
        fun t (ht : t ∈ Icc a b' \ {u}) ↦ ⟨hr_mem ht.1.1 ht.1.2, hne_off t ht⟩)).mul
      (((Complex.continuous_ofReal.comp_continuousOn
        (hf'_cont_off.mul (hf_cont.mono Set.sdiff_subset))).mul continuousOn_const).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((Complex.continuous_ofReal.comp_continuousOn (hf_cont.mono Set.sdiff_subset)).pow 2))))
  have hrem_int_Icc : MeasureTheory.IntegrableOn rem (Icc a b') volume := by
    have hmeas : AEStronglyMeasurable rem (volume.restrict (Icc a b')) := by
      rw [← Measure.restrict_congr_set (MeasureTheory.sdiff_null_ae_eq_self (measure_singleton u))]
      exact hrem_cont_off.aestronglyMeasurable (measurableSet_Icc.diff (measurableSet_singleton u))
    refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hmeas 25620000 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hrem_bd t ht
  have hibp_rem : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ b' → u ∉ Icc p q →
      ‖∫ t in p..q, rem t‖ ≤ (10 : ℝ) ^ 19 := by
    intro p q hap hpq hqb' hu_out
    have hno_u : ∀ t ∈ Icc p q, t ≠ u := fun t ht htu ↦ hu_out (htu ▸ ht)
    have hr_ne : ∀ t ∈ Icc p q, t / u ≠ 1 := fun t ht h ↦
      hno_u t ht (by rw [div_eq_iff hu0.ne', one_mul] at h; exact h)
    let U : ℝ → ℂ := fun t ↦ (profileQuotient (t / u) : ℂ)
    let U' : ℝ → ℂ := fun t ↦ ((u⁻¹ * profileQuotientDeriv (t / u) : ℝ) : ℂ)
    let V : ℝ → ℂ := fun t ↦ (I / 2) * Complex.exp ((u : ℂ) * I) * Complex.exp (-I * (f t : ℂ) ^ 2)
    let V' : ℝ → ℂ := fun t ↦
      (((f' t * f t : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) * Complex.exp (-I * (f t : ℂ) ^ 2))
    have hU_hd : ∀ t ∈ Icc p q, HasDerivAt U (U' t) t := fun t ht ↦ by
      have hr := hr_mem (hap.trans ht.1) (ht.2.trans hqb')
      have hd1 := (hasDerivAt_profileQuotient_and_bound hr.1 hr.2 (hr_ne t ht)).1
      refine ((hd1.comp t ((hasDerivAt_id t).div_const u)).congr_deriv ?_).ofReal_comp
      ring
    have hU'_cont : ContinuousOn U' (Icc p q) := by
      refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
      refine ContinuousOn.comp (fun r (hr : r ∈ {r : ℝ | r ∈ Icc (1 / 20 : ℝ) 2 ∧ r ≠ 1}) ↦
        (hasDerivAt_profileQuotient_and_bound hr.1.1 hr.1.2 hr.2).2.1.continuousWithinAt)
        hdiv_cont.continuousOn fun t ht ↦ ⟨hr_mem (hap.trans ht.1) (ht.2.trans hqb'), hr_ne t ht⟩
    have hV_hd : ∀ t ∈ Icc p q, HasDerivAt V (V' t) t := fun t ht ↦ by
      have hfd := hf_deriv (hap.trans ht.1) (ht.2.trans hqb') (hno_u t ht)
      have h1 := ((hfd.ofReal_comp.pow 2).const_mul (-I)).cexp.const_mul
        ((I / 2) * Complex.exp ((u : ℂ) * I))
      refine h1.congr_deriv ?_
      dsimp [V']; push_cast
      calc (I / 2) * Complex.exp ((u : ℂ) * I) *
            (Complex.exp (-I * (f t : ℂ) ^ 2) * (-I * (2 * (f t : ℂ) ^ 1 * (f' t : ℂ))))
          = (-(I * I)) * (((f' t : ℂ) * (f t : ℂ)) * Complex.exp ((u : ℂ) * I) *
              Complex.exp (-I * (f t : ℂ) ^ 2)) := by ring
        _ = ((f' t : ℂ) * (f t : ℂ)) * Complex.exp ((u : ℂ) * I) *
              Complex.exp (-I * (f t : ℂ) ^ 2) := by rw [I_mul_I, neg_neg, one_mul]
    have hV'_cont : ContinuousOn V' (Icc p q) := by
      have hsub_off : Icc p q ⊆ Icc a b' \ {u} := fun t ht ↦
        ⟨⟨hap.trans ht.1, ht.2.trans hqb'⟩, hno_u t ht⟩
      exact ((Complex.continuous_ofReal.comp_continuousOn
        ((hf'_cont_off.mono hsub_off).mul (hf_cont.mono (Icc_subset_Icc hap hqb')))).mul
        continuousOn_const).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((Complex.continuous_ofReal.comp_continuousOn
            (hf_cont.mono (Icc_subset_Icc hap hqb'))).pow 2)))
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hpq] at ht; exact (hU_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hpq] at ht; exact (hV_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [min_eq_left hpq, max_eq_right hpq] at ht; exact hU_hd t (Ioo_subset_Icc_self ht))
      (fun t ht ↦ by
        rw [min_eq_left hpq, max_eq_right hpq] at ht; exact hV_hd t (Ioo_subset_Icc_self ht))
      (hU'_cont.intervalIntegrable_of_Icc hpq) (hV'_cont.intervalIntegrable_of_Icc hpq)
    have hrem_eq : ∫ t in p..q, rem t = (U q * V q - U p * V p) - ∫ t in p..q, U' t * V t := by
      have hcongr : ∫ t in p..q, rem t = ∫ t in p..q, U t * V' t := rfl
      have hadd := intervalIntegral.integral_add (μ := volume)
        ((hU'_cont.mul fun t ht ↦
          (hV_hd t ht).continuousAt.continuousWithinAt).intervalIntegrable_of_Icc hpq)
        (((show ContinuousOn U (Icc p q) from fun t ht ↦
          (hU_hd t ht).continuousAt.continuousWithinAt).mul hV'_cont).intervalIntegrable_of_Icc
          hpq)
      simp only [Pi.mul_apply] at hadd
      rw [hcongr, ← hibp, hadd]; ring
    have hV_norm : ∀ t : ℝ, ‖V t‖ = 1 / 2 := fun t ↦ by
      dsimp [V]
      rw [norm_mul, norm_mul, norm_div, norm_I,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg zero_le_two,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show -I * (f t : ℂ) ^ 2 = ((-(f t ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hU_norm : ∀ t ∈ Icc p q, ‖U t‖ ≤ 128100 := fun t ht ↦ by
      dsimp [U]; rw [Complex.norm_real, Real.norm_eq_abs]
      exact profileQuotient_bound (hr_mem (hap.trans ht.1) (ht.2.trans hqb')).1
        (hr_mem (hap.trans ht.1) (ht.2.trans hqb')).2
    have hU'V_norm : ∀ t ∈ Icc p q, ‖U' t * V t‖ ≤ u⁻¹ * (10 : ℝ) ^ 18 * (1 / 2) := fun t ht ↦ by
      rw [norm_mul, hV_norm]; dsimp [U']
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu0)]
      have hr := hr_mem (hap.trans ht.1) (ht.2.trans hqb')
      have hbd := (hasDerivAt_profileQuotient_and_bound hr.1 hr.2 (hr_ne t ht)).2.2
      gcongr
    have hint_U'V : ‖∫ t in p..q, U' t * V t‖ ≤ (u⁻¹ * (10 : ℝ) ^ 18 * (1 / 2)) * (q - p) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := u⁻¹ * (10 : ℝ) ^ 18 * (1 / 2)) (f := fun t ↦ U' t * V t) (a := p) (b := q)
        fun t ht ↦ by
          rw [Set.uIoc_of_le hpq] at ht; exact hU'V_norm t (Set.Ioc_subset_Icc_self ht)
      rwa [abs_of_nonneg (sub_nonneg.mpr hpq)] at hb
    rw [hrem_eq]
    have htri : ‖U q * V q - U p * V p - ∫ t in p..q, U' t * V t‖ ≤
        ‖U q * V q‖ + ‖U p * V p‖ + (u⁻¹ * (10 : ℝ) ^ 18 * (1 / 2)) * (q - p) :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hint_U'V)
    rw [norm_mul (U q) (V q), norm_mul (U p) (V p), hV_norm, hV_norm] at htri
    have hUq := hU_norm q (right_mem_Icc.mpr hpq)
    have hUp := hU_norm p (left_mem_Icc.mpr hpq)
    have hprod_le : (u⁻¹ * (10 : ℝ) ^ 18 * (1 / 2)) * (q - p) ≤ (10 : ℝ) ^ 18 := by
      calc (u⁻¹ * (10 : ℝ) ^ 18 * (1 / 2)) * (q - p)
          ≤ (u⁻¹ * (10 : ℝ) ^ 18 * (1 / 2)) * (2 * u) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (10 : ℝ) ^ 18 := by field_simp [hu0.ne']
    linarith [htri, hUq, hUp, hprod_le]
  have hpiece_eq : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ b' → u ∉ Ioo p q →
      (∫ t in p..q, Complex.exp (I * (gonekPhase u t : ℂ))) - ∫ η in f p..f q, g η =
        ∫ t in p..q, rem t := by
    intro p q hap hpq hqb' hu_out
    have hno_u : ∀ {t : ℝ}, t ∈ Ioo p q → t ≠ u := fun ht htu ↦ hu_out (htu ▸ ht)
    have hrem_pq : IntervalIntegrable rem volume p q :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr
        (hrem_int_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hap hqb')))
    have hcov : (∫ t in p..q, f' t • g (f t)) = ∫ η in f p..f q, g η :=
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
        (by rw [Set.uIcc_of_le hpq]; exact hf_cont.mono (Icc_subset_Icc hap hqb'))
        (fun t ht ↦ by
          rw [min_eq_left hpq, max_eq_right hpq] at ht
          exact hf_deriv (hap.trans ht.1.le) (ht.2.le.trans hqb') (hno_u ht))
        (fun t ht ↦ by
          rw [min_eq_left hpq, max_eq_right hpq] at ht
          exact hf'_nn (hap.trans ht.1.le) (ht.2.le.trans hqb'))
    have hlhs_int : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (I * (gonekPhase u t : ℂ)))
        volume p q := (hint_t.mono (Icc_subset_Icc hap hqb')).intervalIntegrable_of_Icc hpq
    have hfg_int : IntervalIntegrable (fun t : ℝ ↦ f' t • g (f t)) volume p q := by
      refine (hlhs_int.sub hrem_pq).congr_ae ?_
      rw [Set.uIoc_of_le hpq]
      change ∀ᵐ t ∂volume.restrict (Ioc p q), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [MeasureTheory.Ioo_ae_eq_Ioc] with t ht_eq ht_ioc
      have ht_ioo : t ∈ Ioo p q := ht_eq.mpr ht_ioc
      exact sub_eq_iff_eq_add.mpr (hdecomp (hap.trans ht_ioo.1.le) (ht_ioo.2.le.trans hqb')
        (hno_u ht_ioo))
    rw [← hcov, ← intervalIntegral.integral_sub hlhs_int hfg_int]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hpq]
    filter_upwards [MeasureTheory.Ioo_ae_eq_Ioc] with t ht_eq ht_ioc
    have ht_ioo : t ∈ Ioo p q := ht_eq.mpr ht_ioc
    exact sub_eq_of_eq_add ((hdecomp (hap.trans ht_ioo.1.le) (ht_ioo.2.le.trans hqb')
      (hno_u ht_ioo)).trans (add_comm _ _))
  have hrem_left : ‖∫ t in a..u, rem t‖ ≤ (10 : ℝ) ^ 19 := by
    let x : ℕ → ℝ := fun n ↦ u - (u - a) / (n + 2 : ℝ)
    have hx_mem : ∀ n : ℕ, a ≤ x n ∧ x n < u := fun n ↦ by
      have : 0 < (u - a) / (n + 2 : ℝ) := by positivity
      have : (u - a) / (n + 2 : ℝ) ≤ u - a :=
        div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [x]; constructor <;> linarith
    have hx_tendsto : Tendsto x atTop (𝓝 u) := by
      simpa [x] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    have hlim := (tendsto_intervalIntegral_of_bound hrem_int_Icc (by norm_num) hrem_bd
      (fun n ↦ ⟨le_rfl, (hx_mem n).1, (hx_mem n).2.le.trans hub'⟩) ⟨le_rfl, hau.le, hub'⟩
      tendsto_const_nhds hx_tendsto (fun _ ↦ le_rfl) (fun n ↦ (hx_mem n).2.le)).norm
    exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Filter.Eventually.of_forall fun n ↦
      hibp_rem le_rfl (hx_mem n).1 ((hx_mem n).2.le.trans hub') fun hu_in ↦
        not_le_of_gt (hx_mem n).2 hu_in.2)
  have hrem_right : ‖∫ t in u..b', rem t‖ ≤ (10 : ℝ) ^ 19 := by
    rcases eq_or_lt_of_le hub' with h_eq | hub'_lt
    · rw [← h_eq, intervalIntegral.integral_same, norm_zero]; positivity
    · let y : ℕ → ℝ := fun n ↦ u + (b' - u) / (n + 2 : ℝ)
      have hy_mem : ∀ n : ℕ, u < y n ∧ y n ≤ b' := fun n ↦ by
        have : 0 < (b' - u) / (n + 2 : ℝ) := by positivity
        have : (b' - u) / (n + 2 : ℝ) ≤ b' - u :=
          div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        dsimp [y]; constructor <;> linarith
      have hy_tendsto : Tendsto y atTop (𝓝 u) := by
        simpa [y] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
      have hlim := (tendsto_intervalIntegral_of_bound hrem_int_Icc (by norm_num) hrem_bd
        (fun n ↦ ⟨hau.le.trans (hy_mem n).1.le, (hy_mem n).2, le_rfl⟩) ⟨hau.le, hub', le_rfl⟩
        hy_tendsto tendsto_const_nhds (fun n ↦ (hy_mem n).1.le) (fun _ ↦ le_rfl)).norm
      exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Filter.Eventually.of_forall fun n ↦
        hibp_rem (hau.le.trans (hy_mem n).1.le) (hy_mem n).2 le_rfl fun hu_in ↦
          not_le_of_gt (hy_mem n).1 hu_in.1)
  have ht_split : ∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ)) =
      (∫ t in a..u, Complex.exp (I * (gonekPhase u t : ℂ))) +
        ∫ t in u..b', Complex.exp (I * (gonekPhase u t : ℂ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hint_t.mono (Icc_subset_Icc_right hub')).intervalIntegrable_of_Icc hau.le)
      ((hint_t.mono (Icc_subset_Icc_left hau.le)).intervalIntegrable_of_Icc hub')).symm
  have hg_split : ∫ η in f a..f b', g η =
      (∫ η in f a..f u, g η) + ∫ η in f u..f b', g η :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (f a) (f u)) (hg_cont.intervalIntegrable (f u) (f b'))).symm
  change ‖(∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) - ∫ η in f a..f b', g η‖ ≤ _
  rw [ht_split, hg_split,
    show (∫ t in a..u, Complex.exp (I * (gonekPhase u t : ℂ))) +
        (∫ t in u..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
        ((∫ η in f a..f u, g η) + ∫ η in f u..f b', g η) =
      ((∫ t in a..u, Complex.exp (I * (gonekPhase u t : ℂ))) - ∫ η in f a..f u, g η) +
        ((∫ t in u..b', Complex.exp (I * (gonekPhase u t : ℂ))) - ∫ η in f u..f b', g η) by ring,
    hpiece_eq le_rfl hau.le hub' (fun h ↦ h.2.ne rfl),
    hpiece_eq hau.le hub' le_rfl (fun h ↦ h.1.ne rfl)]
  exact (norm_add_le _ _).trans (by linarith [hrem_left, hrem_right])

private lemma integral_exp_gonekPhase_inner_bound {a u b b' : ℝ}
    (ha : 10 ≤ a) (hau : a < u) (hub' : u ≤ b') (hb'u : b' ≤ 2 * u)
    (hb'b : b' ≤ b) (hba : b ≤ 10 * a) (hb'def : b' = min b (2 * u)) :
    ‖(∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
        ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
          Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)‖ ≤
      (10 : ℝ) ^ 20 * (1 + a / (|a - u| + a ^ (1 / 2 : ℝ)) + b / (|b - u| + b ^ (1 / 2 : ℝ))) := by
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  have hb0 : 0 < b := by linarith
  have hsqrtu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsqrtu_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  let f : ℝ → ℝ := fun t ↦ Real.sqrt u * signedSqrtProfile (t / u)
  have hfa_nonpos : f a ≤ 0 := by
    dsimp [f]; rw [signedSqrtProfile_def, ite_eq_right (not_le.mpr ((div_lt_one hu0).mpr hau))]
    nlinarith [Real.sqrt_nonneg (phaseProfile (a / u))]
  have hfb'_nonneg : 0 ≤ f b' := by
    dsimp [f]; rw [signedSqrtProfile_def, ite_eq_left ((one_le_div hu0).mpr hub')]
    exact mul_nonneg hsqrtu.le (Real.sqrt_nonneg _)
  have hfull_cov := norm_integral_gonekPhase_cov_sub ha hau (by linarith) hub' hb'u
  let g : ℝ → ℂ := fun η ↦ ((Real.sqrt (2 * u) : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) *
    Complex.exp (-I * (η : ℂ) ^ 2)
  have hg_main : ‖(∫ η in f a..f b', g η) -
      ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
        Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)‖ ≤
      Real.sqrt (2 * u) * (4 / (-f a + 1) + 4 / (f b' + 1)) := by
    have h1 : ∫ η in f a..f b', g η = ((Real.sqrt (2 * u) : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) *
        ((∫ η in (0 : ℝ)..(-f a), Complex.exp (-I * (η : ℂ) ^ 2)) +
          ∫ η in (0 : ℝ)..(f b'), Complex.exp (-I * (η : ℂ) ^ 2)) := by
      have hneg_int : ∫ η in (f a)..0, Complex.exp (-I * (η : ℂ) ^ 2) =
          ∫ η in (0 : ℝ)..(-f a), Complex.exp (-I * (η : ℂ) ^ 2) := by
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun η : ℝ ↦ Complex.exp (-I * (η : ℂ) ^ 2)) (a := 0) (b := -f a)
        simp only [ofReal_neg, neg_sq, neg_zero, neg_neg] at hcomp; exact hcomp.symm
      dsimp [g]
      rw [intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals
          (Continuous.intervalIntegrable (by fun_prop) (f a) 0)
          (Continuous.intervalIntegrable (by fun_prop) 0 (f b')), hneg_int]
    have h2 : ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
        Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I) =
        ((Real.sqrt (2 * u) : ℝ) : ℂ) * Complex.exp ((u : ℂ) * I) *
          (fresnelNegLimit + fresnelNegLimit) := by
      rw [fresnelNegLimit_eq,
        show Real.sqrt (2 * Real.pi * u) = Real.sqrt (2 * u) * Real.sqrt Real.pi by
          rw [show 2 * Real.pi * u = (2 * u) * Real.pi by ring, Real.sqrt_mul (by positivity)],
        show ((u - Real.pi / 4 : ℝ) : ℂ) * I = (u : ℂ) * I + -(Real.pi : ℂ) * I / 4 by
          push_cast; ring, Complex.exp_add]
      push_cast; ring
    rw [h1, h2, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one,
      show (∫ η in (0 : ℝ)..(-f a), Complex.exp (-I * (η : ℂ) ^ 2)) +
          (∫ η in (0 : ℝ)..(f b'), Complex.exp (-I * (η : ℂ) ^ 2)) -
          (fresnelNegLimit + fresnelNegLimit) =
        ((∫ η in (0 : ℝ)..(-f a), Complex.exp (-I * (η : ℂ) ^ 2)) - fresnelNegLimit) +
          ((∫ η in (0 : ℝ)..(f b'), Complex.exp (-I * (η : ℂ) ^ 2)) - fresnelNegLimit) by ring]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (norm_integral_exp_neg_I_sq_sub_fresnelNegLimit_le (neg_nonneg.mpr hfa_nonpos))
      (norm_integral_exp_neg_I_sq_sub_fresnelNegLimit_le hfb'_nonneg))) (Real.sqrt_nonneg _)
  have hsq2 : Real.sqrt (2 * u) ≤ 2 * Real.sqrt u := by
    rw [Real.sqrt_mul zero_le_two]
    nlinarith [(Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (2 : ℝ) ≤ 2 ^ 2)]
  have hf_side_lo : ∀ {t : ℝ}, a ≤ t → t ≤ b' → |t - u| ≤ 2 * Real.sqrt u * |f t| := by
    intro t hat htb'
    dsimp [f]; rw [abs_mul, abs_of_pos hsqrtu]
    have hs := (signedSqrtProfile_bounds (r := t / u)
      ((le_div_iff₀ hu0).mpr (by linarith [hat, hub', hb'b, hba]))
      ((div_le_iff₀ hu0).mpr (by linarith [htb', hb'u]))).1
    have heq : |t / u - 1| = |t - u| / Real.sqrt u ^ 2 := by
      rw [show t / u - 1 = (t - u) / u by field_simp [hu0.ne'], abs_div, abs_of_pos hu0, hsqrtu_sq]
    rw [heq] at hs
    have h1 :
        Real.sqrt u * ((1 / 2) * (|t - u| / Real.sqrt u ^ 2)) = |t - u| / (2 * Real.sqrt u) := by
      field_simp [hsqrtu.ne']
    have h2 : |t - u| / (2 * Real.sqrt u) ≤ Real.sqrt u * |signedSqrtProfile (t / u)| := by
      linarith [mul_le_mul_of_nonneg_left hs hsqrtu.le]
    rw [div_le_iff₀ (by positivity)] at h2; linarith
  have herr_bound : ∀ {y d : ℝ}, 0 ≤ y → 0 < d → d ≤ 2 * Real.sqrt u * (y + 1) →
      Real.sqrt (2 * u) * (4 / (y + 1)) ≤ 16 * u / d := by
    intro y d hy hd hdy
    calc Real.sqrt (2 * u) * (4 / (y + 1))
        ≤ (2 * Real.sqrt u) * (4 / (y + 1)) := mul_le_mul_of_nonneg_right hsq2 (by positivity)
      _ = (8 * Real.sqrt u) / (y + 1) := by ring
      _ ≤ 16 * u / d := by
          rw [div_le_div_iff₀ (by linarith) hd]
          calc (8 * Real.sqrt u) * d ≤ (8 * Real.sqrt u) * (2 * Real.sqrt u * (y + 1)) :=
                mul_le_mul_of_nonneg_left hdy (by positivity)
            _ = 16 * (Real.sqrt u ^ 2) * (y + 1) := by ring
            _ = 16 * u * (y + 1) := by rw [hsqrtu_sq]
  have hfa_err : Real.sqrt (2 * u) * (4 / (-f a + 1)) ≤
      160 * a / (|a - u| + a ^ (1 / 2 : ℝ)) := by
    have hfa_side := hf_side_lo le_rfl (hau.le.trans hub')
    rw [abs_of_nonpos hfa_nonpos] at hfa_side
    have ha_sqrt : a ^ (1 / 2 : ℝ) ≤ Real.sqrt u := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hau.le
    have h1 := herr_bound (y := -f a) (d := |a - u| + a ^ (1 / 2 : ℝ))
      (neg_nonneg.mpr hfa_nonpos) (by positivity) (by nlinarith [Real.sqrt_nonneg u])
    exact h1.trans (div_le_div_of_nonneg_right (by linarith [hub', hb'b, hba]) (by positivity))
  have hfb'_err : Real.sqrt (2 * u) * (4 / (f b' + 1)) ≤
      32 * b / (|b - u| + b ^ (1 / 2 : ℝ)) := by
    have hden_b : |b - u| + b ^ (1 / 2 : ℝ) ≤ 2 * b := by
      rw [abs_of_nonneg (by linarith)]
      have : b ^ (1 / 2 : ℝ) ≤ b := by
        rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_left hb0.le).mpr (by nlinarith)
      linarith
    rcases eq_or_lt_of_le hb'b with hb'_eq_b | hb'_lt
    · have hfb_nonneg : 0 ≤ f b := hb'_eq_b ▸ hfb'_nonneg
      have hfb_side := hf_side_lo (hau.le.trans hub') le_rfl
      rw [hb'_eq_b, abs_of_nonneg hfb_nonneg] at hfb_side
      have hb_sqrt : b ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt u := by
        rw [← Real.sqrt_eq_rpow]
        have h1 : Real.sqrt b ≤ Real.sqrt (4 * u) :=
          Real.sqrt_le_sqrt (by linarith [hb'_eq_b ▸ hb'u])
        have h2 : Real.sqrt (4 * u) = 2 * Real.sqrt u := by
          rw [show (4 : ℝ) * u = 2 ^ 2 * u by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq zero_le_two]
        linarith
      rw [hb'_eq_b]
      have h1 := herr_bound (y := f b) (d := |b - u| + b ^ (1 / 2 : ℝ))
        hfb_nonneg (by positivity) (by nlinarith [Real.sqrt_nonneg u])
      exact h1.trans (div_le_div_of_nonneg_right (by linarith [hb'_eq_b ▸ hub']) (by positivity))
    · have hb'_eq : b' = 2 * u := by
        rcases min_cases b (2 * u) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exfalso; linarith
        · exact hb'def.trans h1
      have hfb'_lo : (1 / 2) * Real.sqrt u ≤ f b' := by
        rw [← abs_of_nonneg hfb'_nonneg]; dsimp [f]; rw [abs_mul, abs_of_pos hsqrtu]
        have hs := (signedSqrtProfile_bounds (r := b' / u)
          ((le_div_iff₀ hu0).mpr (by linarith [hub', hb'b, hba]))
          ((div_le_iff₀ hu0).mpr (by linarith [hb'u]))).1
        rw [hb'_eq, show 2 * u / u - 1 = 1 by field_simp [hu0.ne']; norm_num,
          abs_one, mul_one] at hs
        rw [hb'_eq]
        nlinarith [hs, hsqrtu.le]
      calc Real.sqrt (2 * u) * (4 / (f b' + 1))
          ≤ (2 * Real.sqrt u) * (4 / ((1 / 2) * Real.sqrt u + 1)) :=
            mul_le_mul hsq2 (div_le_div_of_nonneg_left zero_le_four (by positivity) (by linarith))
              (by positivity) (by positivity)
        _ = (8 * Real.sqrt u) / ((1 / 2) * Real.sqrt u + 1) := by ring
        _ ≤ 16 := by rw [div_le_iff₀ (by positivity)]; linarith
        _ ≤ 32 * b / (|b - u| + b ^ (1 / 2 : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; linarith [hden_b]
  have htri : ‖(∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
      ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
        Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)‖ ≤
      2 * (10 : ℝ) ^ 19 + Real.sqrt (2 * u) * (4 / (-f a + 1) + 4 / (f b' + 1)) := by
    calc ‖(∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
          ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
            Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)‖
        = ‖((∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) - ∫ η in f a..f b', g η) +
            ((∫ η in f a..f b', g η) - ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
              Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I))‖ := by congr 1; ring
      _ ≤ ‖(∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) - ∫ η in f a..f b', g η‖ +
            ‖(∫ η in f a..f b', g η) - ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
              Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ 2 * (10 : ℝ) ^ 19 + Real.sqrt (2 * u) * (4 / (-f a + 1) + 4 / (f b' + 1)) :=
            add_le_add hfull_cov hg_main
  have hfa' : Real.sqrt (2 * u) * (4 / (-f a + 1)) ≤
      (10 : ℝ) ^ 20 * (a / (|a - u| + a ^ (1 / 2 : ℝ))) :=
    hfa_err.trans (by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith [ha0]) (by positivity))
  have hfb' : Real.sqrt (2 * u) * (4 / (f b' + 1)) ≤
      (10 : ℝ) ^ 20 * (b / (|b - u| + b ^ (1 / 2 : ℝ))) :=
    hfb'_err.trans (by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith [hb0]) (by positivity))
  calc ‖(∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
        ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
          Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)‖
      ≤ 2 * (10 : ℝ) ^ 19 +
          (Real.sqrt (2 * u) * (4 / (-f a + 1)) + Real.sqrt (2 * u) * (4 / (f b' + 1))) := by
          linarith [htri]
    _ ≤ (10 : ℝ) ^ 20 + ((10 : ℝ) ^ 20 * (a / (|a - u| + a ^ (1 / 2 : ℝ))) +
          (10 : ℝ) ^ 20 * (b / (|b - u| + b ^ (1 / 2 : ℝ)))) := by
          gcongr; norm_num
    _ = (10 : ℝ) ^ 20 *
          (1 + a / (|a - u| + a ^ (1 / 2 : ℝ)) + b / (|b - u| + b ^ (1 / 2 : ℝ))) := by ring

/-- Gonek's stationary-phase oscillatory integral estimate:
uniformly for `10 a ≥ b > a ≥ 10`, `σ ∈ [1/10, 10]`, `m ∈ {0, 1}`, and `u > 0`,
`∫_a^b exp(-i t log(t / (u e))) (t / (2π))^{σ - 1/2} (log(t / (2π)))^m dt`
equals `(2π)^{1 - σ} u^σ exp((u - π/4) i) (log(u / (2π)))^m · 1_{(a, b]}(u) + O(E (log a)^m)`. -/
theorem gonek_stationary_phase_integral :
    ∃ C > 0, ∀ (a b u σ : ℝ) (m : ℕ),
      10 ≤ a → a < b → b ≤ 10 * a → 1 / 10 ≤ σ → σ ≤ 10 → m ≤ 1 → 0 < u →
        ‖(∫ t in a..b,
            Complex.exp (-(t : ℂ) * Complex.I *
              Complex.log ((t / (u * Real.exp 1) : ℝ) : ℂ)) *
              ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ) *
              ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) ^ m) -
          (if a < u ∧ u ≤ b then
            ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - σ : ℝ) : ℂ) * (u : ℂ) ^ (σ : ℂ) *
              Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * Complex.I) *
              ((Real.log (u / (2 * Real.pi)) : ℝ) : ℂ) ^ m
          else 0)‖ ≤
          C * (a ^ (σ - 1 / 2) +
            a ^ (σ + 1 / 2) / (|a - u| + a ^ (1 / 2 : ℝ)) +
            b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ))) *
            (Real.log a) ^ m := by
  refine ⟨(10 : ℝ) ^ 42, by positivity, fun a b u σ m ha hab hba hσ1 hσ2 hm hu ↦ ?_⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hloga_nn : 0 ≤ (Real.log a) ^ m := pow_nonneg (Real.log_nonneg (by linarith)) m
  set E : ℝ := a ^ (σ - 1 / 2) +
    a ^ (σ + 1 / 2) / (|a - u| + a ^ (1 / 2 : ℝ)) +
    b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ))
  have hE1 : 0 < a ^ (σ - 1 / 2) := Real.rpow_pos_of_pos ha0 _
  have hE2 : 0 < a ^ (σ + 1 / 2) / (|a - u| + a ^ (1 / 2 : ℝ)) := by positivity
  have hE3 : 0 < b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ)) := by positivity
  have hcongr : ∫ t in a..b,
      Complex.exp (-(t : ℂ) * I * Complex.log ((t / (u * Real.exp 1) : ℝ) : ℂ)) *
        ((t / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ) *
        ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) ^ m =
      ∫ t in a..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht; exact gonek_integrand_eq ha hu ht.1
  rw [hcongr]
  by_cases haway : u ≤ a / 2 ∨ 2 * b ≤ u
  · have hcond : ¬ (a < u ∧ u ≤ b) := fun h ↦ by rcases haway with h1 | h2 <;> linarith [h.1, h.2]
    rw [ite_eq_right hcond, sub_zero]
    refine
      (norm_integral_gonekAmp_away_le ha hσ1 hσ2 hm hu le_rfl hab.le (by linarith) haway).trans ?_
    have h1 : 16 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) ≤ (10 : ℝ) ^ 42 * E := by
      dsimp [E]; linarith [show (16 * (10 : ℝ) ^ 10) ≤ (10 : ℝ) ^ 42 by norm_num]
    exact mul_le_mul_of_nonneg_right h1 hloga_nn
  · push Not at haway
    by_cases hleft : u ≤ a
    · have hcond : ¬ (a < u ∧ u ≤ b) := fun h ↦ by linarith [h.1]
      rw [ite_eq_right hcond, sub_zero]
      refine (norm_integral_gonekAmp_near_left_le ha hσ1 hσ2 hm haway.1 hleft hab.le hba).trans ?_
      have h1 : 320 * (10 : ℝ) ^ 10 * (a ^ (σ + 1 / 2) / (|a - u| + a ^ (1 / 2 : ℝ))) ≤
          (10 : ℝ) ^ 42 * E := by
        dsimp [E]; linarith [show (320 * (10 : ℝ) ^ 10) ≤ (10 : ℝ) ^ 42 by norm_num]
      exact mul_le_mul_of_nonneg_right h1 hloga_nn
    · by_cases hright : b < u
      · have hcond : ¬ (a < u ∧ u ≤ b) := fun h ↦ by linarith [h.2]
        rw [ite_eq_right hcond, sub_zero]
        refine
          (norm_integral_gonekAmp_near_right_le ha hσ1 hσ2 hm hright.le haway.2 hab.le hba).trans
          ?_
        have h1 : 320 * (10 : ℝ) ^ 20 * (b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ))) ≤
            (10 : ℝ) ^ 42 * E := by
          dsimp [E]; linarith [show (320 * (10 : ℝ) ^ 20) ≤ (10 : ℝ) ^ 42 by norm_num]
        exact mul_le_mul_of_nonneg_right h1 hloga_nn
      · push Not at hleft hright
        rw [ite_eq_left ⟨hleft, hright⟩]
        set b' : ℝ := min b (2 * u)
        have hab' : a ≤ b' := le_min hab.le (by linarith)
        have hub' : u ≤ b' := le_min hright (by linarith)
        have hb'u : b' ≤ 2 * u := min_le_right b _
        have hb'b : b' ≤ b := min_le_left b _
        have hb'a : b' ≤ 10 * a := hb'b.trans hba
        have hint_cont := continuousOn_gonekIntegrand ha hσ1 hσ2 hm hu (hba.trans (by linarith))
        have hsplit_b' : ∫ t in a..b,
            ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ)) =
            (∫ t in a..b', ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))) +
              ∫ t in b'..b, ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ)) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((hint_cont.mono (Icc_subset_Icc_right hb'b)).intervalIntegrable_of_Icc hab')
            ((hint_cont.mono (Icc_subset_Icc_left hab')).intervalIntegrable_of_Icc hb'b)).symm
        have htail_b' : ‖∫ t in b'..b,
            ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))‖ ≤
            16 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m := by
          rcases eq_or_lt_of_le hb'b with h_eq | h_lt
          · rw [← h_eq, intervalIntegral.integral_same, norm_zero]; positivity
          · have hb'_eq : b' = 2 * u := by
              by_contra hne
              have : b' = b := le_antisymm hb'b (by
                dsimp [b'] at hne ⊢
                rcases min_cases b (2 * u) with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact h1.ge
                · exact absurd h1 hne)
              linarith
            exact norm_integral_gonekAmp_away_le ha hσ1 hσ2 hm hu hab' hb'b (by linarith)
              (Or.inl (by linarith))
        have hGu_props := gonekAmp_props (t := u) ha hσ1 hσ2 hm (by linarith) (by linarith)
        have hGu_main : ((gonekAmp σ m u : ℝ) : ℂ) *
            (((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
              Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)) =
            ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - σ : ℝ) : ℂ) * (u : ℂ) ^ (σ : ℂ) *
              Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I) *
              ((Real.log (u / (2 * Real.pi)) : ℝ) : ℂ) ^ m := by
          have h2pi_pos : 0 < 2 * Real.pi := by positivity
          have hrpow_id : (u / (2 * Real.pi)) ^ (σ - 1 / 2) * Real.sqrt (2 * Real.pi * u) =
              (2 * Real.pi) ^ (1 - σ) * u ^ σ := by
            rw [Real.sqrt_eq_rpow, Real.div_rpow hu.le h2pi_pos.le,
              Real.mul_rpow h2pi_pos.le hu.le]
            have h1 : (2 * Real.pi) ^ (1 - σ) =
                ((2 * Real.pi) ^ (σ - 1 / 2))⁻¹ * (2 * Real.pi) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_neg h2pi_pos.le, ← Real.rpow_add h2pi_pos]; congr 1; ring
            have h2 : u ^ σ = u ^ (σ - 1 / 2) * u ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hu]; congr 1; ring
            rw [h1, h2]; field_simp [(Real.rpow_pos_of_pos h2pi_pos (σ - 1 / 2)).ne']
          rw [gonekAmp_def, ← Complex.ofReal_cpow h2pi_pos.le (1 - σ),
            ← Complex.ofReal_cpow hu.le σ]
          have hreal : ((u / (2 * Real.pi)) ^ (σ - 1 / 2) * Real.sqrt (2 * Real.pi * u) : ℝ) =
              (2 * Real.pi) ^ (1 - σ) * u ^ σ := hrpow_id
          calc (((u / (2 * Real.pi)) ^ (σ - 1 / 2) * Real.log (u / (2 * Real.pi)) ^ m : ℝ) : ℂ) *
                  (((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
                    Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I))
              = (((u / (2 * Real.pi)) ^ (σ - 1 / 2) * Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
                  Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I) *
                  ((Real.log (u / (2 * Real.pi)) : ℝ) : ℂ) ^ m := by push_cast; ring
            _ = (((2 * Real.pi) ^ (1 - σ) * u ^ σ : ℝ) : ℂ) *
                  Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I) *
                  ((Real.log (u / (2 * Real.pi)) : ℝ) : ℂ) ^ m := by rw [hreal]
            _ = (((2 * Real.pi) ^ (1 - σ) : ℝ) : ℂ) * ((u ^ σ : ℝ) : ℂ) *
                  Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I) *
                  ((Real.log (u / (2 * Real.pi)) : ℝ) : ℂ) ^ m := by push_cast; ring
        have hdecomp_b' : ∫ t in a..b',
            ((gonekAmp σ m t : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ)) =
            (∫ t in a..b', ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
              Complex.exp (I * (gonekPhase u t : ℂ))) +
              ((gonekAmp σ m u : ℝ) : ℂ) *
                ∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ)) := by
          have hint2 : ContinuousOn (fun t : ℝ ↦
              ((gonekAmp σ m u : ℝ) : ℂ) * Complex.exp (I * (gonekPhase u t : ℂ))) (Icc a b') :=
            continuousOn_const.mul (continuousOn_exp_gonekPhase hu ha0)
          have hint1 : ContinuousOn (fun t : ℝ ↦
              ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
                Complex.exp (I * (gonekPhase u t : ℂ))) (Icc a b') :=
            ((hint_cont.mono (Icc_subset_Icc_right hb'b)).sub hint2).congr fun t _ ↦ by
              simp only [Pi.sub_apply]; push_cast; ring
          rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hint1.intervalIntegrable_of_Icc hab')
              (hint2.intervalIntegrable_of_Icc hab')]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_; push_cast; ring
        have hinner := integral_exp_gonekPhase_inner_bound ha hleft hub' hb'u hb'b hba rfl
        have hapow_a : a ^ (σ - 1 / 2) * (a / (|a - u| + a ^ (1 / 2 : ℝ))) =
            a ^ (σ + 1 / 2) / (|a - u| + a ^ (1 / 2 : ℝ)) := by
          rw [← mul_div_assoc, rpow_sub_half_mul_self ha0]
        have hapow_b : a ^ (σ - 1 / 2) * (b / (|b - u| + b ^ (1 / 2 : ℝ))) ≤
            10 ^ 10 * (b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ))) := by
          calc a ^ (σ - 1 / 2) * (b / (|b - u| + b ^ (1 / 2 : ℝ)))
              ≤ (10 ^ 10 * b ^ (σ - 1 / 2)) * (b / (|b - u| + b ^ (1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_right (rpow_le_ten_pow_mul ha0 hab.le hba hσ1) (by positivity)
            _ = 10 ^ 10 * ((b ^ (σ - 1 / 2) * b) / (|b - u| + b ^ (1 / 2 : ℝ))) := by ring
            _ = 10 ^ 10 * (b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ))) := by
                rw [rpow_sub_half_mul_self hb0]
        have hGu_err : ‖((gonekAmp σ m u : ℝ) : ℂ) *
            ((∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
              ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
                Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I))‖ ≤
            2 * (10 : ℝ) ^ 40 * E * (Real.log a) ^ m := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hGu_props.1.1 hleft.le)]
          have h30 : (10 : ℝ) ^ 10 * 10 ^ 20 = (10 : ℝ) ^ 30 := by norm_num
          calc gonekAmp σ m u * ‖(∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
                ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
                  Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)‖
              ≤ (2 * (10 : ℝ) ^ 10 * a ^ (σ - 1 / 2) * (Real.log a) ^ m) *
                  ((10 : ℝ) ^ 20 * (1 + a / (|a - u| + a ^ (1 / 2 : ℝ)) +
                    b / (|b - u| + b ^ (1 / 2 : ℝ)))) :=
                mul_le_mul hGu_props.1.2 hinner (norm_nonneg _) (by positivity)
            _ = 2 * ((10 : ℝ) ^ 10 * 10 ^ 20) *
                  (a ^ (σ - 1 / 2) +
                    a ^ (σ - 1 / 2) * (a / (|a - u| + a ^ (1 / 2 : ℝ))) +
                    a ^ (σ - 1 / 2) * (b / (|b - u| + b ^ (1 / 2 : ℝ)))) *
                  (Real.log a) ^ m := by ring
            _ ≤ 2 * (10 : ℝ) ^ 30 *
                  (a ^ (σ - 1 / 2) +
                    a ^ (σ + 1 / 2) / (|a - u| + a ^ (1 / 2 : ℝ)) +
                    10 ^ 10 * (b ^ (σ + 1 / 2) / (|b - u| + b ^ (1 / 2 : ℝ)))) *
                  (Real.log a) ^ m := by rw [h30, hapow_a]; gcongr
            _ ≤ 2 * (10 : ℝ) ^ 30 * (10 ^ 10 * E) * (Real.log a) ^ m := by
                gcongr; dsimp [E]; linarith [show (1 : ℝ) ≤ 10 ^ 10 by norm_num]
            _ = 2 * (10 : ℝ) ^ 40 * E * (Real.log a) ^ m := by ring
        have hsub_c := norm_integral_gonekAmp_sub_const_le ha hσ1 hσ2 hm haway.1
          (by linarith) hab' hb'u hb'a
        rw [hsplit_b', hdecomp_b',
          show (∫ t in a..b', ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
                Complex.exp (I * (gonekPhase u t : ℂ))) +
              ((gonekAmp σ m u : ℝ) : ℂ) *
                (∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) +
              (∫ t in b'..b, ((gonekAmp σ m t : ℝ) : ℂ) *
                Complex.exp (I * (gonekPhase u t : ℂ))) -
              ((2 * Real.pi : ℝ) : ℂ) ^ ((1 - σ : ℝ) : ℂ) * (u : ℂ) ^ (σ : ℂ) *
                Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I) *
                ((Real.log (u / (2 * Real.pi)) : ℝ) : ℂ) ^ m =
            ((∫ t in a..b', ((gonekAmp σ m t - gonekAmp σ m u : ℝ) : ℂ) *
                Complex.exp (I * (gonekPhase u t : ℂ))) +
              (∫ t in b'..b, ((gonekAmp σ m t : ℝ) : ℂ) *
                Complex.exp (I * (gonekPhase u t : ℂ)))) +
              ((gonekAmp σ m u : ℝ) : ℂ) *
                ((∫ t in a..b', Complex.exp (I * (gonekPhase u t : ℂ))) -
                  ((Real.sqrt (2 * Real.pi * u) : ℝ) : ℂ) *
                    Complex.exp (((u - Real.pi / 4 : ℝ) : ℂ) * I)) by
            rw [← hGu_main]; ring]
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        have hE_gt : a ^ (σ - 1 / 2) ≤ E := by dsimp [E]; linarith
        have hsum_coeff :
            ((10 : ℝ) ^ 23 + 16 * (10 : ℝ) ^ 10) * a ^ (σ - 1 / 2) * (Real.log a) ^ m +
              2 * (10 : ℝ) ^ 40 * E * (Real.log a) ^ m ≤
            (10 : ℝ) ^ 42 * E * (Real.log a) ^ m := by
          have h1 : ((10 : ℝ) ^ 23 + 16 * (10 : ℝ) ^ 10) * a ^ (σ - 1 / 2) +
              2 * (10 : ℝ) ^ 40 * E ≤ (10 : ℝ) ^ 42 * E := by
            nlinarith [show ((10 : ℝ) ^ 23 + 16 * (10 : ℝ) ^ 10 + 2 * (10 : ℝ) ^ 40) ≤
              (10 : ℝ) ^ 42 by norm_num]
          exact (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h1 hloga_nn)
        linarith [hsub_c, htail_b', hGu_err, hsum_coeff]

end Papers.arxiv_2405_11084
