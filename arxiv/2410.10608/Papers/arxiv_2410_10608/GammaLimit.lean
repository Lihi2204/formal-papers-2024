module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Continuity of $\Gamma(\varepsilon + 1)$ at $\varepsilon \to 0^+$

Proves $\lim_{\varepsilon \to 0^+} \Gamma(\varepsilon + 1) = 1$ via dominated convergence on
Euler's Gamma integral using only `Mathlib.Analysis.SpecialFunctions.Gamma.Basic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Filter MeasureTheory Set
open scoped Topology

/-- Right-hand limit $\lim_{\varepsilon \to 0^+} \Gamma(\varepsilon + 1) = 1$. -/
theorem tendsto_gamma_add_one_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 1) := by
  let F : ℝ → ℝ → ℝ := fun ε t ↦ Real.exp (-t) * t ^ ε
  let bound : ℝ → ℝ := fun t ↦ Real.exp (-t) + Real.exp (-t) * t
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) := by
    have h1 : Integrable (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 : ℝ) - 1))
        (volume.restrict (Ioi 0)) := Real.GammaIntegral_convergent zero_lt_one
    have h2 : Integrable (fun t : ℝ ↦ Real.exp (-t) * t ^ ((2 : ℝ) - 1))
        (volume.restrict (Ioi 0)) := Real.GammaIntegral_convergent zero_lt_two
    refine (h1.add h2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    simp only [bound, sub_self, Real.rpow_zero, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, Pi.add_apply]
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun ε ↦
      ((Real.continuous_exp.measurable.comp measurable_neg).mul
        (measurable_id.pow_const ε)).aestronglyMeasurable
  have hev_ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), ‖F ε t‖ ≤ bound t := by
    refine hev_ioo.mono fun ε hε ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos ht _)]
    rcases le_or_gt t 1 with ht1 | ht1
    · have hp : t ^ ε ≤ 1 := Real.rpow_le_one ht.le ht1 hε.1.le
      calc Real.exp (-t) * t ^ ε ≤ Real.exp (-t) * 1 :=
            mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
        _ ≤ Real.exp (-t) + Real.exp (-t) * t := by
            rw [mul_one]; exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le ht.le)
    · have hp : t ^ ε ≤ t := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1.le hε.2.le
      calc Real.exp (-t) * t ^ ε ≤ Real.exp (-t) * t :=
            mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
        _ ≤ Real.exp (-t) + Real.exp (-t) * t := le_add_of_nonneg_left (Real.exp_pos _).le
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Tendsto (fun ε : ℝ ↦ F ε t) (𝓝[>] 0) (𝓝 (Real.exp (-t) * t ^ ((1 : ℝ) - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.exp (-t) * t ^ ε) 0 :=
      continuousAt_const.mul (Real.continuousAt_const_rpow ht.ne')
    simpa only [sub_self, F] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas hF_bound hbound_int hF_lim
  rw [← Real.Gamma_eq_integral zero_lt_one, Real.Gamma_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.Gamma_eq_integral (by linarith)]
  simp only [F, add_sub_cancel_right]

end Papers.arxiv_2410_10608
