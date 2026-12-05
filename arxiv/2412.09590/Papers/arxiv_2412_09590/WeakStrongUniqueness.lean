module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.RelativeEnergyInequality

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weak (Measure-Valued)–Strong Uniqueness Principle (Theorem 2.2)

This module proves Section 4.2 Steps 1–4 and **Theorem 2.2** (`\label{second result}`) of
Chaudhary–Koley–Wiedemann (`arXiv:2412.09590v1`):
- remainder bounds `reTermI1_add_reTermI2_le` (`\eqref{today101}`), `reTermI3_le`
  (`\eqref{today000}`), and `reTermI4_le` (`\eqref{today106}`),
- an almost-everywhere $L^1$-weight integral Grönwall inequality `ae_gronwall_Ioo`,
- the quantitative relative-energy stability estimate `weak_strong_uniqueness_estimate`
  (`\eqref{RE10}`) and full Dirac recovery `weak_strong_uniqueness` (**Theorem 2.2**,
  `\label{second result}`), all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».reTermI1_add_reTermI2_le`,
  `Papers.«arxiv-2412.09590».reTermI3_le`,
  `Papers.«arxiv-2412.09590».reTermI4_le`: Section 4.2 Steps 1–3 remainder estimates.
- `Papers.«arxiv-2412.09590».ae_gronwall_Ioo`: $L^1$-weight a.e. integral Grönwall inequality on
  `(0, T)`.
- `Papers.«arxiv-2412.09590».weak_strong_uniqueness_estimate`,
  `Papers.«arxiv-2412.09590».weak_strong_uniqueness`: **Theorem 2.2** (`\label{second result}`).

## Source correspondence

- `arXiv:2412.09590v1` (`main.tex`), Theorem 2.2
  (`\label{second result}`) and Section 4.2 (`\eqref{today101}`–`\eqref{RE10}`).

## Formalization notes

- Uses the repaired outer density cutoff `[\delta/2, 2\delta^{-1}]` from
  `exists_relativePressurePotential_coercive` (fixing `\eqref{imp}` / `\eqref{imp2}`) and the
  repaired volume-normalized `torusMean` in `hsol.compatibility` (fixing
  `\eqref{compatibility second}`).
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Almost-everywhere $L^1$-weight integral Grönwall inequality -/

/-- Almost-everywhere integral Grönwall inequality on $(0, T)$ with nonnegative $L^1(0, T)$
weight $w$. -/
theorem ae_gronwall_Ioo {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) {f w : ℝ → ℝ}
    (hf_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ f t)
    (hw_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ w t)
    (hw_int : IntegrableOn w (Ioo 0 T) volume)
    (hwf_int : IntegrableOn (fun t ↦ w t * f t) (Ioo 0 T) volume)
    (hineq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), f τ ≤ A + ∫ t in Ioo 0 τ, w t * f t) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T), f τ ≤ A * Real.exp (∫ t in Ioo 0 T, w t) := by
  have hw_ii : IntervalIntegrable w volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hw_int
  have hwf_ii : IntervalIntegrable (fun t ↦ w t * f t) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hwf_int
  have hwf_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ w t * f t :=
    hw_nn.mp (hf_nn.mono fun _ hf0 hw0 ↦ mul_nonneg hw0 hf0)
  have heps_bound : ∀ (ε : ℝ), 0 < ε → ∀ τ ∈ Ioo 0 T,
      (A + ε) + (∫ t in Ioo 0 τ, w t * f t) ≤
        (A + ε) * Real.exp (∫ t in Ioo 0 T, w t) := fun ε hε τ hτ ↦ by
    have hAε : 0 < A + ε := by linarith
    let S : ℝ → ℝ := fun s ↦ (A + ε) + ∫ t in 0..s, w t * f t
    have hS_eq_Ioo : ∀ s ∈ Icc 0 T, S s = (A + ε) + ∫ t in Ioo 0 s, w t * f t := fun s hs ↦ by
      simp only [S, intervalIntegral.integral_of_le hs.1, setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hS_pos : ∀ s ∈ uIcc 0 τ, 0 < S s := fun s hs ↦ by
      rw [uIcc_of_le hτ.1.le] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ.2.le⟩
      rw [hS_eq_Ioo s hsT]
      have hnn_s : 0 ≤ ∫ t in Ioo 0 s, w t * f t :=
        setIntegral_nonneg_of_ae_restrict (ae_Ioo_of_le hsT.2 hwf_nn)
      linarith
    have hsub_τ : uIcc 0 τ ⊆ uIcc 0 T := by
      rw [uIcc_of_le hτ.1.le, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right hτ.2.le
    have hwf_ii_τ : IntervalIntegrable (fun t ↦ w t * f t) volume 0 τ := hwf_ii.mono_set hsub_τ
    have hw_ii_τ : IntervalIntegrable w volume 0 τ := hw_ii.mono_set hsub_τ
    have hS_ac : AbsolutelyContinuousOnInterval S 0 τ :=
      (LipschitzWith.const (A + ε)).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hwf_ii_τ.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
    have hS_deriv : ∀ᵐ t, t ∈ uIoc 0 τ → HasDerivAt S (w t * f t) t := by
      filter_upwards [hwf_ii_τ.ae_hasDerivAt_integral] with t ht hmem
      have hd := ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
      have hsum : HasDerivAt S (0 + w t * f t) t :=
        ((hasDerivAt_const t (A + ε)).add hd).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rwa [zero_add] at hsum
    have hlog := hS_ac.integral_div_eq_log_sub_log (fun s hs ↦ (hS_pos s hs).ne') hS_deriv
    have hS0 : S 0 = A + ε := by simp [S]
    have hdiv_ii := hS_ac.intervalIntegrable_div_of_ae_hasDerivAt
      (fun s hs ↦ (hS_pos s hs).ne') hS_deriv
    have hdiv_le : ∫ t in 0..τ, (w t * f t) / S t ≤ ∫ t in 0..τ, w t := by
      rw [intervalIntegral.integral_of_le hτ.1.le, intervalIntegral.integral_of_le hτ.1.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.1.le).mp hdiv_ii)
        (hw_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_Ioo_of_le hτ.2.le hw_nn,
        ae_Ioo_of_le hτ.2.le hineq] with t ht hw0 hft
      have ht_uIcc : t ∈ uIcc 0 τ := by rw [uIcc_of_le hτ.1.le]; exact Ioo_subset_Icc_self ht
      have hSt_pos : 0 < S t := hS_pos t ht_uIcc
      have hf_le_S : f t ≤ S t := by
        rw [hS_eq_Ioo t ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩]; linarith
      rw [div_le_iff₀ hSt_pos]
      exact mul_le_mul_of_nonneg_left hf_le_S hw0
    have hw_mono : ∫ t in 0..τ, w t ≤ ∫ t in Ioo 0 T, w t := by
      rw [intervalIntegral.integral_of_le hτ.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_mono_set hw_int hw_nn (Eventually.of_forall (Ioo_subset_Ioo_right hτ.2.le))
    have hlog_le : Real.log (S τ) - Real.log (A + ε) ≤ ∫ t in Ioo 0 T, w t := by
      rw [hS0] at hlog; linarith
    have hSτ_pos : 0 < S τ := hS_pos τ right_mem_uIcc
    have hexp_le : S τ / (A + ε) ≤ Real.exp (∫ t in Ioo 0 T, w t) := by
      rw [← Real.exp_log (div_pos hSτ_pos hAε), Real.log_div hSτ_pos.ne' hAε.ne']
      exact Real.exp_le_exp.mpr hlog_le
    rw [div_le_iff₀ hAε] at hexp_le
    rw [← hS_eq_Ioo τ (Ioo_subset_Icc_self hτ), mul_comm (A + ε)]
    exact hexp_le
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hineq] with τ hτ hτ_in
  have hseq : ∀ n : ℕ, f τ ≤
      (A + 1 / ((n : ℝ) + 1)) * Real.exp (∫ t in Ioo 0 T, w t) := fun n ↦ by
    have hn : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith [heps_bound (1 / ((n : ℝ) + 1)) hn τ hτ]
  have hlim : Tendsto (fun n : ℕ ↦ (A + 1 / ((n : ℝ) + 1)) * Real.exp (∫ t in Ioo 0 T, w t))
      atTop (𝓝 (A * Real.exp (∫ t in Ioo 0 T, w t))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := A)).add tendsto_one_div_add_atTop_nhds_zero_nat).mul
        (tendsto_const_nhds (x := Real.exp (∫ t in Ioo 0 T, w t)))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hseq

/-! ### 2. Section 4.2 Steps 1–3: Remainder bounds for `reTermI1`–`reTermI4` -/

private lemma norm_torusMean_youngMeanVel_le {d : ℕ}
    {ν_t : PeriodicTorus d → Measure (StateSpace d)} (hνt : IsYoungMeasure ν_t)
    {Mv : ℝ} (htV_z : ∀ᵐ y : PeriodicTorus d ∂volume,
      Integrable (fun z ↦ ‖stateVel z‖ ^ 2) (ν_t y))
    (htV_x : Integrable (fun y ↦ youngPairing (ν_t y) (fun z ↦ ‖stateVel z‖ ^ 2)) volume)
    (htV_le : (∫ y : PeriodicTorus d, youngPairing (ν_t y) (fun z ↦ ‖stateVel z‖ ^ 2)) ≤ Mv) :
    ‖torusMean (fun y ↦ youngMeanVel (ν_t y))‖ ≤ 1 + ((2 * Real.pi) ^ d)⁻¹ * Mv := by
  have hw_y := integrable_youngMeanVel_of_vel_sq hνt htV_z htV_x
  rw [torusMean_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint_bd : ‖∫ y : PeriodicTorus d, youngMeanVel (ν_t y)‖ ≤ (2 * Real.pi) ^ d + Mv := by
    calc ‖∫ y, youngMeanVel (ν_t y)‖
        ≤ ∫ y, ‖youngMeanVel (ν_t y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : PeriodicTorus d, (1 + youngPairing (ν_t y) (fun z ↦ ‖stateVel z‖ ^ 2)) := by
          refine integral_mono_ae hw_y.norm (integrable_add_fn (integrable_const 1) htV_x) ?_
          filter_upwards [htV_z] with y hyV
          have := hνt.isProbabilityMeasure y
          exact (integrable_stateVel_of_sq hyV).2
      _ = (2 * Real.pi) ^ d + ∫ y, youngPairing (ν_t y) (fun z ↦ ‖stateVel z‖ ^ 2) := by
          rw [← integral_add_fn (integrable_const 1) htV_x, integral_const,
            volume_real_periodicTorus_univ, smul_eq_mul, mul_one]
      _ ≤ (2 * Real.pi) ^ d + Mv := add_le_add le_rfl htV_le
  calc ((2 * Real.pi) ^ d)⁻¹ * ‖∫ y, youngMeanVel (ν_t y)‖
      ≤ ((2 * Real.pi) ^ d)⁻¹ * ((2 * Real.pi) ^ d + Mv) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = 1 + ((2 * Real.pi) ^ d)⁻¹ * Mv := by
        have hpi : (2 * Real.pi) ^ d ≠ 0 := by positivity
        field_simp [hpi]

private lemma integrableOn_torusMean_vel_diff_sq {d : ℕ} {T lam γ : ℝ} (hT : 0 < T)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hU : IsC1SpaceTime T U) :
    IntegrableOn (fun t ↦ (2 * Real.pi) ^ d *
      ‖torusMean (fun y ↦ youngMeanVel (ν (t, y))) - torusMean (U t)‖ ^ 2)
      (Ioo 0 T) volume := by
  obtain ⟨MU, _, hMU⟩ := hU.torusC1Norm_bdd hT.le
  obtain ⟨Mv, _, hbdd_v⟩ := hsol.vel_sq_bdd
  have hU_m := measurable_restrictIcc hU.continuousOn
  have hmean_sm : StronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦ youngMeanVel (ν q)) := by
    have hm : StronglyMeasurable (fun p : (ℝ × PeriodicTorus d) × StateSpace d ↦ stateVel p.2) :=
      (continuous_stateVel d).stronglyMeasurable.comp_measurable measurable_snd
    simpa only [youngMeanVel_def, youngVecPairing_def, IsYoungMeasure.toKernel_apply] using
      hm.integral_kernel_prod_right' (κ := hsol.young_ν.toKernel)
  let F_mean : ℝ × PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    (fun q ↦ youngMeanVel (ν q)) - restrictIcc T U
  have hFm_meas : StronglyMeasurable F_mean := hmean_sm.sub hU_m.stronglyMeasurable
  have hm_t : AEStronglyMeasurable
      (fun t ↦ (2 * Real.pi) ^ d *
        ‖((2 * Real.pi) ^ d)⁻¹ • ∫ y : PeriodicTorus d, F_mean (t, y)‖ ^ 2)
      (volume.restrict (Ioo 0 T)) :=
    ((continuous_const (y := (2 * Real.pi) ^ d)).mul
      (continuous_norm.pow 2)).comp_aestronglyMeasurable
      (hFm_meas.aestronglyMeasurable.integral_prod_right'.const_smul ((2 * Real.pi) ^ d)⁻¹)
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  set B : ℝ := 1 + ((2 * Real.pi) ^ d)⁻¹ * Mv + MU
  have hae_m : (fun t ↦ (2 * Real.pi) ^ d *
      ‖((2 * Real.pi) ^ d)⁻¹ • ∫ y : PeriodicTorus d, F_mean (t, y)‖ ^ 2) =ᵐ[
        volume.restrict (Ioo 0 T)]
      fun t ↦ (2 * Real.pi) ^ d *
        ‖torusMean (fun y ↦ youngMeanVel (ν (t, y))) - torusMean (U t)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbdd_v] with t ht ⟨htV_z, htV_x, _⟩
    have ht_cc := Ioo_subset_Icc_self ht
    have hνt : IsYoungMeasure (fun y : PeriodicTorus d ↦ ν (t, y)) :=
      hsol.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
    have hw_y := integrable_youngMeanVel_of_vel_sq hνt htV_z htV_x
    have hU_y : Integrable (U t) volume :=
      (hU.isC1Torus ht_cc).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcongr_y : ∀ y : PeriodicTorus d, F_mean (t, y) = youngMeanVel (ν (t, y)) - U t y :=
      fun y ↦ by dsimp only [F_mean, Pi.sub_apply]; rw [restrictIcc_eq ht_cc y]
    simp_rw [hcongr_y]
    rw [← torusMean_def, torusMean_sub hw_y hU_y]
  refine (integrable_const ((2 * Real.pi) ^ d * B ^ 2)).mono' (hm_t.congr hae_m) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hbdd_v] with t ht ⟨htV_z, htV_x, htV_le⟩
  have ht_cc := Ioo_subset_Icc_self ht
  have hνt : IsYoungMeasure (fun y : PeriodicTorus d ↦ ν (t, y)) :=
    hsol.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
  have hv_norm := norm_torusMean_youngMeanVel_le hνt htV_z htV_x htV_le
  have hU_norm : ‖torusMean (U t)‖ ≤ MU := by
    have hU_y : Integrable (U t) volume :=
      (hU.isC1Torus ht_cc).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [torusMean_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((2 * Real.pi) ^ d)⁻¹ * ‖∫ y, U t y‖
        ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ _y : PeriodicTorus d, MU :=
          mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
            (integral_mono hU_y.norm (integrable_const MU) fun y ↦
              (norm_le_torusC1Norm (hU.isC1Torus ht_cc) y).trans (hMU t ht_cc))) (by positivity)
      _ = MU := by
          rw [integral_const, volume_real_periodicTorus_univ, smul_eq_mul]
          have hpi : (2 * Real.pi) ^ d ≠ 0 := by positivity
          field_simp [hpi]
  have hsub_B : ‖torusMean (fun y ↦ youngMeanVel (ν (t, y))) - torusMean (U t)‖ ≤ B := by
    have h1 := (norm_sub_le (torusMean (fun y ↦ youngMeanVel (ν (t, y)))) (torusMean (U t))).trans
      (add_le_add hv_norm hU_norm)
    dsimp only [B]; linarith
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsub_B 2) (by positivity)

private lemma integrableOn_compat_integrand {d : ℕ} {T lam γ : ℝ} (hT : 0 < T) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hU : IsC1SpaceTime T U) :
    IntegrableOn (fun t ↦ ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
      ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
        (U t x - torusMean (U t))‖ ^ 2)) (Ioo 0 T) volume := by
  obtain ⟨MU, _, hMU⟩ := hU.torusC1Norm_bdd hT.le
  obtain ⟨_, _, hbdd_v⟩ := hsol.vel_sq_bdd
  have hU_m := measurable_restrictIcc hU.continuousOn
  let F_vU : ℝ × PeriodicTorus d → StateSpace d → ℝ :=
    fun q z ↦ ‖stateVel z - restrictIcc T U q‖ ^ 2
  have hF_car : IsCaratheodoryIntegrand F_vU :=
    ⟨fun z ↦ ((measurable_const (a := stateVel z)).sub hU_m).norm.pow_const 2,
      fun _ ↦ (((continuous_stateVel d).sub continuous_const).norm.pow 2)⟩
  obtain ⟨_, _, hslice_vU, hprod_vU⟩ := integrableOn_youngPairing_of_bound
    (F := fun t x z ↦ ‖stateVel z - U t x‖ ^ 2) hT (by linarith) hsol
    hF_car (fun t ht x z ↦ by dsimp only [F_vU]; rw [restrictIcc_eq ht])
    (C₁ := 2 * MU ^ 2) (C₂ := 2) (by positivity) zero_le_two fun t ht x z ↦ by
      have hUx := (norm_le_torusC1Norm (hU.isC1Torus ht) x).trans (hMU t ht)
      have h1g : 1 ≤ stateGrowth γ z := by
        rw [stateGrowth_def]
        linarith [Real.rpow_nonneg (stateDensity_nonneg z) γ,
          mul_nonneg (stateDensity_nonneg z) (sq_nonneg ‖stateVel z‖)]
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : ‖stateVel z - U t x‖ ^ 2 ≤ 2 * ‖stateVel z‖ ^ 2 + 2 * MU ^ 2 := by
        have h1 : ‖stateVel z - U t x‖ ≤ ‖stateVel z‖ + MU :=
          (norm_sub_le _ _).trans (add_le_add le_rfl hUx)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith [sq_nonneg (‖stateVel z‖ - MU)]
      have hm1 := mul_le_mul_of_nonneg_left h1g (show (0 : ℝ) ≤ 2 * MU ^ 2 by positivity)
      linarith
  have hvU_t : IntegrableOn (fun t ↦ ∫ x : PeriodicTorus d,
      youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z - U t x‖ ^ 2)) (Ioo 0 T) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hprod_vU
    exact hprod_vU.integral_prod_left
  have hm_int := integrableOn_torusMean_vel_diff_sq hT hsol hU
  refine (integrable_sub_fn hvU_t hm_int).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hslice_vU, hbdd_v] with
    t ht ⟨hvU_z, hvU_x, _⟩ ⟨htV_z, htV_x, _⟩
  have ht_cc := Ioo_subset_Icc_self ht
  set m_d := torusMean (fun y ↦ youngMeanVel (ν (t, y))) - torusMean (U t)
  have hνt : IsYoungMeasure (fun y : PeriodicTorus d ↦ ν (t, y)) :=
    hsol.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
  have hw_x := integrable_youngMeanVel_of_vel_sq hνt htV_z htV_x
  have hU_x : Integrable (U t) volume :=
    (hU.isC1Torus ht_cc).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_x : Integrable (fun x ↦ youngMeanVel (ν (t, x)) - U t x) volume := hw_x.sub hU_x
  have hin_x : Integrable (fun x ↦ ⟪youngMeanVel (ν (t, x)) - U t x, m_d⟫) volume :=
    ((innerSL ℝ m_d).integrable_comp hdiff_x).congr
      (Eventually.of_forall fun _ ↦ by simp only [innerSL_apply_apply, real_inner_comm])
  have hint_in : ∫ x : PeriodicTorus d, ⟪youngMeanVel (ν (t, x)) - U t x, m_d⟫ =
      (2 * Real.pi) ^ d * ‖m_d‖ ^ 2 := by
    have hmean_eq : ∫ x, (youngMeanVel (ν (t, x)) - U t x) = (2 * Real.pi) ^ d • m_d := by
      have h0 := integral_sub_torusMean_eq_zero hdiff_x
      rw [integral_sub hdiff_x (integrable_const _), integral_const,
        volume_real_periodicTorus_univ, torusMean_sub hw_x hU_x] at h0
      exact sub_eq_zero.mp h0
    have hcomm : (fun x : PeriodicTorus d ↦ ⟪youngMeanVel (ν (t, x)) - U t x, m_d⟫) =
        fun x ↦ innerSL ℝ m_d (youngMeanVel (ν (t, x)) - U t x) := by
      ext x; exact real_inner_comm m_d _
    rw [hcomm, (innerSL ℝ m_d).integral_comp_comm hdiff_x, hmean_eq, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hae_z : (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x)) (fun z ↦
      ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
        (U t x - torusMean (U t))‖ ^ 2)) =ᵐ[volume]
      fun x ↦ youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z - U t x‖ ^ 2) -
        2 * ⟪youngMeanVel (ν (t, x)) - U t x, m_d⟫ + ‖m_d‖ ^ 2 := by
    filter_upwards [hvU_z, htV_z] with x hxvU hxV
    have := hsol.young_ν.isProbabilityMeasure (t, x)
    obtain ⟨hvel, _⟩ := integrable_stateVel_of_sq hxV
    have h1 : Integrable (fun z : StateSpace d ↦ stateVel z - U t x) (ν (t, x)) :=
      hvel.sub (integrable_const _)
    have h2 : Integrable (fun z : StateSpace d ↦ ⟪stateVel z - U t x, m_d⟫) (ν (t, x)) :=
      ((innerSL ℝ m_d).integrable_comp h1).congr
        (Eventually.of_forall fun _ ↦ by simp only [innerSL_apply_apply, real_inner_comm])
    have hpt : (fun z : StateSpace d ↦
        ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
          (U t x - torusMean (U t))‖ ^ 2) =
        fun z ↦ (‖stateVel z - U t x‖ ^ 2 - 2 * ⟪stateVel z - U t x, m_d⟫) + ‖m_d‖ ^ 2 := by
      ext z
      have hv_eq : (stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
          (U t x - torusMean (U t)) = (stateVel z - U t x) - m_d := by dsimp only [m_d]; abel
      rw [hv_eq, norm_sub_sq_real]
    rw [hpt, youngPairing_apply,
      ← integral_add_fn (integrable_sub_fn hxvU (integrable_const_mul_fn 2 h2))
        (integrable_const _),
      ← integral_sub_fn hxvU (integrable_const_mul_fn 2 h2), ← integral_const_mul_fn,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      ← youngPairing_apply, ← youngPairing_apply, ← inner_youngVecPairing h1 m_d,
      youngVecPairing_def, integral_sub hvel (integrable_const _), integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul, ← youngVecPairing_def, ← youngMeanVel_def]
  rw [integral_congr_ae hae_z,
    ← integral_add_fn (integrable_sub_fn hvU_x (integrable_const_mul_fn 2 hin_x))
      (integrable_const _),
    ← integral_sub_fn hvU_x (integrable_const_mul_fn 2 hin_x), ← integral_const_mul_fn, hint_in,
    integral_const, volume_real_periodicTorus_univ, smul_eq_mul]
  ring

/-- **Step 2** (`\eqref{today000}`): Compatibility and relative-pressure coercivity bound on
$I_3(\tau)$ for arbitrary $\delta_1 > 0$. -/
theorem reTermI3_le {d : ℕ} [NeZero d] {T lam γ : ℝ} (hT : 0 < T) (hlam : lam ∈ Ioo 0 1)
    (hγ : 2 ≤ γ) {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ C₃ ≥ 0, ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      reTermI3 lam ν r U τ ≤
        C₃ * (∫ t in Ioo 0 τ, relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t)) +
          δ₁ * nonlocalRelDiss lam ν U τ + δ₁ * D τ := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨r_min, r_max, hr_min_pos, hr_le, hr_mm⟩ := exists_r_min_max_of_isSmooth hT hsmooth
  set δ : ℝ := min (1 / 4 : ℝ) (min (r_min / 2) (1 / (2 * r_max + 1)))
  have hr_max0 : 0 ≤ r_max := hr_min_pos.le.trans hr_le
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_in_δ : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, r t x ∈ Icc δ δ⁻¹ := fun t ht x ↦ by
    have h1 : δ ≤ r_min / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ 1 / (2 * r_max + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hinv : 2 * r_max + 1 ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hδ0]; simpa [one_div] using h2
    exact ⟨by linarith [(hr_mm t ht x).1], by linarith [(hr_mm t ht x).2]⟩
  obtain ⟨c_P, hc_P, hcoerc⟩ := exists_relativePressurePotential_coercive hγ hδ0 hδ_half
  obtain ⟨C_lam, hC_lam, hcompat_all⟩ := hsol.compatibility
  have hcompat := hcompat_all U hsmooth.U_c1
  obtain ⟨F_bd, hF_bd0, hF_bd⟩ := exists_norm_alignmentForcePV_le hT.le hlam hsmooth
  obtain ⟨MU, hMU0, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT.le
  obtain ⟨Mv, hMv0, hbdd_v⟩ := hsol.vel_sq_bdd
  obtain ⟨_, _, hbdd_E⟩ := hsol.energy_bdd
  set M_m : ℝ := 1 + ((2 * Real.pi) ^ d)⁻¹ * Mv + MU
  set η : ℝ := δ₁ / C_lam
  have hη : 0 < η := div_pos hδ₁ hC_lam
  set K_A : ℝ := max 1 ((F_bd ^ 2 / 2) * max (2 / (δ * c_P)) c_P⁻¹)
  set K_B : ℝ := ((F_bd * δ⁻¹) ^ 2 / η + 2 * F_bd * δ⁻¹ * M_m) * c_P⁻¹
  set C₃ : ℝ := K_A + K_B
  have hC₃0 : 0 ≤ C₃ := by
    have : 0 ≤ K_A := le_max_of_le_left zero_le_one
    have : 0 ≤ K_B := by positivity
    linarith
  have hI3_prod := integrableOn_reTermI3_integrand hT hlam hγ hsol hsmooth
  obtain ⟨_, _, hre_slice, hre_int⟩ :=
    relativeEnergy_pairing_integrableOn_and_bdd hT hγ hsol hsmooth
  have hcomp_int := integrableOn_compat_integrand hT hγ hsol hsmooth.U_c1
  refine ⟨C₃, hC₃0, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hcompat] with τ hτ hτ_comp
  obtain ⟨hi_I3, hs_I3⟩ := integrableOn_Ioo_slices hτ hI3_prod
  have hi_re : Integrable (fun t ↦ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t))
      (volume.restrict (Ioo 0 τ)) := hre_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
  have hi_cp : Integrable (fun t ↦ ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
      ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
        (U t x - torusMean (U t))‖ ^ 2)) (volume.restrict (Ioo 0 τ)) :=
    hcomp_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
  have hmain_int : reTermI3 lam ν r U τ ≤
      C₃ * (∫ t in Ioo 0 τ, relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t)) +
        η * ∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
          ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
            (U t x - torusMean (U t))‖ ^ 2) := by
    rw [reTermI3_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi_re.const_mul C₃) (hi_cp.const_mul η)]
    refine integral_mono_ae hi_I3 ((hi_re.const_mul C₃).add (hi_cp.const_mul η)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_Ioo_of_le hτ.2.le hre_slice,
      ae_Ioo_of_le hτ.2.le hbdd_E, ae_Ioo_of_le hτ.2.le hbdd_v, hs_I3] with
      t ht ⟨hre_x, _⟩ ⟨htE_z, _, _⟩ ⟨htV_z, htV_x, htV_le⟩ hI3_x
    have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩
    set v_bar := torusMean (fun y ↦ youngMeanVel (ν (t, y)))
    set U_bar := torusMean (U t)
    have hνt : IsYoungMeasure (fun y : PeriodicTorus d ↦ ν (t, y)) :=
      hsol.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
    have hm_diff_le : ‖U_bar - v_bar‖ ≤ M_m := by
      have hw_y := integrable_youngMeanVel_of_vel_sq hνt htV_z htV_x
      have hU_y : Integrable (U t) volume :=
        (hsmooth.U_c1.isC1Torus ht_cc).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hv_n : ‖v_bar‖ ≤ 1 + ((2 * Real.pi) ^ d)⁻¹ * Mv :=
        norm_torusMean_youngMeanVel_le hνt htV_z htV_x htV_le
      have hU_n : ‖U_bar‖ ≤ MU := by
        dsimp only [U_bar]
        rw [torusMean_def, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc ((2 * Real.pi) ^ d)⁻¹ * ‖∫ y, U t y‖
            ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ _y : PeriodicTorus d, MU :=
              mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
                (integral_mono hU_y.norm (integrable_const MU) fun y ↦
                  (norm_le_torusC1Norm (hsmooth.U_c1.isC1Torus ht_cc) y).trans (hMU t ht_cc)))
                (by positivity)
          _ = MU := by
              rw [integral_const, volume_real_periodicTorus_univ, smul_eq_mul]
              have hpi : (2 * Real.pi) ^ d ≠ 0 := by positivity
              field_simp [hpi]
      exact (norm_sub_le _ _).trans (by dsimp [M_m]; linarith)
    have hcp_x : Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν (t, x)) (fun z ↦
        ‖(stateVel z - v_bar) - (U t x - U_bar)‖ ^ 2)) volume := by
      have hm_c : StronglyMeasurable fun x : PeriodicTorus d ↦ youngPairing (ν (t, x)) (fun z ↦
          ‖(stateVel z - v_bar) - (U t x - U_bar)‖ ^ 2) :=
        hνt.stronglyMeasurable_youngPairing_caratheodory
          ⟨fun z ↦ ((continuous_const.sub
              ((hsmooth.U_c1.isC1Torus ht_cc).continuous.sub continuous_const)).norm.pow 2
              ).measurable,
            fun _ ↦ ((((continuous_stateVel d).sub continuous_const).sub
              continuous_const).norm.pow 2)⟩
      set B_w : ℝ := ‖v_bar‖ + MU + ‖U_bar‖
      refine ((htV_x.const_mul 2).add (integrable_const (2 * B_w ^ 2))).mono'
        hm_c.aestronglyMeasurable ?_
      filter_upwards [htV_z] with x hxV
      simp only [Pi.add_apply]
      have := hsol.young_ν.isProbabilityMeasure (t, x)
      rw [Real.norm_of_nonneg
        (by rw [youngPairing_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _)]
      have hWx : ‖v_bar + (U t x - U_bar)‖ ≤ B_w := by
        have h1 := (norm_add_le v_bar (U t x - U_bar)).trans (add_le_add le_rfl
          ((norm_sub_le (U t x) U_bar).trans (add_le_add
            ((norm_le_torusC1Norm (hsmooth.U_c1.isC1Torus ht_cc) x).trans (hMU t ht_cc)) le_rfl)))
        dsimp only [B_w]; linarith
      have hz_int : Integrable (fun z : StateSpace d ↦
          ‖(stateVel z - v_bar) - (U t x - U_bar)‖ ^ 2) (ν (t, x)) :=
        ((hxV.const_mul 2).add (integrable_const (2 * B_w ^ 2))).mono'
          ((((continuous_stateVel d).sub continuous_const).sub
            continuous_const).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
            rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
            have heq : (stateVel z - v_bar) - (U t x - U_bar) =
                stateVel z - (v_bar + (U t x - U_bar)) := by abel
            rw [heq]
            have := norm_sub_le (stateVel z) (v_bar + (U t x - U_bar))
            nlinarith [sq_nonneg (‖stateVel z‖ - ‖v_bar + (U t x - U_bar)‖),
              norm_nonneg (stateVel z), norm_nonneg (v_bar + (U t x - U_bar)),
              norm_nonneg (stateVel z - (v_bar + (U t x - U_bar))),
              pow_le_pow_left₀ (norm_nonneg _) hWx 2])
      calc youngPairing (ν (t, x)) (fun z ↦ ‖(stateVel z - v_bar) - (U t x - U_bar)‖ ^ 2)
          ≤ youngPairing (ν (t, x)) (fun z ↦ 2 * ‖stateVel z‖ ^ 2 + 2 * B_w ^ 2) :=
            youngPairing_mono_ae hz_int ((hxV.const_mul 2).add (integrable_const _))
              (Eventually.of_forall fun z ↦ by
                dsimp only
                have heq : (stateVel z - v_bar) - (U t x - U_bar) =
                    stateVel z - (v_bar + (U t x - U_bar)) := by abel
                rw [heq]
                have := norm_sub_le (stateVel z) (v_bar + (U t x - U_bar))
                nlinarith [sq_nonneg (‖stateVel z‖ - ‖v_bar + (U t x - U_bar)‖),
                  norm_nonneg (stateVel z), norm_nonneg (v_bar + (U t x - U_bar)),
                  norm_nonneg (stateVel z - (v_bar + (U t x - U_bar))),
                  pow_le_pow_left₀ (norm_nonneg _) hWx 2])
        _ = 2 * youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) + 2 * B_w ^ 2 := by
            rw [youngPairing_add (hxV.const_mul 2) (integrable_const _),
              youngPairing_const_mul, youngPairing_const]
    rw [relativeEnergy_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hre_x.const_mul C₃) (hcp_x.const_mul η)]
    refine integral_mono_ae hI3_x ((hre_x.const_mul C₃).add (hcp_x.const_mul η)) ?_
    filter_upwards [htE_z, htV_z] with x hxE hxV
    have := hsol.young_ν.isProbabilityMeasure (t, x)
    have hrx_pos : 0 < r t x := hsmooth.r_pos t ht_cc x
    have hrx_δ := hr_in_δ t ht_cc x
    obtain ⟨hc_in, hc_out⟩ := hcoerc (r t x) hrx_δ
    have hi3_z : Integrable (fun z : StateSpace d ↦ (stateDensity z - r t x) *
        ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫) (ν (t, x)) := by
      obtain ⟨_, hs_int, hsv_int, _⟩ := integrable_state_moments_of_energy hγ hxE
      obtain ⟨hvel_int, _⟩ := integrable_stateVel_of_sq hxV
      have h1 := hs_int.mul_const ⟪U t x, alignmentForcePV lam (r t) (U t) x⟫
      have h2 : Integrable
          (fun z : StateSpace d ↦ ⟪stateDensity z • stateVel z, alignmentForcePV lam (r t) (U t) x⟫)
          (ν (t, x)) :=
        ((innerSL ℝ (alignmentForcePV lam (r t) (U t) x)).integrable_comp hsv_int).congr
          (Eventually.of_forall fun _ ↦ by simp only [innerSL_apply_apply, real_inner_comm])
      have h3 : Integrable
          (fun z : StateSpace d ↦ r t x * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫)
          (ν (t, x)) :=
        (((innerSL ℝ (alignmentForcePV lam (r t) (U t) x)).integrable_comp
          ((integrable_const (U t x)).sub hvel_int)).const_mul (r t x)).congr
          (Eventually.of_forall fun _ ↦ by
            simp only [Pi.sub_apply, innerSL_apply_apply, real_inner_comm])
      exact ((h1.sub h2).sub h3).congr (Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, inner_sub_left, real_inner_smul_left]; ring)
    have hre_z := integrable_relativeEnergyIntegrand_slice hγ1 hxE hxV
      (hsmooth.U_c1.isC1Torus ht_cc) hrx_pos
    have hcp_z : Integrable (fun z : StateSpace d ↦
        ‖(stateVel z - v_bar) - (U t x - U_bar)‖ ^ 2) (ν (t, x)) := by
      set Wx := v_bar + (U t x - U_bar)
      exact ((hxV.const_mul 2).add (integrable_const (2 * ‖Wx‖ ^ 2))).mono'
        ((((continuous_stateVel d).sub continuous_const).sub
          continuous_const).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
          rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
          have heq : (stateVel z - v_bar) - (U t x - U_bar) = stateVel z - Wx := by
            dsimp only [Wx]; abel
          rw [heq]
          have := norm_sub_le (stateVel z) Wx
          nlinarith [sq_nonneg (‖stateVel z‖ - ‖Wx‖), norm_nonneg (stateVel z),
            norm_nonneg Wx, norm_nonneg (stateVel z - Wx)])
    rw [youngPairing_apply, youngPairing_apply, youngPairing_apply,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hre_z.const_mul C₃) (hcp_z.const_mul η)]
    refine integral_mono hi3_z ((hre_z.const_mul C₃).add (hcp_z.const_mul η)) fun z ↦ ?_
    set s := stateDensity z
    have hs0 : 0 ≤ s := stateDensity_nonneg z
    have hA_le := hF_bd t ht_cc x
    have hprod_le : (s - r t x) * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫ ≤
        F_bd * |s - r t x| * ‖stateVel z - U t x‖ := by
      calc (s - r t x) * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫
          ≤ |(s - r t x) * ⟪U t x - stateVel z, alignmentForcePV lam (r t) (U t) x⟫| :=
            le_abs_self _
        _ ≤ |s - r t x| * (‖U t x - stateVel z‖ * F_bd) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hA_le (norm_nonneg _))) (abs_nonneg _)
        _ = F_bd * |s - r t x| * ‖stateVel z - U t x‖ := by rw [norm_sub_rev]; ring
    by_cases hs_ge : δ / 2 ≤ s
    · have hs_pos : 0 < s := by linarith
      have hyoung : F_bd * |s - r t x| * ‖stateVel z - U t x‖ ≤
          (F_bd ^ 2 / 2) * ((s - r t x) ^ 2 / s) +
            (1 / 2 : ℝ) * s * ‖stateVel z - U t x‖ ^ 2 := by
        have hsq : 0 ≤ (F_bd * |s - r t x| - s * ‖stateVel z - U t x‖) ^ 2 := sq_nonneg _
        rw [← sub_nonneg]
        have hnum : (F_bd ^ 2 / 2) * ((s - r t x) ^ 2 / s) +
            (1 / 2 : ℝ) * s * ‖stateVel z - U t x‖ ^ 2 -
            F_bd * |s - r t x| * ‖stateVel z - U t x‖ =
            (F_bd * |s - r t x| - s * ‖stateVel z - U t x‖) ^ 2 / (2 * s) := by
          rw [← sq_abs (s - r t x)]; field_simp [hs_pos.ne']; ring
        rw [hnum]; exact div_nonneg hsq (by positivity)
      have hquot : (s - r t x) ^ 2 / s ≤
          max (2 / (δ * c_P)) c_P⁻¹ * relativePressurePotential γ s (r t x) := by
        by_cases hs_hi : s ≤ 2 * δ⁻¹
        · have hs_in4 : s ∈ Icc (δ / 4) (4 * δ⁻¹) := by
            have : 0 < δ⁻¹ := inv_pos.mpr hδ0
            exact ⟨by linarith, by linarith⟩
          have hc1 := hc_in s hs_in4
          have h1 : (s - r t x) ^ 2 / s ≤ (2 / δ) * (s - r t x) ^ 2 := by
            rw [div_le_iff₀ hs_pos]
            have h2s : 1 ≤ (2 / δ) * s := by
              rw [div_mul_eq_mul_div, one_le_div hδ0]; linarith
            have hstep : (s - r t x) ^ 2 ≤ (2 / δ) * s * (s - r t x) ^ 2 := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right h2s (sq_nonneg (s - r t x))
            linarith [show (2 / δ) * s * (s - r t x) ^ 2 = (2 / δ) * (s - r t x) ^ 2 * s by ring]
          have h2 : (s - r t x) ^ 2 ≤ c_P⁻¹ * relativePressurePotential γ s (r t x) := by
            have hm := mul_le_mul_of_nonneg_left hc1 (inv_nonneg.mpr hc_P.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hc_P.ne', one_mul] at hm
          calc (s - r t x) ^ 2 / s
              ≤ (2 / (δ * c_P)) * relativePressurePotential γ s (r t x) := by
                have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / δ by positivity)
                exact h1.trans (this.trans_eq (by ring))
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
                (relativePressurePotential_nonneg hγ1 hs0 hrx_pos)
        · push Not at hs_hi
          have hs_out : s ∉ Icc (δ / 2) (2 * δ⁻¹) := fun hm ↦ hs_hi.not_ge hm.2
          have hc2 := hc_out s hs0 hs_out
          have hsr_le : (s - r t x) ^ 2 / s ≤ 1 + s ^ γ := by
            have hsr : |s - r t x| ≤ s := abs_sub_le_iff.mpr ⟨by linarith, by linarith [hrx_δ.2]⟩
            have hsq : (s - r t x) ^ 2 ≤ s ^ 2 := by
              rw [← sq_abs (s - r t x)]; exact pow_le_pow_left₀ (abs_nonneg _) hsr 2
            have hdiv : (s - r t x) ^ 2 / s ≤ s := by
              rw [div_le_iff₀ hs_pos]; simpa only [sq] using hsq
            exact hdiv.trans (self_le_one_add_rpow (by linarith : 1 ≤ γ) hs0)
          have h2 : 1 + s ^ γ ≤ c_P⁻¹ * relativePressurePotential γ s (r t x) := by
            have := mul_le_mul_of_nonneg_left hc2 (inv_nonneg.mpr hc_P.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hc_P.ne', one_mul] at this
          calc (s - r t x) ^ 2 / s ≤ c_P⁻¹ * relativePressurePotential γ s (r t x) :=
                hsr_le.trans h2
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
                (relativePressurePotential_nonneg hγ1 hs0 hrx_pos)
      have hKA_le : (F_bd ^ 2 / 2) * ((s - r t x) ^ 2 / s) +
          (1 / 2 : ℝ) * s * ‖stateVel z - U t x‖ ^ 2 ≤
          K_A * relativeEnergyIntegrand γ (r t) (U t) x z := by
        rw [relativeEnergyIntegrand_def]
        have hk_le : (1 / 2 : ℝ) * s * ‖stateVel z - U t x‖ ^ 2 ≤
            K_A * ((1 / 2 : ℝ) * stateDensity z * ‖stateVel z - U t x‖ ^ 2) := by
          simpa only [s, one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 _)
            (mul_nonneg (mul_nonneg (by positivity) hs0) (sq_nonneg _))
        have hp_le : (F_bd ^ 2 / 2) * ((s - r t x) ^ 2 / s) ≤
            K_A * relativePressurePotential γ (stateDensity z) (r t x) :=
          ((mul_le_mul_of_nonneg_left hquot (by positivity)).trans_eq
            (mul_assoc _ _ _).symm).trans
            (mul_le_mul_of_nonneg_right (le_max_right 1 _)
              (relativePressurePotential_nonneg hγ1 hs0 hrx_pos))
        linarith
      have hKB_re0 : 0 ≤ K_B * relativeEnergyIntegrand γ (r t) (U t) x z :=
        mul_nonneg (by dsimp only [K_B]; positivity) (relativeEnergyIntegrand_nonneg hγ1 hrx_pos z)
      have hcp0 : 0 ≤ η * ‖(stateVel z - v_bar) - (U t x - U_bar)‖ ^ 2 := by positivity
      have hsplit : K_A * relativeEnergyIntegrand γ (r t) (U t) x z +
          K_B * relativeEnergyIntegrand γ (r t) (U t) x z =
          C₃ * relativeEnergyIntegrand γ (r t) (U t) x z := by dsimp only [C₃]; ring
      linarith
    · push Not at hs_ge
      have hs_out : s ∉ Icc (δ / 2) (2 * δ⁻¹) := fun hm ↦ hs_ge.not_ge hm.1
      have hc2 := hc_out s hs0 hs_out
      have h1_le_P : 1 ≤ c_P⁻¹ * relativePressurePotential γ s (r t x) := by
        have h1s : 1 ≤ 1 + s ^ γ := le_add_of_nonneg_right (Real.rpow_nonneg hs0 γ)
        have := mul_le_mul_of_nonneg_left hc2 (inv_nonneg.mpr hc_P.le)
        rw [← mul_assoc, inv_mul_cancel₀ hc_P.ne', one_mul] at this
        exact h1s.trans this
      have hδ_inv_gt : 2 < δ⁻¹ := by
        rw [lt_inv_comm₀ zero_lt_two hδ0]; linarith
      have hsr_le : |s - r t x| ≤ 2 * δ⁻¹ := by
        calc |s - r t x| ≤ |s| + |r t x| := abs_sub _ _
          _ = s + r t x := by rw [abs_of_nonneg hs0, abs_of_nonneg hrx_pos.le]
          _ ≤ δ / 2 + δ⁻¹ := add_le_add hs_ge.le hrx_δ.2
          _ ≤ 2 * δ⁻¹ := by linarith
      set Wz := (stateVel z - v_bar) - (U t x - U_bar)
      have hv_split : ‖stateVel z - U t x‖ ≤ ‖Wz‖ + M_m := by
        have heq : stateVel z - U t x = Wz - (U_bar - v_bar) := by dsimp only [Wz]; abel
        rw [heq]; exact (norm_sub_le _ _).trans (add_le_add le_rfl hm_diff_le)
      have hB1 : F_bd * |s - r t x| * ‖stateVel z - U t x‖ ≤
          2 * F_bd * δ⁻¹ * ‖Wz‖ + 2 * F_bd * δ⁻¹ * M_m := by
        have h1 := mul_le_mul hsr_le hv_split (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 hF_bd0
        have heq : F_bd * (2 * δ⁻¹ * (‖Wz‖ + M_m)) =
            2 * F_bd * δ⁻¹ * ‖Wz‖ + 2 * F_bd * δ⁻¹ * M_m := by ring
        linarith
      have hyoung_η : 2 * F_bd * δ⁻¹ * ‖Wz‖ ≤ η * ‖Wz‖ ^ 2 + (F_bd * δ⁻¹) ^ 2 / η := by
        rw [← sub_nonneg]
        have hnum : η * ‖Wz‖ ^ 2 + (F_bd * δ⁻¹) ^ 2 / η - 2 * F_bd * δ⁻¹ * ‖Wz‖ =
            (η * ‖Wz‖ - F_bd * δ⁻¹) ^ 2 / η := by field_simp [hη.ne']; ring
        rw [hnum]; exact div_nonneg (sq_nonneg _) hη.le
      have hKB_le : ((F_bd * δ⁻¹) ^ 2 / η + 2 * F_bd * δ⁻¹ * M_m) ≤
          K_B * relativePressurePotential γ s (r t x) := by
        have hc0 : 0 ≤ (F_bd * δ⁻¹) ^ 2 / η + 2 * F_bd * δ⁻¹ * M_m := by positivity
        simpa [K_B, mul_assoc] using mul_le_mul_of_nonneg_left h1_le_P hc0
      have hKAr0 : 0 ≤ K_A * relativeEnergyIntegrand γ (r t) (U t) x z :=
        mul_nonneg (le_max_of_le_left zero_le_one) (relativeEnergyIntegrand_nonneg hγ1 hrx_pos z)
      have hKB_re : K_B * relativePressurePotential γ s (r t x) ≤
          K_B * relativeEnergyIntegrand γ (r t) (U t) x z :=
        mul_le_mul_of_nonneg_left
          (by rw [relativeEnergyIntegrand_def]
              exact le_add_of_nonneg_left
                (mul_nonneg (mul_nonneg (by positivity) hs0) (sq_nonneg _)))
          (by dsimp only [K_B]; positivity)
      have hsplit : K_A * relativeEnergyIntegrand γ (r t) (U t) x z +
          K_B * relativeEnergyIntegrand γ (r t) (U t) x z =
          C₃ * relativeEnergyIntegrand γ (r t) (U t) x z := by dsimp only [C₃]; ring
      dsimp only [Wz] at hyoung_η
      linarith
  have hη_comp : η * (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d, youngPairing (ν (t, x)) (fun z ↦
      ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
        (U t x - torusMean (U t))‖ ^ 2)) ≤
      δ₁ * nonlocalRelDiss lam ν U τ + δ₁ * D τ := by
    have hm := mul_le_mul_of_nonneg_left hτ_comp hη.le
    have hηC : η * C_lam = δ₁ := div_mul_cancel₀ δ₁ hC_lam.ne'
    rw [← nonlocalRelDiss_def] at hm
    calc _ ≤ η * (C_lam * nonlocalRelDiss lam ν U τ + C_lam * D τ) := hm
      _ = (η * C_lam) * nonlocalRelDiss lam ν U τ + (η * C_lam) * D τ := by ring
      _ = δ₁ * nonlocalRelDiss lam ν U τ + δ₁ * D τ := by rw [hηC]
  linarith

private lemma pointwise_reTermI4_density_bound {γ δ c_P c_ρ : ℝ} (hγ : 2 ≤ γ)
    (hδ0 : 0 < δ) (hc_P : 0 < c_P) (hc_ρ : 0 < c_ρ)
    (hcoerc : ∀ r ∈ Icc δ δ⁻¹,
      (∀ s ∈ Icc (δ / 4) (4 * δ⁻¹), c_P * (s - r) ^ 2 ≤ relativePressurePotential γ s r) ∧
      (∀ s, 0 ≤ s → s ∉ Icc (δ / 2) (2 * δ⁻¹) →
        c_P * (1 + s ^ γ) ≤ relativePressurePotential γ s r))
    {r₁ r₂ s s' : ℝ} (hr₁ : r₁ ∈ Icc δ δ⁻¹) (hr₂ : r₂ ∈ Icc δ δ⁻¹)
    (hs : c_ρ ≤ s) (hs' : c_ρ ≤ s') :
    (s * s' - r₁ * r₂) ^ 2 / (s * s') ≤
      max (32 / (δ ^ 4 * c_P)) ((1 + 4 * δ⁻¹ ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2) / c_P) *
        (relativePressurePotential γ s r₁ + relativePressurePotential γ s' r₂) := by
  have hγ1 : 1 < γ := by linarith
  have hs0 : 0 ≤ s := hc_ρ.le.trans hs
  have hs'0 : 0 ≤ s' := hc_ρ.le.trans hs'
  have hr₁_pos : 0 < r₁ := hδ0.trans_le hr₁.1
  have hr₂_pos : 0 < r₂ := hδ0.trans_le hr₂.1
  have hss'_pos : 0 < s * s' := mul_pos (hc_ρ.trans_le hs) (hc_ρ.trans_le hs')
  have hp1_nn := relativePressurePotential_nonneg hγ1 hs0 hr₁_pos
  have hp2_nn := relativePressurePotential_nonneg hγ1 hs'0 hr₂_pos
  by_cases h_in : s ∈ Icc (δ / 2) (2 * δ⁻¹) ∧ s' ∈ Icc (δ / 2) (2 * δ⁻¹)
  · rcases h_in with ⟨hsi, hs'i⟩
    have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ0
    have hs4 : s ∈ Icc (δ / 4) (4 * δ⁻¹) := ⟨by linarith [hsi.1], by linarith [hsi.2]⟩
    have hs'4 : s' ∈ Icc (δ / 4) (4 * δ⁻¹) := ⟨by linarith [hs'i.1], by linarith [hs'i.2]⟩
    have hc1 := (hcoerc r₁ hr₁).1 s hs4
    have hc2 := (hcoerc r₂ hr₂).1 s' hs'4
    have hnum : (s * s' - r₁ * r₂) ^ 2 ≤
        8 * δ⁻¹ ^ 2 * ((s - r₁) ^ 2 + (s' - r₂) ^ 2) := by
      have hid : s * s' - r₁ * r₂ = s' * (s - r₁) + r₁ * (s' - r₂) := by ring
      have hs'2 : s' ^ 2 ≤ 4 * δ⁻¹ ^ 2 := by nlinarith [hs'i.2]
      have hr₁2 : r₁ ^ 2 ≤ 4 * δ⁻¹ ^ 2 := by nlinarith [hr₁.2, hr₁_pos]
      rw [hid]
      nlinarith [sq_nonneg (s' * (s - r₁) - r₁ * (s' - r₂)), sq_nonneg (s - r₁),
        sq_nonneg (s' - r₂)]
    have hden : δ ^ 2 / 4 ≤ s * s' := by nlinarith [hsi.1, hs'i.1]
    have hdiv : (s * s' - r₁ * r₂) ^ 2 / (s * s') ≤
        (32 / δ ^ 4) * ((s - r₁) ^ 2 + (s' - r₂) ^ 2) := by
      rw [div_le_iff₀ hss'_pos]
      have h1 : (32 / δ ^ 4) * (δ ^ 2 / 4) = 8 * δ⁻¹ ^ 2 := by field_simp [hδ0.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left hden
        (mul_nonneg (show (0 : ℝ) ≤ 32 / δ ^ 4 by positivity)
          (add_nonneg (sq_nonneg (s - r₁)) (sq_nonneg (s' - r₂))))
      calc (s * s' - r₁ * r₂) ^ 2
          ≤ 8 * δ⁻¹ ^ 2 * ((s - r₁) ^ 2 + (s' - r₂) ^ 2) := hnum
        _ = ((32 / δ ^ 4) * (δ ^ 2 / 4)) * ((s - r₁) ^ 2 + (s' - r₂) ^ 2) := by rw [h1]
        _ = (32 / δ ^ 4) * ((s - r₁) ^ 2 + (s' - r₂) ^ 2) * (δ ^ 2 / 4) := by ring
        _ ≤ (32 / δ ^ 4) * ((s - r₁) ^ 2 + (s' - r₂) ^ 2) * (s * s') := h2
    have hco : (s - r₁) ^ 2 + (s' - r₂) ^ 2 ≤
        c_P⁻¹ * (relativePressurePotential γ s r₁ + relativePressurePotential γ s' r₂) := by
      have hsum : c_P * ((s - r₁) ^ 2 + (s' - r₂) ^ 2) ≤
          relativePressurePotential γ s r₁ + relativePressurePotential γ s' r₂ := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc_P.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_P.ne', one_mul] at hm
    calc (s * s' - r₁ * r₂) ^ 2 / (s * s')
        ≤ (32 / (δ ^ 4 * c_P)) *
            (relativePressurePotential γ s r₁ + relativePressurePotential γ s' r₂) := by
          have := mul_le_mul_of_nonneg_left hco (show (0 : ℝ) ≤ 32 / δ ^ 4 by positivity)
          exact hdiv.trans (this.trans_eq (by ring))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hp1_nn hp2_nn)
  · have hbase : (s * s' - r₁ * r₂) ^ 2 / (s * s') ≤
        s ^ 2 + s' ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 := by
      have hnum : (s * s' - r₁ * r₂) ^ 2 ≤ 2 * (s * s') ^ 2 + 2 * δ⁻¹ ^ 4 := by
        have hr12 : r₁ * r₂ ≤ δ⁻¹ ^ 2 := by
          have := mul_le_mul hr₁.2 hr₂.2 hr₂_pos.le (inv_pos.mpr hδ0).le
          simpa [sq] using this
        have hrr2 : (r₁ * r₂) ^ 2 ≤ δ⁻¹ ^ 4 := by
          have := pow_le_pow_left₀ (mul_nonneg hr₁_pos.le hr₂_pos.le) hr12 2
          simpa [ ← pow_mul] using this
        nlinarith [sq_nonneg (s * s' + r₁ * r₂)]
      have hc2_le : c_ρ ^ 2 ≤ s * s' := by nlinarith
      have hd1 : 2 * δ⁻¹ ^ 4 / (s * s') ≤ 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc2_le
      calc (s * s' - r₁ * r₂) ^ 2 / (s * s')
          ≤ (2 * (s * s') ^ 2 + 2 * δ⁻¹ ^ 4) / (s * s') :=
            div_le_div_of_nonneg_right hnum hss'_pos.le
        _ = 2 * (s * s') + 2 * δ⁻¹ ^ 4 / (s * s') := by
            rw [add_div]; congr 1; field_simp [hss'_pos.ne']
        _ ≤ (s ^ 2 + s' ^ 2) + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 := by
            nlinarith [sq_nonneg (s - s')]
    set K_out : ℝ := 1 + 4 * δ⁻¹ ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2
    have hsum_out : s ^ 2 + s' ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 ≤
        (K_out / c_P) *
          (relativePressurePotential γ s r₁ + relativePressurePotential γ s' r₂) := by
      by_cases hs_in : s ∈ Icc (δ / 2) (2 * δ⁻¹)
      · have hs'_out : s' ∉ Icc (δ / 2) (2 * δ⁻¹) := fun h2 ↦ h_in ⟨hs_in, h2⟩
        have hc2 := (hcoerc r₂ hr₂).2 s' hs'0 hs'_out
        have hs2 : s ^ 2 ≤ 4 * δ⁻¹ ^ 2 := by nlinarith [hs_in.2]
        have hs'2 := sq_le_one_add_rpow hγ hs'0
        have hlhs : s ^ 2 + s' ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 ≤ K_out * (1 + s' ^ γ) := by
          dsimp [K_out]
          have : 0 ≤ s' ^ γ := Real.rpow_nonneg hs'0 γ
          have : 0 ≤ 4 * δ⁻¹ ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 := by positivity
          nlinarith
        have hP : 1 + s' ^ γ ≤ c_P⁻¹ * relativePressurePotential γ s' r₂ := by
          have := mul_le_mul_of_nonneg_left hc2 (inv_nonneg.mpr hc_P.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc_P.ne', one_mul] at this
        calc s ^ 2 + s' ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2
            ≤ (K_out / c_P) * relativePressurePotential γ s' r₂ :=
              hlhs.trans ((mul_le_mul_of_nonneg_left hP (by dsimp [K_out]; positivity)).trans_eq
                (by ring))
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp1_nn)
              (by dsimp [K_out]; positivity)
      · have hc1 := (hcoerc r₁ hr₁).2 s hs0 hs_in
        have hs2 := sq_le_one_add_rpow hγ hs0
        have hP1 : 1 + s ^ γ ≤ c_P⁻¹ * relativePressurePotential γ s r₁ := by
          have := mul_le_mul_of_nonneg_left hc1 (inv_nonneg.mpr hc_P.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc_P.ne', one_mul] at this
        by_cases hs'_in : s' ∈ Icc (δ / 2) (2 * δ⁻¹)
        · have hs'2 : s' ^ 2 ≤ 4 * δ⁻¹ ^ 2 := by nlinarith [hs'_in.2]
          have hlhs : s ^ 2 + s' ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 ≤ K_out * (1 + s ^ γ) := by
            dsimp [K_out]
            have : 0 ≤ s ^ γ := Real.rpow_nonneg hs0 γ
            have : 0 ≤ 4 * δ⁻¹ ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 := by positivity
            nlinarith
          calc s ^ 2 + s' ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2
              ≤ (K_out / c_P) * relativePressurePotential γ s r₁ :=
                hlhs.trans ((mul_le_mul_of_nonneg_left hP1
                  (by dsimp [K_out]; positivity)).trans_eq (by ring))
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp2_nn)
                (by dsimp [K_out]; positivity)
        · have hc2 := (hcoerc r₂ hr₂).2 s' hs'0 hs'_in
          have hs'2 := sq_le_one_add_rpow hγ hs'0
          have hP2 : 1 + s' ^ γ ≤ c_P⁻¹ * relativePressurePotential γ s' r₂ := by
            have := mul_le_mul_of_nonneg_left hc2 (inv_nonneg.mpr hc_P.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hc_P.ne', one_mul] at this
          have hlhs : s ^ 2 + s' ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 ≤
              K_out * ((1 + s ^ γ) + (1 + s' ^ γ)) := by
            dsimp [K_out]
            have : 0 ≤ s ^ γ := Real.rpow_nonneg hs0 γ
            have : 0 ≤ s' ^ γ := Real.rpow_nonneg hs'0 γ
            have : 0 ≤ 4 * δ⁻¹ ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2 := by positivity
            nlinarith
          calc s ^ 2 + s' ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2
              ≤ K_out * (c_P⁻¹ * relativePressurePotential γ s r₁ +
                  c_P⁻¹ * relativePressurePotential γ s' r₂) :=
                hlhs.trans (mul_le_mul_of_nonneg_left (add_le_add hP1 hP2)
                  (by dsimp [K_out]; positivity))
            _ = _ := by ring
    exact (hbase.trans hsum_out).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hp1_nn hp2_nn))

/-- **Step 3** (`\eqref{today106}`): Binary-tensor support and relative-pressure coercivity bound
on $I_4(\tau)$ for arbitrary $\delta_1 > 0$. -/
theorem reTermI4_le {d : ℕ} [NeZero d] {T lam γ : ℝ} (hT : 0 < T) (hlam : lam ∈ Ioo 0 1)
    (hγ : 2 ≤ γ) {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ C₄ ≥ 0, ∀ τ ∈ Ioo 0 T,
      reTermI4 lam ν r U τ ≤
        C₄ * (∫ t in Ioo 0 τ, relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t)) +
          δ₁ * nonlocalRelDiss lam ν U τ := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨r_min, r_max, hr_min_pos, hr_le, hr_mm⟩ := exists_r_min_max_of_isSmooth hT hsmooth
  obtain ⟨c_ρ, hc_ρ, hsupp⟩ := hsol.support_binaryTensor_subset
  set δ : ℝ := min (1 / 4 : ℝ) (min (r_min / 2) (1 / (2 * r_max + 1)))
  have hr_max0 : 0 ≤ r_max := hr_min_pos.le.trans hr_le
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_in_δ : ∀ t ∈ Icc 0 T, ∀ x : PeriodicTorus d, r t x ∈ Icc δ δ⁻¹ := fun t ht x ↦ by
    have h1 : δ ≤ r_min / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ 1 / (2 * r_max + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hinv : 2 * r_max + 1 ≤ δ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hδ0]; simpa [one_div] using h2
    exact ⟨by linarith [(hr_mm t ht x).1], by linarith [(hr_mm t ht x).2]⟩
  obtain ⟨c_P, hc_P, hcoerc⟩ := exists_relativePressurePotential_coercive hγ hδ0 hδ_half
  obtain ⟨MU, hMU0, hMU⟩ := hsmooth.U_c1.torusC1Norm_bdd hT.le
  set I_k : ℝ := ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
  have hIk0 : 0 ≤ I_k := integral_nonneg fun _ ↦
    mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg _ _)
  set K₄ : ℝ := max (32 / (δ ^ 4 * c_P)) ((1 + 4 * δ⁻¹ ^ 2 + 2 * δ⁻¹ ^ 4 / c_ρ ^ 2) / c_P)
  have hK₄0 : 0 ≤ K₄ := le_max_of_le_left (by positivity)
  set C_a : ℝ := K₄ / (16 * δ₁)
  have hC_a0 : 0 ≤ C_a := by positivity
  set C₄ : ℝ := 2 * C_a * MU ^ 2 * I_k
  have hC₄0 : 0 ≤ C₄ := by positivity
  have hI4_prod := integrableOn_reTermI4_integrand hT hlam hγ hsol hsmooth
  have hND_prod := integrableOn_nonlocalRelDiss_integrand hT hlam hγ hsol hsmooth
  obtain ⟨_, _, hre_slice, hre_int⟩ :=
    relativeEnergy_pairing_integrableOn_and_bdd hT hγ hsol hsmooth
  obtain ⟨_, _, hbdd_E⟩ := hsol.energy_bdd
  obtain ⟨_, _, hbdd_v⟩ := hsol.vel_sq_bdd
  refine ⟨C₄, hC₄0, fun τ hτ ↦ ?_⟩
  obtain ⟨hi_I4, hs_I4⟩ := integrableOn_Ioo_slices hτ hI4_prod
  obtain ⟨hi_ND, hs_ND⟩ := integrableOn_Ioo_slices hτ hND_prod
  have hi_re : Integrable (fun t ↦ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t))
      (volume.restrict (Ioo 0 τ)) := hre_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
  rw [reTermI4_def, nonlocalRelDiss_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hi_re.const_mul C₄) (hi_ND.const_mul δ₁)]
  refine integral_mono_ae (hi_I4.const_mul _) ((hi_re.const_mul C₄).add (hi_ND.const_mul δ₁)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_Ioo_of_le hτ.2.le hsupp,
    ae_Ioo_of_le hτ.2.le hre_slice, ae_Ioo_of_le hτ.2.le hbdd_E,
    ae_Ioo_of_le hτ.2.le hbdd_v, hs_I4, hs_ND] with
    t ht ht_supp ⟨hre_x, _⟩ ⟨htE_z, _, _⟩ ⟨htV_z, _, _⟩ hI4_p hND_p
  have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩
  have hU_c1 := hsmooth.U_c1.isC1Torus ht_cc
  have hMU_t := hMU t ht_cc
  let P_x : PeriodicTorus d → ℝ := fun x ↦
    youngPairing (ν (t, x)) (fun z ↦ relativePressurePotential γ (stateDensity z) (r t x))
  have hPx_nn : ∀ x, 0 ≤ P_x x := fun x ↦ by
    dsimp only [P_x]
    rw [youngPairing_apply]
    exact integral_nonneg fun z ↦
      relativePressurePotential_nonneg hγ1 (stateDensity_nonneg z) (hsmooth.r_pos t ht_cc x)
  have hPx_le_re : ∀ᵐ x : PeriodicTorus d ∂volume,
      P_x x ≤ youngPairing (ν (t, x)) (relativeEnergyIntegrand γ (r t) (U t) x) := by
    filter_upwards [htE_z, htV_z] with x hxE hxV
    have := hsol.young_ν.isProbabilityMeasure (t, x)
    have hrx_pos := hsmooth.r_pos t ht_cc x
    have hre_z := integrable_relativeEnergyIntegrand_slice hγ1 hxE hxV hU_c1 hrx_pos
    have hp_z : Integrable (fun z : StateSpace d ↦
        relativePressurePotential γ (stateDensity z) (r t x)) (ν (t, x)) :=
      hre_z.mono' ((continuous_relativePressurePotential hγ1.le).comp
        ((continuous_stateDensity d).prodMk continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (relativePressurePotential_nonneg hγ1 (stateDensity_nonneg z)
            hrx_pos), relativeEnergyIntegrand_def]
          exact le_add_of_nonneg_left
            (mul_nonneg (mul_nonneg (by positivity) (stateDensity_nonneg z)) (sq_nonneg _)))
    exact youngPairing_mono_ae hp_z hre_z (Eventually.of_forall fun z ↦ by
      rw [relativeEnergyIntegrand_def]
      exact le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg (by positivity) (stateDensity_nonneg z)) (sq_nonneg _)))
  have hPx_int : Integrable P_x volume := by
    have hνt : IsYoungMeasure (fun x : PeriodicTorus d ↦ ν (t, x)) :=
      hsol.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
    have hm : StronglyMeasurable P_x :=
      hνt.stronglyMeasurable_youngPairing_caratheodory
        ⟨fun _ ↦ ((continuous_relativePressurePotential hγ1.le).comp
            (continuous_const.prodMk (hsmooth.r_c1.isC1Torus ht_cc).continuous)).measurable,
          fun _ ↦ (continuous_relativePressurePotential hγ1.le).comp
            ((continuous_stateDensity d).prodMk continuous_const)⟩
    refine hre_x.mono' hm.aestronglyMeasurable (hPx_le_re.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (hPx_nn x)]; exact hx
  let K_U : PeriodicTorus d × PeriodicTorus d → ℝ :=
    fun p ↦ ‖U t p.1 - U t p.2‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)
  have hKU_meas : AEStronglyMeasurable K_U (volume.prod volume) :=
    (((hU_c1.continuous.comp continuous_fst).sub
      (hU_c1.continuous.comp continuous_snd)).norm.pow 2).aestronglyMeasurable.mul
      ((measurable_periodicFracKernel lam).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hKU_dom : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      MU ^ 2 * (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 * periodicFracKernel lam (p.1 - p.2)))
      (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using
      (integrable_prod_norm_sq_mul_periodicFracKernel (d := d) hlam.1 hlam.2).const_mul (MU ^ 2)
  have hKU_le_dom : ∀ p : PeriodicTorus d × PeriodicTorus d,
      K_U p ≤ MU ^ 2 * (‖torusCenteredRep (p.1 - p.2)‖ ^ 2 *
        periodicFracKernel lam (p.1 - p.2)) := fun p ↦ by
    have hlip := (norm_sub_le_of_isC1Torus hU_c1 p.1 p.2).trans
      (mul_le_mul_of_nonneg_right hMU_t (norm_nonneg _))
    calc K_U p ≤ (MU * ‖torusCenteredRep (p.1 - p.2)‖) ^ 2 * periodicFracKernel lam (p.1 - p.2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlip 2)
            (periodicFracKernel_nonneg _ _)
      _ = _ := by ring
  have hP1K_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ P_x p.1 * K_U p)
      volume := by
    have hm_p1 : AEStronglyMeasurable
        (fun p : PeriodicTorus d × PeriodicTorus d ↦ P_x p.1 * K_U p) (volume.prod volume) :=
      (hPx_int.aestronglyMeasurable.comp_fst).mul hKU_meas
    rw [Measure.volume_eq_prod, integrable_prod_iff hm_p1]
    refine ⟨Eventually.of_forall fun x ↦
      (integrable_norm_sub_sq_mul_periodicFracKernel_of_isC1Torus hlam.1 hlam.2 hU_c1 x
        ).const_mul (P_x x), ?_⟩
    refine (hPx_int.const_mul (MU ^ 2 * I_k)).mono' hm_p1.norm.integral_prod_right'
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hnn_y : ∀ y, 0 ≤ P_x x * K_U (x, y) := fun y ↦
      mul_nonneg (hPx_nn x) (mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg _ _))
    simp_rw [Real.norm_of_nonneg (hnn_y _)]
    rw [Real.norm_of_nonneg (integral_nonneg hnn_y), integral_const_mul]
    have hky := (integral_norm_sub_sq_mul_periodicFracKernel_le hlam.1 hlam.2 hU_c1 x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (torusC1Norm_nonneg hU_c1) hMU_t 2) hIk0)
    exact (mul_le_mul_of_nonneg_left hky (hPx_nn x)).trans_eq (mul_comm _ _)
  have hP2K_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ P_x p.2 * K_U p)
      volume := by
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure (PeriodicTorus d)))
      (ν := volume)).integrable_comp_of_integrable
      (by rwa [← Measure.volume_eq_prod] : Integrable (fun p ↦ P_x p.1 * K_U p)
        (volume.prod volume))
    rw [Measure.volume_eq_prod]
    refine hswap.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, Prod.fst_swap, K_U, Prod.snd_swap]
    rw [norm_sub_rev (U t p.2) (U t p.1),
      show p.2 - p.1 = -(p.1 - p.2) by abel, periodicFracKernel_neg]
  have hp_bound : (∫ p : PeriodicTorus d × PeriodicTorus d,
      -(1 / 2 : ℝ) * (youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
          ⟪U t p.1 - U t p.2, (stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)⟫) *
        periodicFracKernel lam (p.1 - p.2))) ≤
      C_a * (∫ p, (P_x p.1 * K_U p + P_x p.2 * K_U p)) +
        δ₁ * ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2) := by
    rw [integral_const_mul_fn, integral_const_mul_fn,
      integral_add_fn (integrable_const_mul_fn C_a (integrable_add_fn hP1K_int hP2K_int))
        (integrable_const_mul_fn δ₁ hND_p)]
    refine integral_mono_ae (integrable_const_mul_fn _ hI4_p)
      (integrable_add_fn (integrable_const_mul_fn C_a (integrable_add_fn hP1K_int hP2K_int))
        (integrable_const_mul_fn δ₁ hND_p)) ?_
    filter_upwards [ht_supp, Measure.quasiMeasurePreserving_fst.ae htE_z,
      Measure.quasiMeasurePreserving_snd.ae htE_z,
      Measure.quasiMeasurePreserving_fst.ae htV_z,
      Measure.quasiMeasurePreserving_snd.ae htV_z] with p hp_supp hpE1 hpE2 hpV1 hpV2
    have := hsol.young_ν.isProbabilityMeasure (t, p.1)
    have := hsol.young_ν.isProbabilityMeasure (t, p.2)
    have : IsProbabilityMeasure (binaryTensorYoungMeasure ν (t, p)) := by
      rw [binaryTensorYoungMeasure_def]
      exact (hsol.young_ν.fiberBinaryTensorMeasure).isProbabilityMeasure (t, p)
    have hae_w : ∀ᵐ w ∂binaryTensorYoungMeasure ν (t, p),
        c_ρ ≤ stateDensity w.1 ∧ c_ρ ≤ stateDensity w.2 :=
      ae_iff.mpr (measure_mono_null (Set.compl_subset_compl.mpr hp_supp)
        (Measure.measure_compl_support (μ := binaryTensorYoungMeasure ν (t, p))))
    obtain ⟨hss, hdv, _⟩ := integrable_binaryTensor_moments hγ hpE1 hpE2 hpV1 hpV2
    obtain ⟨hv1, _⟩ := integrable_stateVel_of_sq hpV1
    obtain ⟨hv2, _⟩ := integrable_stateVel_of_sq hpV2
    set dU := U t p.1 - U t p.2
    have hss' : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2) (binaryTensorYoungMeasure ν (t, p)) := by
      rw [binaryTensorYoungMeasure_apply]; exact hss
    have hdv' : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2)
        (binaryTensorYoungMeasure ν (t, p)) := by
      rw [binaryTensorYoungMeasure_apply]; exact hdv
    have hm_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ⟪stateVel w.1 - stateVel w.2, dU⟫)
        (binaryTensorYoungMeasure ν (t, p)) := by
      refine (hdv'.add (hss'.mul_const (‖dU‖ ^ 2))).mono'
        ((((continuous_stateDensity d).comp continuous_fst).mul
          ((continuous_stateDensity d).comp continuous_snd)).mul
          (Continuous.inner (𝕜 := ℝ) (((continuous_stateVel d).comp continuous_fst).sub
            ((continuous_stateVel d).comp continuous_snd)) continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ ?_)
      have hs := mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)
      rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
      have := abs_real_inner_le_norm (stateVel w.1 - stateVel w.2) dU
      nlinarith [sq_nonneg (‖stateVel w.1 - stateVel w.2‖ - ‖dU‖)]
    have hrr_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        r t p.1 * r t p.2 * ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)
        (binaryTensorYoungMeasure ν (t, p)) := by
      have hi1 : Integrable (fun w : StateSpace d × StateSpace d ↦ ⟪dU, stateVel w.1⟫)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]
        exact (((innerSL ℝ dU).integrable_comp hv1).congr (Eventually.of_forall fun _ ↦ rfl)
          ).comp_fst (ν := ν (t, p.2))
      have hi2 : Integrable (fun w : StateSpace d × StateSpace d ↦ ⟪dU, stateVel w.2⟫)
          (binaryTensorYoungMeasure ν (t, p)) := by
        rw [binaryTensorYoungMeasure_apply]
        exact (((innerSL ℝ dU).integrable_comp hv2).congr (Eventually.of_forall fun _ ↦ rfl)
          ).comp_snd (μ := ν (t, p.1))
      exact (((hi1.sub hi2).sub (integrable_const ⟪dU, dU⟫)).const_mul (r t p.1 * r t p.2)).congr
        (Eventually.of_forall fun _ ↦ by simp [inner_sub_right])
    have hi4_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
          ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)
        (binaryTensorYoungMeasure ν (t, p)) := by
      have hss_in : Integrable (fun w : StateSpace d × StateSpace d ↦
          stateDensity w.1 * stateDensity w.2 * ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫)
          (binaryTensorYoungMeasure ν (t, p)) :=
        (hm_w.sub (hss'.mul_const ⟪dU, dU⟫)).congr (Eventually.of_forall fun w ↦ by
          dsimp only [Pi.sub_apply]
          rw [inner_sub_right dU (stateVel w.1 - stateVel w.2) dU,
            real_inner_comm (stateVel w.1 - stateVel w.2) dU]; ring)
      exact (hss_in.sub hrr_w).congr (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.sub_apply]; ring)
    have hnd_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ‖(stateVel w.1 - stateVel w.2) - dU‖ ^ 2)
        (binaryTensorYoungMeasure ν (t, p)) :=
      ((hdv'.sub (hm_w.const_mul 2)).add (hss'.mul_const (‖dU‖ ^ 2))).congr
        (Eventually.of_forall fun w ↦ by
          dsimp only [Pi.add_apply, Pi.sub_apply]
          rw [norm_sub_sq_real (stateVel w.1 - stateVel w.2) dU]; ring)
    have hp1_z : Integrable (fun z : StateSpace d ↦
        relativePressurePotential γ (stateDensity z) (r t p.1)) (ν (t, p.1)) := by
      have hrx := hsmooth.r_pos t ht_cc p.1
      obtain ⟨hB, _, _, _⟩ := integrable_state_moments_of_energy hγ hpE1
      refine (hB.const_mul ((γ - 1)⁻¹ + r_max ^ γ)).mono'
        ((continuous_relativePressurePotential hγ1.le).comp
          ((continuous_stateDensity d).prodMk continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      have hs := stateDensity_nonneg z
      rw [Real.norm_of_nonneg (relativePressurePotential_nonneg hγ1 hs hrx),
        relativePressurePotential_eq_sub_add_pressure hγ1 hrx.le,
        pressurePotential_of_nonneg hs, div_eq_inv_mul (stateDensity z ^ γ) (γ - 1),
        pressure_of_nonneg hrx.le, stateGrowth_def]
      have hrp := Real.rpow_le_rpow hrx.le (hr_mm t ht_cc p.1).2 (by linarith : 0 ≤ γ)
      have hsp := mul_nonneg hs (pressurePotentialDeriv_nonneg hγ1 (r t p.1))
      have hg_ge1 : 1 ≤ 1 + stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 := by
        linarith [Real.rpow_nonneg hs γ, mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
      have hg_ges : stateDensity z ^ γ ≤
          1 + stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 := by
        linarith [mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
      have hm1 := mul_le_mul_of_nonneg_left hg_ges (show (0 : ℝ) ≤ (γ - 1)⁻¹ by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hg_ge1 (Real.rpow_nonneg hr_max0 γ)
      linarith
    have hp2_z : Integrable (fun z : StateSpace d ↦
        relativePressurePotential γ (stateDensity z) (r t p.2)) (ν (t, p.2)) := by
      have hry := hsmooth.r_pos t ht_cc p.2
      obtain ⟨hB, _, _, _⟩ := integrable_state_moments_of_energy hγ hpE2
      refine (hB.const_mul ((γ - 1)⁻¹ + r_max ^ γ)).mono'
        ((continuous_relativePressurePotential hγ1.le).comp
          ((continuous_stateDensity d).prodMk continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      have hs := stateDensity_nonneg z
      rw [Real.norm_of_nonneg (relativePressurePotential_nonneg hγ1 hs hry),
        relativePressurePotential_eq_sub_add_pressure hγ1 hry.le,
        pressurePotential_of_nonneg hs, div_eq_inv_mul (stateDensity z ^ γ) (γ - 1),
        pressure_of_nonneg hry.le, stateGrowth_def]
      have hrp := Real.rpow_le_rpow hry.le (hr_mm t ht_cc p.2).2 (by linarith : 0 ≤ γ)
      have hsp := mul_nonneg hs (pressurePotentialDeriv_nonneg hγ1 (r t p.2))
      have hg_ge1 : 1 ≤ 1 + stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 := by
        linarith [Real.rpow_nonneg hs γ, mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
      have hg_ges : stateDensity z ^ γ ≤
          1 + stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 := by
        linarith [mul_nonneg hs (sq_nonneg ‖stateVel z‖)]
      have hm1 := mul_le_mul_of_nonneg_left hg_ges (show (0 : ℝ) ≤ (γ - 1)⁻¹ by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hg_ge1 (Real.rpow_nonneg hr_max0 γ)
      linarith
    have hp1_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        relativePressurePotential γ (stateDensity w.1) (r t p.1))
        (binaryTensorYoungMeasure ν (t, p)) := by
      rw [binaryTensorYoungMeasure_apply]; exact hp1_z.comp_fst (ν := ν (t, p.2))
    have hp2_w : Integrable (fun w : StateSpace d × StateSpace d ↦
        relativePressurePotential γ (stateDensity w.2) (r t p.2))
        (binaryTensorYoungMeasure ν (t, p)) := by
      rw [binaryTensorYoungMeasure_apply]; exact hp2_z.comp_snd (μ := ν (t, p.1))
    have hpair_le : -(1 / 2 : ℝ) * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
        (stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2) *
          ⟪dU, (stateVel w.1 - stateVel w.2) - dU⟫) ≤
        C_a * (P_x p.1 + P_x p.2) * ‖dU‖ ^ 2 +
          δ₁ * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖(stateVel w.1 - stateVel w.2) - dU‖ ^ 2) := by
      have hm_eq : C_a * (P_x p.1 + P_x p.2) * ‖dU‖ ^ 2 +
          δ₁ * youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 * ‖(stateVel w.1 - stateVel w.2) - dU‖ ^ 2) =
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            (C_a * ‖dU‖ ^ 2) * (relativePressurePotential γ (stateDensity w.1) (r t p.1) +
              relativePressurePotential γ (stateDensity w.2) (r t p.2)) +
            δ₁ * (stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - dU‖ ^ 2)) := by
        have hp12 : Integrable (fun w : StateSpace d × StateSpace d ↦
            relativePressurePotential γ (stateDensity w.1) (r t p.1) +
            relativePressurePotential γ (stateDensity w.2) (r t p.2))
            (binaryTensorYoungMeasure ν (t, p)) := hp1_w.add hp2_w
        rw [youngPairing_add (hp12.const_mul _) (hnd_w.const_mul _),
          youngPairing_const_mul, youngPairing_const_mul, youngPairing_add hp1_w hp2_w,
          binaryTensorYoungMeasure_def,
          youngPairing_fiberBinaryTensorMeasure_fst hsol.young_ν t p.1 p.2
            (fun z ↦ relativePressurePotential γ (stateDensity z) (r t p.1)),
          youngPairing_fiberBinaryTensorMeasure_snd hsol.young_ν t p.1 p.2
            (fun z ↦ relativePressurePotential γ (stateDensity z) (r t p.2))]
        dsimp only [P_x]; ring
      rw [← youngPairing_const_mul, hm_eq]
      refine youngPairing_mono_ae (hi4_w.const_mul _)
        (((hp1_w.add hp2_w).const_mul _).add (hnd_w.const_mul _)) (hae_w.mono fun w ⟨hw1, hw2⟩ ↦ ?_)
      have hss_pos : 0 < stateDensity w.1 * stateDensity w.2 :=
        mul_pos (hc_ρ.trans_le hw1) (hc_ρ.trans_le hw2)
      set a := stateDensity w.1 * stateDensity w.2 - r t p.1 * r t p.2
      set dv := (stateVel w.1 - stateVel w.2) - dU
      have h1 : -(1 / 2 : ℝ) * (a * ⟪dU, dv⟫) ≤ (1 / 2 : ℝ) * |a| * ‖dU‖ * ‖dv‖ := by
        calc -(1 / 2 : ℝ) * (a * ⟪dU, dv⟫)
            ≤ |(1 / 2 : ℝ) * (a * ⟪dU, dv⟫)| := by
              simpa [neg_mul] using neg_le_abs ((1 / 2 : ℝ) * (a * ⟪dU, dv⟫))
          _ ≤ (1 / 2 : ℝ) * |a| * (‖dU‖ * ‖dv‖) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), mul_assoc (1 / 2 : ℝ) |a|]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm dU dv) (abs_nonneg a))
                (by positivity)
          _ = _ := by ring
      have hy : (1 / 2 : ℝ) * |a| * ‖dU‖ * ‖dv‖ ≤
          (1 / (16 * δ₁)) * (a ^ 2 / (stateDensity w.1 * stateDensity w.2)) * ‖dU‖ ^ 2 +
            δ₁ * (stateDensity w.1 * stateDensity w.2 * ‖dv‖ ^ 2) := by
        rw [← sub_nonneg]
        have hnum : (1 / (16 * δ₁)) * (a ^ 2 / (stateDensity w.1 * stateDensity w.2)) * ‖dU‖ ^ 2 +
            δ₁ * (stateDensity w.1 * stateDensity w.2 * ‖dv‖ ^ 2) -
            (1 / 2 : ℝ) * |a| * ‖dU‖ * ‖dv‖ =
            (|a| * ‖dU‖ - 4 * δ₁ * (stateDensity w.1 * stateDensity w.2) * ‖dv‖) ^ 2 /
              (16 * δ₁ * (stateDensity w.1 * stateDensity w.2)) := by
          rw [← sq_abs a]
          have hs1_ne : stateDensity w.1 ≠ 0 := (hc_ρ.trans_le hw1).ne'
          have hs2_ne : stateDensity w.2 ≠ 0 := (hc_ρ.trans_le hw2).ne'
          field_simp [hδ₁.ne', hs1_ne, hs2_ne]
          ring
        rw [hnum]; exact div_nonneg (sq_nonneg _) (by positivity)
      have hden_bd := pointwise_reTermI4_density_bound hγ hδ0 hc_P hc_ρ hcoerc
        (hr_in_δ t ht_cc p.1) (hr_in_δ t ht_cc p.2) hw1 hw2
      have hm_den : (1 / (16 * δ₁)) * (a ^ 2 / (stateDensity w.1 * stateDensity w.2)) * ‖dU‖ ^ 2 ≤
          (C_a * ‖dU‖ ^ 2) * (relativePressurePotential γ (stateDensity w.1) (r t p.1) +
            relativePressurePotential γ (stateDensity w.2) (r t p.2)) := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hden_bd (show 0 ≤ 1 / (16 * δ₁) by positivity))
          (sq_nonneg ‖dU‖)
        have heq_den : (1 / (16 * δ₁)) * (K₄ *
              (relativePressurePotential γ (stateDensity w.1) (r t p.1) +
                relativePressurePotential γ (stateDensity w.2) (r t p.2))) * ‖dU‖ ^ 2 =
            (C_a * ‖dU‖ ^ 2) * (relativePressurePotential γ (stateDensity w.1) (r t p.1) +
              relativePressurePotential γ (stateDensity w.2) (r t p.2)) := by
          dsimp only [C_a]; ring
        dsimp only [a, K₄] at hstep heq_den ⊢
        linarith
      dsimp only [a, dv] at h1 hy hm_den ⊢
      linarith
    have hm_ker := mul_le_mul_of_nonneg_right hpair_le (periodicFracKernel_nonneg lam (p.1 - p.2))
    dsimp only [K_U, dU] at hm_ker ⊢
    linarith
  have hspatial_le : C_a * (∫ p, (P_x p.1 * K_U p + P_x p.2 * K_U p)) ≤
      C₄ * relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) := by
    have hk1 : ∫ p : PeriodicTorus d × PeriodicTorus d, P_x p.1 * K_U p ≤
        (MU ^ 2 * I_k) * ∫ x : PeriodicTorus d, P_x x := by
      have h1 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ P_x p.1 * K_U p)
          (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
      rw [Measure.volume_eq_prod, integral_prod _ h1, ← integral_const_mul]
      refine integral_mono h1.integral_prod_left (hPx_int.const_mul (MU ^ 2 * I_k)) fun x ↦ ?_
      dsimp only
      rw [integral_const_mul]
      have hky := (integral_norm_sub_sq_mul_periodicFracKernel_le hlam.1 hlam.2 hU_c1 x).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (torusC1Norm_nonneg hU_c1) hMU_t 2) hIk0)
      exact (mul_le_mul_of_nonneg_left hky (hPx_nn x)).trans_eq (mul_comm _ _)
    have hk2 : ∫ p : PeriodicTorus d × PeriodicTorus d, P_x p.2 * K_U p =
        ∫ p : PeriodicTorus d × PeriodicTorus d, P_x p.1 * K_U p := by
      have heq_s : (fun p : PeriodicTorus d × PeriodicTorus d ↦ P_x p.2 * K_U p) =
          (fun p ↦ P_x p.1 * K_U p) ∘ Prod.swap := by
        ext p
        dsimp only [Function.comp_apply, Prod.fst_swap, K_U, Prod.snd_swap]
        rw [norm_sub_rev (U t p.2) (U t p.1),
          show p.2 - p.1 = -(p.1 - p.2) by abel, periodicFracKernel_neg]
      have h1 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ P_x p.1 * K_U p)
          (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
      have h2 : Integrable (((fun p : PeriodicTorus d × PeriodicTorus d ↦ P_x p.1 * K_U p) ∘
          Prod.swap)) (volume.prod volume) := by rwa [← heq_s, ← Measure.volume_eq_prod]
      rw [heq_s, Measure.volume_eq_prod, integral_prod _ h2, integral_prod_symm _ h1]
      rfl
    have hPx_re : ∫ x : PeriodicTorus d, P_x x ≤
        relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) := by
      rw [relativeEnergy_def]; exact integral_mono_ae hPx_int hre_x hPx_le_re
    rw [integral_add hP1K_int hP2K_int, hk2]
    calc C_a * ((∫ p, P_x p.1 * K_U p) + ∫ p, P_x p.1 * K_U p)
        ≤ C_a * (2 * ((MU ^ 2 * I_k) * ∫ x, P_x x)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_a0
      _ ≤ C_a * (2 * ((MU ^ 2 * I_k) * relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hPx_re (by positivity)) zero_le_two) hC_a0
      _ = C₄ * relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) := by dsimp [C₄]; ring
  rw [integral_const_mul] at hp_bound
  linarith

/-! ### 3. Step 4 and Theorem 2.2: Stability estimate and weak-strong uniqueness -/

private lemma measure_eq_dirac_of_ae_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {z₀ : α}
    (hae : ∀ᵐ z ∂μ, z = z₀) : μ = Measure.dirac z₀ := by
  have hcompl : μ {z₀}ᶜ = 0 := ae_iff.mp hae
  ext A hA
  by_cases hz₀ : z₀ ∈ A
  · have hAc : μ Aᶜ = 0 :=
      measure_mono_null (fun x hx ↦ by
        rw [mem_compl_iff] at hx ⊢
        rintro rfl
        exact hx hz₀) hcompl
    have hu : μ A + μ Aᶜ = 1 := by
      rw [measure_add_measure_compl hA, measure_univ]
    rw [hAc, add_zero] at hu
    rw [hu, Measure.dirac_apply' z₀ hA, indicator_of_mem hz₀, Pi.one_apply]
  · have hA0 : μ A = 0 :=
      measure_mono_null (fun x hx ↦ by
        rw [mem_compl_iff, mem_singleton_iff]
        rintro rfl
        exact hz₀ hx) hcompl
    rw [hA0, Measure.dirac_apply' z₀ hA, indicator_of_notMem hz₀]

/-- **Theorem 2.2, quantitative stability estimate** (`\label{second result}`, `\eqref{RE10}`):
For any dissipative measure-valued solution $[\nu, \mathcal{D}]$ and any smooth classical solution
$(r, \mathbf{U})$ of the Euler alignment system on $(0, T) \times \mathbb{T}^d$, there exists a
constant $K_T > 0$ such that for a.e. $\tau \in (0, T)$,
$$\mathcal{E}_{mv}(\nu_\tau \mid r(\tau), \mathbf{U}(\tau))
  + \mathrm{nonlocalRelDiss}(\tau) + \mathcal{D}(\tau)
  \le K_T \, \mathcal{E}_{mv}(\nu_0 \mid r(0), \mathbf{U}(0)).$$ -/
theorem weak_strong_uniqueness_estimate {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    ∃ K_T > 0, ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      relativeEnergy γ (fun x ↦ ν (τ, x)) (r τ) (U τ) +
        nonlocalRelDiss lam ν U τ + D τ ≤
      K_T * relativeEnergy γ ν₀ (r 0) (U 0) := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨χ, ξ, C_def, hC_def0, hχ_int, hξ_int, hχξ_nn, hD_prod_int, hre_ineq⟩ :=
    relative_energy_inequality hT hlam hγ hsol hsmooth
  obtain ⟨C₁₂, hC₁₂0, hI12⟩ := reTermI1_add_reTermI2_le hT hγ hsol hsmooth
  obtain ⟨C₃, hC₃0, hI3⟩ := reTermI3_le hT hlam hγ hsol hsmooth (δ₁ := (1 / 8 : ℝ)) (by positivity)
  obtain ⟨C₄, hC₄0, hI4⟩ := reTermI4_le hT hlam hγ hsol hsmooth (δ₁ := (1 / 8 : ℝ)) (by positivity)
  obtain ⟨M_E, hME0, hre_slice, hre_int⟩ :=
    relativeEnergy_pairing_integrableOn_and_bdd hT hγ hsol hsmooth
  obtain ⟨M_D, hMD0, hD_bdd⟩ := hsol.D_bdd
  set C_sum : ℝ := C₁₂ + C₃ + C₄
  have hC_sum0 : 0 ≤ C_sum := by positivity
  let f : ℝ → ℝ := fun t ↦ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) + (7 / 8 : ℝ) * D t
  let w : ℝ → ℝ := fun t ↦ C_sum + (8 / 7 : ℝ) * C_def * (χ t + ξ t)
  have hre_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      0 ≤ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [relativeEnergy_def]
    refine integral_nonneg fun x ↦ ?_
    rw [youngPairing_apply]
    exact integral_nonneg fun z ↦
      relativeEnergyIntegrand_nonneg hγ1 (hsmooth.r_pos t (Ioo_subset_Icc_self ht) x) z
  have hf_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ f t :=
    hre_nn.mp (hsol.D_nonneg.mono fun _ hD0 hE0 ↦ add_nonneg hE0 (by positivity))
  have hw_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ w t :=
    hχξ_nn.mono fun _ ⟨h1, h2⟩ ↦ add_nonneg hC_sum0 (by positivity)
  have hw_int : IntegrableOn w (Ioo 0 T) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
    exact (integrable_const C_sum).add ((hχ_int.add hξ_int).const_mul ((8 / 7 : ℝ) * C_def))
  have hwf_int : IntegrableOn (fun t ↦ w t * f t) (Ioo 0 T) volume := by
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) :=
      hre_int.aestronglyMeasurable.add (hsol.D_meas.const_mul (7 / 8 : ℝ))
    refine ((hw_int.norm).const_mul (M_E + (7 / 8 : ℝ) * M_D)).mono'
      (hw_int.aestronglyMeasurable.mul hf_meas) ?_
    filter_upwards [hre_slice, hD_bdd, hf_nn] with t ⟨_, htE⟩ htD hft0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hft0, Real.norm_eq_abs]
    have hf_le : f t ≤ M_E + (7 / 8 : ℝ) * M_D := by dsimp [f]; linarith
    exact (mul_le_mul_of_nonneg_left hf_le (abs_nonneg _)).trans_eq (mul_comm _ _)
  set A₀ : ℝ := relativeEnergy γ ν₀ (r 0) (U 0)
  have hA₀ : 0 ≤ A₀ := by
    dsimp only [A₀]
    rw [relativeEnergy_def]
    refine integral_nonneg fun x ↦ ?_
    rw [youngPairing_apply]
    exact integral_nonneg fun z ↦
      relativeEnergyIntegrand_nonneg hγ1 (hsmooth.r_pos 0 ⟨le_rfl, hT.le⟩ x) z
  have hstep4 : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      f τ + (1 / 4 : ℝ) * nonlocalRelDiss lam ν U τ ≤
        A₀ + ∫ t in Ioo 0 τ, w t * f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hre_ineq, hI3] with τ hτ hre_τ hI3_τ
    have h12_τ := hI12 τ hτ
    have h4_τ := hI4 τ hτ
    have hi_re_τ : Integrable (fun t ↦ relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t))
        (volume.restrict (Ioo 0 τ)) := hre_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
    have hi_D_τ : Integrable (fun t ↦ (χ t + ξ t) * D t) (volume.restrict (Ioo 0 τ)) :=
      hD_prod_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
    have hi_wf_τ : Integrable (fun t ↦ w t * f t) (volume.restrict (Ioo 0 τ)) :=
      hwf_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
    have hrhs_le : C_sum * (∫ t in Ioo 0 τ, relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t)) +
        C_def * (∫ t in Ioo 0 τ, (χ t + ξ t) * D t) ≤
        ∫ t in Ioo 0 τ, w t * f t := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi_re_τ.const_mul C_sum) (hi_D_τ.const_mul C_def)]
      refine integral_mono_ae ((hi_re_τ.const_mul C_sum).add (hi_D_τ.const_mul C_def)) hi_wf_τ ?_
      filter_upwards [ae_Ioo_of_le hτ.2.le hre_nn, ae_Ioo_of_le hτ.2.le hsol.D_nonneg,
        ae_Ioo_of_le hτ.2.le hχξ_nn] with t hEt0 hDt0 ⟨hχ0, hξ0⟩
      dsimp only [w, f]
      have : 0 ≤ (8 / 7 : ℝ) * C_def * (χ t + ξ t) *
          relativeEnergy γ (fun x ↦ ν (t, x)) (r t) (U t) := by positivity
      have : 0 ≤ C_sum * ((7 / 8 : ℝ) * D t) := by positivity
      linarith
    dsimp only [f, C_sum, A₀] at *
    linarith
  have hgron : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      f τ ≤ A₀ * Real.exp (∫ t in Ioo 0 T, w t) := by
    refine ae_gronwall_Ioo hT hA₀ hf_nn hw_nn hw_int hwf_int (hstep4.mono fun τ hτ ↦ ?_)
    linarith [nonlocalRelDiss_nonneg lam ν U τ]
  set E_w : ℝ := Real.exp (∫ t in Ioo 0 T, w t)
  have hEw_pos : 0 < E_w := Real.exp_pos _
  set C_T : ℝ := E_w + E_w * ∫ t in Ioo 0 T, w t
  have hCT_pos : 0 < C_T := by
    have hw_int_nn : 0 ≤ ∫ t in Ioo 0 T, w t := setIntegral_nonneg_of_ae_restrict hw_nn
    positivity
  refine ⟨4 * C_T, by positivity, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hstep4, hre_nn, hsol.D_nonneg] with
    τ hτ hst hE0 hD0
  have hint_wf_le : ∫ t in Ioo 0 τ, w t * f t ≤
      (A₀ * E_w) * ∫ t in Ioo 0 T, w t := by
    have hi_wf_τ : Integrable (fun t ↦ w t * f t) (volume.restrict (Ioo 0 τ)) :=
      hwf_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
    have hi_w_τ : Integrable w (volume.restrict (Ioo 0 τ)) :=
      hw_int.mono_set (Ioo_subset_Ioo_right hτ.2.le)
    calc ∫ t in Ioo 0 τ, w t * f t
        ≤ ∫ t in Ioo 0 τ, w t * (A₀ * E_w) := by
          refine integral_mono_ae hi_wf_τ (hi_w_τ.mul_const _) ?_
          filter_upwards [ae_Ioo_of_le hτ.2.le hw_nn, ae_Ioo_of_le hτ.2.le hgron] with t hwt hft
          exact mul_le_mul_of_nonneg_left hft hwt
      _ = (A₀ * E_w) * ∫ t in Ioo 0 τ, w t := by rw [integral_mul_const, mul_comm]
      _ ≤ (A₀ * E_w) * ∫ t in Ioo 0 T, w t :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hw_int hw_nn
              (Eventually.of_forall (Ioo_subset_Ioo_right hτ.2.le)))
            (mul_nonneg hA₀ hEw_pos.le)
  have h1_le_Ew : 1 ≤ E_w :=
    Real.one_le_exp (setIntegral_nonneg_of_ae_restrict hw_nn)
  have hcomb : f τ + (1 / 4 : ℝ) * nonlocalRelDiss lam ν U τ ≤ C_T * A₀ := by
    dsimp only [C_T]
    nlinarith [mul_le_mul_of_nonneg_left h1_le_Ew hA₀]
  have hnd0 := nonlocalRelDiss_nonneg lam ν U τ
  dsimp only [f, A₀] at hcomb ⊢
  linarith

/-- **Theorem 2.2** (`\label{second result}` — **Weak (measure-valued)–strong uniqueness
principle**):
Let $[\nu, \mathcal{D}]$ be a dissipative measure-valued solution and $(r, \mathbf{U})$ a smooth
classical solution of the Euler alignment system on $(0, T) \times \mathbb{T}^d$.
1. There exists $\Sigma_T > 0$ such that for a.e. $\tau \in (0, T)$,
   $$\mathcal{E}_{mv}(\nu_\tau \mid r(\tau), \mathbf{U}(\tau))
     + \mathrm{nonlocalRelDiss}(\tau) + \mathcal{D}(\tau)
     \le \Sigma_T \, \mathcal{E}_{mv}(\nu_0 \mid r(0), \mathbf{U}(0)).$$
2. Consequently, if $\nu_0(x) = \delta_{(r(0, x), \mathbf{U}(0, x))}$ for a.e. $x \in \mathbb{T}^d$,
   then $\mathcal{D}(\tau) = 0$ for a.e. $\tau \in (0, T)$ and
   $\nu(\tau, x) = \delta_{(r(\tau, x), \mathbf{U}(\tau, x))}$ for a.e. $\tau \in (0, T)$ and a.e.
   $x \in \mathbb{T}^d$. -/
theorem weak_strong_uniqueness {d : ℕ} [NeZero d] {T lam γ : ℝ}
    (hT : 0 < T) (hlam : lam ∈ Ioo 0 1) (hγ : 2 ≤ γ)
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hsol : IsDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    {r : ℝ → PeriodicTorus d → ℝ} {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothEulerAlignmentSol T lam γ r U) :
    (∃ K_T > 0, ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      relativeEnergy γ (fun x ↦ ν (τ, x)) (r τ) (U τ) +
        nonlocalRelDiss lam ν U τ + D τ ≤
      K_T * relativeEnergy γ ν₀ (r 0) (U 0)) ∧
    ((∀ᵐ x : PeriodicTorus d ∂volume, ν₀ x = Measure.dirac (mkState (r 0 x) (U 0 x))) →
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T), D τ = 0) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T), ∀ᵐ x : PeriodicTorus d ∂volume,
        ν (τ, x) = Measure.dirac (mkState (r τ x) (U τ x)))) := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨K_T, hK_pos, hest⟩ := weak_strong_uniqueness_estimate hT hlam hγ hsol hsmooth
  refine ⟨⟨K_T, hK_pos, hest⟩, fun hinit ↦ ?_⟩
  have hre0 : relativeEnergy γ ν₀ (r 0) (U 0) = 0 := by
    rw [relativeEnergy_def]
    have hae0 : (fun x : PeriodicTorus d ↦
        youngPairing (ν₀ x) (relativeEnergyIntegrand γ (r 0) (U 0) x)) =ᵐ[volume] 0 := by
      filter_upwards [hinit] with x hx
      have hr0_pos : 0 < r 0 x := hsmooth.r_pos 0 ⟨le_rfl, hT.le⟩ x
      rw [hx, youngPairing_dirac, Pi.zero_apply, relativeEnergyIntegrand_def,
        stateDensity_mkState_of_nonneg hr0_pos.le, stateVel_mkState, sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add,
        (relativePressurePotential_eq_zero_iff hγ1 hr0_pos.le hr0_pos).mpr rfl]
    rw [integral_congr_ae hae0]
    simp only [Pi.zero_apply, integral_zero]
  obtain ⟨_, _, hre_slice, _⟩ := relativeEnergy_pairing_integrableOn_and_bdd hT hγ hsol hsmooth
  obtain ⟨_, _, hbdd_E⟩ := hsol.energy_bdd
  obtain ⟨_, _, hbdd_v⟩ := hsol.vel_sq_bdd
  have hboth : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      D τ = 0 ∧ ∀ᵐ x : PeriodicTorus d ∂volume,
        ν (τ, x) = Measure.dirac (mkState (r τ x) (U τ x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hest, hsol.D_nonneg, hre_slice,
      hbdd_E, hbdd_v] with τ hτ hτ_est hD0 ⟨hre_x, _⟩ ⟨hτE_z, _, _⟩ ⟨hτV_z, _, _⟩
    have hτ_cc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
    rw [hre0, mul_zero] at hτ_est
    have hre_nn_x : ∀ x : PeriodicTorus d,
        0 ≤ youngPairing (ν (τ, x)) (relativeEnergyIntegrand γ (r τ) (U τ) x) := fun x ↦ by
      rw [youngPairing_apply]
      exact integral_nonneg fun z ↦
        relativeEnergyIntegrand_nonneg hγ1 (hsmooth.r_pos τ hτ_cc x) z
    have hre_τ_nn : 0 ≤ relativeEnergy γ (fun x ↦ ν (τ, x)) (r τ) (U τ) := by
      rw [relativeEnergy_def]
      exact integral_nonneg hre_nn_x
    have hnd0 := nonlocalRelDiss_nonneg lam ν U τ
    have hD_eq0 : D τ = 0 := by linarith
    have hre_eq0 : relativeEnergy γ (fun x ↦ ν (τ, x)) (r τ) (U τ) = 0 := by linarith
    rw [relativeEnergy_def] at hre_eq0
    have hx_zero : (fun x : PeriodicTorus d ↦
        youngPairing (ν (τ, x)) (relativeEnergyIntegrand γ (r τ) (U τ) x)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hre_nn_x hre_x).mp hre_eq0
    refine ⟨hD_eq0, ?_⟩
    filter_upwards [hx_zero, hτE_z, hτV_z] with x hx0 hxE hxV
    have := hsol.young_ν.isProbabilityMeasure (τ, x)
    have hrx_pos : 0 < r τ x := hsmooth.r_pos τ hτ_cc x
    have hre_z := integrable_relativeEnergyIntegrand_slice hγ1 hxE hxV
      (hsmooth.U_c1.isC1Torus hτ_cc) hrx_pos
    rw [Pi.zero_apply, youngPairing_apply] at hx0
    have hz_zero : relativeEnergyIntegrand γ (r τ) (U τ) x =ᵐ[ν (τ, x)] 0 :=
      (integral_eq_zero_iff_of_nonneg (relativeEnergyIntegrand_nonneg hγ1 hrx_pos) hre_z).mp hx0
    refine measure_eq_dirac_of_ae_eq (hz_zero.mono fun z hz ↦ ?_)
    rw [Pi.zero_apply, relativeEnergyIntegrand_def] at hz
    have hs0 := stateDensity_nonneg z
    have hk_nn : 0 ≤ (1 / 2 : ℝ) * stateDensity z * ‖stateVel z - U τ x‖ ^ 2 := by positivity
    have hp_nn := relativePressurePotential_nonneg hγ1 hs0 hrx_pos
    have hp_eq0 : relativePressurePotential γ (stateDensity z) (r τ x) = 0 := by linarith
    have hs_eq : stateDensity z = r τ x :=
      (relativePressurePotential_eq_zero_iff hγ1 hs0 hrx_pos).mp hp_eq0
    rw [hp_eq0, add_zero, hs_eq] at hz
    have hnorm_sq0 : ‖stateVel z - U τ x‖ ^ 2 = 0 := by nlinarith
    have hv_eq : stateVel z = U τ x :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq0))
    refine Prod.ext ?_ ?_
    · rw [mkState_def, ← NNReal.coe_inj, ← stateDensity_def, hs_eq, Real.coe_toNNReal _ hrx_pos.le]
    · rw [mkState_def, ← stateVel_def, hv_eq]
  exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2⟩

end Papers.arxiv_2412_09590
