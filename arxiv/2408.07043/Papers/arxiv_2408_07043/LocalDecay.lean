/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07043.LocalEnergyBound

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2408_07043.WeakDecayVirial

/-!
# Sharp Local Energy Decay on `Λ_{1/2}(t)` (`Theorem \ref{TH1}`)

This file completes Section 4 of `arXiv:2408.07043`, proving `Theorem \ref{TH1}` together with its
sharp `L = 0` strengthening (`tendsto_l1SetNorm_expandingInterval_half_h2Momentum_zero` and
`tendsto_l1SetNorm_expandingInterval_half_h2ValueL_zero`): for `0 < b < 3` and any global
`H²(ℝ)` weak `b`-family solution `u ∈ C([0, ∞); H²(ℝ))` with `m(0) ≥ 0` a.e. and `m(0) ∈ L¹(ℝ)`,
both `‖m(t)‖_{L¹(Λ_{1/2}(t))}` and `‖u(t)‖_{L¹(Λ_{1/2}(t))}` converge to `0` as `t → ∞`.

The argument pairs the integrable derivative bound of `LocalEnergyBound`
(`abs_deriv_localMomentumVirialFun_le`) with integration by parts relating `ℰ(t)` and
`U(t) = ∫ sech²(x / λ_{1/2}(t)) u(t, x) dx`, then forces `L = 0` from Cauchy–Schwarz and the
weighted spacetime `H¹` integrability `integrableOn_inv_scaleLambda_half_sechSqWeight_h2_sq`.

## Main declarations

* `Papers.«arxiv-2408.07043».tendsto_localMomentumVirialFun_sub_sechSqWeight_h2ValueL_zero`
* `Papers.«arxiv-2408.07043».tendsto_localMomentumVirialFun_zero`
* `Papers.«arxiv-2408.07043».tendsto_sechSqWeight_mul_h2ValueL_zero`
* `Papers.«arxiv-2408.07043».tendsto_l1SetNorm_expandingInterval_half_h2Momentum_zero`
* `Papers.«arxiv-2408.07043».tendsto_l1SetNorm_expandingInterval_half_h2ValueL_zero`
* `Papers.«arxiv-2408.07043».localDecay_th1`
* `Papers.«arxiv-2408.07043».localDecay_th1_of_eq_sechSqMomentumH2`

## Source correspondence

* `preprint.tex`: `Theorem \ref{TH1}` (lines 264–274) and
  Section 4.3 proof of `Theorem \ref{TH1}` (lines 711–768).

## Formalization notes

None in the statements formalized below; see `README.md#formalization-notes` for intermediate
estimates (`|ψ''| ≤ ψ`, `ψ(x/λ) = e^{-|x/λ|}`, and `‖·‖_{L¹(Λ_{1/2})} ≥ ℰ`) in `preprint.tex`
lines 731, 734, 746, and 757.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma exists_tendsto_of_hasDerivAt_of_integrableOn {F F' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t ∈ Ici a, HasDerivAt F (F' t) t)
    {B : ℝ → ℝ} (hB_int : IntegrableOn B (Ioi a) volume)
    (hB_bd : ∀ t ∈ Ici a, |F' t| ≤ B t) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) := by
  have hcont : ContinuousOn F (Ici a) := fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  let q : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) * (F (t + ((n : ℝ) + 1)⁻¹) - F t)
  have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) (volume.restrict (Ioi a)) := fun n ↦ by
    have hc : ContinuousOn (q n) (Ioi a) := by
      refine continuousOn_const.mul ((hcont.comp (continuousOn_id.add continuousOn_const)
        fun t ht ↦ mem_Ici.mpr <| by
          have ht' := mem_Ioi.mp ht
          have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          change a ≤ t + ((n : ℝ) + 1)⁻¹
          linarith
        ).sub (hcont.mono Ioi_subset_Ici_self))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hq_lim : ∀ᵐ t ∂(volume.restrict (Ioi a)),
      Tendsto (fun n : ℕ ↦ q n t) atTop (𝓝 (F' t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        .of_forall fun n ↦ inv_ne_zero (by positivity)⟩
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp (hd t (mem_Ioi.mp ht).le)).comp hinv
    refine hsl.congr fun n ↦ ?_
    dsimp only [Function.comp_def, q]
    rw [inv_inv, smul_eq_mul]
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ioi a)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hq_meas hq_lim
  have hF'_int : IntegrableOn F' (Ioi a) volume := by
    refine hB_int.mono' hF'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact hB_bd t (mem_Ioi.mp ht).le
  have htail : IntegrableOn F' (Ioi (a + 1)) volume :=
    hF'_int.mono_set (Ioi_subset_Ioi (by linarith))
  have hlim_int : Tendsto (fun b : ℝ ↦ ∫ r in (a + 1)..b, F' r) atTop
      (𝓝 (∫ r in Ioi (a + 1), F' r)) :=
    intervalIntegral_tendsto_integral_Ioi (a + 1) htail tendsto_id
  refine ⟨F (a + 1) + ∫ r in Ioi (a + 1), F' r, ?_⟩
  have hev : ∀ᶠ b : ℝ in atTop, F b = F (a + 1) + ∫ r in (a + 1)..b, F' r := by
    filter_upwards [eventually_ge_atTop (a + 1)] with b hb
    have hii : IntervalIntegrable F' volume (a + 1) b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        (htail.mono_set Ioc_subset_Ioi_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a + 1) (b := b)
      (fun r hr ↦ hd r (mem_Ici.mpr <| by
        have hr' := mem_Icc.mp (Set.uIcc_of_le hb ▸ hr)
        linarith [hr'.1])) hii
    linarith
  exact (tendsto_const_nhds.add hlim_int).congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Comparison between weighted momentum `ℰ(t)` and weighted solution `U(t)` -/

/-- Asymptotic equivalence between the weighted momentum virial functional
`ℰ(t) = ∫ sech²(x / λ_{1/2}(t)) m(t, x) dx` and
`U(t) = ∫ sech²(x / λ_{1/2}(t)) u(t, x) dx`: `ℰ(t) - U(t) → 0` as `t → ∞`. -/
theorem tendsto_localMomentumVirialFun_sub_sechSqWeight_h2ValueL_zero {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    Tendsto (fun t : ℝ ↦ localMomentumVirialFun u t -
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x)
      atTop (𝓝 0) := by
  let M₀ : ℝ := ∫ x : ℝ, h2Momentum (u 0) x
  have hlam_inv_sq : Tendsto (fun t : ℝ ↦ (4 * M₀) * (scaleLambda (1 / 2) t)⁻¹ ^ 2)
      atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp (tendsto_scaleLambda_atTop
      (by norm_num : (0 : ℝ) < 1 / 2))).pow 2
    simpa only [Function.comp_def, zero_pow two_ne_zero, mul_zero] using h0.const_mul (4 * M₀)
  refine squeeze_zero_norm' ?_ hlam_inv_sq
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
  have hlam_pos : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht1
  let lam := scaleLambda (1 / 2) t
  let φ : ℝ → ℝ := fun x ↦ sechSqWeight (x / lam)
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_sechSqWeight.comp (contDiff_id.div_const lam)
  have hφ_d1 : ∀ x : ℝ, deriv φ x = lam⁻¹ * sechSqWeightDeriv (x / lam) := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / lam) lam⁻¹ x := by
      simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const lam⁻¹
    exact ((hasDerivAt_sechSqWeight (x / lam)).comp x h1).deriv.trans (by ring)
  have hφ_d2 : ∀ x : ℝ, deriv (deriv φ) x = lam⁻¹ ^ 2 * sechSqWeightSecondDeriv (x / lam) :=
    fun x ↦ by
    have heq : deriv φ = fun y ↦ lam⁻¹ * sechSqWeightDeriv (y / lam) := funext hφ_d1
    rw [heq]
    have h1 : HasDerivAt (fun y : ℝ ↦ y / lam) lam⁻¹ x := by
      simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const lam⁻¹
    have h2 := ((hasDerivAt_sechSqWeightDeriv (x / lam)).comp x h1).const_mul lam⁻¹
    exact h2.deriv.trans (by ring)
  have hm0 := memLp_two_sechSqWeight_div hlam_pos
  have hm1 : MemLp (deriv φ) 2 volume := by
    rw [show deriv φ = fun x ↦ lam⁻¹ * sechSqWeightDeriv (x / lam) from funext hφ_d1]
    exact (memLp_two_sechSqWeightDeriv_div hlam_pos).const_mul lam⁻¹
  have hm2 : MemLp (deriv (deriv φ)) 2 volume := by
    rw [show deriv (deriv φ) = fun x ↦ lam⁻¹ ^ 2 * sechSqWeightSecondDeriv (x / lam) from
      funext hφ_d2]
    exact (memLp_two_sechSqWeightSecondDeriv_div hlam_pos).const_mul (lam⁻¹ ^ 2)
  let Φ : Wkp (volume : Measure ℝ) ⊤ 2 2 := h2OfContDiff hφ_cd hm0 hm1 hm2
  have hibp := integral_h2ValueL_mul_h2Momentum_comm Φ (u t)
  have hl : ∫ x : ℝ, h2ValueL Φ x * h2Momentum (u t) x = localMomentumVirialFun u t := by
    rw [localMomentumVirialFun_def]
    exact integral_congr_ae ((h2ValueL_h2OfContDiff_ae hφ_cd hm0 hm1 hm2).mono
      fun x hx ↦ by dsimp only; rw [hx])
  have hu_int := integrable_h2ValueL_of_nonneg_h2Momentum hu hw hm0_nn hm0_int
    (zero_lt_one.trans ht1).le
  have hsec_cont : Continuous fun x : ℝ ↦ sechSqWeightSecondDeriv (x / lam) :=
    continuous_sechSqWeightSecondDeriv.comp (continuous_id.div_const _)
  have hi_sec : Integrable (fun x : ℝ ↦ sechSqWeightSecondDeriv (x / lam) * h2ValueL (u t) x)
      volume :=
    hu_int.bdd_mul (c := 4) hsec_cont.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sechSqWeightSecondDeriv_le _).trans
        (by nlinarith [sechSqWeight_le_one (x / lam)]))
  have hr : ∫ x : ℝ, h2Momentum Φ x * h2ValueL (u t) x =
      (∫ x : ℝ, sechSqWeight (x / lam) * h2ValueL (u t) x) -
        lam⁻¹ ^ 2 * ∫ x : ℝ, sechSqWeightSecondDeriv (x / lam) * h2ValueL (u t) x := by
    have hae : (fun x : ℝ ↦ h2Momentum Φ x * h2ValueL (u t) x) =ᵐ[volume]
        fun x ↦ sechSqWeight (x / lam) * h2ValueL (u t) x -
          lam⁻¹ ^ 2 * (sechSqWeightSecondDeriv (x / lam) * h2ValueL (u t) x) := by
      filter_upwards [h2Momentum_ae Φ, h2ValueL_h2OfContDiff_ae hφ_cd hm0 hm1 hm2,
        h2SecondDerivL_h2OfContDiff_ae hφ_cd hm0 hm1 hm2] with x hm hv hs
      rw [hm, hv, hs, hφ_d2 x]; dsimp only [φ]; ring
    have hi1 : Integrable (fun x : ℝ ↦ sechSqWeight (x / lam) * h2ValueL (u t) x) volume :=
      hu_int.bdd_mul (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    rw [integral_congr_ae hae, integral_sub hi1 (hi_sec.const_mul _), integral_const_mul]
  have hdiff_eq : localMomentumVirialFun u t -
      (∫ x : ℝ, sechSqWeight (x / lam) * h2ValueL (u t) x) =
      -(lam⁻¹ ^ 2 * ∫ x : ℝ, sechSqWeightSecondDeriv (x / lam) * h2ValueL (u t) x) := by
    rw [← hl, hibp, hr]; ring
  have hu_bd : ∫ x : ℝ, |h2ValueL (u t) x| ≤ M₀ :=
    integral_abs_h2ValueL_le_integral_h2Momentum hu hw hm0_nn hm0_int (zero_lt_one.trans ht1).le
  have hnorm_le : |∫ x : ℝ, sechSqWeightSecondDeriv (x / lam) * h2ValueL (u t) x| ≤
      ∫ x : ℝ, |sechSqWeightSecondDeriv (x / lam) * h2ValueL (u t) x| := by
    have h0 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun x ↦ sechSqWeightSecondDeriv (x / lam) * h2ValueL (u t) x)
    simp only [Real.norm_eq_abs] at h0
    exact h0
  rw [Real.norm_eq_abs]
  dsimp only [lam] at hdiff_eq hnorm_le hi_sec ⊢
  rw [hdiff_eq, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc (scaleLambda (1 / 2) t)⁻¹ ^ 2 *
        |∫ x : ℝ, sechSqWeightSecondDeriv (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x|
      ≤ (scaleLambda (1 / 2) t)⁻¹ ^ 2 *
          ∫ x : ℝ, |sechSqWeightSecondDeriv (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x| :=
        mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg _)
    _ ≤ (scaleLambda (1 / 2) t)⁻¹ ^ 2 * ∫ x : ℝ, 4 * |h2ValueL (u t) x| := by
        refine mul_le_mul_of_nonneg_left (integral_mono hi_sec.abs (hu_int.abs.const_mul 4)
          fun x ↦ ?_) (sq_nonneg _)
        dsimp only; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((abs_sechSqWeightSecondDeriv_le _).trans
          (by nlinarith [sechSqWeight_le_one (x / scaleLambda (1 / 2) t)])) (abs_nonneg _)
    _ = (scaleLambda (1 / 2) t)⁻¹ ^ 2 * (4 * ∫ x : ℝ, |h2ValueL (u t) x|) := by
        rw [integral_const_mul]
    _ ≤ (scaleLambda (1 / 2) t)⁻¹ ^ 2 * (4 * M₀) := by gcongr
    _ = (4 * M₀) * (scaleLambda (1 / 2) t)⁻¹ ^ 2 := by ring

/-! ### Sharp `L = 0` convergence and `Theorem \ref{TH1}` -/

/-- Sharp limit vanishing of `localMomentumVirialFun`:
`∫ sech²(x / λ_{1/2}(t)) m(t, x) dx → 0` as `t → ∞`. -/
theorem tendsto_localMomentumVirialFun_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    Tendsto (localMomentumVirialFun u) atTop (𝓝 0) := by
  obtain ⟨T₀, hT₀_10, E', hE'⟩ := abs_deriv_localMomentumVirialFun_le hu hw hm0_nn hm0_int
  have hT₀_1 : 1 < T₀ := by linarith
  let M₀ : ℝ := ∫ x : ℝ, h2Momentum (u 0) x
  let C_mom : ℝ := ∫ y : ℝ, y ^ 2 * sechSqWeight y
  let B : ℝ → ℝ := fun t ↦ C_mom * (t * (Real.log t) ^ 2)⁻¹ +
    (6 * M₀) * (Real.log t / t ^ (3 / 2 : ℝ)) +
    (7 + |b - 1|) * (scaleLambda (1 / 2) t)⁻¹ *
      ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)
  have hB_int : IntegrableOn B (Ioi T₀) volume := by
    have h1 := (integrableOn_inv_mul_log_pow_Ioi (n := 2) le_rfl hT₀_1).const_mul C_mom
    have h2 := (integrableOn_log_div_rpow_Ioi (p := (3 / 2 : ℝ)) (by norm_num)
      (by linarith : 0 < T₀)).const_mul (6 * M₀)
    have h3 := (integrableOn_inv_scaleLambda_half_sechSqWeight_h2_sq hb0 hb3 hu hw hm0_nn hm0_int
      hT₀_1).const_mul (7 + |b - 1|)
    exact ((h1.add h2).add h3).congr (.of_forall fun t ↦ by dsimp only [Pi.add_apply, B]; ring)
  obtain ⟨L, hE_lim⟩ := exists_tendsto_of_hasDerivAt_of_integrableOn
    (fun t ht ↦ (hE' t ht).1) hB_int (fun t ht ↦ (hE' t ht).2)
  let U : ℝ → ℝ := fun t ↦ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x
  have hU_lim : Tendsto U atTop (𝓝 L) := by
    have hdiff :=
      tendsto_localMomentumVirialFun_sub_sechSqWeight_h2ValueL_zero hu hw hm0_nn hm0_int
    simpa only [sub_zero] using (hE_lim.sub hdiff).congr fun t ↦ by dsimp only [U]; ring
  have hU_sq_lim : Tendsto (fun t : ℝ ↦ U t ^ 2) atTop (𝓝 (L ^ 2)) := hU_lim.pow 2
  have hU_cont : ContinuousOn U (Ioi 2) := fun t₀ ht₀ ↦ by
    have ht₀1 : 1 < t₀ := by linarith [mem_Ioi.mp ht₀]
    have ht₀0 : 0 < t₀ := zero_lt_one.trans ht₀1
    have hlam₀ : 0 < scaleLambda (1 / 2) t₀ := scaleLambda_pos (1 / 2) ht₀1
    have hu_int₀ : Integrable (h2ValueL (u t₀) : ℝ → ℝ) volume :=
      integrable_h2ValueL_of_nonneg_h2Momentum hu hw hm0_nn hm0_int ht₀0.le
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    let d1 : ℝ → ℝ := fun t ↦ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
      (h2ValueL (u t) x - h2ValueL (u t₀) x)
    let d2 : ℝ → ℝ := fun t ↦ ∫ x : ℝ, (sechSqWeight (x / scaleLambda (1 / 2) t) -
      sechSqWeight (x / scaleLambda (1 / 2) t₀)) * h2ValueL (u t₀) x
    have hd1_lim : Tendsto (fun t : ℝ ↦ |d1 t|) (𝓝[Ioi 2] t₀) (𝓝 0) := by
      have hlam_c : ContinuousAt (scaleLambda (1 / 2)) t₀ :=
        (hasDerivAt_scaleLambda (1 / 2) ht₀1).continuousAt
      have hval_c :
          Tendsto (fun t ↦ ‖h2ValueL (u t) - h2ValueL (u t₀)‖) (𝓝[Ioi 2] t₀) (𝓝 0) := by
        have huc : ContinuousWithinAt (fun t ↦ h2ValueL (u t)) (Ioi 2) t₀ :=
          ((h2ValueL.continuous.comp_continuousOn hu).mono fun _ ht ↦
            (zero_lt_one.trans (by linarith [mem_Ioi.mp ht] : (1 : ℝ) < _)).le) t₀ ht₀
        simpa only [sub_self, norm_zero] using (huc.tendsto.sub_const (h2ValueL (u t₀))).norm
      have hscale_c : Tendsto (fun t ↦ Real.sqrt (2 * scaleLambda (1 / 2) t)) (𝓝[Ioi 2] t₀)
          (𝓝 (Real.sqrt (2 * scaleLambda (1 / 2) t₀))) :=
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hlam_c)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hprod0 : Tendsto (fun t ↦ Real.sqrt (2 * scaleLambda (1 / 2) t) *
            ‖h2ValueL (u t) - h2ValueL (u t₀)‖) (𝓝[Ioi 2] t₀) (𝓝 0) := by
        simpa only [mul_zero] using hscale_c.mul hval_c
      refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hprod0
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht1 : 1 < t := by linarith [mem_Ioi.mp ht]
      have hlam_t : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht1
      let wt := memLp_two_sechSqWeight_div hlam_t |>.toLp
        fun x ↦ sechSqWeight (x / scaleLambda (1 / 2) t)
      have hwt_norm_sq : ‖wt‖ ^ 2 ≤ 2 * scaleLambda (1 / 2) t := by
        rw [norm_sq_lp_two_eq_integral]
        calc ∫ x : ℝ, (wt x) ^ 2
            = ∫ x : ℝ, (sechSqWeight (x / scaleLambda (1 / 2) t)) ^ 2 :=
              integral_congr_ae ((memLp_two_sechSqWeight_div hlam_t).coeFn_toLp.mono
                fun x hx ↦ by dsimp only [wt]; rw [hx])
          _ ≤ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) := by
              refine integral_mono ?_ (integrable_sechSqWeight.comp_div hlam_t.ne') fun x ↦ ?_
              · exact (integrable_sechSqWeight.comp_div hlam_t.ne').mono'
                  ((continuous_sechSqWeight.comp (continuous_id.div_const _)).pow 2
                    ).aestronglyMeasurable
                  (.of_forall fun y ↦ by
                    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
                    exact mul_le_of_le_one_left (sechSqWeight_pos _).le (sechSqWeight_le_one _))
              · dsimp only; rw [sq]
                exact mul_le_of_le_one_left (sechSqWeight_pos _).le (sechSqWeight_le_one _)
          _ = 2 * scaleLambda (1 / 2) t := by
              rw [MeasureTheory.Measure.integral_comp_div sechSqWeight (scaleLambda (1 / 2) t),
                abs_of_pos hlam_t, smul_eq_mul, integral_sechSqWeight]
              ring
      have hwt_norm : ‖wt‖ ≤ Real.sqrt (2 * scaleLambda (1 / 2) t) := by
        have h := Real.sqrt_le_sqrt hwt_norm_sq
        rwa [Real.sqrt_sq (norm_nonneg _)] at h
      have hd1_in : d1 t = inner ℝ wt (h2ValueL (u t) - h2ValueL (u t₀)) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_two_sechSqWeight_div hlam_t).coeFn_toLp,
          Lp.coeFn_sub (h2ValueL (u t)) (h2ValueL (u t₀))] with x hx hs
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp only [wt, d1]
        rw [hx, hs, Pi.sub_apply, mul_comm]
      rw [hd1_in]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hwt_norm (norm_nonneg _))
    have hd2_lim : Tendsto (fun t : ℝ ↦ |d2 t|) (𝓝[Ioi 2] t₀) (𝓝 0) := by
      have h0 : Tendsto d2 (𝓝[Ioi 2] t₀) (𝓝 0) := by
        rw [← integral_zero (α := ℝ) (μ := volume) (G := ℝ)]
        refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * |h2ValueL (u t₀) x|)
          ?_ ?_ (hu_int₀.abs.const_mul 2) ?_
        · filter_upwards [self_mem_nhdsWithin] with t _
          exact (((continuous_sechSqWeight.comp (continuous_id.div_const _)).sub
            (continuous_sechSqWeight.comp (continuous_id.div_const _))).aestronglyMeasurable).mul
            (Lp.aestronglyMeasurable _)
        · filter_upwards [self_mem_nhdsWithin] with t _
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 := sechSqWeight_le_one (x / scaleLambda (1 / 2) t)
          have h2 := sechSqWeight_le_one (x / scaleLambda (1 / 2) t₀)
          have hp1 := (sechSqWeight_pos (x / scaleLambda (1 / 2) t)).le
          have hp2 := (sechSqWeight_pos (x / scaleLambda (1 / 2) t₀)).le
          exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg hp1, abs_of_nonneg hp2]; linarith)
        · filter_upwards with x
          have hc : ContinuousAt (fun t : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) -
              sechSqWeight (x / scaleLambda (1 / 2) t₀)) t₀ :=
            (continuous_sechSqWeight.continuousAt.comp (continuousAt_const.div
              (hasDerivAt_scaleLambda (1 / 2) ht₀1).continuousAt
              hlam₀.ne')).sub continuousAt_const
          simpa only [sub_self, zero_mul] using
            (hc.tendsto.mono_left nhdsWithin_le_nhds).mul_const (h2ValueL (u t₀) x)
      simpa only [abs_zero] using h0.abs
    have hdiff_ev : ∀ t ∈ Ioi (2 : ℝ), ‖U t - U t₀‖ ≤ |d1 t| + |d2 t| := fun t ht ↦ by
      have ht1 : 1 < t := by linarith [mem_Ioi.mp ht]
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hut := integrable_h2ValueL_of_nonneg_h2Momentum hu hw hm0_nn hm0_int ht0.le
      have hi1 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
          h2ValueL (u t) x) volume :=
        hut.bdd_mul (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have hi2 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
          h2ValueL (u t₀) x) volume :=
        hu_int₀.bdd_mul
          (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have hi3 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t₀) *
          h2ValueL (u t₀) x) volume :=
        hu_int₀.bdd_mul
          (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
      have heq : U t - U t₀ = d1 t + d2 t := by
        have hd1' : d1 t = ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x -
            sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t₀) x :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
        have hd2' : d2 t = ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t₀) x -
            sechSqWeight (x / scaleLambda (1 / 2) t₀) * h2ValueL (u t₀) x :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
        rw [hd1', hd2', integral_sub hi1 hi2, integral_sub hi2 hi3]
        dsimp only [U]; ring
      rw [Real.norm_eq_abs, heq]; exact abs_add_le _ _
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_iff.mpr (.of_forall fun t ht ↦ hdiff_ev t ht))
      (by simpa only [add_zero] using hd1_lim.add hd2_lim)
  have hlog_c : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t) (Ioi 2) := by
    refine ContinuousOn.div (ContinuousOn.pow ?_ 2) continuousOn_id
      fun t ht ↦ ne_of_gt (by linarith [mem_Ioi.mp ht])
    exact Real.continuousOn_log.mono fun t ht ↦ mem_compl_singleton_iff.mpr
      (ne_of_gt (by linarith [mem_Ioi.mp ht]))
  have hlog_sq_u2 : IntegrableOn (fun t : ℝ ↦ ((Real.log t) ^ 2 / t) * U t ^ 2) (Ioi 2) volume := by
    have hweak := (integrableOn_inv_scaleLambda_half_sechSqWeight_h2_sq hb0 hb3 hu hw hm0_nn hm0_int
      (by norm_num : (1 : ℝ) < 2)).const_mul 2
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.log t) ^ 2 / t) * U t ^ 2)
        (volume.restrict (Ioi 2)) :=
      (hlog_c.mul (hU_cont.pow 2)).aestronglyMeasurable measurableSet_Ioi
    refine hweak.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := by linarith [mem_Ioi.mp ht]
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlam : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht1
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) ht0.le) (sq_nonneg _))]
    have hu_int := integrable_h2ValueL_of_nonneg_h2Momentum hu hw hm0_nn hm0_int ht0.le
    have hi_w : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t)) volume :=
      integrable_sechSqWeight.comp_div hlam.ne'
    have hi_wu : Integrable
        (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x) volume :=
      hu_int.bdd_mul (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    have hi_wu2 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
        (h2ValueL (u t) x) ^ 2) volume :=
      (integrable_lp_two_sq (h2ValueL (u t))).bdd_mul
        (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    have hi_h1 : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
        ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) volume :=
      ((integrable_lp_two_sq (h2ValueL (u t))).add
        (integrable_lp_two_sq (h2DerivL (u t)))).bdd_mul
        (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
    have hint_w :
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) = 2 * scaleLambda (1 / 2) t := by
      rw [MeasureTheory.Measure.integral_comp_div sechSqWeight (scaleLambda (1 / 2) t),
        abs_of_pos hlam, smul_eq_mul, integral_sechSqWeight]
      ring
    have hq_nn : 0 ≤ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
        (2 * scaleLambda (1 / 2) t * h2ValueL (u t) x - U t) ^ 2 :=
      integral_nonneg fun x ↦ mul_nonneg (sechSqWeight_pos _).le (sq_nonneg _)
    have hq_eq : ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
          (2 * scaleLambda (1 / 2) t * h2ValueL (u t) x - U t) ^ 2 =
        4 * (scaleLambda (1 / 2) t) ^ 2 *
          (∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) -
        4 * scaleLambda (1 / 2) t * U t *
          (∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x) +
        (U t) ^ 2 * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) := by
      have hi12 : Integrable (fun x : ℝ ↦
          4 * (scaleLambda (1 / 2) t) ^ 2 *
            (sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) -
          4 * scaleLambda (1 / 2) t * U t *
            (sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x)) volume :=
        (hi_wu2.const_mul _).sub (hi_wu.const_mul _)
      calc ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
            (2 * scaleLambda (1 / 2) t * h2ValueL (u t) x - U t) ^ 2
          = ∫ x : ℝ, (4 * (scaleLambda (1 / 2) t) ^ 2 *
              (sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) -
            4 * scaleLambda (1 / 2) t * U t *
              (sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x)) +
            (U t) ^ 2 * sechSqWeight (x / scaleLambda (1 / 2) t) :=
              integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
        _ = (∫ x : ℝ, 4 * (scaleLambda (1 / 2) t) ^ 2 *
              (sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) -
            4 * scaleLambda (1 / 2) t * U t *
              (sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x)) +
            ∫ x : ℝ, (U t) ^ 2 * sechSqWeight (x / scaleLambda (1 / 2) t) :=
              integral_add hi12 (hi_w.const_mul _)
        _ = (4 * (scaleLambda (1 / 2) t) ^ 2 *
              ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) -
            (4 * scaleLambda (1 / 2) t * U t *
              ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x) +
            (U t) ^ 2 * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) := by
              rw [integral_sub (hi_wu2.const_mul _) (hi_wu.const_mul _),
                integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hq_eq, hint_w] at hq_nn
    have hcs : U t ^ 2 ≤ 2 * scaleLambda (1 / 2) t *
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2 := by
      have hmul : 2 * scaleLambda (1 / 2) t * U t ^ 2 ≤
          4 * (scaleLambda (1 / 2) t) ^ 2 *
            ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2 := by
        dsimp only [U] at hq_nn ⊢; linarith
      calc U t ^ 2 = (2 * scaleLambda (1 / 2) t)⁻¹ * (2 * scaleLambda (1 / 2) t * U t ^ 2) := by
            field_simp [hlam.ne']
        _ ≤ (2 * scaleLambda (1 / 2) t)⁻¹ * (4 * (scaleLambda (1 / 2) t) ^ 2 *
              ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) := by
            gcongr
        _ = 2 * scaleLambda (1 / 2) t *
              ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2 := by
            field_simp [hlam.ne']; ring
    have hlam_sq : (Real.log t) ^ 2 / t = (scaleLambda (1 / 2) t)⁻¹ ^ 2 := by
      rw [scaleLambda_def, inv_div, div_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul ht0.le]
      norm_num
    have hmono : ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2 ≤
        ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
          ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2) :=
      integral_mono hi_wu2 hi_h1 fun x ↦
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sechSqWeight_pos _).le
    calc ((Real.log t) ^ 2 / t) * U t ^ 2
        = (scaleLambda (1 / 2) t)⁻¹ ^ 2 * U t ^ 2 := by rw [hlam_sq]
      _ ≤ (scaleLambda (1 / 2) t)⁻¹ ^ 2 * (2 * scaleLambda (1 / 2) t *
            ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) := by
          gcongr
      _ = 2 * ((scaleLambda (1 / 2) t)⁻¹ *
            ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * (h2ValueL (u t) x) ^ 2) := by
          field_simp [hlam.ne']
      _ ≤ 2 * ((scaleLambda (1 / 2) t)⁻¹ * ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) *
            ((h2ValueL (u t) x) ^ 2 + (h2DerivL (u t) x) ^ 2)) := by
          gcongr
  have hliminf_u2 : Filter.liminf (fun t : ℝ ↦ U t ^ 2) atTop = 0 := by
    exact (liminf_eq_zero_of_not_integrableOn (.of_forall fun _ ↦ sq_nonneg _)
      (hlog_c.aestronglyMeasurable measurableSet_Ioi)
      (fun t ht ↦ div_nonneg (sq_nonneg _) (by linarith [mem_Ioi.mp ht]))
      (fun b _ ↦ not_integrableOn_log_sq_div_id_Ioi b)
      hlog_sq_u2).2
  have hL_sq : L ^ 2 = 0 := by
    rw [← hU_sq_lim.liminf_eq, hliminf_u2]
  have hL0 : L = 0 := sq_eq_zero_iff.mp hL_sq
  rwa [hL0] at hE_lim

/-- Sharp vanishing of `U(t) = ∫ sech²(x / λ_{1/2}(t)) u(t, x) dx → 0` as `t → ∞`. -/
theorem tendsto_sechSqWeight_mul_h2ValueL_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, sechSqWeight (x / scaleLambda (1 / 2) t) * h2ValueL (u t) x)
      atTop (𝓝 0) := by
  have hE := tendsto_localMomentumVirialFun_zero hb0 hb3 hu hw hm0_nn hm0_int
  have hD := tendsto_localMomentumVirialFun_sub_sechSqWeight_h2ValueL_zero hu hw hm0_nn hm0_int
  simpa only [sub_sub_cancel, sub_zero] using hE.sub hD

/-- Sharp `L = 0` decay for the `L¹(Λ_{1/2}(t))` norm of `m(t) = u(t) - u''(t)`:
for `0 < b < 3` and any global `H²(ℝ)` weak `b`-family solution with `m(0) ≥ 0` a.e. and
`m(0) ∈ L¹(ℝ)`, `lim_{t → ∞} ‖m(t)‖_{L¹(Λ_{1/2}(t))} = 0`. -/
theorem tendsto_l1SetNorm_expandingInterval_half_h2Momentum_zero {b : ℝ} (hb0 : 0 < b)
    (hb3 : b < 3) {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    Tendsto (fun t ↦ l1SetNorm (expandingInterval (1 / 2) t) (h2Momentum (u t)))
      atTop (𝓝 0) := by
  have hE0 := (tendsto_localMomentumVirialFun_zero hb0 hb3 hu hw hm0_nn hm0_int).const_mul
    (sechSqWeight 1)⁻¹
  rw [mul_zero] at hE0
  refine squeeze_zero' (.of_forall fun t ↦ l1SetNorm_nonneg _ _) ?_ hE0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 ≤ t := (zero_lt_one.trans ht1).le
  have hlam : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht1
  have hm_nn := h2Momentum_ae_nonneg_of_initial hu hw hm0_nn t ht0
  have hm_int := integrable_h2Momentum_of_nonneg hu hw hm0_nn hm0_int (mem_Ici.mpr ht0)
  have hi_wm : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
      h2Momentum (u t) x) volume :=
    hm_int.bdd_mul (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  rw [expandingInterval_eq_Ioo_scaleLambda ht0, localMomentumVirialFun_def]
  refine l1SetNorm_le_mul_integral_of_weight measurableSet_Ioo (sechSqWeight_pos 1) hm_nn hm_int
    (fun _ ↦ (sechSqWeight_pos _).le) (fun x hx ↦ ?_) hi_wm
  exact sechSqWeight_one_le_of_abs_le_one (by
    rw [abs_div, abs_of_pos hlam, div_le_one hlam]; exact (abs_lt.mpr (mem_Ioo.mp hx)).le)

/-- Sharp `L = 0` decay for the `L¹(Λ_{1/2}(t))` norm of `u(t)`:
for `0 < b < 3` and any global `H²(ℝ)` weak `b`-family solution with `m(0) ≥ 0` a.e. and
`m(0) ∈ L¹(ℝ)`, `lim_{t → ∞} ‖u(t)‖_{L¹(Λ_{1/2}(t))} = 0`. -/
theorem tendsto_l1SetNorm_expandingInterval_half_h2ValueL_zero {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    Tendsto (fun t ↦ l1SetNorm (expandingInterval (1 / 2) t) (h2ValueL (u t)))
      atTop (𝓝 0) := by
  have hU0 := (tendsto_sechSqWeight_mul_h2ValueL_zero hb0 hb3 hu hw hm0_nn hm0_int).const_mul
    (sechSqWeight 1)⁻¹
  rw [mul_zero] at hU0
  refine squeeze_zero' (.of_forall fun t ↦ l1SetNorm_nonneg _ _) ?_ hU0
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 ≤ t := (zero_lt_one.trans ht1).le
  have hlam : 0 < scaleLambda (1 / 2) t := scaleLambda_pos (1 / 2) ht1
  have hu_nn : 0 ≤ᵐ[volume] (h2ValueL (u t) : ℝ → ℝ) :=
    h2ValueL_ae_nonneg_of_h2Momentum_ae_nonneg (h2Momentum_ae_nonneg_of_initial hu hw hm0_nn t ht0)
  have hu_int := integrable_h2ValueL_of_nonneg_h2Momentum hu hw hm0_nn hm0_int ht0
  have hi_wu : Integrable (fun x : ℝ ↦ sechSqWeight (x / scaleLambda (1 / 2) t) *
      h2ValueL (u t) x) volume :=
    hu_int.bdd_mul (continuous_sechSqWeight.comp (continuous_id.div_const _)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sechSqWeight_pos _).le]; exact sechSqWeight_le_one _)
  rw [expandingInterval_eq_Ioo_scaleLambda ht0]
  refine l1SetNorm_le_mul_integral_of_weight measurableSet_Ioo (sechSqWeight_pos 1) hu_nn hu_int
    (fun _ ↦ (sechSqWeight_pos _).le) (fun x hx ↦ ?_) hi_wu
  exact sechSqWeight_one_le_of_abs_le_one (by
    rw [abs_div, abs_of_pos hlam, div_le_one hlam]; exact (abs_lt.mpr (mem_Ioo.mp hx)).le)

/-- `Theorem \ref{TH1}` (`preprint.tex` lines 264–274): for `0 < b < 3` and any global `H²(ℝ)`
weak `b`-family solution `u ∈ C([0, ∞); H²(ℝ))` with `m(0) ≥ 0` a.e. and `m(0) ∈ L¹(ℝ)`, there
exists `L : ℝ` (sharply `L = 0`) such that
`lim_{t → ∞} ‖m(t)‖_{L¹(Λ_{1/2}(t))} = lim_{t → ∞} ‖u(t)‖_{L¹(Λ_{1/2}(t))} = L`. -/
theorem localDecay_th1 {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ))
    (hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume) :
    ∃ L : ℝ,
      Tendsto (fun t ↦ l1SetNorm (expandingInterval (1 / 2) t) (h2Momentum (u t))) atTop (𝓝 L) ∧
      Tendsto (fun t ↦ l1SetNorm (expandingInterval (1 / 2) t) (h2ValueL (u t))) atTop (𝓝 L) :=
  ⟨0, tendsto_l1SetNorm_expandingInterval_half_h2Momentum_zero hb0 hb3 hu hw hm0_nn hm0_int,
    tendsto_l1SetNorm_expandingInterval_half_h2ValueL_zero hb0 hb3 hu hw hm0_nn hm0_int⟩

/-! ### Joint non-vacuity check on `sechSqMomentumH2` -/

/-- Joint non-vacuity check for `Theorem \ref{TH1}`: any global `H²(ℝ)` weak `b`-family solution
`u` (`0 < b < 3`) with initial data `u 0 = sechSqMomentumH2` satisfies `u 0 ≠ 0`, `m(0) ≥ 0` a.e.,
`m(0) ∈ L¹(ℝ)`, and sharp `L = 0` decay of both `‖m(t)‖_{L¹(Λ_{1/2}(t))}` and
`‖u(t)‖_{L¹(Λ_{1/2}(t))}`. -/
theorem localDecay_th1_of_eq_sechSqMomentumH2 {b : ℝ} (hb0 : 0 < b) (hb3 : b < 3)
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hu0 : u 0 = sechSqMomentumH2) :
    u 0 ≠ 0 ∧
    0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ) ∧
    Integrable (h2Momentum (u 0) : ℝ → ℝ) volume ∧
    Tendsto (fun t ↦ l1SetNorm (expandingInterval (1 / 2) t) (h2Momentum (u t))) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ l1SetNorm (expandingInterval (1 / 2) t) (h2ValueL (u t))) atTop (𝓝 0) := by
  have hm0_nn : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ) := hu0 ▸ h2Momentum_sechSqMomentumH2_nonneg
  have hm0_int : Integrable (h2Momentum (u 0) : ℝ → ℝ) volume :=
    hu0 ▸ integrable_h2Momentum_sechSqMomentumH2
  exact ⟨hu0 ▸ sechSqMomentumH2_ne_zero, hm0_nn, hm0_int,
    tendsto_l1SetNorm_expandingInterval_half_h2Momentum_zero hb0 hb3 hu hw hm0_nn hm0_int,
    tendsto_l1SetNorm_expandingInterval_half_h2ValueL_zero hb0 hb3 hu hw hm0_nn hm0_int⟩

end Papers.arxiv_2408_07043
