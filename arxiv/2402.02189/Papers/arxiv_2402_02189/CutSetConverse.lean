module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02189.ChannelModel
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Operational Cut-Set Converse Bound for $(\mathbf{M}, \mathbf{N})$-Channels

This module proves the operational cut-set converse bound for the capacity region `capacityRegion`
of Section II (`arXiv:2402.02189v1`, lines 215–253) under standard Lean axioms, using Fano's
inequality, data processing, the KL chain rule, and the complex AWGN KL divergence identity.

## Main declarations

- `Papers.«arxiv-2402.02189».rate_le_cutSet_of_mem_capacityRegion`
- `Papers.«arxiv-2402.02189».bddAbove_normalizedSumRate_capacityRegion`
- `Papers.«arxiv-2402.02189».isBoundedUnder_sSup_capacityRegion`
-/

public section

namespace Papers.arxiv_2402_02189

open MeasureTheory Filter ProbabilityTheory InformationTheory
open scoped BigOperators Topology ENNReal ComplexOrder

variable {K : ℕ}

private lemma map_add_complexGaussian1D_zero (s : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (InformationTheory.complexGaussian1D 0 v).map (fun z ↦ s + z) =
      InformationTheory.complexGaussian1D s v := by
  have hC : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext _ _
      simp [Matrix.conjTranspose]
    · simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Matrix.of_apply, Pi.star_apply]
      have hre : (star (x ()) * ((v : ℂ) * x ())).re = v * ‖x ()‖ ^ 2 := by
        rw [show star (x ()) * ((v : ℂ) * x ()) = (v : ℂ) * (star (x ()) * x ()) by ring]
        rw [Complex.star_def, Complex.conj_mul', Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        norm_cast
      have him : (star (x ()) * ((v : ℂ) * x ())).im = 0 := by
        rw [show star (x ()) * ((v : ℂ) * x ()) = (v : ℂ) * (star (x ()) * x ()) by ring]
        rw [Complex.star_def, Complex.conj_mul', Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        norm_cast
        simp
      rw [Complex.le_def]
      refine ⟨?_, by rw [Complex.zero_im, him]⟩
      rw [Complex.zero_re, hre]
      exact mul_nonneg hv (sq_nonneg ‖x ()‖)
  rw [InformationTheory.complexGaussian1D_def, InformationTheory.complexGaussian1D_def]
  have hmeas_eval : Measurable (fun w : Unit → ℂ ↦ w ()) := measurable_pi_apply ()
  rw [Measure.map_map (by fun_prop) hmeas_eval]
  have hcomp : ((fun z : ℂ ↦ s + z) ∘ fun w : Unit → ℂ ↦ w ()) =
      (fun w : Unit → ℂ ↦ w ()) ∘
        (fun w : Unit → ℂ ↦ (1 : Matrix Unit Unit ℂ).mulVec w + fun _ ↦ s) := by
    ext w
    simp [add_comm]
  rw [hcomp, ← Measure.map_map hmeas_eval (by fun_prop),
    TauCeti.Probability.map_affine_properComplexGaussianMeasure _ hC]
  congr 1
  simp [Pi.add_def]

private lemma sum_norm_sq_signal_le_ae {T : ℕ} {M N : Matrix (Fin K) (Fin K) ℕ}
    {mc : Fin K → Fin K → ℕ} [∀ p q, NeZero (mc p q)]
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] {H_max P : ℝ} (hH : 0 < H_max)
    (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) (C : NetworkBlockCode K T M mc)
    (hpow : satisfiesNetworkBlockPower μ_re P C) (p₀ : Fin K) :
    let μ := (uniformMsgMeasure K mc).prod (blockFadingMeasure K T μ_re)
    (∀ t : Fin T, Integrable (fun aH ↦ ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2) μ) ∧
      ∑ t : Fin T, ∫ aH, ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ∂μ ≤
        (T : ℝ) * (2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) := by
  rw [satisfiesNetworkBlockPower_def] at hpow
  intro μ
  have hH_ae : ∀ᵐ aH ∂μ, ∀ t p q, ‖aH.2 t p q‖ ^ 2 ≤ 2 * H_max ^ 2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_norm_sq_le_blockFadingMeasure K T hsupp)
  have hpointwise : ∀ t : Fin T, ∀ᵐ aH ∂μ,
      ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ≤
        (2 * (K : ℝ) * H_max ^ 2) * ∑ q : Fin K, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 := by
    intro t
    filter_upwards [hH_ae] with aH hH_bd
    have hcs : ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ≤
        (K : ℝ) * ∑ q ∈ Finset.univ.filter (fun q ↦ N p₀ q = 1),
          ‖aH.2 t p₀ q * codeTxSignal C aH.1 aH.2 q t‖ ^ 2 := by
      have htri : ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ≤
          ∑ q ∈ Finset.univ.filter (fun q ↦ N p₀ q = 1),
            ‖aH.2 t p₀ q * codeTxSignal C aH.1 aH.2 q t‖ := by
        simpa [codeRxSignal_def] using norm_sum_le
          (Finset.univ.filter (fun q : Fin K ↦ N p₀ q = 1))
          (fun q ↦ aH.2 t p₀ q * codeTxSignal C aH.1 aH.2 q t)
      have hsq : ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ≤
          (∑ q ∈ Finset.univ.filter (fun q ↦ N p₀ q = 1),
            ‖aH.2 t p₀ q * codeTxSignal C aH.1 aH.2 q t‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (codeRxSignal N C aH.1 aH.2 p₀ t)]) htri
      have hcard : ((Finset.univ.filter (fun q : Fin K ↦ N p₀ q = 1)).card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      exact hsq.trans (le_trans sq_sum_le_card_mul_sum_sq
        (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    refine hcs.trans ?_
    have hsum_le :
        (∑ q ∈ Finset.univ.filter (fun q ↦ N p₀ q = 1),
          ‖aH.2 t p₀ q * codeTxSignal C aH.1 aH.2 q t‖ ^ 2) ≤
        (2 * H_max ^ 2) * ∑ q : Fin K, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 := by
      rw [Finset.mul_sum]
      calc
        ∑ q ∈ Finset.univ.filter (fun q ↦ N p₀ q = 1),
            ‖aH.2 t p₀ q * codeTxSignal C aH.1 aH.2 q t‖ ^ 2
          ≤ ∑ q : Fin K, ‖aH.2 t p₀ q * codeTxSignal C aH.1 aH.2 q t‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ ∑ q : Fin K, (2 * H_max ^ 2) * ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (hH_bd t p₀ q) (sq_nonneg _)
    calc
      (K : ℝ) * ∑ q ∈ Finset.univ.filter (fun q ↦ N p₀ q = 1),
          ‖aH.2 t p₀ q * codeTxSignal C aH.1 aH.2 q t‖ ^ 2
        ≤ (K : ℝ) * ((2 * H_max ^ 2) * ∑ q : Fin K, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg K)
      _ = (2 * (K : ℝ) * H_max ^ 2) * ∑ q : Fin K, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 := by ring
  have hint : ∀ t : Fin T, Integrable (fun aH ↦ ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2) μ := by
    intro t
    have hdom : Integrable
        (fun aH ↦ (2 * (K : ℝ) * H_max ^ 2) * ∑ q : Fin K, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2)
        μ := (integrable_finsetSum Finset.univ fun q _ ↦ (hpow q).1 t).const_mul _
    have hmeas : Measurable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦
        ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2) :=
      ((continuous_norm.pow 2).measurable.comp (measurable_pi_apply t)).comp
        (measurable_codeRxSignal N C p₀)
    exact hdom.mono' hmeas.aestronglyMeasurable (by
      filter_upwards [hpointwise t] with aH hle
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hle)
  refine ⟨hint, ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  · have hTposR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
    have hstep : ∀ t : Fin T,
        ∫ aH, ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ∂μ ≤
          (2 * (K : ℝ) * H_max ^ 2) *
            ∑ q : Fin K, ∫ aH, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 ∂μ := by
      intro t
      have hdom : Integrable
          (fun aH ↦ (2 * (K : ℝ) * H_max ^ 2) * ∑ q : Fin K, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2)
          μ := (integrable_finsetSum Finset.univ fun q _ ↦ (hpow q).1 t).const_mul _
      calc
        ∫ aH, ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ∂μ
          ≤ ∫ aH, (2 * (K : ℝ) * H_max ^ 2) *
              ∑ q : Fin K, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 ∂μ :=
            integral_mono_ae (hint t) hdom (hpointwise t)
        _ = (2 * (K : ℝ) * H_max ^ 2) *
              ∑ q : Fin K, ∫ aH, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 ∂μ := by
            rw [integral_const_mul, integral_finsetSum _ fun q _ ↦ (hpow q).1 t]
    calc
      ∑ t : Fin T, ∫ aH, ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ∂μ
        ≤ ∑ t : Fin T, (2 * (K : ℝ) * H_max ^ 2) *
            ∑ q : Fin K, ∫ aH, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 ∂μ :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (2 * (K : ℝ) * H_max ^ 2) *
            ∑ q : Fin K, ∑ t : Fin T, ∫ aH, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 ∂μ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 * (K : ℝ) * H_max ^ 2) * ∑ _q : Fin K, ((T : ℝ) * P) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) (by positivity)
          have hq := (hpow q).2
          rw [one_div, inv_mul_le_iff₀ hTposR] at hq
          exact hq
      _ = (T : ℝ) * (2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private lemma mutualInfoRV_msg_output_le {T : ℕ} {M N : Matrix (Fin K) (Fin K) ℕ}
    {mc : Fin K → Fin K → ℕ} [∀ p q, NeZero (mc p q)]
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] {H_max P : ℝ} (hH : 0 < H_max) (hP : 0 ≤ P)
    (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) (C : NetworkBlockCode K T M mc)
    (hpow : satisfiesNetworkBlockPower μ_re P C) (p₀ q₀ : Fin K) :
    mutualInfoRV (fun ω : ChannelSample K T mc ↦ ω.1 p₀ q₀)
      (fun ω ↦ (ω.2.1, codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀))
      (jointChannelMeasure K T mc μ_re) ≤
      ENNReal.ofReal ((T : ℝ) * Real.log (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P)) := by
  set P_joint := jointChannelMeasure K T mc μ_re
  set μ : Measure (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) :=
    (uniformMsgMeasure K mc).prod (blockFadingMeasure K T μ_re)
  set P_tot : ℝ := 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P
  have hP_tot_nn : 0 ≤ P_tot := by positivity
  set ν_Y : Measure (Fin T → ℂ) :=
    Measure.pi fun _ : Fin T ↦ InformationTheory.complexGaussian1D 0 (P_tot + 1)
  have : IsProbabilityMeasure ν_Y := by dsimp [ν_Y]; infer_instance
  let ν₀ : Measure (Fin T → ℂ) :=
    Measure.pi fun _ : Fin T ↦ InformationTheory.complexGaussian1D 0 1
  have : IsProbabilityMeasure ν₀ := by dsimp [ν₀]; infer_instance
  let κFun : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) → Measure (Fin T → ℂ) :=
    fun aH ↦ Measure.pi fun t : Fin T ↦
      InformationTheory.complexGaussian1D (codeRxSignal N C aH.1 aH.2 p₀ t) 1
  have hκ_eq_map : ∀ aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ),
      κFun aH = ν₀.map (fun z : Fin T → ℂ ↦ fun t ↦ codeRxSignal N C aH.1 aH.2 p₀ t + z t) := by
    intro aH
    exact ((MeasureTheory.measurePreserving_pi _ _ fun t ↦
      ⟨by fun_prop, map_add_complexGaussian1D_zero (codeRxSignal N C aH.1 aH.2 p₀ t)
        zero_le_one⟩).map_eq).symm
  have hκ_meas : Measurable κFun := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦ κFun aH s) =
        fun aH ↦ ∫⁻ z, s.indicator 1
          (fun t ↦ codeRxSignal N C aH.1 aH.2 p₀ t + z t) ∂ν₀ := by
      ext aH
      rw [hκ_eq_map aH, Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one (by
        exact (by fun_prop : Measurable (fun z : Fin T → ℂ ↦
          fun t ↦ codeRxSignal N C aH.1 aH.2 p₀ t + z t)) hs)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : (fun t ↦ codeRxSignal N C aH.1 aH.2 p₀ t + z t) ∈ s
      · simp [Set.indicator, hz]
      · simp [Set.indicator, hz]
    rw [hfun]
    have hshift_meas : Measurable (fun q : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) ×
        (Fin T → ℂ) ↦ fun t ↦ codeRxSignal N C q.1.1 q.1.2 p₀ t + q.2 t) := by
      refine measurable_pi_iff.mpr fun t ↦ ?_
      exact (((measurable_pi_apply t).comp (measurable_codeRxSignal N C p₀)).comp
        measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
    exact (measurable_const.indicator hs |>.comp hshift_meas).lintegral_prod_right'
  let κ : Kernel (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) (Fin T → ℂ) :=
    ⟨κFun, hκ_meas⟩
  have : IsMarkovKernel κ := ⟨fun aH ↦ by dsimp [κ, κFun]; infer_instance⟩
  let η : Kernel (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) (Fin T → ℂ) :=
    Kernel.const _ ν_Y
  have : IsMarkovKernel η := inferInstance
  -- Step 1: Identify the law of `((a, H), Y_{p₀})` under `P_joint` with `μ ⊗ₘ κ`.
  have hmeas_out_full : Measurable (fun ω : ChannelSample K T mc ↦
      codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀) := by
    refine measurable_pi_iff.mpr fun t ↦ ?_
    simp_rw [codeRxOutput_def]
    have hs1 : Measurable (fun ω : ChannelSample K T mc ↦
        codeRxSignal N C ω.1 ω.2.1 p₀ t) :=
      ((measurable_pi_apply t).comp (measurable_codeRxSignal N C p₀)).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hz0 : Measurable (fun ω : ChannelSample K T mc ↦ ω.2.2 t) :=
      (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
    have hz1 : Measurable (fun ω : ChannelSample K T mc ↦ ω.2.2 t p₀) :=
      (measurable_pi_apply p₀).comp hz0
    exact hs1.add hz1
  have hlaw_full :
      P_joint.map (fun ω : ChannelSample K T mc ↦
        ((ω.1, ω.2.1), codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀)) = μ ⊗ₘ κ := by
    let eAssoc : ChannelSample K T mc ≃ᵐ
        (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) × (Fin T → Fin K → ℂ) :=
      MeasurableEquiv.prodAssoc.symm
    have hmp_assoc : MeasurePreserving eAssoc P_joint (μ.prod (blockNoiseMeasure K T)) := by
      rw [show P_joint = (uniformMsgMeasure K mc).prod
        ((blockFadingMeasure K T μ_re).prod (blockNoiseMeasure K T)) from
        jointChannelMeasure_def K T mc μ_re]
      exact (MeasureTheory.measurePreserving_prodAssoc (uniformMsgMeasure K mc)
        (blockFadingMeasure K T μ_re) (blockNoiseMeasure K T)).symm
    have hmap_noise : (blockNoiseMeasure K T).map (fun Z : Fin T → Fin K → ℂ ↦ fun t ↦ Z t p₀) =
        ν₀ := by
      rw [blockNoiseMeasure_def]
      exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
        MeasureTheory.measurePreserving_eval
          (fun _ : Fin K ↦ InformationTheory.complexGaussian1D 0 1) p₀).map_eq
    have hshift : ∀ aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ),
        (blockNoiseMeasure K T).map (fun Z : Fin T → Fin K → ℂ ↦
          codeRxOutput N C aH.1 aH.2 Z p₀) = κ aH := by
      intro aH
      have hcomp : (fun Z : Fin T → Fin K → ℂ ↦ codeRxOutput N C aH.1 aH.2 Z p₀) =
          (fun z : Fin T → ℂ ↦ fun t ↦ codeRxSignal N C aH.1 aH.2 p₀ t + z t) ∘
            (fun Z : Fin T → Fin K → ℂ ↦ fun t ↦ Z t p₀) := by
        ext Z t; rw [codeRxOutput_def]; rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_noise, ← hκ_eq_map aH]
      rfl
    have hq_meas : Measurable (fun q : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) ×
        (Fin T → Fin K → ℂ) ↦ (q.1, codeRxOutput N C q.1.1 q.1.2 q.2 p₀)) :=
      measurable_fst.prodMk (by
        refine measurable_pi_iff.mpr fun t ↦ ?_
        simp_rw [codeRxOutput_def]
        have hs1 : Measurable (fun q : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) ×
            (Fin T → Fin K → ℂ) ↦ codeRxSignal N C q.1.1 q.1.2 p₀ t) :=
          ((measurable_pi_apply t).comp (measurable_codeRxSignal N C p₀)).comp measurable_fst
        have hz0 : Measurable (fun q : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) ×
            (Fin T → Fin K → ℂ) ↦ q.2 t) :=
          (measurable_pi_apply t).comp measurable_snd
        have hz1 : Measurable (fun q : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) ×
            (Fin T → Fin K → ℂ) ↦ q.2 t p₀) :=
          (measurable_pi_apply p₀).comp hz0
        exact hs1.add hz1)
    ext s hs
    have hmeas_f : Measurable (fun ω : ChannelSample K T mc ↦
        ((ω.1, ω.2.1), codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀)) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk hmeas_out_full
    rw [Measure.map_apply hmeas_f hs, Measure.compProd_apply hs]
    have hpre_eq :
        (fun ω : ChannelSample K T mc ↦
          ((ω.1, ω.2.1), codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀)) ⁻¹' s =
        eAssoc ⁻¹' ((fun q : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) ×
          (Fin T → Fin K → ℂ) ↦ (q.1, codeRxOutput N C q.1.1 q.1.2 q.2 p₀)) ⁻¹' s) := by
      ext ω
      simp [eAssoc, MeasurableEquiv.prodAssoc]
    rw [hpre_eq, hmp_assoc.measure_preimage (hq_meas hs).nullMeasurableSet,
      Measure.prod_apply (hq_meas hs)]
    refine lintegral_congr fun aH ↦ ?_
    have hZ_meas : Measurable (fun Z : Fin T → Fin K → ℂ ↦
        codeRxOutput N C aH.1 aH.2 Z p₀) := by
      refine measurable_pi_iff.mpr fun t ↦ ?_
      simp_rw [codeRxOutput_def]
      exact measurable_const.add ((measurable_pi_apply p₀).comp (measurable_pi_apply t))
    rw [← hshift aH, Measure.map_apply hZ_meas (measurable_prodMk_left hs)]
    rfl
  -- Step 2: Project `((a, H), Y)` to `(a p₀ q₀, (H, Y))` and bound via DPI and variational formula.
  let proj : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) × (Fin T → ℂ) →
      Fin (mc p₀ q₀) × ((Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ)) :=
    fun q ↦ (q.1.1 p₀ q₀, (q.1.2, q.2))
  have hproj_meas : Measurable proj := by
    have h1 : Measurable (fun q : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) × (Fin T → ℂ) ↦
        q.1.1 p₀) := (measurable_pi_apply p₀).comp (measurable_fst.comp measurable_fst)
    have h2 : Measurable (fun q : (MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) × (Fin T → ℂ) ↦
        q.1.1 p₀ q₀) := (measurable_pi_apply q₀).comp h1
    exact h2.prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  set ρ := P_joint.map (fun ω : ChannelSample K T mc ↦
    (ω.1 p₀ q₀, (ω.2.1, codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀)))
  have hρ_prob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by
      have h0 : Measurable (fun ω : ChannelSample K T mc ↦ ω.1 p₀) :=
        (measurable_pi_apply p₀).comp measurable_fst
      have h1 : Measurable (fun ω : ChannelSample K T mc ↦ ω.1 p₀ q₀) :=
        (measurable_pi_apply q₀).comp h0
      have h2 : Measurable (fun ω : ChannelSample K T mc ↦ ω.2.1) :=
        measurable_fst.comp measurable_snd
      exact (h1.prodMk (h2.prodMk hmeas_out_full)).aemeasurable)).mpr inferInstance
  have hρ_eq : ρ = (μ ⊗ₘ κ).map proj := by
    have hmeas_f : Measurable (fun ω : ChannelSample K T mc ↦
        ((ω.1, ω.2.1), codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀)) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk hmeas_out_full
    rw [← hlaw_full, Measure.map_map hproj_meas hmeas_f]
    rfl
  have href_eq : ρ.fst.prod ((blockFadingMeasure K T μ_re).prod ν_Y) = (μ ⊗ₘ η).map proj := by
    have hμ_η : μ ⊗ₘ η = μ.prod ν_Y := Measure.compProd_const
    rw [hμ_η]
    have hmsg_meas : Measurable (fun a : MsgTuple K mc ↦ a p₀ q₀) :=
      (measurable_pi_apply q₀).comp (measurable_pi_apply p₀)
    have hfst : ρ.fst = (uniformMsgMeasure K mc).map (fun a : MsgTuple K mc ↦ a p₀ q₀) := by
      rw [Measure.fst, hρ_eq, Measure.map_map measurable_fst hproj_meas]
      have hcomp : (Prod.fst ∘ proj) =
          (fun a : MsgTuple K mc ↦ a p₀ q₀) ∘ Prod.fst ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hmsg_meas (measurable_fst.comp measurable_fst)]
      have h1 : (μ ⊗ₘ κ).map Prod.fst = μ := by
        rw [← Measure.fst]
        exact Measure.fst_compProd μ κ
      rw [← Measure.map_map measurable_fst measurable_fst, h1, Measure.map_fst_prod]
      simp
    rw [hfst]
    have hproj_comp : proj =
        ⇑(MeasurableEquiv.prodAssoc : (Fin (mc p₀ q₀) × (Fin T → Fin K → Fin K → ℂ)) ×
          (Fin T → ℂ) ≃ᵐ Fin (mc p₀ q₀) × ((Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ))) ∘
          Prod.map (Prod.map (fun a : MsgTuple K mc ↦ a p₀ q₀) id) id := rfl
    rw [hproj_comp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hmsg_meas.prodMap measurable_id).prodMap measurable_id),
      ← Measure.map_prod_map _ _ (hmsg_meas.prodMap measurable_id) measurable_id, Measure.map_id,
      ← Measure.map_prod_map _ _ hmsg_meas measurable_id, Measure.map_id,
      (MeasureTheory.measurePreserving_prodAssoc _ _ _).map_eq]
  have hmi_le_kl : mutualInfoRV (fun ω ↦ ω.1 p₀ q₀)
      (fun ω ↦ (ω.2.1, codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀)) P_joint ≤
      ∫⁻ aH, klDiv (κ aH) (η aH) ∂μ := by
    calc
      mutualInfoRV (fun ω ↦ ω.1 p₀ q₀)
          (fun ω ↦ (ω.2.1, codeRxOutput N C ω.1 ω.2.1 ω.2.2 p₀)) P_joint
        = mutualInfo ρ := by rw [InformationTheory.mutualInfoRV_def]
      _ ≤ klDiv ρ (ρ.fst.prod ((blockFadingMeasure K T μ_re).prod ν_Y)) :=
          InformationTheory.mutualInfo_le_klDiv_fst_prod ρ _
      _ = klDiv ((μ ⊗ₘ κ).map proj) ((μ ⊗ₘ η).map proj) := by rw [href_eq, hρ_eq]
      _ ≤ klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) :=
          InformationTheory.klDiv_map_le (μ ⊗ₘ κ) (μ ⊗ₘ η) hproj_meas
      _ = ∫⁻ aH, klDiv (κ aH) (η aH) ∂μ := TauCeti.klDiv_compProd_right
  -- Step 3: Evaluate `klDiv (κ aH) (η aH)` slot-by-slot and integrate using the power bound.
  have hkl_eval : ∀ aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ),
      klDiv (κ aH) (η aH) =
        ∑ t : Fin T, ENNReal.ofReal (Real.log (1 + P_tot) +
          (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1)) := by
    intro aH
    change klDiv (Measure.pi fun t : Fin T ↦
        InformationTheory.complexGaussian1D (codeRxSignal N C aH.1 aH.2 p₀ t) 1)
      (Measure.pi fun _ : Fin T ↦ InformationTheory.complexGaussian1D 0 (P_tot + 1)) = _
    rw [InformationTheory.klDiv_pi_eq_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa [one_mul, mul_one, div_one, norm_one, one_pow] using
      InformationTheory.klDiv_complexGaussian1D_awgn 1 (codeRxSignal N C aH.1 aH.2 p₀ t)
        hP_tot_nn zero_lt_one
  have hsum_sig := sum_norm_sq_signal_le_ae (N := N) hH hsupp C hpow p₀
  have hterm_nn : ∀ (aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ)) (t : Fin T),
      0 ≤ Real.log (1 + P_tot) +
        (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1) := by
    intro aH t
    have hlog : P_tot / (P_tot + 1) ≤ Real.log (1 + P_tot) := by
      have h1 : 1 - (1 + P_tot)⁻¹ ≤ Real.log (1 + P_tot) :=
        Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + P_tot)
      have h2 : 1 - (1 + P_tot)⁻¹ = P_tot / (P_tot + 1) := by
        field_simp [show (1 + P_tot : ℝ) ≠ 0 by linarith]
        ring
      linarith
    have h3 : -P_tot / (P_tot + 1) ≤
        (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith [sq_nonneg ‖codeRxSignal N C aH.1 aH.2 p₀ t‖]
    linarith [show -P_tot / (P_tot + 1) = -(P_tot / (P_tot + 1)) by ring]
  refine hmi_le_kl.trans ?_
  simp_rw [hkl_eval]
  rw [MeasureTheory.lintegral_finsetSum _ fun t _ ↦ by
    refine ENNReal.measurable_ofReal.comp ?_
    have hmeas_s : Measurable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦
        ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2) :=
      ((continuous_norm.pow 2).measurable.comp (measurable_pi_apply t)).comp
        (measurable_codeRxSignal N C p₀)
    exact measurable_const.add ((hmeas_s.sub measurable_const).div_const _)]
  have hint_slot : ∀ t : Fin T,
      (∫ aH, Real.log (1 + P_tot) +
          (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1) ∂μ) =
        Real.log (1 + P_tot) +
          ((∫ aH, ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ∂μ) - P_tot) / (P_tot + 1) := by
    intro t
    have hint_sub : Integrable (fun aH : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) ↦
        (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1)) μ :=
      ((hsum_sig.1 t).sub (integrable_const P_tot)).div_const (P_tot + 1)
    rw [integral_add (integrable_const (Real.log (1 + P_tot))) hint_sub,
      integral_const, probReal_univ, one_smul, integral_div,
      integral_sub (hsum_sig.1 t) (integrable_const P_tot), integral_const, probReal_univ, one_smul]
  have hlint_eq : ∀ t : Fin T,
      ∫⁻ aH, ENNReal.ofReal (Real.log (1 + P_tot) +
          (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1)) ∂μ =
        ENNReal.ofReal (Real.log (1 + P_tot) +
          ((∫ aH, ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ∂μ) - P_tot) / (P_tot + 1)) := by
    intro t
    have hint_t : Integrable (fun aH ↦ Real.log (1 + P_tot) +
        (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1)) μ :=
      (integrable_const (Real.log (1 + P_tot))).add
        (((hsum_sig.1 t).sub (integrable_const P_tot)).div_const (P_tot + 1))
    have hnn_ae : (0 : MsgTuple K mc × (Fin T → Fin K → Fin K → ℂ) → ℝ) ≤ᵐ[μ]
        fun aH ↦ Real.log (1 + P_tot) +
          (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1) := by
      filter_upwards with aH
      exact hterm_nn aH t
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_ae, hint_slot t]
  simp_rw [hlint_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ by
    have h1 : 0 ≤ ∫ aH, (Real.log (1 + P_tot) +
        (‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 - P_tot) / (P_tot + 1)) ∂μ :=
      integral_nonneg fun aH ↦ hterm_nn aH t
    rwa [hint_slot t] at h1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hle0 : ((∑ t : Fin T, ∫ aH, ‖codeRxSignal N C aH.1 aH.2 p₀ t‖ ^ 2 ∂μ) -
      (T : ℝ) * P_tot) / (P_tot + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hsum_sig.2]) (by linarith)
  linarith

/-- **Operational Cut-Set Converse Bound**: Every rate tuple
$\mathbf{R} \in \mathcal{C}(\mathsf{P})$ for an $(\mathbf{M}, \mathbf{N})$-channel with fading
supported on $[-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$ satisfies
$R_{p, q} \le \log_2(1 + 2 \mathsf{K}^2 \mathsf{H}_{\max}^2 \mathsf{P})$
for every active message pair $\mathbf{M}[p, q] = 1$. -/
theorem rate_le_cutSet_of_mem_capacityRegion {M N : Matrix (Fin K) (Fin K) ℕ}
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] {H_max P : ℝ} (hH : 0 < H_max) (hP : 0 ≤ P)
    (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) {R : Matrix (Fin K) (Fin K) ℝ}
    (hR : R ∈ capacityRegion M N μ_re P) {p₀ q₀ : Fin K} (hM : M p₀ q₀ = 1) :
    R p₀ q₀ ≤ Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) := by
  rw [mem_capacityRegion_iff] at hR
  rcases hR with ⟨hR_nn, _, C, hpow, herr_lim⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B : ℝ := Real.log (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P)
  have hB_nn : 0 ≤ B := Real.log_nonneg (by
    linarith [show 0 ≤ 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P by positivity])
  have hineq : ∀ T : ℕ, 1 ≤ T →
      (1 - networkErrorProb M N μ_re (C T)) * (R p₀ q₀ * Real.log 2) ≤
        B + Real.log 2 / (T : ℝ) := by
    intro T hT
    set M₀ := msgCard M R T p₀ q₀
    have hM₀_pos : 1 ≤ M₀ := one_le_msgCard M R T p₀ q₀
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rcases eq_or_lt_of_le hM₀_pos with hM₀1 | hM₀2
    · have hR0 : R p₀ q₀ = 0 := by
        have hle := mul_rate_le_logb_msgCard (M := M) (R := R) (T := T) hM
        rw [show msgCard M R T p₀ q₀ = 1 from hM₀1.symm, Nat.cast_one, Real.logb_one] at hle
        exact le_antisymm (nonpos_of_mul_nonpos_right hle hTpos) (hR_nn p₀ q₀)
      rw [hR0, zero_mul, mul_zero]
      positivity
    · set P_joint := jointChannelMeasure K T (msgCard M R T) μ_re
      let A₀ : ChannelSample K T (msgCard M R T) → Fin M₀ := fun ω ↦ ω.1 p₀ q₀
      let HY : ChannelSample K T (msgCard M R T) →
          (Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ) :=
        fun ω ↦ (ω.2.1, codeRxOutput N (C T) ω.1 ω.2.1 ω.2.2 p₀)
      let g : (Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ) → Fin M₀ :=
        fun hy ↦ (C T).dec p₀ q₀ hy.1 hy.2
      let Ahat : ChannelSample K T (msgCard M R T) → Fin M₀ := g ∘ HY
      have hmsg_meas' : Measurable (fun a : MsgTuple K (msgCard M R T) ↦ a p₀ q₀) :=
        (measurable_pi_apply q₀).comp (measurable_pi_apply p₀)
      have hA₀_meas : Measurable A₀ := hmsg_meas'.comp measurable_fst
      have hHY_meas : Measurable HY := by
        refine (measurable_fst.comp measurable_snd).prodMk ?_
        refine measurable_pi_iff.mpr fun t ↦ ?_
        simp_rw [codeRxOutput_def]
        have hs1 : Measurable (fun ω : ChannelSample K T (msgCard M R T) ↦
            codeRxSignal N (C T) ω.1 ω.2.1 p₀ t) :=
          ((measurable_pi_apply t).comp (measurable_codeRxSignal N (C T) p₀)).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        have hz0 : Measurable (fun ω : ChannelSample K T (msgCard M R T) ↦ ω.2.2 t) :=
          (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
        have hz1 : Measurable (fun ω : ChannelSample K T (msgCard M R T) ↦ ω.2.2 t p₀) :=
          (measurable_pi_apply p₀).comp hz0
        exact hs1.add hz1
      have hg_meas : Measurable g := (C T).dec_measurable p₀ q₀
      have hAhat_meas : Measurable Ahat := hg_meas.comp hHY_meas
      have hmap_A₀ : P_joint.map A₀ = (PMF.uniformFintype (Fin M₀)).toMeasure := by
        have hcomp : A₀ = (fun a : MsgTuple K (msgCard M R T) ↦ a p₀ q₀) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map hmsg_meas' measurable_fst]
        dsimp [P_joint]
        rw [jointChannelMeasure_def, Measure.map_fst_prod]
        simp only [measure_univ, one_smul, uniformMsgMeasure_def]
        have h1 := (MeasureTheory.measurePreserving_eval
          (fun p : Fin K ↦ Measure.pi fun q : Fin K ↦
            (PMF.uniformFintype (Fin (msgCard M R T p q))).toMeasure) p₀).map_eq
        have h2 := (MeasureTheory.measurePreserving_eval
          (fun q : Fin K ↦
            (PMF.uniformFintype (Fin (msgCard M R T p₀ q))).toMeasure) q₀).map_eq
        have hcomp2 : (fun a : MsgTuple K (msgCard M R T) ↦ a p₀ q₀) =
            (fun r : ∀ q : Fin K, Fin (msgCard M R T p₀ q) ↦ r q₀) ∘
              (fun a : MsgTuple K (msgCard M R T) ↦ a p₀) := rfl
        rw [hcomp2, ← Measure.map_map (measurable_pi_apply q₀) (measurable_pi_apply p₀), h1, h2]
      have hent_A₀ : shannonEntropyRVReal A₀ P_joint = Real.log (M₀ : ℝ) := by
        rw [shannonEntropyRVReal_def, hmap_A₀, shannonEntropyReal_toMeasure,
          (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
      have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P_joint)
        (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin M₀))
        hA₀_meas.aemeasurable hAhat_meas.aemeasurable (gHat := id) measurable_id
      rw [Fintype.card_fin] at hfano
      have herr_sub : P_joint.real {ω | Ahat ω ≠ A₀ ω} ≤ networkErrorProb M N μ_re (C T) := by
        rw [networkErrorProb_def]
        refine measureReal_mono fun ω hω ↦ ?_
        rw [Set.mem_ofPred_eq, networkErrorEvent_def]
        exact ⟨p₀, q₀, hM, hω⟩
      have hmi_dpi : mutualInfoRV A₀ Ahat P_joint ≤ ENNReal.ofReal ((T : ℝ) * B) :=
        (mutualInfoRV_comp_le hA₀_meas.aemeasurable hHY_meas.aemeasurable measurable_id
          hg_meas).trans (mutualInfoRV_msg_output_le hH hP hsupp (C T) (hpow T hT) p₀ q₀)
      have hmi_toReal : (mutualInfoRV A₀ Ahat P_joint).toReal ≤ (T : ℝ) * B := by
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi_dpi
        rwa [ENNReal.toReal_ofReal (mul_nonneg hTpos.le hB_nn)] at htr
      have hcond_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        (P := P_joint) hA₀_meas.aemeasurable hAhat_meas.aemeasurable
      rw [hent_A₀] at hcond_eq
      have hM₀_ge2 : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀2
      have hlog_sub_le : Real.log ((M₀ : ℝ) - 1) ≤ Real.log (M₀ : ℝ) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_pos : 0 ≤ Real.log (M₀ : ℝ) := Real.log_nonneg (by linarith)
      have hpe_le : P_joint.real {ω | Ahat ω ≠ A₀ ω} * Real.log ((M₀ : ℝ) - 1) ≤
          networkErrorProb M N μ_re (C T) * Real.log (M₀ : ℝ) := by
        calc
          P_joint.real {ω | Ahat ω ≠ A₀ ω} * Real.log ((M₀ : ℝ) - 1)
            ≤ P_joint.real {ω | Ahat ω ≠ A₀ ω} * Real.log (M₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_sub_le measureReal_nonneg
          _ ≤ networkErrorProb M N μ_re (C T) * Real.log (M₀ : ℝ) :=
              mul_le_mul_of_nonneg_right herr_sub hlog_pos
      have hstep1 : (1 - networkErrorProb M N μ_re (C T)) * Real.log (M₀ : ℝ) ≤
          (T : ℝ) * B + Real.log 2 := by
        simp only [id_eq] at hfano
        calc
          (1 - networkErrorProb M N μ_re (C T)) * Real.log (M₀ : ℝ)
            = Real.log (M₀ : ℝ) - networkErrorProb M N μ_re (C T) * Real.log (M₀ : ℝ) := by ring
          _ ≤ Real.log (M₀ : ℝ) -
                P_joint.real {ω | Ahat ω ≠ A₀ ω} * Real.log ((M₀ : ℝ) - 1) := by linarith
          _ ≤ Real.log (M₀ : ℝ) - (condEntropyRVReal A₀ Ahat P_joint - Real.log 2) := by linarith
          _ = (mutualInfoRV A₀ Ahat P_joint).toReal + Real.log 2 := by linarith
          _ ≤ (T : ℝ) * B + Real.log 2 := by linarith
      have hTR_le : (T : ℝ) * (R p₀ q₀ * Real.log 2) ≤ Real.log (M₀ : ℝ) := by
        have h1 := mul_rate_le_logb_msgCard (M := M) (R := R) (T := T) hM
        rw [Real.logb, le_div_iff₀ hlog2] at h1
        linarith
      have h1sub_nn : 0 ≤ 1 - networkErrorProb M N μ_re (C T) :=
        sub_nonneg.mpr (networkErrorProb_le_one M N μ_re (C T))
      have hstep2 : (1 - networkErrorProb M N μ_re (C T)) * ((T : ℝ) * (R p₀ q₀ * Real.log 2)) ≤
          (T : ℝ) * B + Real.log 2 :=
        (mul_le_mul_of_nonneg_left hTR_le h1sub_nn).trans hstep1
      have hstep3 : (T : ℝ) * ((1 - networkErrorProb M N μ_re (C T)) * (R p₀ q₀ * Real.log 2)) ≤
          (T : ℝ) * (B + Real.log 2 / (T : ℝ)) := by
        rw [mul_add, mul_div_cancel₀ _ hTpos.ne']
        linarith
      exact le_of_mul_le_mul_left hstep3 hTpos
  have hlhs : Tendsto (fun T : ℕ ↦
      (1 - networkErrorProb M N μ_re (C T)) * (R p₀ q₀ * Real.log 2))
      atTop (nhds (R p₀ q₀ * Real.log 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).sub herr_lim).mul
      (tendsto_const_nhds (x := R p₀ q₀ * Real.log 2)))
  have hrhs : Tendsto (fun T : ℕ ↦ B + Real.log 2 / (T : ℝ)) atTop (nhds B) := by
    simpa using (tendsto_const_nhds (x := B)).add
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_natCast_atTop_atTop)
  have hlim : R p₀ q₀ * Real.log 2 ≤ B :=
    le_of_tendsto_of_tendsto hlhs hrhs (eventually_ge_atTop 1 |>.mono hineq)
  rw [Real.logb, le_div_iff₀ hlog2]
  exact hlim

/-- Under a bounded fading distribution `μ_re`, the normalized sum-rates in `capacityRegion` are
bounded above for every `0 ≤ P`. -/
theorem bddAbove_normalizedSumRate_capacityRegion (M N : Matrix (Fin K) (Fin K) ℕ)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] {H_max : ℝ} (hH : 0 < H_max)
    (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) {P : ℝ} (hP : 0 ≤ P) :
    BddAbove (normalizedSumRate M P '' capacityRegion M N μ_re P) := by
  refine ⟨max 0 ((K * K : ℝ) *
      Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) / Real.logb 2 P), ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  rw [normalizedSumRate_def]; simp_rw [← Finset.sum_div]
  have hR_nn : ∀ p q, 0 ≤ R p q := (mem_capacityRegion_iff.mp hR).1
  have hsum_nn : 0 ≤ ∑ p : Fin K, ∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1), R p q :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hR_nn p q
  have hsum_le :
      (∑ p : Fin K, ∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1), R p q) ≤
        (K * K : ℝ) * Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) := by
    have hlog_nn : 0 ≤ Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) :=
      Real.logb_nonneg one_lt_two (by
        linarith [show 0 ≤ 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P by positivity])
    calc
      ∑ p : Fin K, ∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1), R p q
        ≤ ∑ p : Fin K, ∑ _q ∈ Finset.univ.filter (fun q ↦ M p q = 1),
            Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q hq ↦
            rate_le_cutSet_of_mem_capacityRegion hH hP hsupp hR (Finset.mem_filter.mp hq).2
      _ ≤ ∑ _p : Fin K, ∑ _q : Fin K,
            Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hlog_nn
      _ = (K * K : ℝ) * Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) := by
          simp [mul_assoc]
  rcases le_or_gt (Real.logb 2 P) 0 with hlog0 | hlogPos
  · exact (div_nonpos_of_nonneg_of_nonpos hsum_nn hlog0).trans (le_max_left _ _)
  · exact (div_le_div_of_nonneg_right hsum_le hlogPos.le).trans (le_max_right _ _)

/-- Under a bounded fading distribution `μ_re`, the supremum normalized sum-rate over
`capacityRegion M N μ_re P` is eventually bounded above by `3 * K^2` as `P → ∞`. -/
theorem isBoundedUnder_sSup_capacityRegion (M N : Matrix (Fin K) (Fin K) ℕ)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] {H_max : ℝ} (hH : 0 < H_max)
    (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun P : ℝ ↦ sSup (normalizedSumRate M P '' capacityRegion M N μ_re P)) := by
  let C₀ : ℝ := max 2 (2 * (K : ℝ) ^ 2 * H_max ^ 2)
  refine isBoundedUnder_of_eventually_le (a := 3 * (K * K : ℝ)) ?_
  filter_upwards [eventually_ge_atTop C₀] with P hP
  have hP2 : (2 : ℝ) ≤ P := (le_max_left _ _).trans hP
  have hPpos : 0 ≤ P := by linarith
  have hC_le : 2 * (K : ℝ) ^ 2 * H_max ^ 2 ≤ P := (le_max_right _ _).trans hP
  refine csSup_le ⟨normalizedSumRate M P 0, 0, zero_mem_capacityRegion M N μ_re hPpos, rfl⟩ ?_
  rintro _ ⟨R, hR, rfl⟩
  rw [normalizedSumRate_def]; simp_rw [← Finset.sum_div]
  have hlogP : 0 < Real.logb 2 P := Real.logb_pos one_lt_two (by linarith)
  have hlog_nn : 0 ≤ Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) :=
    Real.logb_nonneg one_lt_two (by
      linarith [show 0 ≤ 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P by positivity])
  have hsum_le :
      (∑ p : Fin K, ∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1), R p q) ≤
        (K * K : ℝ) * Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) := by
    calc
      ∑ p : Fin K, ∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1), R p q
        ≤ ∑ p : Fin K, ∑ _q ∈ Finset.univ.filter (fun q ↦ M p q = 1),
            Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q hq ↦
            rate_le_cutSet_of_mem_capacityRegion hH hPpos hsupp hR (Finset.mem_filter.mp hq).2
      _ ≤ ∑ _p : Fin K, ∑ _q : Fin K,
            Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hlog_nn
      _ = (K * K : ℝ) * Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) := by
          simp [mul_assoc]
  have hlog3 : Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P) ≤ 3 * Real.logb 2 P := by
    have hpoly : 1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P ≤ P ^ 3 := by
      have h1 : 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P ≤ P * P := mul_le_mul_of_nonneg_right hC_le hPpos
      have h2 : P ^ 3 = P * (P * P) := by ring
      nlinarith [sq_nonneg P]
    calc
      Real.logb 2 (1 + 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P)
        ≤ Real.logb 2 (P ^ 3) :=
          Real.logb_le_logb_of_le one_lt_two
            (by linarith [show 0 ≤ 2 * (K : ℝ) ^ 2 * H_max ^ 2 * P by positivity]) hpoly
      _ = 3 * Real.logb 2 P := by rw [Real.logb_pow]; norm_num
  calc
    (∑ p : Fin K, ∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1), R p q) / Real.logb 2 P
      ≤ ((K * K : ℝ) * (3 * Real.logb 2 P)) / Real.logb 2 P :=
        div_le_div_of_nonneg_right
          (hsum_le.trans (mul_le_mul_of_nonneg_left hlog3 (by positivity))) hlogP.le
    _ = 3 * (K * K : ℝ) := by
        rw [← mul_assoc, mul_comm (K * K : ℝ) 3, mul_div_assoc, div_self hlogP.ne', mul_one]

end Papers.arxiv_2402_02189
