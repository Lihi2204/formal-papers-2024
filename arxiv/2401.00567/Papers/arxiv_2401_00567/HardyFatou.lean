module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.HardyConvergence

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Fatou Radial Limits for $H^r(\mathbb{D})$ (`arXiv:2401.00567`, §3)

Formalizes the existence of $2\pi$-periodic almost-everywhere radial boundary limits in
$H^r(\mathbb{T})$ ($0 < r < 1$) for every $F \in H^r(\mathbb{D})$ (`hardy_ae_radial_limit`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_00567

section HardyFatouRadialLimits

/-- **Fatou Radial Limit Existence for $H^r(\mathbb{D})$** ($0 < r < 1$):
for a fixed holomorphic $F \in H^r(\mathbb{D})$, yields a $2\pi$-periodic function $f$ that is
the radial boundary limit of $F$ a.e. on $\mathbb{T}$. -/
theorem hardy_ae_radial_limit_of {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F) :
    ∃ f : ℝ → ℂ, Function.Periodic f (2 * Real.pi) ∧
      ∀ᵐ (t : ℝ) ∂circleMeasure,
        Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := by
  obtain ⟨K, M2, hK_diff, _, hFK_maj, hK_M2⟩ := exists_h2_majorant_on_ball hr0 hr1 hF hFH
  obtain ⟨k, hk_meas, hk_int2, hk_lim⟩ := exists_h2_boundary_limit_of_disk hK_diff hK_M2
  let k₀ : ℝ → ℂ := hk_meas.mk k
  have hk₀_meas : Measurable k₀ := hk_meas.measurable_mk
  have hk_ae_k₀ : k =ᵐ[circleMeasure] k₀ := hk_meas.ae_eq_mk
  let toU : ℝ → UnitAddCircle := fun t ↦ ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)
  have htoU_mp : MeasurePreserving toU circleMeasure volume := by
    have hlin : MeasurePreserving (fun t : ℝ ↦ t / (2 * Real.pi))
        circleMeasure (volume.restrict (Set.Ioc 0 (0 + 1))) := by
      refine ⟨measurable_id.div_const _, ?_⟩
      ext s hs
      have hmeas_div : Measurable (fun t : ℝ ↦ t / (2 * Real.pi)) := measurable_id.div_const _
      rw [Measure.map_apply hmeas_div hs, circleMeasure_def, smul_apply,
        Measure.restrict_apply (hs.preimage hmeas_div),
        Measure.restrict_apply hs, smul_eq_mul]
      have hpre : (fun t : ℝ ↦ t / (2 * Real.pi)) ⁻¹' s ∩ Set.Ioc 0 (2 * Real.pi) =
          ((2 * Real.pi)⁻¹ * ·) ⁻¹' (s ∩ Set.Ioc 0 (0 + 1)) := by
        ext t
        simp only [mem_inter_iff, mem_preimage, mem_Ioc, zero_add]
        exact ⟨fun ⟨h1, h0, h2⟩ ↦ ⟨by simpa [div_eq_inv_mul] using h1,
            mul_pos (inv_pos.mpr Real.two_pi_pos) h0,
            by rw [← div_eq_inv_mul]; exact (div_le_one Real.two_pi_pos).mpr h2⟩,
          fun ⟨h1, h0, h2⟩ ↦ ⟨by simpa [div_eq_inv_mul] using h1,
            pos_of_mul_pos_right h0 (inv_nonneg.mpr Real.two_pi_pos.le),
            (div_le_one Real.two_pi_pos).mp (by simpa [div_eq_inv_mul] using h2)⟩⟩
      rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero Real.two_pi_pos.ne'), inv_inv,
        abs_of_pos Real.two_pi_pos, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
    exact (UnitAddCircle.measurePreserving_mk 0).comp hlin
  have htoCircle_toU : ∀ t : ℝ, (AddCircle.toCircle (toU t) : ℂ) =
      Complex.exp ((t : ℂ) * Complex.I) := fun t ↦ by
    dsimp [toU]
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    congr 1
    push_cast
    field_simp [Real.two_pi_pos.ne']
  let fromU : UnitAddCircle → ℝ := fun s ↦ 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 s : ℝ)
  have hfromU_meas : Measurable fromU :=
    measurable_const.mul (continuous_subtype_val.measurable.comp
      (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable)
  have hfromU_toU : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), fromU (toU t) = t := by
    intro t ht
    dsimp [fromU, toU]
    have ht1 : t / (2 * Real.pi) ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [Set.mem_Ioc] at ht ⊢
      refine ⟨div_pos ht.1 Real.two_pi_pos, (div_le_one Real.two_pi_pos).mpr ht.2⟩
    have heq : (AddCircle.equivIoc (1 : ℝ) 0 ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℝ) =
        t / (2 * Real.pi) := by
      have h := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) (x := t / (2 * Real.pi))
        (by simpa using ht1)
      exact congrArg Subtype.val h
    rw [heq, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hae_fromU_toU : ∀ᵐ (t : ℝ) ∂circleMeasure, fromU (toU t) = t := by
    rw [ae_iff, circleMeasure_eq_zero_iff]
    have hemp : {t : ℝ | ¬ fromU (toU t) = t} ∩ Set.Ioc 0 (2 * Real.pi) = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 ↦ h1 (hfromU_toU t h2)
    rw [hemp, measure_empty]
  have hk₀_fromU_sq_int : Integrable (fun s : UnitAddCircle ↦ ‖k₀ (fromU s)‖ ^ (2 : ℕ)) volume := by
    have hcomp_int : Integrable (fun t : ℝ ↦ ‖k₀ (fromU (toU t))‖ ^ (2 : ℕ)) circleMeasure := by
      refine hk_int2.congr ?_
      filter_upwards [hk_ae_k₀, hae_fromU_toU] with t hkt hft
      rw [hft, hkt]
    have hm : Measurable (fun s : UnitAddCircle ↦ ‖k₀ (fromU s)‖ ^ (2 : ℕ)) :=
      ((hk₀_meas.comp hfromU_meas).norm).pow_const 2
    have hmap : Integrable (fun s : UnitAddCircle ↦ ‖k₀ (fromU s)‖ ^ (2 : ℕ))
        (Measure.map toU circleMeasure) :=
      (integrable_map_measure hm.aestronglyMeasurable htoU_mp.aemeasurable).mpr hcomp_int
    rwa [htoU_mp.map_eq] at hmap
  let u : UnitAddCircle → ℝ := fun s ↦ -(1 / r) * Real.log (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ))
  have hu_meas : Measurable u :=
    measurable_const.mul
      (Real.measurable_log.comp
        (measurable_const.add ((hk₀_meas.comp hfromU_meas).norm.pow_const 2)))
  have hu_le0 : ∀ s : UnitAddCircle, u s ≤ 0 := fun s ↦ by
    dsimp [u]
    have hlog_nn : 0 ≤ Real.log (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) :=
      Real.log_nonneg (by linarith [sq_nonneg ‖k₀ (fromU s)‖])
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hlog_nn
  have hu_int : Integrable u volume := by
    refine (hk₀_fromU_sq_int.const_mul (1 / r)).mono' hu_meas.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    have hlog_nn : 0 ≤ Real.log (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) :=
      Real.log_nonneg (by linarith [sq_nonneg ‖k₀ (fromU s)‖])
    have hlog_le : Real.log (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) ≤ ‖k₀ (fromU s)‖ ^ (2 : ℕ) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ))
      linarith
    dsimp [u]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / r),
      abs_of_nonneg hlog_nn]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  obtain ⟨v, hv_norm, hv_bd, hv_outer⟩ :=
    Complex.exists_outer_exp_radialBoundaryValue_eq hu_int (M := 0) (Eventually.of_forall hu_le0)
  let V : ℂ → ℂ := Complex.bcfZeroExtend v.1
  have hV_diff : DifferentiableOn ℂ V (Metric.ball 0 1) := v.2
  have hV_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, V w ≠ 0 := fun w hw ↦ by
    dsimp [V]
    rw [Complex.bcfZeroExtend_of_mem v.1 hw]
    exact hv_outer.1 ⟨w, hw⟩
  have hV_le1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖V w‖ ≤ 1 := fun w hw ↦
    (Complex.norm_bcfZeroExtend_le_norm v w).trans (hv_norm.trans_eq Real.exp_zero)
  have hvol_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hcirc_unit : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : ℂ → E) (ρ : ℝ),
      Real.circleAverage g 0 ρ =
        ∫ s : UnitAddCircle, g ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) := by
    intro E _ _ g ρ
    rw [hvol_haar]
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun ζ : ℂ ↦ g ((ρ : ℂ) * ζ)) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at h
    rw [h, Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [circleMap_zero, Complex.ofReal_one, one_mul]
  obtain ⟨LV, hLV_diff, hLV_exp⟩ := exists_log_on_ball zero_lt_one hV_diff hV_ne
  let W : ℂ → ℂ := fun w ↦ Complex.exp (((r / 2 : ℝ) : ℂ) * LV w)
  have hW_diff : DifferentiableOn ℂ W (Metric.ball 0 1) := (hLV_diff.const_mul _).cexp
  have hW_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖W w‖ = ‖V w‖ ^ (r / 2) := fun w hw ↦ by
    have h1 : ‖W w‖ = Real.exp ((r / 2) * (LV w).re) := by
      simp [W, Complex.norm_exp, Complex.mul_re]
    have h2 : ‖V w‖ = Real.exp (LV w).re := by rw [← hLV_exp w hw, Complex.norm_exp]
    rw [h1, h2, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have hW_le1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖W w‖ ≤ 1 := fun w hw ↦ by
    rw [hW_norm w hw]
    exact Real.rpow_le_one (norm_nonneg _) (hV_le1 w hw) (by positivity)
  let wH := Complex.toHInftyBanachAlg
    (Complex.isBoundedHolomorphicOn_iff.mpr ⟨hW_diff, 1, zero_le_one, hW_le1⟩)
  let w₀ : UnitAddCircle → ℂ := Complex.radialBoundaryValue wH
  have hw₀_lim : ∀ᵐ s : UnitAddCircle ∂volume,
      Tendsto (fun R : ℝ ↦ W ((R : ℂ) * (AddCircle.toCircle s : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (w₀ s)) := by
    filter_upwards [Complex.fatouRadialLimitProperty wH] with s ⟨Lw, hLw⟩
    have hLw_eq : Lw = w₀ s := hLw.radialBoundaryValue_eq.symm
    rw [← hLw_eq]
    refine (Complex.hasRadialBoundaryLimitAt_iff.mp hLw).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
    have hmem : (R : ℂ) * (AddCircle.toCircle s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
        Circle.norm_coe, mul_one]
      exact hR.2
    dsimp [wH]
    rw [Complex.bcfZeroExtend_of_mem _ hmem, Complex.coe_toHInftyBanachAlg_apply _ ⟨_, hmem⟩]
  let σ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hσ_mem : ∀ n : ℕ, σ n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨sub_pos.mpr ((div_lt_one hp).mpr (by linarith)), sub_lt_self _ (by positivity)⟩
  have hσ_lt1 : Tendsto σ atTop (nhdsWithin 1 (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hσ_mem n).2⟩
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [σ] using tendsto_const_nhds.sub h0
  have hw₀_meas : AEStronglyMeasurable w₀ volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_)
      (hw₀_lim.mono fun s hs ↦ hs.comp hσ_lt1)
    exact (hW_diff.continuousOn.comp_continuous
      (f := fun s : UnitAddCircle ↦ (σ n : ℂ) * (AddCircle.toCircle s : ℂ))
      (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
      fun s ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hσ_mem n).1.le, Circle.norm_coe, mul_one]
        exact (hσ_mem n).2).aestronglyMeasurable
  have hw₀_norm : ∀ᵐ s : UnitAddCircle ∂volume,
      ‖w₀ s‖ = (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hw₀_lim, Complex.fatouRadialLimitProperty v, hv_bd] with
      s hWs ⟨Lv, hLv⟩ hLv_norm
    rw [hLv.radialBoundaryValue_eq] at hLv_norm
    have hV_lim : Tendsto (fun R : ℝ ↦ V ((R : ℂ) * (AddCircle.toCircle s : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds Lv) := Complex.hasRadialBoundaryLimitAt_iff.mp hLv
    have hnorm_lim1 : Tendsto (fun n : ℕ ↦ ‖W ((σ n : ℂ) * (AddCircle.toCircle s : ℂ))‖)
        atTop (nhds ‖w₀ s‖) := (hWs.norm).comp hσ_lt1
    have hnorm_lim2 : Tendsto (fun n : ℕ ↦ ‖W ((σ n : ℂ) * (AddCircle.toCircle s : ℂ))‖)
        atTop (nhds (Real.exp (u s) ^ (r / 2))) := by
      have h1 : Tendsto (fun R : ℝ ↦ ‖V ((R : ℂ) * (AddCircle.toCircle s : ℂ))‖ ^ (r / 2))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (‖Lv‖ ^ (r / 2))) :=
        hV_lim.norm.rpow_const (Or.inr (by positivity : 0 ≤ r / 2))
      rw [hLv_norm] at h1
      refine (h1.comp hσ_lt1).congr fun n ↦ ?_
      have hmem : (σ n : ℂ) * (AddCircle.toCircle s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hσ_mem n).1.le, Circle.norm_coe, mul_one]
        exact (hσ_mem n).2
      exact (hW_norm _ hmem).symm
    have heq_norm := tendsto_nhds_unique hnorm_lim1 hnorm_lim2
    rw [heq_norm, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    dsimp [u]
    have hmul_u : (-(1 / r) * Real.log (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ))) * (r / 2) =
        (-(1 / 2 : ℝ)) * Real.log (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) := by
      field_simp [hr0.ne']
    rw [hmul_u, mul_comm,
      ← Real.rpow_def_of_pos (by positivity : 0 < 1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ))]
  have hw₀_le1 : ∀ᵐ s : UnitAddCircle ∂volume, ‖w₀ s‖ ≤ 1 := by
    filter_upwards [hw₀_norm] with s hs
    rw [hs]
    calc
      (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) ^ (-(1 / 2 : ℝ))
        ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg ‖k₀ (fromU s)‖])
            (by norm_num)
      _ = 1 := Real.one_rpow _
  have hk₀w₀_le1 : ∀ᵐ s : UnitAddCircle ∂volume, ‖k₀ (fromU s) * w₀ s‖ ≤ 1 := by
    filter_upwards [hw₀_norm] with s hs
    rw [norm_mul, hs]
    have hsq_le : (‖k₀ (fromU s)‖ *
        (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) ≤ 1 ^ (2 : ℕ) := by
      have hpos : 0 < 1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ) := by positivity
      have hrp_sq : ((1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) =
          (1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num
        exact Real.rpow_neg_one _
      rw [mul_pow, hrp_sq, one_pow, mul_inv_le_iff₀ hpos]
      linarith
    exact le_of_sq_le_sq hsq_le zero_le_one
  have hk₀_norm_int : Integrable (fun s : UnitAddCircle ↦ ‖k₀ (fromU s)‖) volume := by
    have h1 : Integrable (fun s : UnitAddCircle ↦ 1 + ‖k₀ (fromU s)‖ ^ (2 : ℕ)) volume :=
      (integrable_const 1).add hk₀_fromU_sq_int
    refine h1.mono' ((hk₀_meas.comp hfromU_meas).norm.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖k₀ (fromU s)‖ - 1)]
  have hk₀_int : Integrable (fun s : UnitAddCircle ↦ k₀ (fromU s)) volume :=
    (integrable_norm_iff (hk₀_meas.comp hfromU_meas).aestronglyMeasurable).mp hk₀_norm_int
  let H : ℂ → ℂ := fun w ↦ K w * W w
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := hK_diff.mul hW_diff
  have hKV_le1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖K z‖ ^ (2 : ℕ) * ‖V z‖ ^ r ≤ 1 := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let Pz : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 z (AddCircle.toCircle s : ℂ)
    have hPz_nn : ∀ s : UnitAddCircle, 0 ≤ Pz s := fun s ↦
      TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using hz_lt.le)
    have hPz_cont : Continuous Pz :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := sphere 0 1) fun h ↦
        hz_lt.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
        (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun _ ↦ by
          rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
    have hPz_int1 : ∫ s : UnitAddCircle, Pz s = 1 := by
      have h1 := TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) (w := z) (by simpa using hz)
      rw [hcirc_unit (poissonKernel 0 z) 1] at h1
      simpa [Pz] using h1
    let ρ : ℕ → ℝ := fun n ↦ max ((‖z‖ + 1) / 2) (1 - 1 / ((n : ℝ) + 2))
    have hρ_mem : ∀ n : ℕ, ρ n ∈ Set.Ioo ‖z‖ 1 := fun n ↦ by
      have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) ?_⟩
      exact sub_lt_self _ (by positivity)
    have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n ↦ (norm_nonneg z).trans_lt (hρ_mem n).1
    have hρ_lim : Tendsto ρ atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
        (fun n ↦ le_max_right _ _) (fun n ↦ (hρ_mem n).2.le)
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hρ_lt1 : Tendsto ρ atTop (nhdsWithin 1 (Set.Iio 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hρ_lim, Eventually.of_forall fun n ↦ (hρ_mem n).2⟩
    let r₀ : ℝ := (‖z‖ + 1) / 2
    have hr₀_gt : ‖z‖ < r₀ := by dsimp [r₀]; linarith
    have hr₀_le : ∀ n : ℕ, r₀ ≤ ρ n := fun n ↦ le_max_left _ _
    have hP_unif : TendstoUniformly
        (fun (n : ℕ) (s : UnitAddCircle) ↦
          poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)))
        Pz atTop := by
      let Φ : ℝ × UnitAddCircle → ℝ := fun q ↦
        poissonKernel 0 z ((q.1 : ℂ) * (AddCircle.toCircle q.2 : ℂ))
      have hΦ_cont : ContinuousOn Φ (Set.Icc r₀ 1 ×ˢ Set.univ) := by
        have hmap_cont : Continuous fun q : ℝ × UnitAddCircle ↦
            (q.1 : ℂ) * (AddCircle.toCircle q.2 : ℂ) :=
          (Complex.continuous_ofReal.comp continuous_fst).mul
            ((continuous_subtype_val.comp AddCircle.continuous_toCircle).comp continuous_snd)
        refine (TauCeti.continuousOn_poissonKernel (c := 0) (w := z)
          (s := {ζ : ℂ | r₀ ≤ ‖ζ‖}) fun h ↦ ?_).comp hmap_cont.continuousOn fun q hq ↦ ?_
        · exact not_le_of_gt hr₀_gt h
        · simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
          have hq1 : 0 ≤ q.1 := (norm_nonneg z).trans (hr₀_gt.le.trans hq.1.1)
          rw [Real.norm_of_nonneg hq1]
          exact hq.1.1
      have hcomp_prod : IsCompact (Set.Icc r₀ 1 ×ˢ (Set.univ : Set UnitAddCircle)) :=
        isCompact_Icc.prod isCompact_univ
      have hunif_prod := hcomp_prod.uniformContinuousOn_of_continuous hΦ_cont
      rw [Metric.uniformContinuousOn_iff] at hunif_prod
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := hunif_prod ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hρ_lim δ hδ0
      refine eventually_atTop.mpr ⟨N₀, fun n hn s ↦ ?_⟩
      have hq1 : (ρ n, s) ∈ Set.Icc r₀ 1 ×ˢ (Set.univ : Set UnitAddCircle) :=
        ⟨⟨hr₀_le n, (hρ_mem n).2.le⟩, mem_univ s⟩
      have hq2 : ((1 : ℝ), s) ∈ Set.Icc r₀ 1 ×ˢ (Set.univ : Set UnitAddCircle) :=
        ⟨⟨by dsimp [r₀]; linarith, le_rfl⟩, mem_univ s⟩
      have hdist_q : dist (ρ n, s) ((1 : ℝ), s) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hN₀ n hn
      simpa [Φ, Pz, Real.dist_eq, abs_sub_comm] using hδ (ρ n, s) hq1 ((1 : ℝ), s) hq2 hdist_q
    have hH_poiss_n : ∀ n : ℕ, H z =
        ∫ s : UnitAddCircle,
          poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) •
            H ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) := fun n ↦ by
      have hH_dc : DiffContOnCl ℂ H (Metric.ball 0 (ρ n)) :=
        (hH_diff.mono (by
          rw [closure_ball 0 (hρ_pos n).ne']
          exact Metric.closedBall_subset_ball (hρ_mem n).2)).diffContOnCl
      have havg := hH_dc.circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr (hρ_mem n).1)
      rw [hcirc_unit (poissonKernel 0 z • H) (ρ n)] at havg
      exact havg.symm
    obtain ⟨MP1, hMP1⟩ := isCompact_univ.exists_bound_of_continuousOn hPz_cont.continuousOn
    set C_P : ℝ := max MP1 1
    have hCP_pos : 0 < C_P := by positivity
    have hH_int_eq : H z = ∫ s : UnitAddCircle, Pz s • (k₀ (fromU s) * w₀ s) := by
      have hKl2_lim : Tendsto (fun n : ℕ ↦
            ∫ s : UnitAddCircle,
              ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ ^ (2 : ℕ))
          atTop (nhds 0) := by
        have h1 := hk_lim.comp hρ_lt1
        refine h1.congr fun n ↦ ?_
        have hg_meas : AEStronglyMeasurable (fun s : UnitAddCircle ↦
            ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ ^ (2 : ℕ)) volume := by
          have hcont_K : Continuous fun s : UnitAddCircle ↦
              K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) :=
            hK_diff.continuousOn.comp_continuous
              (f := fun s : UnitAddCircle ↦ (ρ n : ℂ) * (AddCircle.toCircle s : ℂ))
              (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
              fun s ↦ by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
                exact (hρ_mem n).2
          exact ((hcont_K.aestronglyMeasurable.sub
            (hk₀_meas.comp hfromU_meas).aestronglyMeasurable).norm.pow 2)
        have hg_meas' : AEStronglyMeasurable (fun s : UnitAddCircle ↦
            ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ ^ (2 : ℕ))
            (Measure.map toU circleMeasure) := htoU_mp.map_eq.symm ▸ hg_meas
        rw [← htoU_mp.map_eq, integral_map htoU_mp.aemeasurable hg_meas']
        refine integral_congr_ae ?_
        filter_upwards [hk_ae_k₀, hae_fromU_toU] with t hkt hft
        rw [htoCircle_toU t, hft, hkt]
      have hPz_kw_int :
          Integrable (fun s : UnitAddCircle ↦ Pz s • (k₀ (fromU s) * w₀ s)) volume := by
        refine (hk₀_norm_int.const_mul C_P).mono'
          (hPz_cont.aestronglyMeasurable.smul
            ((hk₀_meas.comp hfromU_meas).aestronglyMeasurable.mul hw₀_meas)) ?_
        filter_upwards [hw₀_le1] with s hs
        rw [norm_smul, norm_mul, Real.norm_of_nonneg (hPz_nn s)]
        have hPz_le : Pz s ≤ C_P :=
          (le_abs_self (Pz s)).trans ((hMP1 s (mem_univ s)).trans (le_max_left MP1 1))
        calc
          Pz s * (‖k₀ (fromU s)‖ * ‖w₀ s‖) ≤ C_P * (‖k₀ (fromU s)‖ * 1) :=
            mul_le_mul hPz_le (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
              (by positivity) hCP_pos.le
          _ = C_P * ‖k₀ (fromU s)‖ := by ring
      let φ : ℕ → UnitAddCircle → ℝ := fun n s ↦
        (C_P + 1) * (‖k₀ (fromU s)‖ *
          ‖W ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - w₀ s‖)
      have hW_cont_n : ∀ n : ℕ, Continuous fun s : UnitAddCircle ↦
          W ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) := fun n ↦
        hW_diff.continuousOn.comp_continuous
          (f := fun s : UnitAddCircle ↦ (ρ n : ℂ) * (AddCircle.toCircle s : ℂ))
          (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
          fun s ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
            exact (hρ_mem n).2
      have hK_cont_n : ∀ n : ℕ, Continuous fun s : UnitAddCircle ↦
          K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) := fun n ↦
        hK_diff.continuousOn.comp_continuous
          (f := fun s : UnitAddCircle ↦ (ρ n : ℂ) * (AddCircle.toCircle s : ℂ))
          (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
          fun s ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
            exact (hρ_mem n).2
      have hφ_lim : Tendsto (fun n : ℕ ↦ ∫ s : UnitAddCircle, φ n s) atTop (nhds 0) := by
        have h0_eq : (0 : ℝ) = ∫ _ : UnitAddCircle, (0 : ℝ) := by simp
        rw [h0_eq]
        refine tendsto_integral_of_dominated_convergence
          (fun s : UnitAddCircle ↦ (C_P + 1) * (‖k₀ (fromU s)‖ * 2))
          (fun n ↦ (((hk₀_meas.comp hfromU_meas).norm.aestronglyMeasurable.mul
            ((hW_cont_n n).aestronglyMeasurable.sub hw₀_meas).norm).const_mul (C_P + 1)))
          ((hk₀_norm_int.mul_const 2).const_mul (C_P + 1)) ?_ ?_
        · intro n
          filter_upwards [hw₀_le1] with s hs
          have hmem : (ρ n : ℂ) * (AddCircle.toCircle s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
            exact (hρ_mem n).2
          have hsub : ‖W ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - w₀ s‖ ≤ 2 := by
            calc
              ‖W ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - w₀ s‖
                ≤ ‖W ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))‖ + ‖w₀ s‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (hW_le1 _ hmem) hs
              _ = 2 := by norm_num
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _)
            (norm_nonneg _)))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (norm_nonneg _))
            (by positivity)
        · filter_upwards [hw₀_lim] with s hs
          have hlim_s : Tendsto (fun n : ℕ ↦
              ‖W ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - w₀ s‖) atTop (nhds 0) := by
            simpa using ((hs.comp hρ_lt1).sub (tendsto_const_nhds (x := w₀ s))).norm
          simpa [φ] using (tendsto_const_nhds.mul hlim_s).const_mul (C_P + 1)
      have hlim_rhs : Tendsto (fun n : ℕ ↦
            ∫ s : UnitAddCircle,
              poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) •
                H ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)))
          atTop (nhds (∫ s : UnitAddCircle, Pz s • (k₀ (fromU s) * w₀ s))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        set η₁ : ℝ := min (ε / (3 * (∫ s : UnitAddCircle, ‖k₀ (fromU s)‖) + 3)) 1
        have hη₁_pos : 0 < η₁ := by
          have : 0 ≤ ∫ s : UnitAddCircle, ‖k₀ (fromU s)‖ := integral_nonneg fun _ ↦ norm_nonneg _
          exact lt_min (by positivity) zero_lt_one
        obtain ⟨N₁, hN₁⟩ :=
          eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hP_unif η₁ hη₁_pos)
        set η₂ : ℝ := (min (ε / (3 * (C_P + 1))) 1) ^ (2 : ℕ)
        have hη₂_pos : 0 < η₂ := by positivity
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hKl2_lim η₂ hη₂_pos
        obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 3) (by positivity)
        refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
        have hP_int_n : Integrable (fun s : UnitAddCircle ↦
            poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) •
              H ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))) volume := by
          have hPk : Continuous fun s : UnitAddCircle ↦
              poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) :=
            (TauCeti.continuousOn_poissonKernel (c := 0) (w := z)
              (s := sphere 0 (ρ n)) fun h ↦
                (hρ_mem n).1.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
              (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
              fun s ↦ by
                rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
          exact (hPk.smul ((hK_cont_n n).mul (hW_cont_n n))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [dist_eq_norm, ← integral_sub hP_int_n hPz_kw_int]
        refine (norm_integral_le_integral_norm _).trans_lt ?_
        have hPn_nn : ∀ s : UnitAddCircle,
            0 ≤ poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) := fun s ↦ by
          refine TauCeti.poissonKernel_nonneg ?_
          rw [sub_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le,
            Circle.norm_coe, mul_one]
          exact (hρ_mem n).1.le
        have hPn_le : ∀ s : UnitAddCircle,
            poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) ≤ C_P + 1 := fun s ↦ by
          have hd := hN₁ n ((le_max_left _ _).trans hn) s
          rw [Real.dist_eq, abs_lt] at hd
          have h1 : poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) ≤ Pz s + η₁ := by
            linarith
          have h2 : η₁ ≤ 1 := min_le_right _ _
          have hPz_le : Pz s ≤ C_P :=
            (le_abs_self (Pz s)).trans ((hMP1 s (mem_univ s)).trans (le_max_left MP1 1))
          linarith
        have hpt_le : ∀ᵐ s : UnitAddCircle ∂volume,
            ‖poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) •
                H ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) -
              Pz s • (k₀ (fromU s) * w₀ s)‖ ≤
            (C_P + 1) * ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ +
              φ n s + η₁ * ‖k₀ (fromU s)‖ := by
          filter_upwards [hw₀_le1] with s hs
          set p_n := poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))
          set kn := K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))
          set wn := W ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))
          set k_0 := k₀ (fromU s)
          set w_0 := w₀ s
          have hdecomp : p_n • (kn * wn) - Pz s • (k_0 * w_0) =
              p_n • ((kn - k_0) * wn) + p_n • (k_0 * (wn - w_0)) +
                (p_n - Pz s) • (k_0 * w_0) := by
            simp only [Complex.real_smul, Complex.ofReal_sub]; ring
          have hmem : (ρ n : ℂ) * (AddCircle.toCircle s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le,
              Circle.norm_coe, mul_one]
            exact (hρ_mem n).2
          have htri : ‖p_n • (kn * wn) - Pz s • (k_0 * w_0)‖ ≤
              p_n * (‖kn - k_0‖ * ‖wn‖) + p_n * (‖k_0‖ * ‖wn - w_0‖) +
                |p_n - Pz s| * (‖k_0‖ * ‖w_0‖) := by
            rw [hdecomp]
            calc
              ‖p_n • ((kn - k_0) * wn) + p_n • (k_0 * (wn - w_0)) +
                  (p_n - Pz s) • (k_0 * w_0)‖
                ≤ ‖p_n • ((kn - k_0) * wn) + p_n • (k_0 * (wn - w_0))‖ +
                    ‖(p_n - Pz s) • (k_0 * w_0)‖ := norm_add_le _ _
              _ ≤ (‖p_n • ((kn - k_0) * wn)‖ + ‖p_n • (k_0 * (wn - w_0))‖) +
                    ‖(p_n - Pz s) • (k_0 * w_0)‖ := add_le_add (norm_add_le _ _) le_rfl
              _ = p_n * (‖kn - k_0‖ * ‖wn‖) + p_n * (‖k_0‖ * ‖wn - w_0‖) +
                    |p_n - Pz s| * (‖k_0‖ * ‖w_0‖) := by
                  simp only [norm_smul, norm_mul, Real.norm_eq_abs]
                  rw [abs_of_nonneg (hPn_nn s)]
          have hdiff_p : |p_n - Pz s| ≤ η₁ := by
            simpa [Real.dist_eq, abs_sub_comm] using
              (hN₁ n ((le_max_left _ _).trans hn) s).le
          have h1 : p_n * (‖kn - k_0‖ * ‖wn‖) ≤ (C_P + 1) * ‖kn - k_0‖ := by
            calc
              p_n * (‖kn - k_0‖ * ‖wn‖) ≤ (C_P + 1) * (‖kn - k_0‖ * 1) :=
                mul_le_mul (hPn_le s)
                  (mul_le_mul_of_nonneg_left (hW_le1 _ hmem) (norm_nonneg _))
                  (by positivity) (by positivity)
              _ = (C_P + 1) * ‖kn - k_0‖ := by ring
          have h2 : p_n * (‖k_0‖ * ‖wn - w_0‖) ≤ φ n s :=
            mul_le_mul_of_nonneg_right (hPn_le s) (by positivity)
          have h3 : |p_n - Pz s| * (‖k_0‖ * ‖w_0‖) ≤ η₁ * ‖k_0‖ := by
            calc
              |p_n - Pz s| * (‖k_0‖ * ‖w_0‖) ≤ η₁ * (‖k_0‖ * 1) :=
                mul_le_mul hdiff_p (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
                  (by positivity) hη₁_pos.le
              _ = η₁ * ‖k_0‖ := by ring
          exact htri.trans (add_le_add (add_le_add h1 h2) h3)
        have hdiff_norm_int : Integrable (fun s : UnitAddCircle ↦
            ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖) volume :=
          (((hK_cont_n n).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).sub hk₀_int).norm
        have hdiff_sq : Integrable (fun s : UnitAddCircle ↦
            ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ ^ (2 : ℕ)) volume := by
          have hK_sq_int : Integrable (fun s : UnitAddCircle ↦
              ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))‖ ^ (2 : ℕ)) volume :=
            ((hK_cont_n n).norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          refine ((hK_sq_int.add hk₀_fromU_sq_int).const_mul 2).mono'
            (((hK_cont_n n).aestronglyMeasurable.sub
              (hk₀_meas.comp hfromU_meas).aestronglyMeasurable).norm.pow 2)
            (Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have htr := norm_sub_le (K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))) (k₀ (fromU s))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
          simp only [Pi.add_apply]
          nlinarith [hsq, sq_nonneg (‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ))‖ - ‖k₀ (fromU s)‖)]
        have hφ_int : Integrable (φ n) volume := by
          refine ((hk₀_norm_int.mul_const 2).const_mul (C_P + 1)).mono'
            (((hk₀_meas.comp hfromU_meas).norm.aestronglyMeasurable.mul
              ((hW_cont_n n).aestronglyMeasurable.sub hw₀_meas).norm).const_mul (C_P + 1)) ?_
          filter_upwards [hw₀_le1] with s hs
          have hmem : (ρ n : ℂ) * (AddCircle.toCircle s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
            exact (hρ_mem n).2
          have hsub : ‖W ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - w₀ s‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hW_le1 _ hmem])
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _)
            (norm_nonneg _)))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (norm_nonneg _))
            (by positivity)
        have hdom_int : Integrable (fun s : UnitAddCircle ↦
            (C_P + 1) * ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ +
              φ n s + η₁ * ‖k₀ (fromU s)‖) volume :=
          ((hdiff_norm_int.const_mul (C_P + 1)).add hφ_int).add (hk₀_norm_int.const_mul η₁)
        have hint_le : ∫ s : UnitAddCircle,
            ‖poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) •
                H ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) -
              Pz s • (k₀ (fromU s) * w₀ s)‖ ≤
            (C_P + 1) * (∫ s : UnitAddCircle,
              ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖) +
            (∫ s : UnitAddCircle, φ n s) +
            η₁ * ∫ s : UnitAddCircle, ‖k₀ (fromU s)‖ := by
          have hsum1 : ∫ s : UnitAddCircle,
              ((C_P + 1) * ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ +
                φ n s + η₁ * ‖k₀ (fromU s)‖) =
              (∫ s : UnitAddCircle,
                ((C_P + 1) * ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ +
                  φ n s)) +
              ∫ s : UnitAddCircle, η₁ * ‖k₀ (fromU s)‖ :=
            integral_add ((hdiff_norm_int.const_mul (C_P + 1)).add hφ_int)
              (hk₀_norm_int.const_mul η₁)
          have hsum2 : ∫ s : UnitAddCircle,
              ((C_P + 1) * ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ +
                φ n s) =
              (∫ s : UnitAddCircle,
                (C_P + 1) * ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖) +
              ∫ s : UnitAddCircle, φ n s :=
            integral_add (hdiff_norm_int.const_mul (C_P + 1)) hφ_int
          refine (integral_mono_ae (hP_int_n.sub hPz_kw_int).norm hdom_int hpt_le).trans_eq ?_
          rw [hsum1, hsum2, integral_const_mul (C_P + 1), integral_const_mul η₁]
        have hl2_lt : ∫ s : UnitAddCircle,
            ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ ^ (2 : ℕ) < η₂ := by
          have h1 := hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
        have hl1_sq : (∫ s : UnitAddCircle,
            ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖) ^ (2 : ℕ) < η₂ :=
          ((Even.convexOn_pow (by decide)).map_integral_le (continuous_pow 2).continuousOn
            isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _)
            hdiff_norm_int hdiff_sq).trans_lt hl2_lt
        have hl1_lt : ∫ s : UnitAddCircle,
            ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ <
            min (ε / (3 * (C_P + 1))) 1 :=
          lt_of_pow_lt_pow_left₀ 2 (by positivity) hl1_sq
        have hterm1 : (C_P + 1) * ∫ s : UnitAddCircle,
            ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖ < ε / 3 := by
          have hlt := mul_lt_mul_of_pos_left hl1_lt (by positivity : 0 < C_P + 1)
          have hle : (C_P + 1) * min (ε / (3 * (C_P + 1))) 1 ≤ ε / 3 :=
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
              (by field_simp [(by positivity : C_P + 1 ≠ 0)])
          exact hlt.trans_le hle
        have hterm2 : ∫ s : UnitAddCircle, φ n s < ε / 3 := by
          have h1 := hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
          have hnn : 0 ≤ ∫ s : UnitAddCircle, φ n s :=
            integral_nonneg fun s ↦ mul_nonneg (by positivity)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
        have hterm3 : η₁ * ∫ s : UnitAddCircle, ‖k₀ (fromU s)‖ < ε / 3 := by
          have hnn : 0 ≤ ∫ s : UnitAddCircle, ‖k₀ (fromU s)‖ :=
            integral_nonneg fun _ ↦ norm_nonneg _
          have hη₁_le : η₁ ≤ ε / (3 * (∫ s : UnitAddCircle, ‖k₀ (fromU s)‖) + 3) := min_le_left _ _
          calc
            η₁ * ∫ s : UnitAddCircle, ‖k₀ (fromU s)‖
              ≤ (ε / (3 * (∫ s : UnitAddCircle, ‖k₀ (fromU s)‖) + 3)) *
                  ∫ s : UnitAddCircle, ‖k₀ (fromU s)‖ := mul_le_mul_of_nonneg_right hη₁_le hnn
            _ < ε / 3 := by
                rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) zero_lt_three]
                linarith
        calc
          ∫ s : UnitAddCircle,
              ‖poissonKernel 0 z ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) •
                  H ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) -
                Pz s • (k₀ (fromU s) * w₀ s)‖
            ≤ (C_P + 1) * (∫ s : UnitAddCircle,
                  ‖K ((ρ n : ℂ) * (AddCircle.toCircle s : ℂ)) - k₀ (fromU s)‖) +
                (∫ s : UnitAddCircle, φ n s) +
                η₁ * ∫ s : UnitAddCircle, ‖k₀ (fromU s)‖ := hint_le
          _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hterm1 hterm2) hterm3
          _ = ε := by ring
      have hlim_lhs : Tendsto (fun _n : ℕ ↦ H z) atTop (nhds (H z)) := tendsto_const_nhds
      exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (hH_poiss_n n).symm)
    have hPz_int : Integrable Pz volume :=
      hPz_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hkw_int : Integrable (fun s : UnitAddCircle ↦ Pz s • (k₀ (fromU s) * w₀ s)) volume := by
      refine hPz_int.mono'
        (hPz_cont.aestronglyMeasurable.smul
          ((hk₀_meas.comp hfromU_meas).aestronglyMeasurable.mul hw₀_meas)) ?_
      filter_upwards [hk₀w₀_le1] with s hs
      rw [norm_smul, Real.norm_of_nonneg (hPz_nn s)]
      exact mul_le_of_le_one_right (hPz_nn s) hs
    have hH_le1 : ‖H z‖ ≤ 1 := by
      rw [hH_int_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_ae hkw_int.norm hPz_int ?_).trans hPz_int1.le
      filter_upwards [hk₀w₀_le1] with s hs
      rw [norm_smul, Real.norm_of_nonneg (hPz_nn s)]
      exact mul_le_of_le_one_right (hPz_nn s) hs
    have hW_sq : ‖W z‖ ^ (2 : ℕ) = ‖V z‖ ^ r := by
      rw [hW_norm z hz, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have hsq_le : ‖H z‖ ^ (2 : ℕ) ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hH_le1 2
    dsimp only [H] at hsq_le
    rwa [norm_mul, mul_pow, hW_sq] at hsq_le
  -- Step 4: Combine `‖F w‖ ^ r ≤ ‖K w‖ ^ 2` and `‖K w‖ ^ 2 * ‖V w‖ ^ r ≤ 1` for
  -- `‖F w * V w‖ ≤ 1`.
  have hFV_le1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w * V w‖ ≤ 1 := fun w hw ↦ by
    have hpow : ‖F w * V w‖ ^ r ≤ 1 := by
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (hFK_maj w hw)
        (Real.rpow_nonneg (norm_nonneg _) _)).trans (hKV_le1 w hw)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow
      (by positivity : 0 ≤ 1 / r)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one,
      Real.one_rpow] at h
  -- Step 5: Deduce a.e. radial limits of `F = (F * V) / V` from `fatouRadialLimitProperty`.
  let gH := Complex.toHInftyBanachAlg
    (Complex.isBoundedHolomorphicOn_iff.mpr ⟨hF.mul hV_diff, 1, zero_le_one, hFV_le1⟩)
  have hae_U : ∀ᵐ s : UnitAddCircle ∂volume,
      ∃ L : ℂ, Tendsto (fun R : ℝ ↦ F ((R : ℂ) * (AddCircle.toCircle s : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
    filter_upwards [Complex.fatouRadialLimitProperty gH, Complex.fatouRadialLimitProperty v,
      hv_bd] with s ⟨Lg, hLg⟩ ⟨Lv, hLv⟩ hLv_norm
    have hLv_ne : Lv ≠ 0 := by
      intro h0
      rw [hLv.radialBoundaryValue_eq, h0, norm_zero] at hLv_norm
      exact (Real.exp_pos (u s)).ne hLv_norm
    refine ⟨Lg / Lv, ?_⟩
    have hlim_div := (Complex.hasRadialBoundaryLimitAt_iff.mp hLg).div
      (Complex.hasRadialBoundaryLimitAt_iff.mp hLv) hLv_ne
    refine hlim_div.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
    have hmem : (R : ℂ) * (AddCircle.toCircle s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.1.le,
        Circle.norm_coe, mul_one]; exact hR.2
    dsimp [gH]
    rw [Complex.bcfZeroExtend_of_mem _ hmem, Complex.coe_toHInftyBanachAlg_apply _ ⟨_, hmem⟩,
      Complex.bcfZeroExtend_of_mem _ hmem]
    dsimp [V]
    rw [Complex.bcfZeroExtend_of_mem v.1 hmem, mul_div_cancel_right₀ _ (hv_outer.1 ⟨_, hmem⟩)]
  have hae_R : ∀ᵐ t : ℝ ∂circleMeasure,
      ∃ L : ℂ, Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds L) := by
    let badU : Set UnitAddCircle := {s : UnitAddCircle |
      ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ F ((R : ℂ) * (AddCircle.toCircle s : ℂ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds L)}
    let N : Set UnitAddCircle := toMeasurable volume badU
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume badU
    have hN_zero : volume N = 0 := (measure_toMeasurable badU).trans (ae_iff.mp hae_U)
    have hpre_zero : circleMeasure (toU ⁻¹' N) = 0 := by
      rw [htoU_mp.measure_preimage hN_meas.nullMeasurableSet, hN_zero]
    rw [ae_iff]
    refine measure_mono_null (t := toU ⁻¹' N) (fun t ht ↦ ?_) hpre_zero
    by_contra hnotN
    apply ht
    have hnot_bad : toU t ∉ badU := fun hbad ↦ hnotN (subset_toMeasurable volume badU hbad)
    dsimp [badU] at hnot_bad
    push Not at hnot_bad
    simpa only [htoCircle_toU t] using hnot_bad
  classical
  let f : ℝ → ℂ := fun t ↦
    if h : ∃ L : ℂ, Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds L) then h.choose else 0
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    have hexp : ∀ R : ℝ,
        (R : ℂ) * Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := fun R ↦ by
      congr 1
      exact exp_circle_periodic t
    simp only [f, hexp]
  refine ⟨f, hf_per, ?_⟩
  filter_upwards [hae_R] with t ht
  dsimp [f]
  split_ifs
  exact ht.choose_spec

/-- **Fatou Radial Limit Existence for $H^r(\mathbb{D})$** ($0 < r < 1$):
every $F \in H^r(\mathbb{D})$ admits a $2\pi$-periodic radial boundary function
$f \in H^r(\mathbb{T})$ that is the a.e. radial limit of $F$ on $\mathbb{T}$. -/
theorem hardy_ae_radial_limit {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F) :
    ∃ f : ℝ → ℂ, MemCircleHardy r f ∧ Function.Periodic f (2 * Real.pi) ∧
      ∀ᵐ (t : ℝ) ∂circleMeasure,
        Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := by
  obtain ⟨f, hf_per, hf_rad⟩ := hardy_ae_radial_limit_of hr0 hr1 hF hFH
  exact ⟨f, ⟨F, hF, hFH, hf_rad⟩, hf_per, hf_rad⟩

end HardyFatouRadialLimits

end Papers.arxiv_2401_00567
