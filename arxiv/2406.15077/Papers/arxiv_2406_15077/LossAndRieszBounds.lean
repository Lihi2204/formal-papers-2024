module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Papers.arxiv_2406_15077.EntropyBound

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Entropy Growth, Loss-Frequency Lower Bounds, and Gain Riesz Potential Bounds

Pointwise lower bounds on `inelasticLossFreq` (`pi_mul_norm_le_inelasticLossFreq`,
`inelasticLossFreq_lower_bound`) and 3D Riesz potential estimates for the inelastic Boltzmann gain
operator (`integral_inelasticGainOp_self_mul_inv_norm_sub_le`), re-exporting
`entropy_bound_of_solution` from `EntropyBound`, formalized under standard Lean axioms
(`arXiv:2406.15077v2`, Section 2, Lemmas 2.2–2.4).

## Main declarations

- `entropy_bound_of_solution` (re-exported from `EntropyBound`): Lemma 2.2
  (`\label{entropy_lemma}`).
- `pi_mul_norm_le_inelasticLossFreq`, `inelasticLossFreq_lower_bound`: Lemma 2.3 (`\label{Lf>|v|}`).
- `lintegral_inelasticGainLIntegral_mul_inv_norm_sub_le`,
  `integrable_inelasticGainOp_mul_inv_norm_sub`, `integral_inelasticGainOp_mul_inv_norm_sub_le`,
  `integral_inelasticGainOp_self_mul_inv_norm_sub_le`: Lemma 2.4 (`\label{Q+_estimate}`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_15077

open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "postV" => inelasticPostVel
local notation "postVStar" => inelasticPostVelStar
local notation "preV" => inelasticPreVel
local notation "preVStar" => inelasticPreVelStar
local notation "gainLI" => inelasticGainLIntegral
local notation "gainOp" => inelasticGainOp
local notation "lossF" => inelasticLossFreq
local notation "collOp" => inelasticCollisionOp
local notation "ofR" => ENNReal.ofReal

/-- For nonnegative `g ∈ L¹(ℝ³)`, `weightedLpNorm 1 0 g = ∫ v, g v`. -/
theorem weightedLpNorm_one_zero_eq_integral {g : R3 → ℝ} (hg_nn : ∀ v, 0 ≤ g v)
    (hg_int : Integrable g volume) : weightedLpNorm 1 0 g = ∫ v, g v := by
  have hg0 : Integrable (fun v ↦ g v * japaneseWeight 0 v) volume := by
    simpa only [japaneseWeight_zero_left, mul_one] using hg_int
  rw [weightedLpNorm_def, eLpNorm_one_eq_lintegral_eNorm hg0.aestronglyMeasurable]
  simp only [japaneseWeight_zero_left, mul_one, show (fun v ↦ ‖g v‖ₑ) = fun v ↦
      ENNReal.ofReal (g v) from funext fun v ↦ by rw [Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (hg_nn v)], ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)]

/-- Measurability of `inelasticGainOp α f g` for measurable nonnegative densities `f, g`. -/
theorem measurable_inelasticGainOp {α : ℝ} {f g : R3 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w) :
    Measurable (inelasticGainOp α f g) := by
  rw [show gainOp α f g = fun v₁ ↦ (gainLI α (fun w ↦ ENNReal.ofReal (f w))
      (fun w ↦ ENNReal.ofReal (g w)) v₁).toReal from funext fun v₁ ↦
    inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf hg hf_nn hg_nn v₁]
  exact (measurable_inelasticGainLIntegral α hf.ennreal_ofReal hg.ennreal_ofReal).ennreal_toReal

/-- Helper converting `ENNReal.ofReal (C * (∫ g) * (∫ f))` into `lintegral` products. -/
theorem ofReal_gain_integrals_eq {f g : R3 → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w) {C : ℝ}
    (hC : 0 ≤ C) : ENNReal.ofReal (C * (∫ w, g w) * (∫ w, f w)) =
      ENNReal.ofReal C * (∫⁻ w, ENNReal.ofReal (g w)) * (∫⁻ w, ENNReal.ofReal (f w)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg_nn),
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf_nn),
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (mul_nonneg hC (integral_nonneg hg_nn))]

/-- Bochner integrability of `x ↦ inelasticGainOp α f g x * φ x` against any measure `μ`
from a finite `lintegral` bound on `inelasticGainLIntegral`. -/
theorem integrable_inelasticGainOp_mul_of_lintegral_le {α : ℝ} {μ : Measure R3} {φ : R3 → ℝ}
    (hφ : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) {f g : R3 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w) {B : ℝ≥0∞} (hB : B < ⊤)
    (hbd : (∫⁻ x, inelasticGainLIntegral α (fun w ↦ ENNReal.ofReal (f w))
        (fun w ↦ ENNReal.ofReal (g w)) x * ENNReal.ofReal (φ x) ∂μ) ≤ B) :
    Integrable (fun x ↦ inelasticGainOp α f g x * φ x) μ := by
  refine ⟨((measurable_inelasticGainOp hf hg hf_nn hg_nn).mul hφ).aestronglyMeasurable,
    lt_of_le_of_lt ((lintegral_mono fun x ↦ ?_).trans hbd) hB⟩
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (inelasticGainOp_nonneg α hf_nn hg_nn x)
    (hφ_nn x)), ENNReal.ofReal_mul (inelasticGainOp_nonneg α hf_nn hg_nn x),
    inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf hg hf_nn hg_nn x]
  exact mul_le_mul_of_nonneg_right ENNReal.ofReal_toReal_le (by simp)

/-- Bochner integral upper bound for `x ↦ inelasticGainOp α f g x * φ x` against `μ` from an
extended-nonnegative `lintegral` bound. -/
theorem integral_inelasticGainOp_mul_le_of_lintegral_le {α : ℝ} {μ : Measure R3} {φ : R3 → ℝ}
    (hφ : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) {f g : R3 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) {C : ℝ} (hC : 0 ≤ C)
    (hbd : (∫⁻ x, inelasticGainLIntegral α (fun w ↦ ENNReal.ofReal (f w))
        (fun w ↦ ENNReal.ofReal (g w)) x * ENNReal.ofReal (φ x) ∂μ) ≤
      ENNReal.ofReal C * (∫⁻ w, ENNReal.ofReal (g w)) * (∫⁻ w, ENNReal.ofReal (f w))) :
    (∫ x, inelasticGainOp α f g x * φ x ∂μ) ≤ C * (∫ w, g w) * (∫ w, f w) := by
  have hB : ENNReal.ofReal C * (∫⁻ w, ENNReal.ofReal (g w)) * (∫⁻ w, ENNReal.ofReal (f w)) < ⊤ :=
    by rw [← ofReal_gain_integrals_eq hf_int hg_int hf_nn hg_nn hC]; exact ENNReal.ofReal_lt_top
  have hint := integrable_inelasticGainOp_mul_of_lintegral_le (α := α) (μ := μ) hφ hφ_nn hf hg
    hf_nn hg_nn hB hbd
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC (integral_nonneg hg_nn))
      (integral_nonneg hf_nn)), ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦
      mul_nonneg (inelasticGainOp_nonneg α hf_nn hg_nn x) (hφ_nn x))]
  refine (lintegral_mono fun x ↦ ?_).trans (hbd.trans_eq
    (ofReal_gain_integrals_eq hf_int hg_int hf_nn hg_nn hC).symm)
  rw [ENNReal.ofReal_mul (inelasticGainOp_nonneg α hf_nn hg_nn x),
    inelasticGainOp_eq_toReal_inelasticGainLIntegral α hf hg hf_nn hg_nn x]
  exact mul_le_mul_of_nonneg_right ENNReal.ofReal_toReal_le (by simp)

/-! ### 1. Collision Frequency Lower Bounds -/

/-- General linear-velocity lower bound `π ‖v₁‖ ≤ L(g)(v₁)` for any nonnegative normalized
zero-momentum density `g ∈ L¹₁(ℝ³)`. -/
theorem pi_mul_norm_le_inelasticLossFreq {g : R3 → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ v, 0 ≤ g v) (hg_mass : (∫ vStar, g vStar) = 1)
    (hg_mom : ∀ i : Fin 3, (∫ vStar, g vStar * vStar i) = 0)
    (hg_int : Integrable (fun vStar ↦ (1 + ‖vStar‖) * g vStar) volume) (v₁ : R3) :
    Real.pi * ‖v₁‖ ≤ inelasticLossFreq g v₁ := by
  rcases eq_or_ne v₁ 0 with rfl | hv₁
  · rw [norm_zero, mul_zero]; exact inelasticLossFreq_nonneg hg_nn 0
  have hg1 : Integrable g volume := hg_int.mono' hg_meas.aestronglyMeasurable
    (ae_of_all _ fun vStar ↦ by
      rw [Real.norm_of_nonneg (hg_nn vStar)]
      exact le_mul_of_one_le_left (hg_nn vStar) (by linarith [norm_nonneg vStar]))
  have hg_norm : Integrable (fun vStar ↦ ‖vStar‖ * g vStar) volume :=
    hg_int.mono' (continuous_norm.measurable.mul hg_meas).aestronglyMeasurable
      (ae_of_all _ fun vStar ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hg_nn vStar))]
        exact mul_le_mul_of_nonneg_right (by linarith) (hg_nn vStar))
  have hg_coord (i : Fin 3) : Integrable (fun vStar ↦ g vStar * vStar i) volume :=
    hg_norm.mono' (hg_meas.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable
      |>.aestronglyMeasurable) (ae_of_all _ fun vStar ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn vStar), mul_comm]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le vStar i) (hg_nn vStar))
  let w : R3 := ‖v₁‖⁻¹ • v₁; have hw1 : ‖w‖ = 1 := norm_smul_inv_norm hv₁
  have hinner_self : ⟪w, v₁⟫_ℝ = ‖v₁‖ := by
    rw [show w = ‖v₁‖⁻¹ • v₁ from rfl, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁),
      one_mul]
  have hint_sub : Integrable (fun vStar ↦ ‖v₁ - vStar‖ * g vStar) volume :=
    (hg_int.const_mul (1 + ‖v₁‖)).mono' (((continuous_const.sub
      continuous_id).norm.measurable.mul hg_meas).aestronglyMeasurable) (ae_of_all _ fun vStar ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hg_nn vStar)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((norm_sub_le v₁ vStar).trans
          (by nlinarith [norm_nonneg v₁, norm_nonneg vStar])) (hg_nn vStar))
  have hdot_int : Integrable (fun vStar ↦ ⟪w, v₁ - vStar⟫_ℝ * g vStar) volume :=
    hint_sub.mono' (((continuous_const.inner (continuous_const.sub
      continuous_id)).measurable.mul hg_meas).aestronglyMeasurable) (ae_of_all _ fun vStar ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn vStar)]
        exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm w (v₁ - vStar)).trans_eq
          (by rw [hw1, one_mul])) (hg_nn vStar))
  have hin_eq : (fun vStar ↦ ⟪w, v₁ - vStar⟫_ℝ * g vStar) =
      fun vStar ↦ ‖v₁‖ * g vStar - ∑ i : Fin 3, w i * (g vStar * vStar i) := funext fun vStar ↦ by
    rw [inner_sub_right, hinner_self, PiLp.inner_apply, sub_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hsum_int : Integrable (fun vStar ↦ ∑ i : Fin 3, w i * (g vStar * vStar i)) volume :=
    integrable_finsetSum _ fun i _ ↦ (hg_coord i).const_mul (w i)
  have hdot_eval : (∫ vStar, ⟪w, v₁ - vStar⟫_ℝ * g vStar) = ‖v₁‖ := by
    rw [hin_eq, integral_sub (hg1.const_mul ‖v₁‖) hsum_int, integral_const_mul, hg_mass, mul_one,
      integral_finsetSum _ fun i _ ↦ (hg_coord i).const_mul (w i)]
    simp [integral_const_mul, hg_mom]
  have hmono := integral_mono hdot_int hint_sub fun vStar ↦ mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans (abs_real_inner_le_norm w (v₁ - vStar))).trans_eq
      (by rw [hw1, one_mul])) (hg_nn vStar)
  rw [hdot_eval] at hmono; rw [inelasticLossFreq_def]
  exact mul_le_mul_of_nonneg_left hmono Real.pi_pos.le

/-- Uniform-constant quantitative lower bound on `inelasticLossFreq (f t) v₁`, with positive
constants `C₁` and `C₂` depending strictly on an initial entropy upper bound `H_max`. -/
theorem inelasticLossFreq_lower_bound_of_entropy_le {H_max : ℝ} :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ},
      IsNormalizedInitialDatum f₀ → IsInelasticBoltzmannSolution α f₀ f →
      Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume → boltzmannEntropy f₀ ≤ H_max →
      ∀ t ≥ 0, ∀ v₁ : R3,
        max (Real.pi * ‖v₁‖) (C₁ * Real.exp (-C₂ * (1 / α ^ 2 - 1) * t) * (1 + ‖v₁‖)) ≤
          inelasticLossFreq (f t) v₁ := by
  let negEnt : ℝ := 1 / 2 + carlemanNegEntropyConst
  have hnegEnt_pos : 0 < negEnt := by dsimp only [negEnt]; linarith [carlemanNegEntropyConst_pos]
  let M₀ : ℝ := max 1 (H_max + negEnt)
  have hM₀_ge : 1 ≤ M₀ := le_max_left 1 _
  let C₂ : ℝ := 4 * Real.pi / 3
  let c₁ : ℝ := (Real.pi / 2) * (3 / (16 * Real.pi)) ^ (1 / 3 : ℝ) * Real.exp (-(4 / 3) * M₀)
  let C₁ : ℝ := (1 / 2) * min c₁ Real.pi
  refine ⟨C₁, by positivity, C₂, by positivity, fun {α} hα0 hα1 {f₀ f} h₀ h hH₀ hH_le t ht v₁ ↦
    max_le ?_ ?_⟩
  · have hg_int : Integrable (fun vStar ↦ (1 + ‖vStar‖) * f t vStar) volume :=
      ((h.integrable ht).add (h.integrable_mul_norm ht)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
    exact pi_mul_norm_le_inelasticLossFreq (h.measurable_time_slice t) (h.nonneg t ht)
      (h.integral_eq_one h₀ ht) (h.integral_mul_coord_eq_zero h₀ ht) hg_int v₁
  · have hα_nn : 0 ≤ 1 / α ^ 2 - 1 := sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr
      (by nlinarith))
    obtain ⟨hent_int, hent_le⟩ := entropy_bound_of_solution hα0 hα1 h₀ h hH₀ ht
    obtain ⟨hneg_int, hneg_le⟩ := integrable_negPart_mul_log_of_integrable_norm_sq
      (h.measurable_time_slice t) (h.nonneg t ht) (h.integrable ht) (h.integrable_mul_norm_sq ht)
    have hneg_bd : (∫ v, max (-(f t v * Real.log (f t v))) 0) ≤ negEnt := by
      dsimp only [negEnt]; linarith [h.integral_mul_norm_sq_le_one h₀ hα0.le hα1 ht]
    let posPart : R3 → ℝ := fun v ↦ max (f t v * Real.log (f t v)) 0
    have hpos_eq : posPart = fun v ↦
        f t v * Real.log (f t v) + max (-(f t v * Real.log (f t v))) 0 := funext fun v ↦ by
      dsimp only [posPart]
      rcases le_total (f t v * Real.log (f t v)) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
    have hpos_int : Integrable posPart volume := hpos_eq ▸ hent_int.add hneg_int
    let L : ℝ := 4 * (Real.pi * (1 / α ^ 2 - 1) * t + M₀)
    have hL_pos : 0 < L := by
      have h1 : 0 ≤ Real.pi * (1 / α ^ 2 - 1) * t := mul_nonneg (mul_nonneg Real.pi_pos.le hα_nn) ht
      dsimp only [L]; linarith
    have hpos_bd : (∫ v, posPart v) ≤ L / 4 := by
      rw [hpos_eq, integral_add hent_int hneg_int, ← boltzmannEntropy_def]
      dsimp only [L]; linarith [hH_le, le_max_right (1 : ℝ) (H_max + negEnt)]
    let j : ℝ := Real.exp L; have hj_gt : 1 < j := Real.one_lt_exp_iff.mpr hL_pos
    let r : ℝ := (3 / (16 * Real.pi * j)) ^ (1 / 3 : ℝ); have hr_pos : 0 < r := by positivity
    have hvol_ball : (volume (ball v₁ r)).toReal = 1 / (4 * j) := by
      have hr3 : r ^ 3 = 3 / (16 * Real.pi * j) := by
        rw [← Real.rpow_natCast r 3, ← Real.rpow_mul (by positivity)]; norm_num
      rw [EuclideanSpace.volume_ball_fin_three v₁ r, ← ENNReal.ofReal_pow hr_pos.le,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), hr3]
      field_simp [Real.pi_pos.ne', (zero_lt_one.trans hj_gt).ne']; ring
    let S₁ : Set R3 := ball v₁ r ∩ (f t ⁻¹' Iic j)
    let S₂ : Set R3 := ball v₁ r ∩ (f t ⁻¹' Ioi j)
    have hS₁_meas : MeasurableSet S₁ :=
      measurableSet_ball.inter (measurableSet_Iic.preimage (h.measurable_time_slice t))
    have hS₂_meas : MeasurableSet S₂ :=
      measurableSet_ball.inter (measurableSet_Ioi.preimage (h.measurable_time_slice t))
    have hS_union : S₁ ∪ S₂ = ball v₁ r := by
      ext vStar; simp only [mem_union, mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, S₁, S₂]
      exact ⟨fun h12 ↦ h12.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1),
        fun hb ↦ (le_or_gt (f t vStar) j).elim (fun h1 ↦ Or.inl ⟨hb, h1⟩)
          (fun h2 ↦ Or.inr ⟨hb, h2⟩)⟩
    have hf_int := h.integrable ht
    have hI₁ : (∫ vStar in S₁, f t vStar) ≤ 1 / 4 := by
      have hfin : volume S₁ < ⊤ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
      have hle := setIntegral_mono_on hf_int.integrableOn (integrableOn_const hfin.ne) hS₁_meas
        fun _ hvStar ↦ hvStar.2
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
      have hvol_le : volume.real S₁ ≤ 1 / (4 * j) := (ENNReal.toReal_mono measure_ball_lt_top.ne
        (measure_mono inter_subset_left)).trans_eq hvol_ball
      exact hle.trans ((mul_le_mul_of_nonneg_left hvol_le (zero_lt_one.trans hj_gt).le).trans_eq
        (by field_simp [(zero_lt_one.trans hj_gt).ne']))
    have hI₂ : (∫ vStar in S₂, f t vStar) ≤ 1 / 4 := by
      have hle := setIntegral_mono_on hf_int.integrableOn
        (hpos_int.const_mul (Real.log j)⁻¹).integrableOn hS₂_meas fun vStar hvStar ↦ by
          have hlt : j < f t vStar := hvStar.2
          have hmul : f t vStar * Real.log j ≤ posPart vStar :=
            (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hj_gt) hlt.le)
              (zero_lt_one.trans (hj_gt.trans hlt)).le).trans (le_max_left _ 0)
          rw [Real.log_exp] at hmul ⊢; exact (le_inv_mul_iff₀ hL_pos).mpr (by linarith)
      rw [integral_const_mul, Real.log_exp] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left ((setIntegral_le_integral hpos_int
        (ae_of_all _ fun _ ↦ le_max_right _ 0)).trans hpos_bd) (inv_nonneg.mpr hL_pos.le)).trans_eq
        (by field_simp [hL_pos.ne']))
    have hS_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_le_of_gt (mem_Ioi.mp h2.2) (mem_Iic.mp h1.2)
    have hcompl_ge : 1 / 2 ≤ ∫ vStar in (ball v₁ r)ᶜ, f t vStar := by
      have hball_le : (∫ vStar in ball v₁ r, f t vStar) ≤ 1 / 2 := by
        rw [← hS_union, setIntegral_union hS_disj hS₂_meas hf_int.integrableOn hf_int.integrableOn]
        linarith
      have htot := setIntegral_union (s := ball v₁ r) (t := (ball v₁ r)ᶜ) disjoint_compl_right
        measurableSet_ball.compl hf_int.integrableOn hf_int.integrableOn
      rw [Set.union_compl_self, setIntegral_univ, h.integral_eq_one h₀ ht] at htot; linarith
    have hint_norm : Integrable (fun vStar ↦ ‖v₁ - vStar‖ * f t vStar) volume :=
      (((h.integrable ht).const_mul (1 + ‖v₁‖)).add (h.integrable_mul_norm ht)).mono'
        (((continuous_const.sub continuous_id).norm.measurable.mul
          (h.measurable_time_slice t)).aestronglyMeasurable) (ae_of_all _ fun vStar ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (h.nonneg t ht vStar))]
          have := norm_sub_le v₁ vStar
          dsimp only [Pi.add_apply]; nlinarith [h.nonneg t ht vStar, norm_nonneg v₁])
    have hloss_exp : c₁ * Real.exp (-C₂ * (1 / α ^ 2 - 1) * t) ≤ lossF (f t) v₁ := by
      have hmono := setIntegral_mono_on (hf_int.const_mul r).integrableOn hint_norm.integrableOn
        measurableSet_ball.compl fun vStar hvStar ↦ by
          rw [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hvStar
          exact mul_le_mul_of_nonneg_right hvStar (h.nonneg t ht vStar)
      rw [integral_const_mul] at hmono
      have hge := ((mul_le_mul_of_nonneg_left hcompl_ge hr_pos.le).trans hmono).trans
        (setIntegral_le_integral hint_norm (ae_of_all _ fun _ ↦
          mul_nonneg (norm_nonneg _) (h.nonneg t ht _)))
      have halg : (Real.pi / 2) * r = c₁ * Real.exp (-C₂ * (1 / α ^ 2 - 1) * t) := by
        have hj_pow : j⁻¹ ^ (1 / 3 : ℝ) =
            Real.exp (-C₂ * (1 / α ^ 2 - 1) * t) * Real.exp (-(4 / 3) * M₀) := by
          dsimp only [j, L, C₂]; rw [← Real.exp_neg, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
        rw [show r = ((3 / (16 * Real.pi)) * j⁻¹) ^ (1 / 3 : ℝ) from by dsimp only [r]; ring_nf,
          Real.mul_rpow (by positivity) (inv_nonneg.mpr (Real.exp_pos _).le), hj_pow]
        dsimp only [c₁]; ring
      rw [inelasticLossFreq_def]
      calc c₁ * Real.exp (-C₂ * (1 / α ^ 2 - 1) * t) = (Real.pi / 2) * r := halg.symm
        _ = Real.pi * (r * (1 / 2)) := by ring
        _ ≤ Real.pi * ∫ x, ‖v₁ - x‖ * f t x := mul_le_mul_of_nonneg_left hge Real.pi_pos.le
    have hexp_le_one : Real.exp (-C₂ * (1 / α ^ 2 - 1) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [show -C₂ * (1 / α ^ 2 - 1) * t = -(C₂ * (1 / α ^ 2 - 1) * t) by ring, neg_nonpos]
      exact mul_nonneg (mul_nonneg (by positivity) hα_nn) ht)
    have hloss_norm : Real.pi * ‖v₁‖ * Real.exp (-C₂ * (1 / α ^ 2 - 1) * t) ≤ lossF (f t) v₁ :=
      (mul_le_of_le_one_right (by positivity) hexp_le_one).trans
        (pi_mul_norm_le_inelasticLossFreq (h.measurable_time_slice t) (h.nonneg t ht)
          (h.integral_eq_one h₀ ht) (h.integral_mul_coord_eq_zero h₀ ht)
          (((h.integrable ht).add (h.integrable_mul_norm ht)).congr
            (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)) v₁)
    have h0 : min c₁ Real.pi * (1 + ‖v₁‖) ≤ c₁ + Real.pi * ‖v₁‖ := by
      have hmin1 := min_le_left c₁ Real.pi; have hmin2 := min_le_right c₁ Real.pi
      nlinarith [norm_nonneg v₁]
    have h1 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-C₂ * (1 / α ^ 2 - 1) * t)).le
    dsimp only [C₁]; linarith

/-- Quantitative pointwise lower bound on the loss frequency `inelasticLossFreq (f t) v₁` for all
`t ≥ 0` and `v₁ : R3` (`\label{Lf>|v|}`). -/
theorem inelasticLossFreq_lower_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h₀ : IsNormalizedInitialDatum f₀) (h : IsInelasticBoltzmannSolution α f₀ f)
    (hH₀ : Integrable (fun v ↦ f₀ v * Real.log (f₀ v)) volume) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0, ∀ v₁ : R3,
      max (Real.pi * ‖v₁‖) (C₁ * Real.exp (-C₂ * (1 / α ^ 2 - 1) * t) * (1 + ‖v₁‖)) ≤
        inelasticLossFreq (f t) v₁ :=
  let ⟨C₁, hC₁, C₂, hC₂, hmain⟩ :=
    inelasticLossFreq_lower_bound_of_entropy_le (H_max := boltzmannEntropy f₀)
  ⟨C₁, hC₁, C₂, hC₂, fun t ht v₁ ↦ hmain hα0 hα1 h₀ h hH₀ le_rfl t ht v₁⟩

/-! ### 2. Gain-Operator Riesz Potential Estimates -/

private lemma lintegral_outer_factor {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {C : ℝ} : (∫⁻ v₀ : R3, ∫⁻ vStar : R3, ENNReal.ofReal C * (F vStar * G v₀)) =
      ENNReal.ofReal C * (∫⁻ w, G w) * (∫⁻ w, F w) := by
  simp_rw [show ∀ v₀ vStar : R3, ENNReal.ofReal C * (F vStar * G v₀) =
      (ENNReal.ofReal C * G v₀) * F vStar from fun _ _ ↦ by ring, lintegral_const_mul _ hF,
    show ∀ v₀ : R3, (ENNReal.ofReal C * G v₀) * (∫⁻ w, F w) =
      (ENNReal.ofReal C * (∫⁻ w, F w)) * G v₀ from fun _ ↦ by ring, lintegral_const_mul _ hG]
  ring

/-- Extended-nonnegative Riesz potential bound for the gain operator:
`∫⁻ v₁, gainLI α F G v₁ * ofReal ‖v₁ - v‖⁻¹ ≤ ofReal (4π) * (∫⁻ G) * (∫⁻ F)`. -/
theorem lintegral_inelasticGainLIntegral_mul_inv_norm_sub_le {α : ℝ} (hα0 : 0 < α)
    {F G : R3 → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) (v : R3) :
    ∫⁻ v₁, inelasticGainLIntegral α F G v₁ * ENNReal.ofReal ‖v₁ - v‖⁻¹ ≤
      ENNReal.ofReal (4 * Real.pi) * (∫⁻ w, G w) * (∫⁻ w, F w) := by
  have hΦ : Measurable fun v₁ : R3 ↦ ENNReal.ofReal ‖v₁ - v‖⁻¹ :=
    ((continuous_id.sub continuous_const).norm.measurable.inv).ennreal_ofReal
  rw [lintegral_inelasticGainLIntegral_mul_sigma hα0 hF hG hΦ]
  let β : ℝ := restitutionBeta α; have hβ_half : 1 / 2 < β := half_lt_restitutionBeta hα0
  have hβ_pos : 0 < β := by linarith
  have hs_le (v₀ vStar : R3) :
      (∫⁻ σ : S2, ENNReal.ofReal ‖v₀ - vStar‖ * F vStar * G v₀ *
          ENNReal.ofReal ‖inelasticPostVelSigma α v₀ vStar σ.1 - v‖⁻¹ ∂μS) ≤
        ENNReal.ofReal (16 * Real.pi) * (F vStar * G v₀) := by
    by_cases hne : v₀ = vStar
    · subst hne; simp
    · have hnorm_pos : 0 < ‖v₀ - vStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let r : ℝ := (β / 2) * ‖v₀ - vStar‖; have hr_pos : 0 < r := by positivity
      let A : R3 := r⁻¹ • ((1 / 2 : ℝ) • (v₀ + vStar) + ((1 - β) / 2) • (v₀ - vStar) - v)
      have hvec (σ : S2) : inelasticPostVelSigma α v₀ vStar σ.1 - v = r • (σ.1 + A) := by
        rw [inelasticPostVelSigma_def]; dsimp only [A]
        conv_rhs => rw [smul_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        dsimp only [r, β]; module
      have hpt (σ : S2) : ENNReal.ofReal ‖v₀ - vStar‖ * F vStar * G v₀ *
          ENNReal.ofReal ‖inelasticPostVelSigma α v₀ vStar σ.1 - v‖⁻¹ =
          (ENNReal.ofReal (2 / β) * (F vStar * G v₀)) * ENNReal.ofReal ‖σ.1 + A‖⁻¹ := by
        rw [hvec σ, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_inv,
          ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le)]
        have hfac : ENNReal.ofReal ‖v₀ - vStar‖ * ENNReal.ofReal r⁻¹ = ENNReal.ofReal (2 / β) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]; congr 1
          dsimp only [r]; field_simp [hβ_pos.ne', hnorm_pos.ne']
        rw [show ENNReal.ofReal ‖v₀ - vStar‖ * F vStar * G v₀ *
            (ENNReal.ofReal r⁻¹ * ENNReal.ofReal ‖σ.1 + A‖⁻¹) =
          (ENNReal.ofReal ‖v₀ - vStar‖ * ENNReal.ofReal r⁻¹) * (F vStar * G v₀) *
            ENNReal.ofReal ‖σ.1 + A‖⁻¹ by ring, hfac, mul_assoc]
      simp_rw [hpt]
      rw [lintegral_const_mul _ (by fun_prop : Measurable fun σ : S2 ↦
        ENNReal.ofReal ‖σ.1 + A‖⁻¹)]
      refine (mul_le_mul_of_nonneg_left
        (lintegral_sphereThree_inv_norm_add_le A) (by simp)).trans ?_
      rw [mul_comm (ENNReal.ofReal (2 / β) * _), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by simp)
      rw [show 4 * Real.pi * (2 / β) = 8 * Real.pi / β by ring, div_le_iff₀ hβ_pos]
      nlinarith [Real.pi_pos]
  have houter := (lintegral_mono fun v₀ ↦ (lintegral_mono fun vStar ↦ hs_le v₀ vStar)).trans_eq
    (lintegral_outer_factor hF hG)
  refine (mul_le_mul_of_nonneg_left houter (by simp)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show (1 / 4 : ℝ) * (16 * Real.pi) = 4 * Real.pi by ring]

/-- Bochner integrability of `v₁ ↦ inelasticGainOp α f g v₁ * ‖v₁ - v‖⁻¹` for nonnegative
`f, g ∈ L¹(ℝ³)`. -/
theorem integrable_inelasticGainOp_mul_inv_norm_sub {α : ℝ} (hα0 : 0 < α)
    {f g : R3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) (v : R3) :
    Integrable (fun v₁ ↦ inelasticGainOp α f g v₁ * ‖v₁ - v‖⁻¹) volume :=
  integrable_inelasticGainOp_mul_of_lintegral_le
    (continuous_id.sub continuous_const).norm.measurable.inv
    (fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) hf_meas hg_meas hf_nn hg_nn (by
      rw [← ofReal_gain_integrals_eq hf_int hg_int hf_nn hg_nn (by positivity)]
      exact ENNReal.ofReal_lt_top)
    (lintegral_inelasticGainLIntegral_mul_inv_norm_sub_le hα0 hf_meas.ennreal_ofReal
      hg_meas.ennreal_ofReal v)

/-- Riesz potential estimate for the gain operator (bilinear `L¹` form):
`∫ v₁, inelasticGainOp α f g v₁ * ‖v₁ - v‖⁻¹ ≤ 4π (∫ g) (∫ f)`. -/
theorem integral_inelasticGainOp_mul_inv_norm_sub_le {α : ℝ} (hα0 : 0 < α)
    {f g : R3 → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ w, 0 ≤ f w) (hg_nn : ∀ w, 0 ≤ g w)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) (v : R3) :
    (∫ v₁, inelasticGainOp α f g v₁ * ‖v₁ - v‖⁻¹) ≤ 4 * Real.pi * (∫ w, g w) * (∫ w, f w) :=
  integral_inelasticGainOp_mul_le_of_lintegral_le
    (continuous_id.sub continuous_const).norm.measurable.inv
    (fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) hf_meas hg_meas hf_nn hg_nn hf_int hg_int
    (by positivity) (lintegral_inelasticGainLIntegral_mul_inv_norm_sub_le hα0
      hf_meas.ennreal_ofReal hg_meas.ennreal_ofReal v)

/-- Diagonal Riesz potential bound for the gain operator (`\label{Q+_estimate}`):
`∫ v₁, inelasticGainOp α f f v₁ * ‖v₁ - v‖⁻¹ ≤ 4π ‖f‖_{1,0}²`. -/
theorem integral_inelasticGainOp_self_mul_inv_norm_sub_le {α : ℝ} (hα0 : 0 < α)
    {f : R3 → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ w, 0 ≤ f w)
    (hf_int : Integrable f volume) (v : R3) :
    (∫ v₁, inelasticGainOp α f f v₁ * ‖v₁ - v‖⁻¹) ≤ 4 * Real.pi * weightedLpNorm 1 0 f ^ 2 := by
  have hle := integral_inelasticGainOp_mul_inv_norm_sub_le hα0 hf_meas hf_meas hf_nn hf_nn
    hf_int hf_int v
  rwa [weightedLpNorm_one_zero_eq_integral hf_nn hf_int, sq, ← mul_assoc]

end Papers.arxiv_2406_15077
end
