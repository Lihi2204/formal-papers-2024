module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Piccioli, "Computing an Aircraft's
   Gliding Range and Minimal Return Altitude in Presence of Obstacles and Wind",
   arXiv:2407.18056 (v1), https://arxiv.org/abs/2407.18056v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Eikonal.Continuous
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2407_18056.Defs

import PaperLib.MeasureTheory.Integral.BiLipschitzReparam
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Gliding Reachable Region Equivalence, HJB Reduction, and Eikonal Front Propagation

Formalizes Sections II.A--II.C of `arXiv:2407.18056v1` (*Computing an Aircraft's Gliding Range and
Minimal Return Altitude in Presence of Obstacles and Wind* by Giovanni Piccioli): polar sink-rate
bounds, bi-Lipschitz equivalence of time-parametrized and lost-altitude-parametrized GRRP, static
HJB reduction from $\mathbb{R}^2$ to $S^1$, the constant-airspeed wind-triangle formula, Bellman
verification and optimal feedback synthesis under altitude-independent wind, and isotropic eikonal
reduction under zero wind.

## Main declarations

- `Papers.arxiv_2407_18056.exists_sink_rate_bounds` and
  `Papers.arxiv_2407_18056.IsGroundSpeedODETraj.admissibleTimeTraj`.
- `Papers.arxiv_2407_18056.AdmissibleTimeTraj.exists_admissibleHeightTraj`,
  `Papers.arxiv_2407_18056.AdmissibleHeightTraj.exists_admissibleTimeTraj`,
  `Papers.arxiv_2407_18056.glidingReachableRegionTime_eq_glidingReachableRegion`, and
  `Papers.arxiv_2407_18056.minAltitudeLossTime_eq_minAltitudeLoss`.
- `Papers.arxiv_2407_18056.sInf_neg_inner_altitudeLossVel_eq_neg_one_iff` and
  `Papers.arxiv_2407_18056.constant_airspeed_wind_triangle`.
- `Papers.arxiv_2407_18056.admissibleHeightTraj_le_of_hjb_le`,
  `Papers.arxiv_2407_18056.le_minAltitudeLoss_of_hjb_le`, and
  `Papers.arxiv_2407_18056.eq_minAltitudeLoss_of_ae_isGRRPOptimalDir`.
- `Papers.arxiv_2407_18056.windlessGlideRatio`,
  `Papers.arxiv_2407_18056.isGRRPHJBSolution_const_iff_isStationaryEikonalOn`, and
  `Papers.arxiv_2407_18056.isGRRPHJBSolution_zero_wind_iff`.

## Source correspondence

- `apssamp.tex` Section II.A--II.B (`eq:dyn1`--`eq:opt_vect_field_grrp`): ODE-to-integral bridge,
  lost-altitude reparametrization, static HJB reduction, constant-airspeed wind triangle, and
  Bellman verification of optimal trajectories.
- `apssamp.tex` Section II.C (`eq:eikonal`): windless front propagation and isotropic eikonal PDE.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_18056

open MeasureTheory Set Filter PaperLib
open scoped RealInnerProductSpace Topology NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {s : ℝ → ℝ} {vStall vNeverExceed : ℝ} {W : Plane × ℝ → Plane} {hMin : Plane → ℝ}

/-! ### Polar Sink-Rate Bounds and Classical ODE Bridge -/

/-- Every horizontal airspeed in `allowedAirspeeds` has norm strictly below $V_{\mathrm{NE}}$. -/
theorem norm_lt_of_mem_allowedAirspeeds {aTilde : Plane}
    (ha : aTilde ∈ allowedAirspeeds s vStall vNeverExceed) : ‖aTilde‖ < vNeverExceed :=
  (by rw [norm_airspeedVec]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (s ‖aTilde‖)]) :
    ‖aTilde‖ ≤ ‖airspeedVec s aTilde‖).trans_lt (mem_allowedAirspeeds_iff.mp ha).2

/-- For continuous $s < 0$ on $[0, \infty)$ and $V_{\mathrm{NE}} > 0$, $|s(\|\tilde{\bm a}\|)|$ is
bounded between $0 < m \le M$ and $\|\tilde{\bm a}\| \le V_{\mathrm{NE}}$ on `allowedAirspeeds`. -/
theorem exists_sink_rate_bounds (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    (vStall : ℝ) (hNE : 0 < vNeverExceed) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ aTilde ∈ allowedAirspeeds s vStall vNeverExceed,
      ‖aTilde‖ ≤ vNeverExceed ∧ m ≤ |s ‖aTilde‖| ∧ |s ‖aTilde‖| ≤ M := by
  have hne : (Icc 0 vNeverExceed).Nonempty := nonempty_Icc.mpr hNE.le
  obtain ⟨vMin, hvMin_m, hvMin⟩ := isCompact_Icc.exists_isMinOn hne hs.abs.continuousOn
  obtain ⟨vTop, hvTop_m, hvTop⟩ := isCompact_Icc.exists_isMaxOn hne hs.abs.continuousOn
  refine ⟨|s vMin|, |s vTop|, abs_pos.mpr (hneg vMin hvMin_m.1).ne,
    isMinOn_iff.mp hvMin vTop hvTop_m, fun aTilde ha ↦ ?_⟩
  have hlt := norm_lt_of_mem_allowedAirspeeds ha
  exact ⟨hlt.le, isMinOn_iff.mp hvMin _ ⟨norm_nonneg _, hlt.le⟩,
    isMaxOn_iff.mp hvTop _ ⟨norm_nonneg _, hlt.le⟩⟩

private lemma integrableOn_Icc_of_bound {E : Type*} [NormedAddCommGroup E] {T : ℝ} (B : ℝ)
    {f : ℝ → E} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hf_bound : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B) : IntegrableOn f (Icc 0 T) volume := by
  refine Integrable.mono' (integrableOn_const (C := max B 0) (hs := measure_Icc_lt_top.ne))
    hf_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hf_bound t ht).trans (le_max_left B 0)

private lemma intervalIntegrable_sub_Icc {E : Type*} [NormedAddCommGroup E] {T : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Icc 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))

private lemma norm_groundSpeed_le {BW : ℝ} {r : Plane × ℝ} {a : Plane}
    (ha : a ∈ allowedGroundSpeeds s vStall vNeverExceed W r) (hW : ‖W r‖ ≤ BW) :
    ‖a‖ ≤ vNeverExceed + BW := by
  have hlt := norm_lt_of_mem_allowedAirspeeds (mem_allowedGroundSpeeds_iff_sub.mp ha)
  calc ‖a‖ = ‖(a - W r) + W r‖ := by rw [sub_add_cancel]
    _ ≤ ‖a - W r‖ + ‖W r‖ := norm_add_le _ _
    _ ≤ vNeverExceed + BW := add_le_add hlt.le hW

private lemma aestronglyMeasurable_polar_norm {T : ℝ} {a w : ℝ → Plane}
    (hs : Continuous s) (ha : Measurable a) (hw : ContinuousOn w (Icc 0 T)) :
    AEStronglyMeasurable (fun τ ↦ s ‖a τ - w τ‖) (volume.restrict (Icc 0 T)) :=
  (hs.comp continuous_norm).comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.sub (hw.aestronglyMeasurable measurableSet_Icc))

private lemma integrableOn_groundSpeed_and_sink {T : ℝ} {x a : ℝ → Plane} {z : ℝ → ℝ}
    (hs : Continuous s) (hW : Continuous W) (ha : Measurable a) (hx : ContinuousOn x (Icc 0 T))
    (hz : ContinuousOn z (Icc 0 T))
    (hctrl : ∀ t ∈ Icc 0 T, a t ∈ allowedGroundSpeeds s vStall vNeverExceed W (x t, z t)) :
    IntegrableOn a (Icc 0 T) volume ∧
      IntegrableOn (fun τ ↦ s ‖a τ - W (x τ, z τ)‖) (Icc 0 T) volume := by
  have hW_c : ContinuousOn (fun t ↦ W (x t, z t)) (Icc 0 T) := hW.comp_continuousOn (hx.prodMk hz)
  obtain ⟨BW, hBW⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_c
  obtain ⟨BS, hBS⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hs.continuousOn (s := Icc 0 vNeverExceed))
  exact ⟨integrableOn_Icc_of_bound (vNeverExceed + BW) ha.aestronglyMeasurable
      fun t ht ↦ norm_groundSpeed_le (hctrl t ht) (hBW t ht),
    integrableOn_Icc_of_bound BS (aestronglyMeasurable_polar_norm hs ha hW_c) fun t ht ↦
      hBS _ ⟨norm_nonneg _,
        (norm_lt_of_mem_allowedAirspeeds (mem_allowedGroundSpeeds_iff_sub.mp (hctrl t ht))).le⟩⟩

/-- Classical ground-speed ODE trajectories (`IsGroundSpeedODETraj`) with measurable control and
continuous polar and wind satisfy `AdmissibleTimeTraj`. -/
theorem IsGroundSpeedODETraj.admissibleTimeTraj {x₀ y : Plane} {z₀ t_f : ℝ}
    {x a : ℝ → Plane} {z : ℝ → ℝ} (hode : IsGroundSpeedODETraj s W a x z t_f)
    (hs : Continuous s) (hW : Continuous W) (ha_meas : Measurable a)
    (hx₀ : x 0 = x₀) (hz₀ : z 0 = z₀) (hxf : x t_f = y)
    (hhMin : ∀ t ∈ Icc 0 t_f, hMin (x t) ≤ z t)
    (hctrl : ∀ t ∈ Icc 0 t_f, a t ∈ allowedGroundSpeeds s vStall vNeverExceed W (x t, z t)) :
    AdmissibleTimeTraj s vStall vNeverExceed W hMin x₀ z₀ y t_f x z a := by
  rcases isGroundSpeedODETraj_iff.mp hode with ⟨htf, hx_d, hz_d⟩
  have hx_c : ContinuousOn x (Icc 0 t_f) := fun t ht ↦ (hx_d t ht).continuousWithinAt
  have hz_c : ContinuousOn z (Icc 0 t_f) := fun t ht ↦ (hz_d t ht).continuousWithinAt
  obtain ⟨ha_int, hs_int⟩ := integrableOn_groundSpeed_and_sink hs hW ha_meas hx_c hz_c hctrl
  rw [admissibleTimeTraj_def]
  refine ⟨htf, ha_meas, intervalIntegrable_sub_Icc ha_int ⟨htf, le_rfl⟩,
    intervalIntegrable_sub_Icc hs_int ⟨htf, le_rfl⟩, fun t ht ↦ ?_, fun t ht ↦ ?_, hxf,
    hhMin, hctrl⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hx_c.mono (Icc_subset_Icc_right ht.2)) (fun τ hτ ↦ (hx_d τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)
        |>.hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2)))
      (intervalIntegrable_sub_Icc ha_int ht), hx₀, add_sub_cancel]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hz_c.mono (Icc_subset_Icc_right ht.2)) (fun τ hτ ↦ (hz_d τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)
        |>.hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2)))
      (intervalIntegrable_sub_Icc hs_int ht), hz₀, add_sub_cancel]

/-! ### Equivalence of Time-Parametrized and Lost-Altitude-Parametrized GRRP -/

private noncomputable def clampedReparamInv (T : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  TauCeti.reparamInv 0 T w (max 0 (min (TauCeti.reparamMap 0 w T) u))

private lemma clampedReparamInv_props {T c C : ℝ} {w : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_lo : ∀ s ∈ Icc 0 T, c ≤ w s) (hw_hi : ∀ s ∈ Icc 0 T, w s ≤ C) :
    let U := TauCeti.reparamMap 0 w T
    0 ≤ U ∧ Continuous (clampedReparamInv T w) ∧ (∀ u, clampedReparamInv T w u ∈ Icc 0 T) ∧
      clampedReparamInv T w U = T ∧
      (∀ s ∈ Icc 0 T, clampedReparamInv T w (TauCeti.reparamMap 0 w s) = s) ∧
      (∀ u ∈ Icc 0 U, TauCeti.reparamMap 0 w (clampedReparamInv T w u) = u) := by
  intro U
  have hU : 0 ≤ U := by
    have hb := (TauCeti.reparamMap_sub_bounds hw_meas hw_lo hw_hi le_rfl hT le_rfl).1
    rw [TauCeti.reparamMap_left, sub_zero, sub_zero] at hb; exact (mul_nonneg hc.le hT).trans hb
  have hcm (u : ℝ) : max 0 (min U u) ∈ Icc 0 U := ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩
  have heq : EqOn (clampedReparamInv T w) (TauCeti.reparamInv 0 T w) (Icc 0 U) := fun u hu ↦ by
    change TauCeti.reparamInv 0 T w (max 0 (min U u)) = _; rw [min_eq_right hu.2, max_eq_right hu.1]
  refine ⟨hU, (TauCeti.lipschitzOnWith_reparamInv hT hc hw_meas hw_lo hw_hi).continuousOn
      |>.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcm,
    fun u ↦ TauCeti.reparamInv_mapsTo hT hc.le hw_meas hw_lo hw_hi (hcm u),
    (heq ⟨hU, le_rfl⟩).trans (TauCeti.reparamInv_right hT hc hw_meas hw_lo hw_hi),
    fun s hs ↦ ?_, fun u hu ↦ (congrArg _ (heq hu)).trans
      (TauCeti.reparamMap_reparamInv hT hc.le hw_meas hw_lo hw_hi u hu)⟩
  have hs_img : TauCeti.reparamMap 0 w s ∈ Icc 0 U := by
    rw [← TauCeti.image_Icc_reparamMap hT hc.le hw_meas hw_lo hw_hi]; exact mem_image_of_mem _ hs
  rw [heq hs_img, TauCeti.reparamInv_reparamMap hc hw_meas hw_lo hw_hi s hs]

private lemma integral_eq_of_clampedReparamInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T c C : ℝ} {w : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_lo : ∀ s ∈ Icc 0 T, c ≤ w s) (hw_hi : ∀ s ∈ Icc 0 T, w s ≤ C)
    {g : ℝ → F} (hg_int : IntegrableOn g (Icc 0 (TauCeti.reparamMap 0 w T)) volume)
    {u : ℝ} (hu : u ∈ Icc 0 (TauCeti.reparamMap 0 w T)) :
    ∫ v in (0 : ℝ)..u, g v =
      ∫ s in (0 : ℝ)..clampedReparamInv T w u, w s • g (TauCeti.reparamMap 0 w s) := by
  obtain ⟨_, _, hmem, _, _, hrightInv⟩ := clampedReparamInv_props hT hc hw_meas hw_lo hw_hi
  have hs₀ := hmem u
  have hwm := hw_meas.mono_set (Icc_subset_Icc_right hs₀.2)
  have hwlo := fun s (hs : s ∈ Icc 0 (clampedReparamInv T w u)) ↦ hw_lo s ⟨hs.1, hs.2.trans hs₀.2⟩
  have hwhi := fun s (hs : s ∈ Icc 0 (clampedReparamInv T w u)) ↦ hw_hi s ⟨hs.1, hs.2.trans hs₀.2⟩
  have hg_sub : IntervalIntegrable g volume (TauCeti.reparamMap 0 w 0)
      (TauCeti.reparamMap 0 w (clampedReparamInv T w u)) := by
    rw [TauCeti.reparamMap_left, hrightInv u hu]; exact intervalIntegrable_sub_Icc hg_int hu
  have hsub := (TauCeti.absolutelyContinuousOnInterval_reparamMap hs₀.1 hc.le hwm hwlo hwhi)
    |>.integral_deriv_smul_comp_of_monotoneOn hs₀.1
      (TauCeti.strictMonoOn_reparamMap hc hwm hwlo hwhi).monotoneOn hg_sub
  rw [TauCeti.reparamMap_left, hrightInv u hu] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (TauCeti.ae_hasDerivAt_reparamMap hs₀.1 hwm hwlo hwhi)] with s hsd hs_uIoc
  rw [uIoc_of_le hs₀.1] at hs_uIoc; rw [(hsd ⟨hs_uIoc.1.le, hs_uIoc.2⟩).deriv]

private lemma continuousOn_of_eq_base_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {x₀ : E} {f x : ℝ → E}
    (hf : IntervalIntegrable f volume 0 T) (hx : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, f τ) :
    ContinuousOn x (Icc 0 T) := by
  have hc := (hf.absolutelyContinuousOnInterval_intervalIntegral' (c := 0)
    (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)).continuousOn
  rw [uIcc_of_le hT] at hc; exact (continuousOn_const.add hc).congr hx

/-- Forward GRRP reparametrization: every `AdmissibleTimeTraj` reparametrizes by
$h = z_0 - z(t)$ into an `AdmissibleHeightTraj`. -/
theorem AdmissibleTimeTraj.exists_admissibleHeightTraj {x₀ y : Plane} {z₀ t_f : ℝ}
    {x a : ℝ → Plane} {z : ℝ → ℝ} (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    (hW : Continuous W) (hadm : AdmissibleTimeTraj s vStall vNeverExceed W hMin x₀ z₀ y t_f x z a) :
    ∃ x_h a_h, AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y (z₀ - z t_f) x_h a_h := by
  rw [admissibleTimeTraj_def] at hadm
  rcases hadm with ⟨htf, ha_meas, ha_int, hs_int, hx_eq, hz_eq, hxf, hhMin, hctrl⟩
  have hNE : 0 < vNeverExceed := (norm_nonneg _).trans_lt
    (norm_lt_of_mem_allowedAirspeeds (mem_allowedGroundSpeeds_iff_sub.mp (hctrl 0 ⟨le_rfl, htf⟩)))
  obtain ⟨m, M, hm, _, hbounds⟩ := exists_sink_rate_bounds hs hneg vStall hNE
  have hx_c := continuousOn_of_eq_base_add_integral htf ha_int hx_eq
  have hW_c : ContinuousOn (fun τ ↦ W (x τ, z τ)) (Icc 0 t_f) :=
    hW.comp_continuousOn (hx_c.prodMk (continuousOn_of_eq_base_add_integral htf hs_int hz_eq))
  let w : ℝ → ℝ := fun τ ↦ |s ‖a τ - W (x τ, z τ)‖|
  have hw_lo : ∀ τ ∈ Icc 0 t_f, m ≤ w τ :=
    fun τ hτ ↦ (hbounds _ (mem_allowedGroundSpeeds_iff_sub.mp (hctrl τ hτ))).2.1
  have hw_hi : ∀ τ ∈ Icc 0 t_f, w τ ≤ M :=
    fun τ hτ ↦ (hbounds _ (mem_allowedGroundSpeeds_iff_sub.mp (hctrl τ hτ))).2.2
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 t_f)) :=
    aestronglyMeasurable_polar_norm hs.abs ha_meas hW_c
  have hφ_loss (t : ℝ) (ht : t ∈ Icc 0 t_f) : TauCeti.reparamMap 0 w t = z₀ - z t := by
    rw [TauCeti.reparamMap_def, zero_add, hz_eq t ht, sub_add_eq_sub_sub, sub_self, zero_sub,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun τ _ ↦ abs_of_neg (hneg _ (norm_nonneg _))
  have hhf_eq : TauCeti.reparamMap 0 w t_f = z₀ - z t_f := hφ_loss t_f ⟨htf, le_rfl⟩
  obtain ⟨hhf, hψ_c, hψ_m, hψ_r, hψ_lInv, hψ_rInv⟩ :=
    clampedReparamInv_props htf hm hw_meas hw_lo hw_hi
  let ψ := clampedReparamInv t_f w
  let x_h : ℝ → Plane := fun u ↦ x (ψ u); let a_h : ℝ → Plane := fun u ↦ a (ψ u)
  refine ⟨x_h, a_h, ?_⟩; rw [admissibleHeightTraj_def]
  have ha_hm : Measurable a_h := ha_meas.comp hψ_c.measurable
  have hz_ψ (u : ℝ) (hu : u ∈ Icc 0 (z₀ - z t_f)) : z (ψ u) = z₀ - u := by
    have h := hφ_loss (ψ u) (hψ_m u); rw [hψ_rInv u (hhf_eq.symm ▸ hu)] at h; linarith
  obtain ⟨BW, hBW⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_c
  have hWh_c : ContinuousOn (fun u ↦ W (x_h u, z₀ - u)) (Icc 0 (z₀ - z t_f)) :=
    hW.comp_continuousOn ((hx_c.comp hψ_c.continuousOn fun u _ ↦ hψ_m u).prodMk
      (continuousOn_const.sub continuousOn_id))
  have hF_meas : AEStronglyMeasurable (fun u ↦ altitudeLossVel s W (x_h u) (z₀ - u) (a_h u))
      (volume.restrict (Icc 0 (z₀ - z t_f))) := by
    simp_rw [altitudeLossVel_def]
    exact ((aestronglyMeasurable_polar_norm hs.abs ha_hm hWh_c).aemeasurable.inv
      |>.aestronglyMeasurable).smul ha_hm.aestronglyMeasurable
  have hF_int := integrableOn_Icc_of_bound ((vNeverExceed + BW) / m) hF_meas fun u hu ↦ by
    rw [norm_altitudeLossVel, glideRatio_def, (hz_ψ u hu).symm]
    have hnb := norm_groundSpeed_le (hctrl (ψ u) (hψ_m u)) (hBW (ψ u) (hψ_m u))
    exact div_le_div₀ ((norm_nonneg _).trans hnb) hnb hm (hw_lo (ψ u) (hψ_m u))
  have hhf' : 0 ≤ z₀ - z t_f := hhf_eq ▸ hhf
  refine ⟨hhf', ha_hm, intervalIntegrable_sub_Icc hF_int ⟨hhf', le_rfl⟩,
    fun h hh ↦ ?_, ?_, fun h hh ↦ hz_ψ h hh ▸ hhMin (ψ h) (hψ_m h),
    fun h hh ↦ hz_ψ h hh ▸ hctrl (ψ h) (hψ_m h)⟩
  · rw [integral_eq_of_clampedReparamInv htf hm hw_meas hw_lo hw_hi
      (hhf_eq.symm ▸ hF_int) (hhf_eq.symm ▸ hh), show x_h h = x (ψ h) from rfl,
      hx_eq (ψ h) (hψ_m h), add_right_inj]
    refine (intervalIntegral.integral_congr_ae ?_).symm
    filter_upwards with τ hτ
    rw [uIoc_of_le (hψ_m h).1] at hτ
    have hτm : τ ∈ Icc 0 t_f := ⟨hτ.1.le, hτ.2.trans (hψ_m h).2⟩
    have hzτ : z₀ - TauCeti.reparamMap 0 w τ = z τ := by linarith [hφ_loss τ hτm]
    rw [altitudeLossVel_def]; simp only [x_h, a_h, ψ, hψ_lInv τ hτm, hzτ, w]
    rw [smul_smul, mul_inv_cancel₀ (hm.trans_le (hw_lo τ hτm)).ne', one_smul]
  · change x (clampedReparamInv t_f w (z₀ - z t_f)) = y; rw [← hhf_eq, hψ_r, hxf]

/-- Backward GRRP reparametrization: every `AdmissibleHeightTraj` reparametrizes into an
`AdmissibleTimeTraj` with $z_0 - z(t_f) = h_f$. -/
theorem AdmissibleHeightTraj.exists_admissibleTimeTraj {x₀ y : Plane} {z₀ h_f : ℝ}
    {x_h a_h : ℝ → Plane} (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0) (hW : Continuous W)
    (hadm : AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x_h a_h) :
    ∃ t_f x_t z_t a_t,
      AdmissibleTimeTraj s vStall vNeverExceed W hMin x₀ z₀ y t_f x_t z_t a_t ∧
        z₀ - z_t t_f = h_f := by
  rw [admissibleHeightTraj_def] at hadm
  rcases hadm with ⟨hhf, ha_meas, hvel_int, hx_eq, hxf, hhMin, hctrl⟩
  have hNE : 0 < vNeverExceed := (norm_nonneg _).trans_lt
    (norm_lt_of_mem_allowedAirspeeds (mem_allowedGroundSpeeds_iff_sub.mp (hctrl 0 ⟨le_rfl, hhf⟩)))
  obtain ⟨m, M, hm, hmM, hbounds⟩ := exists_sink_rate_bounds hs hneg vStall hNE
  have hM_pos : 0 < M := hm.trans_le hmM
  have hx_c := continuousOn_of_eq_base_add_integral hhf hvel_int hx_eq
  have hW_c : ContinuousOn (fun u ↦ W (x_h u, z₀ - u)) (Icc 0 h_f) :=
    hW.comp_continuousOn (hx_c.prodMk (continuousOn_const.sub continuousOn_id))
  let wInv : ℝ → ℝ := fun u ↦ (|s ‖a_h u - W (x_h u, z₀ - u)‖|)⁻¹
  have hw_lo : ∀ u ∈ Icc 0 h_f, M⁻¹ ≤ wInv u := fun u hu ↦ by
    have hbd := hbounds _ (mem_allowedGroundSpeeds_iff_sub.mp (hctrl u hu))
    exact inv_anti₀ (hm.trans_le hbd.2.1) hbd.2.2
  have hw_hi : ∀ u ∈ Icc 0 h_f, wInv u ≤ m⁻¹ := fun u hu ↦
    inv_anti₀ hm (hbounds _ (mem_allowedGroundSpeeds_iff_sub.mp (hctrl u hu))).2.1
  have hw_meas : AEStronglyMeasurable wInv (volume.restrict (Icc 0 h_f)) :=
    (aestronglyMeasurable_polar_norm hs.abs ha_meas hW_c).aemeasurable.inv.aestronglyMeasurable
  obtain ⟨htf, hh_c, hh_m, hh_r, hh_lInv, _⟩ :=
    clampedReparamInv_props hhf (inv_pos.mpr hM_pos) hw_meas hw_lo hw_hi
  let t_f := TauCeti.reparamMap 0 wInv h_f; let hOfT := clampedReparamInv h_f wInv
  let x_t : ℝ → Plane := fun t ↦ x_h (hOfT t); let z_t : ℝ → ℝ := fun t ↦ z₀ - hOfT t
  let a_t : ℝ → Plane := fun t ↦ a_h (hOfT t)
  refine ⟨t_f, x_t, z_t, a_t, ?_, ?_⟩
  · rw [admissibleTimeTraj_def]
    have ha_tm : Measurable a_t := ha_meas.comp hh_c.measurable
    obtain ⟨ha_int, hs_int⟩ := integrableOn_groundSpeed_and_sink hs hW ha_tm
      (hx_c.comp hh_c.continuousOn fun t _ ↦ hh_m t) (continuousOn_const.sub hh_c.continuousOn)
      fun t _ ↦ hctrl (hOfT t) (hh_m t)
    refine ⟨htf, ha_tm, intervalIntegrable_sub_Icc ha_int ⟨htf, le_rfl⟩,
      intervalIntegrable_sub_Icc hs_int ⟨htf, le_rfl⟩, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_,
      fun t _ ↦ hhMin (hOfT t) (hh_m t), fun t _ ↦ hctrl (hOfT t) (hh_m t)⟩
    · rw [integral_eq_of_clampedReparamInv hhf (inv_pos.mpr hM_pos) hw_meas hw_lo hw_hi ha_int ht,
        show x_t t = x_h (hOfT t) from rfl, hx_eq (hOfT t) (hh_m t), add_right_inj]
      refine (intervalIntegral.integral_congr_ae ?_).symm
      filter_upwards with u hu
      rw [uIoc_of_le (hh_m t).1] at hu
      have hum : u ∈ Icc 0 h_f := ⟨hu.1.le, hu.2.trans (hh_m t).2⟩
      rw [altitudeLossVel_def]; simp only [a_t, hOfT, hh_lInv u hum, wInv]
    · have hs_int' : IntegrableOn (fun τ ↦ s ‖a_t τ - W (x_t τ, z_t τ)‖) (Icc 0 t_f) volume :=
        hs_int
      rw [integral_eq_of_clampedReparamInv hhf (inv_pos.mpr hM_pos) hw_meas hw_lo hw_hi hs_int' ht]
      have hcongr : ∫ u in (0 : ℝ)..hOfT t,
          wInv u • s ‖a_t (TauCeti.reparamMap 0 wInv u) -
            W (x_t (TauCeti.reparamMap 0 wInv u), z_t (TauCeti.reparamMap 0 wInv u))‖ =
          ∫ _ in (0 : ℝ)..hOfT t, (-1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u hu
        rw [uIoc_of_le (hh_m t).1] at hu
        have hum : u ∈ Icc 0 h_f := ⟨hu.1.le, hu.2.trans (hh_m t).2⟩
        simp only [a_t, x_t, z_t, hOfT, hh_lInv u hum, wInv, smul_eq_mul]
        have hs_neg : s ‖a_h u - W (x_h u, z₀ - u)‖ < 0 := hneg _ (norm_nonneg _)
        rw [abs_of_neg hs_neg, inv_neg, neg_mul, inv_mul_cancel₀ hs_neg.ne]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg_one]
      change z₀ - hOfT t = z₀ + -hOfT t; ring
    · change x_h (clampedReparamInv h_f wInv (TauCeti.reparamMap 0 wInv h_f)) = y; rw [hh_r, hxf]
  · change z₀ - (z₀ - clampedReparamInv h_f wInv (TauCeti.reparamMap 0 wInv h_f)) = h_f
    rw [hh_r, sub_sub_cancel]

/-- Equality of the time-parametrized and lost-altitude-parametrized gliding reachable regions. -/
theorem glidingReachableRegionTime_eq_glidingReachableRegion (hs : Continuous s)
    (hneg : ∀ v ≥ 0, s v < 0) (hW : Continuous W) (x₀ : Plane) (z₀ : ℝ) :
    glidingReachableRegionTime s vStall vNeverExceed W hMin x₀ z₀ =
      glidingReachableRegion s vStall vNeverExceed W hMin x₀ z₀ := by
  ext y; rw [mem_glidingReachableRegionTime_iff, mem_glidingReachableRegion_iff]
  exact ⟨fun ⟨_, _, z, _, h⟩ ↦ let ⟨xh, ah, hh⟩ := h.exists_admissibleHeightTraj hs hneg hW
      ⟨z₀ - z _, xh, ah, hh⟩,
    fun ⟨_, _, _, h⟩ ↦ let ⟨tf, xt, zt, at_, ht, _⟩ := h.exists_admissibleTimeTraj hs hneg hW
      ⟨tf, xt, zt, at_, ht⟩⟩

/-- Equality of minimal altitude loss value functions in the time- and lost-altitude-parametrized
Gliding Reachable Region Problem formulations. -/
theorem minAltitudeLossTime_eq_minAltitudeLoss (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    (hW : Continuous W) (x₀ : Plane) (z₀ : ℝ) (y : Plane) :
    minAltitudeLossTime s vStall vNeverExceed W hMin x₀ z₀ y =
      minAltitudeLoss s vStall vNeverExceed W hMin x₀ z₀ y := by
  rw [minAltitudeLossTime_def, minAltitudeLoss_def]; congr 1; ext loss
  exact ⟨fun ⟨_, _, _, _, h, hloss⟩ ↦ hloss ▸ h.exists_admissibleHeightTraj hs hneg hW,
    fun ⟨_, _, h⟩ ↦ let ⟨tf, xt, zt, at_, ht, hl⟩ := h.exists_admissibleTimeTraj hs hneg hW
      ⟨tf, xt, zt, at_, ht, hl.symm⟩⟩

private lemma admissibleHeightTraj_zero_self {x₀ : Plane} {z₀ : ℝ}
    (hne : (allowedAirspeeds s vStall vNeverExceed).Nonempty) (h₀ : hMin x₀ ≤ z₀) :
    ∃ x a, AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ x₀ 0 x a := by
  obtain ⟨aTilde₀, haTilde₀⟩ := hne
  refine ⟨fun _ ↦ x₀, fun _ ↦ aTilde₀ + W (x₀, z₀), ?_⟩; rw [admissibleHeightTraj_def]
  refine ⟨le_rfl, measurable_const, IntervalIntegrable.refl, fun h hh ↦ ?_, rfl,
    fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · obtain rfl : h = 0 := le_antisymm hh.2 hh.1; simp
  · obtain rfl : h = 0 := le_antisymm hh.2 hh.1; simpa using h₀
  · obtain rfl : h = 0 := le_antisymm hh.2 hh.1
    rwa [sub_zero, mem_allowedGroundSpeeds_iff_sub, add_sub_cancel_right]

/-- When `allowedAirspeeds` is nonempty, $\bm x_0 \in \mathrm{GRR}(\bm x_0, z_0) \iff
h_{\min}(\bm x_0) \le z_0$. -/
theorem mem_glidingReachableRegion_self_iff {x₀ : Plane} {z₀ : ℝ}
    (hne : (allowedAirspeeds s vStall vNeverExceed).Nonempty) :
    x₀ ∈ glidingReachableRegion s vStall vNeverExceed W hMin x₀ z₀ ↔ hMin x₀ ≤ z₀ := by
  rw [mem_glidingReachableRegion_iff]
  refine ⟨?_, fun h₀ ↦ let ⟨x, a, h⟩ := admissibleHeightTraj_zero_self hne h₀; ⟨0, x, a, h⟩⟩
  rintro ⟨h_f, x, a, hadm⟩; rw [admissibleHeightTraj_def] at hadm
  rcases hadm with ⟨hhf, _, _, hx_eq, _, hhMin, _⟩
  have hx0 : x 0 = x₀ := by simpa using hx_eq 0 ⟨le_rfl, hhf⟩
  have h0 := hhMin 0 ⟨le_rfl, hhf⟩; rwa [hx0, sub_zero] at h0

/-- The set of admissible altitude losses to reach any point $\bm y$ is bounded below by $0$. -/
theorem bddBelow_altitudeLoss_set (s : ℝ → ℝ) (vStall vNeverExceed : ℝ) (W : Plane × ℝ → Plane)
    (hMin : Plane → ℝ) (x₀ : Plane) (z₀ : ℝ) (y : Plane) :
    BddBelow
      {h_f : ℝ | ∃ x a, AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a} := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, _, hadm⟩; rw [admissibleHeightTraj_def] at hadm; exact hadm.1

/-- Minimal altitude loss `minAltitudeLoss` is everywhere nonnegative. -/
theorem minAltitudeLoss_nonneg (s : ℝ → ℝ) (vStall vNeverExceed : ℝ) (W : Plane × ℝ → Plane)
    (hMin : Plane → ℝ) (x₀ : Plane) (z₀ : ℝ) (y : Plane) :
    0 ≤ minAltitudeLoss s vStall vNeverExceed W hMin x₀ z₀ y := by
  rw [minAltitudeLoss_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, hadm⟩; rw [admissibleHeightTraj_def] at hadm; exact hadm.1

/-- At $\bm x_0$ with $h_{\min}(\bm x_0) \le z_0$ and nonempty admissible airspeeds,
$U(\bm x_0) = 0$. -/
theorem minAltitudeLoss_self {x₀ : Plane} {z₀ : ℝ}
    (hne : (allowedAirspeeds s vStall vNeverExceed).Nonempty) (h₀ : hMin x₀ ≤ z₀) :
    minAltitudeLoss s vStall vNeverExceed W hMin x₀ z₀ x₀ = 0 :=
  le_antisymm ((minAltitudeLoss_def _ _ _ _ _ _ _ _).trans_le
    (csInf_le (bddBelow_altitudeLoss_set s vStall vNeverExceed W hMin x₀ z₀ x₀)
      (admissibleHeightTraj_zero_self hne h₀)))
    (minAltitudeLoss_nonneg s vStall vNeverExceed W hMin x₀ z₀ x₀)

/-! ### Static HJB Hamiltonian Reduction and Wind-Triangle Formula -/

private lemma unitCircle_nonempty : Nonempty unitCircle :=
  ⟨⟨vec2 1 0, by simp [mem_unitCircle_iff, norm_vec2]⟩⟩

private lemma norm_inv_smul_mem_unitCircle {v : Plane} (hv : 0 < ‖v‖) : ‖v‖⁻¹ • v ∈ unitCircle := by
  rw [mem_unitCircle_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv.ne']

private lemma norm_pos_smul_unitCircle {r : ℝ} (hr : 0 < r) {u : Plane} (hu : u ∈ unitCircle) :
    ‖r • u‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, (mem_unitCircle_iff u).mp hu, mul_one]

private lemma inner_le_norm_of_mem_unitCircle (p : Plane) {u : Plane} (hu : u ∈ unitCircle) :
    ⟪p, u⟫ ≤ ‖p‖ :=
  (real_inner_le_norm p u).trans_eq (by rw [(mem_unitCircle_iff u).mp hu, mul_one])

private lemma real_sSup_le {S : Set ℝ} {B : ℝ} (h0 : 0 ≤ B) (hS : ∀ x ∈ S, x ≤ B) : sSup S ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa [Real.sSup_empty] using h0
  · exact csSup_le hne hS

private lemma exists_glideRatio_upper_bound (vStall vNeverExceed : ℝ) (W : Plane × ℝ → Plane)
    (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0) (y : Plane) (z : ℝ) :
    ∃ B ≥ 0, ∀ a ∈ allowedGroundSpeeds s vStall vNeverExceed W (y, z),
      glideRatio s W y z a ≤ B := by
  by_cases hNE : 0 < vNeverExceed
  · obtain ⟨m, _, hm, _, hbounds⟩ := exists_sink_rate_bounds hs hneg vStall hNE
    refine ⟨(vNeverExceed + ‖W (y, z)‖) / m,
      div_nonneg (add_nonneg hNE.le (norm_nonneg _)) hm.le, fun a ha ↦ ?_⟩
    rw [glideRatio_def]
    exact div_le_div₀ (add_nonneg hNE.le (norm_nonneg _)) (norm_groundSpeed_le ha le_rfl) hm
      (hbounds _ (mem_allowedGroundSpeeds_iff_sub.mp ha)).2.1
  · exact ⟨0, le_rfl, fun a ha ↦ False.elim (hNE ((norm_nonneg _).trans_lt
      (norm_lt_of_mem_allowedAirspeeds (mem_allowedGroundSpeeds_iff_sub.mp ha))))⟩

/-- Under polar continuity and negativity, the directional glide-ratio set at $(\bm y, z)$ is
bounded above. -/
theorem bddAbove_dirGlideRatio_set (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    (y : Plane) (z : ℝ) (aHat : Plane) :
    BddAbove {v : ℝ | ∃ r > (0 : ℝ), r • aHat ∈ allowedGroundSpeeds s vStall vNeverExceed W (y, z) ∧
      v = glideRatio s W y z (r • aHat)} := by
  obtain ⟨B, _, hB⟩ := exists_glideRatio_upper_bound vStall vNeverExceed W hs hneg y z
  refine ⟨B, ?_⟩; rintro v ⟨r, _, hr_mem, hv⟩; rw [hv]; exact hB (r • aHat) hr_mem

/-- The directional optimal glide ratio `dirGlideRatio` is everywhere nonnegative. -/
theorem dirGlideRatio_nonneg (s : ℝ → ℝ) (vStall vNeverExceed : ℝ) (W : Plane × ℝ → Plane)
    (y : Plane) (z : ℝ) (aHat : Plane) :
    0 ≤ dirGlideRatio s vStall vNeverExceed W y z aHat := by
  rw [dirGlideRatio_def]; refine Real.sSup_nonneg ?_
  rintro v ⟨r, _, _, hv⟩; rw [hv]; exact glideRatio_nonneg s W y z (r • aHat)

private lemma bddAbove_unitCircle_dirGlideRatio_range (vStall vNeverExceed : ℝ)
    (W : Plane × ℝ → Plane) (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    (y : Plane) (z : ℝ) (p : Plane) :
    BddAbove (range fun aHat : unitCircle ↦
      ⟪p, (aHat : Plane)⟫ * dirGlideRatio s vStall vNeverExceed W y z aHat) := by
  obtain ⟨B, hB₀, hB⟩ := exists_glideRatio_upper_bound vStall vNeverExceed W hs hneg y z
  refine ⟨‖p‖ * B, ?_⟩; rintro _ ⟨aHat, rfl⟩
  have hdir_le : dirGlideRatio s vStall vNeverExceed W y z aHat ≤ B := by
    rw [dirGlideRatio_def]; exact real_sSup_le hB₀ fun v ⟨r, _, hm, hv⟩ ↦ hv ▸ hB _ hm
  exact (mul_le_mul_of_nonneg_right (inner_le_norm_of_mem_unitCircle p aHat.2)
    (dirGlideRatio_nonneg s vStall vNeverExceed W y z aHat)).trans
    (mul_le_mul_of_nonneg_left hdir_le (norm_nonneg p))

private lemma bddAbove_inner_altitudeLossVel_image (vStall vNeverExceed : ℝ)
    (W : Plane × ℝ → Plane) (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    (y : Plane) (z : ℝ) (p : Plane) :
    BddAbove ((fun a ↦ ⟪p, altitudeLossVel s W y z a⟫) ''
      allowedGroundSpeeds s vStall vNeverExceed W (y, z)) := by
  obtain ⟨B, _, hB⟩ := exists_glideRatio_upper_bound vStall vNeverExceed W hs hneg y z
  exact ⟨‖p‖ * B, fun _ ⟨a, ha, h⟩ ↦ h ▸ (real_inner_le_norm _ _).trans
    ((norm_altitudeLossVel s W y z a).symm ▸ mul_le_mul_of_nonneg_left (hB a ha) (norm_nonneg p))⟩

private lemma inner_altitudeLossVel_le_dirGlideRatio (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    {y p a : Plane} {z : ℝ} (ha : a ∈ allowedGroundSpeeds s vStall vNeverExceed W (y, z))
    (hpa : 0 < ⟪p, a⟫) :
    ∃ aHat ∈ unitCircle, ⟪p, altitudeLossVel s W y z a⟫ ≤
      ⟪p, aHat⟫ * dirGlideRatio s vStall vNeverExceed W y z aHat := by
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpa
  have hra : ‖a‖ • (‖a‖⁻¹ • a) = a := smul_inv_smul₀ hr.ne' a
  have hle : glideRatio s W y z a ≤ dirGlideRatio s vStall vNeverExceed W y z (‖a‖⁻¹ • a) := by
    rw [dirGlideRatio_def]
    exact le_csSup (bddAbove_dirGlideRatio_set hs hneg y z _)
      ⟨‖a‖, hr, hra.symm ▸ ha, by rw [hra]⟩
  refine ⟨‖a‖⁻¹ • a, norm_inv_smul_mem_unitCircle hr, ?_⟩
  rw [altitudeLossVel_eq_glideRatio_smul, inner_smul_right, mul_comm (glideRatio s W y z a)]
  exact mul_le_mul_of_nonneg_left hle
    (by rw [inner_smul_right]; exact mul_nonneg (inv_nonneg.mpr hr.le) hpa.le)

private lemma iSup_unitCircle_dirGlideRatio_eq_max_sSup (hs : Continuous s)
    (hneg : ∀ v ≥ 0, s v < 0) {y : Plane} {z : ℝ}
    (hne : (allowedGroundSpeeds s vStall vNeverExceed W (y, z)).Nonempty) (p : Plane) :
    (⨆ aHat : unitCircle, ⟪p, (aHat : Plane)⟫ *
        dirGlideRatio s vStall vNeverExceed W y z aHat) =
      max (sSup ((fun a ↦ ⟪p, altitudeLossVel s W y z a⟫) ''
        allowedGroundSpeeds s vStall vNeverExceed W (y, z))) 0 := by
  have : Nonempty unitCircle := unitCircle_nonempty
  have hbdd_S₂ := bddAbove_unitCircle_dirGlideRatio_range vStall vNeverExceed W hs hneg y z p
  have hbdd_S₁ := bddAbove_inner_altitudeLossVel_image vStall vNeverExceed W hs hneg y z p
  have hu₀ : vec2 1 0 ∈ unitCircle := by simp [mem_unitCircle_iff, norm_vec2]
  obtain ⟨u, hu, hpu⟩ : ∃ u ∈ unitCircle, 0 ≤ ⟪p, u⟫ :=
    if h : 0 ≤ ⟪p, vec2 1 0⟫ then ⟨vec2 1 0, hu₀, h⟩
    else ⟨-vec2 1 0, by rw [mem_unitCircle_iff, norm_neg, (mem_unitCircle_iff _).mp hu₀],
      by rw [inner_neg_right]; linarith⟩
  have hM₂_nonneg := (mul_nonneg hpu (dirGlideRatio_nonneg s vStall vNeverExceed W y z u)).trans
    (le_ciSup hbdd_S₂ ⟨u, hu⟩)
  refine le_antisymm (ciSup_le fun aHat ↦ ?_) (max_le (csSup_le (hne.image _) ?_) hM₂_nonneg)
  · by_cases hpa : ⟪p, (aHat : Plane)⟫ ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hpa
        (dirGlideRatio_nonneg s vStall vNeverExceed W y z aHat)).trans (le_max_right _ _)
    · push Not at hpa
      have hdir_le : dirGlideRatio s vStall vNeverExceed W y z aHat ≤
          max (sSup ((fun a ↦ ⟪p, altitudeLossVel s W y z a⟫) ''
            allowedGroundSpeeds s vStall vNeverExceed W (y, z))) 0 / ⟪p, (aHat : Plane)⟫ := by
        rw [dirGlideRatio_def]; refine real_sSup_le (div_nonneg (le_max_right _ _) hpa.le) ?_
        rintro v ⟨r, hr, hr_mem, hv⟩; rw [hv, le_div_iff₀ hpa, mul_comm]
        have hunit : ‖r • (aHat : Plane)‖⁻¹ • (r • (aHat : Plane)) = aHat := by
          rw [norm_pos_smul_unitCircle hr aHat.2, inv_smul_smul₀ hr.ne']
        have hinner_eq : ⟪p, (aHat : Plane)⟫ * glideRatio s W y z (r • (aHat : Plane)) =
            ⟪p, altitudeLossVel s W y z (r • (aHat : Plane))⟫ := by
          rw [altitudeLossVel_eq_glideRatio_smul, hunit, inner_smul_right, mul_comm]
        exact hinner_eq.trans_le
          ((le_csSup hbdd_S₁ ⟨r • (aHat : Plane), hr_mem, rfl⟩).trans (le_max_left _ _))
      exact (mul_le_mul_of_nonneg_left hdir_le hpa.le).trans_eq (mul_div_cancel₀ _ hpa.ne')
  · rintro _ ⟨a, ha, rfl⟩
    by_cases hpa : 0 < ⟪p, a⟫
    · obtain ⟨aHat, haHat, hle⟩ := inner_altitudeLossVel_le_dirGlideRatio hs hneg ha hpa
      exact hle.trans (le_ciSup hbdd_S₂ ⟨aHat, haHat⟩)
    · push Not at hpa
      refine (?_ : ⟪p, altitudeLossVel s W y z a⟫ ≤ 0).trans hM₂_nonneg
      rw [altitudeLossVel_def, inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (abs_nonneg _)) hpa

private lemma sInf_neg_image_eq_neg_sSup {α : Type*} {A : Set α} (hne : A.Nonempty) {f : α → ℝ}
    (hbdd : BddAbove (f '' A)) : sInf ((fun a ↦ -f a) '' A) = -sSup (f '' A) := by
  have ⟨B, hB⟩ := hbdd
  have hbdd_below : BddBelow ((fun a ↦ -f a) '' A) :=
    ⟨-B, fun _ ⟨a, ha, h⟩ ↦ h ▸ neg_le_neg (hB ⟨a, ha, rfl⟩)⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨a, ha, h⟩ ↦
    h ▸ neg_le_neg (le_csSup hbdd ⟨a, ha, rfl⟩))
  rw [le_neg]; refine csSup_le (hne.image f) ?_
  rintro _ ⟨a, ha, rfl⟩; linarith [csInf_le hbdd_below ⟨a, ha, rfl⟩]

/-- Equivalence of the $\mathbb{R}^2$ ground-speed static HJB equation and the $S^1$ directional
static HJB equation for any covector $\bm p$ (such as $\nabla U(\bm y)$) and state $(\bm y, z)$
with nonempty admissible ground speeds. -/
theorem sInf_neg_inner_altitudeLossVel_eq_neg_one_iff (hs : Continuous s)
    (hneg : ∀ v ≥ 0, s v < 0) {y : Plane} {z : ℝ}
    (hne : (allowedGroundSpeeds s vStall vNeverExceed W (y, z)).Nonempty) (p : Plane) :
    sInf ((fun a ↦ ⟪-p, altitudeLossVel s W y z a⟫) ''
        allowedGroundSpeeds s vStall vNeverExceed W (y, z)) = -1 ↔
      (⨆ aHat : unitCircle, ⟪p, (aHat : Plane)⟫ *
          dirGlideRatio s vStall vNeverExceed W y z aHat) = 1 := by
  have hbdd := bddAbove_inner_altitudeLossVel_image vStall vNeverExceed W hs hneg y z p
  have hneg_fn : (fun a ↦ ⟪-p, altitudeLossVel s W y z a⟫) =
      fun a ↦ -⟪p, altitudeLossVel s W y z a⟫ := funext fun _ ↦ inner_neg_left p _
  rw [hneg_fn, sInf_neg_image_eq_neg_sSup hne hbdd,
    iSup_unitCircle_dirGlideRatio_eq_max_sSup hs hneg hne p]
  set M := sSup ((fun a ↦ ⟪p, altitudeLossVel s W y z a⟫) ''
    allowedGroundSpeeds s vStall vNeverExceed W (y, z))
  refine ⟨fun h ↦ by simp [show M = 1 by linarith], fun h ↦ ?_⟩
  rcases max_choice M 0 with hm | hm <;> rw [hm] at h <;> linarith

/-- Constant-horizontal-airspeed wind-triangle formula: when $\|\bm W(\bm x, z)\| < v$ with
$v > 0$ and $s(v) < 0$, for every $\hat{\bm a} \in S^1$ there is a unique $r > 0$ with
$\|r \hat{\bm a} - \bm W(\bm x, z)\| = v$, yielding positive glide ratio
$r / |s(v)| = r / (-s(v))$. -/
theorem constant_airspeed_wind_triangle {x aHat : Plane} {z v : ℝ} (hv : 0 < v) (hsv : s v < 0)
    (hwind : ‖W (x, z)‖ < v) (haHat : aHat ∈ unitCircle) :
    let w := W (x, z)
    let r := ⟪w, aHat⟫ + √(⟪w, aHat⟫ ^ 2 + v ^ 2 - ‖w‖ ^ 2)
    0 < r ∧ ‖r • aHat - w‖ = v ∧ (∀ r' > 0, ‖r' • aHat - w‖ = v → r' = r) ∧
      0 < glideRatio s W x z (r • aHat) ∧ glideRatio s W x z (r • aHat) = r / |s v| ∧
      glideRatio s W x z (r • aHat) = r / (-s v) := by
  intro w r
  have haHat_n : ‖aHat‖ = 1 := (mem_unitCircle_iff aHat).mp haHat
  let D := ⟪w, aHat⟫ ^ 2 + v ^ 2 - ‖w‖ ^ 2
  have hD_gt : ⟪w, aHat⟫ ^ 2 < D := by
    dsimp [D]; linarith [sq_lt_sq' (by linarith [norm_nonneg w]) hwind]
  have hD_pos : 0 < D := (sq_nonneg _).trans_lt hD_gt
  have habs_lt : |⟪w, aHat⟫| < √D :=
    Real.sqrt_sq_eq_abs ⟪w, aHat⟫ ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
  have hr_pos : 0 < r := by dsimp [r]; linarith [(abs_lt.mp habs_lt).1]
  have hnsq (t : ℝ) : ‖t • aHat - w‖ ^ 2 = (t - ⟪w, aHat⟫) ^ 2 + ‖w‖ ^ 2 - ⟪w, aHat⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, haHat_n, mul_one, sq_abs, inner_smul_left,
      real_inner_comm aHat w]; simp only [conj_trivial]; ring
  have hr_eq : ‖r • aHat - w‖ = v := by
    have hsq : ‖r • aHat - w‖ ^ 2 = v ^ 2 := by
      rw [hnsq r, show r - ⟪w, aHat⟫ = √D by dsimp [r, D]; ring, Real.sq_sqrt hD_pos.le]
      dsimp [D]; ring
    nlinarith [norm_nonneg (r • aHat - w)]
  have huniq (r' : ℝ) (hr' : r' > 0) (hreq : ‖r' • aHat - w‖ = v) : r' = r := by
    have hsq : (r' - ⟪w, aHat⟫) ^ 2 = (√D) ^ 2 := by
      rw [Real.sq_sqrt hD_pos.le]; have h1 := congrArg (· ^ 2) hreq; rw [hnsq r'] at h1
      dsimp [D]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg_r
    · dsimp [r, D]; linarith
    · exfalso; linarith [(abs_lt.mp habs_lt).2]
  have hgr : glideRatio s W x z (r • aHat) = r / |s v| := by
    rw [glideRatio_def, norm_pos_smul_unitCircle hr_pos haHat, hr_eq]
  exact ⟨hr_pos, hr_eq, huniq, hgr ▸ div_pos hr_pos (abs_pos.mpr hsv.ne), hgr,
    hgr.trans (by rw [abs_of_neg hsv])⟩

/-! ### Bellman Verification Principle and Optimal Trajectories -/

private lemma dirGlideRatio_congr_alt (hW_indep : ∀ p z₁ z₂, W (p, z₁) = W (p, z₂))
    (p : Plane) (z₁ z₂ : ℝ) (aHat : Plane) :
    dirGlideRatio s vStall vNeverExceed W p z₁ aHat =
      dirGlideRatio s vStall vNeverExceed W p z₂ aHat := by
  rw [dirGlideRatio_def, dirGlideRatio_def]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, mem_allowedGroundSpeeds_iff_sub, glideRatio_def, hW_indep p z₁ z₂]

private lemma ftc_along_admissibleHeightTraj {x₀ y : Plane} {z₀ h_f : ℝ} {x a : ℝ → Plane}
    {U : Plane → ℝ} (hU_reg : ContDiff ℝ 1 U) (hU₀ : U x₀ = 0)
    (hadm : AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a) :
    IntervalIntegrable
      (fun h ↦ ⟪gradient U (x h), altitudeLossVel s W (x h) (z₀ - h) (a h)⟫) volume 0 h_f ∧
      ∫ h in (0 : ℝ)..h_f,
        ⟪gradient U (x h), altitudeLossVel s W (x h) (z₀ - h) (a h)⟫ = U y := by
  rw [admissibleHeightTraj_def] at hadm
  rcases hadm with ⟨hhf, _, hvel_int, hx_eq, hxf, _, _⟩
  let V : ℝ → Plane := fun h ↦ altitudeLossVel s W (x h) (z₀ - h) (a h)
  let γ : ℝ → Plane := fun h ↦ x₀ + ∫ u in (0 : ℝ)..h, V u
  have hγ_eq : ∀ h ∈ Icc 0 h_f, γ h = x h := fun h hh ↦ (hx_eq h hh).symm
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 h_f :=
    (isometry_add_left x₀).absolutelyContinuousOnInterval_comp_iff.mpr
      (hvel_int.absolutelyContinuousOnInterval_intervalIntegral' (c := 0)
        (by rw [uIcc_of_le hhf]; exact ⟨le_rfl, hhf⟩))
  have hV_d : ∀ᵐ h, h ∈ uIoc 0 h_f → HasDerivAt γ (V h) h := by
    filter_upwards [hvel_int.ae_hasDerivAt_integral] with h hh hmem
    exact (hh (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add x₀
  have hftc := hγ_ac.integral_fderiv_apply_eq_sub hV_d hU_reg
  rw [hγ_eq h_f ⟨hhf, le_rfl⟩, hxf, show γ 0 = x₀ by simp [γ], hU₀, sub_zero] at hftc
  have hdf_c : ContinuousOn (fun h ↦ fderiv ℝ U (x h)) (Icc 0 h_f) :=
    (hU_reg.continuous_fderiv one_ne_zero).comp_continuousOn
      (continuousOn_of_eq_base_add_integral hhf hvel_int hx_eq)
  obtain ⟨BG, hBG⟩ := isCompact_Icc.exists_bound_of_continuousOn hdf_c
  have hint : IntervalIntegrable (fun h ↦ ⟪gradient U (x h), V h⟫) volume 0 h_f := by
    simp_rw [inner_gradient_left]; rw [intervalIntegrable_iff_integrableOn_Icc_of_le hhf]
    have hvI := (intervalIntegrable_iff_integrableOn_Icc_of_le hhf).mp hvel_int
    refine Integrable.mono' (hvI.norm.const_mul (max BG 0))
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hdf_c.aestronglyMeasurable measurableSet_Icc).prodMk hvI.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with h hh
    exact ((fderiv ℝ U (x h)).le_opNorm (V h)).trans
      (mul_le_mul_of_nonneg_right ((hBG h hh).trans (le_max_left BG 0)) (norm_nonneg _))
  refine ⟨hint, hftc ▸ intervalIntegral.integral_congr_ae ?_⟩
  filter_upwards with h hh
  rw [uIoc_of_le hhf] at hh; rw [inner_gradient_left, hγ_eq h ⟨hh.1.le, hh.2⟩]

section BellmanVerification

variable {x₀ y : Plane} {z₀ h_f : ℝ} {x a : ℝ → Plane} {U : Plane → ℝ}
  (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
  (hW_indep : ∀ p z₁ z₂, W (p, z₁) = W (p, z₂)) (hU_reg : ContDiff ℝ 1 U) (hU₀ : U x₀ = 0)
  (hHJB : ∀ p, ∀ aHat ∈ unitCircle,
    ⟪gradient U p, aHat⟫ * dirGlideRatio s vStall vNeverExceed W p (z₀ - U p) aHat ≤ 1)

include hs hneg hW_indep hU_reg hU₀ hHJB

/-- Bellman verification inequality: under altitude-independent wind, any $C^1$ HJB subsolution
$U$ with $U(\bm x_0) = 0$ satisfies $U(\bm y) \le h_f$ for every admissible trajectory reaching
$\bm y$. -/
theorem admissibleHeightTraj_le_of_hjb_le
    (hadm : AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a) : U y ≤ h_f := by
  obtain ⟨hint, hftc⟩ := ftc_along_admissibleHeightTraj hU_reg hU₀ hadm
  rw [admissibleHeightTraj_def] at hadm; rcases hadm with ⟨hhf, _, _, _, _, _, hctrl⟩
  rw [← hftc]
  refine (intervalIntegral.integral_mono_on hhf hint
    (intervalIntegrable_const (c := (1 : ℝ))) fun h hh ↦ ?_).trans_eq (by simp)
  by_cases hpa : 0 < ⟪gradient U (x h), a h⟫
  · obtain ⟨aHat, haHat, hle⟩ := inner_altitudeLossVel_le_dirGlideRatio hs hneg (hctrl h hh) hpa
    rw [dirGlideRatio_congr_alt hW_indep (x h) (z₀ - h) (z₀ - U (x h)) aHat] at hle
    exact hle.trans (hHJB (x h) aHat haHat)
  · push Not at hpa
    refine (?_ : ⟪gradient U (x h), altitudeLossVel s W (x h) (z₀ - h) (a h)⟫ ≤ 0).trans zero_le_one
    rw [altitudeLossVel_def, inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (abs_nonneg _)) hpa

/-- Bellman lower bound on `minAltitudeLoss`: under altitude-independent wind, every $C^1$ HJB
subsolution $U$ with $U(\bm x_0) = 0$ satisfies $U(\bm y) \le \mathrm{minAltitudeLoss}(\bm y)$ on
the gliding reachable region. -/
theorem le_minAltitudeLoss_of_hjb_le
    (hy : y ∈ glidingReachableRegion s vStall vNeverExceed W hMin x₀ z₀) :
    U y ≤ minAltitudeLoss s vStall vNeverExceed W hMin x₀ z₀ y := by
  rcases mem_glidingReachableRegion_iff.mp hy with ⟨h_f, x, a, hadm⟩
  rw [minAltitudeLoss_def]
  exact le_csInf ⟨h_f, x, a, hadm⟩ fun _ ⟨_, _, hadm'⟩ ↦
    admissibleHeightTraj_le_of_hjb_le hs hneg hW_indep hU_reg hU₀ hHJB hadm'

/-- Optimality of trajectories satisfying the HJB alignment identity a.e. on $[0, h_f]$. -/
theorem eq_minAltitudeLoss_of_ae_inner_gradient_eq_one
    (hadm : AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a)
    (halign : ∀ᵐ h ∂volume.restrict (Icc 0 h_f),
      ⟪gradient U (x h), altitudeLossVel s W (x h) (z₀ - h) (a h)⟫ = 1) :
    h_f = U y ∧ minAltitudeLoss s vStall vNeverExceed W hMin x₀ z₀ y = U y := by
  have hhf : 0 ≤ h_f := by rw [admissibleHeightTraj_def] at hadm; exact hadm.1
  obtain ⟨_, hftc⟩ := ftc_along_admissibleHeightTraj hU_reg hU₀ hadm
  rw [ae_restrict_iff' measurableSet_Icc] at halign
  have hcongr : ∫ h in (0 : ℝ)..h_f,
      ⟪gradient U (x h), altitudeLossVel s W (x h) (z₀ - h) (a h)⟫ =
      ∫ _ in (0 : ℝ)..h_f, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [halign] with h hh hm; rw [uIoc_of_le hhf] at hm; exact hh ⟨hm.1.le, hm.2⟩
  have hhf_eq : h_f = U y := by
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hftc
    exact hftc
  refine ⟨hhf_eq, le_antisymm ?_ (le_minAltitudeLoss_of_hjb_le hs hneg hW_indep hU_reg hU₀ hHJB
    (mem_glidingReachableRegion_iff.mpr ⟨h_f, x, a, hadm⟩))⟩
  exact ((minAltitudeLoss_def _ _ _ _ _ _ _ _).trans_le
    (csInf_le (bddBelow_altitudeLoss_set s vStall vNeverExceed W hMin x₀ z₀ y)
      ⟨x, a, hadm⟩)).trans_eq hhf_eq

/-- Optimality of feedback trajectories aligned with `IsGRRPOptimalDir` almost everywhere on
$[0, h_f]$. -/
theorem eq_minAltitudeLoss_of_ae_isGRRPOptimalDir
    (hadm : AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a)
    (hopt : ∀ᵐ h ∂volume.restrict (Icc 0 h_f),
      (⨆ aHat : unitCircle, ⟪gradient U (x h), (aHat : Plane)⟫ *
          dirGlideRatio s vStall vNeverExceed W (x h) (z₀ - U (x h)) aHat) = 1 ∧
        IsGRRPOptimalDir (dirGlideRatio s vStall vNeverExceed W) z₀ U (x h) (‖a h‖⁻¹ • a h) ∧
        glideRatio s W (x h) (z₀ - h) (a h) =
          dirGlideRatio s vStall vNeverExceed W (x h) (z₀ - h) (‖a h‖⁻¹ • a h)) :
    h_f = U y ∧ minAltitudeLoss s vStall vNeverExceed W hMin x₀ z₀ y = U y := by
  have : Nonempty unitCircle := unitCircle_nonempty
  refine eq_minAltitudeLoss_of_ae_inner_gradient_eq_one hs hneg hW_indep hU_reg hU₀ hHJB hadm ?_
  filter_upwards [hopt] with h ⟨heq, hdir, hgl⟩
  rcases isGRRPOptimalDir_iff.mp hdir with ⟨haHat_m, hmax⟩
  have hbdd := bddAbove_unitCircle_dirGlideRatio_range vStall vNeverExceed W
    hs hneg (x h) (z₀ - U (x h)) (gradient U (x h))
  rw [altitudeLossVel_eq_glideRatio_smul, inner_smul_right, hgl,
    dirGlideRatio_congr_alt hW_indep (x h) (z₀ - h) (z₀ - U (x h)) (‖a h‖⁻¹ • a h), mul_comm]
  exact (le_antisymm (le_ciSup hbdd ⟨‖a h‖⁻¹ • a h, haHat_m⟩) (ciSup_le fun u ↦ hmax u u.2)).trans
    heq

end BellmanVerification

/-! ### Zero-Wind Front Propagation and Eikonal Equation -/

/-- Constant isotropic glide ratio
$g = \sup_{V_{\mathrm{S}} < \sqrt{r^2 + s(r)^2} < V_{\mathrm{NE}},\, r > 0} r / |s(r)|$ for
$\bm W = 0$. -/
noncomputable def windlessGlideRatio (s : ℝ → ℝ) (vStall vNeverExceed : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ r > (0 : ℝ), vStall < √(r ^ 2 + (s r) ^ 2) ∧
    √(r ^ 2 + (s r) ^ 2) < vNeverExceed ∧ v = r / |s r|}

/-- Unfolding identity for `windlessGlideRatio`. -/
theorem windlessGlideRatio_def (s : ℝ → ℝ) (vStall vNeverExceed : ℝ) :
    windlessGlideRatio s vStall vNeverExceed =
      sSup {v : ℝ | ∃ r > (0 : ℝ), vStall < √(r ^ 2 + (s r) ^ 2) ∧
        √(r ^ 2 + (s r) ^ 2) < vNeverExceed ∧ v = r / |s r|} := by rfl

/-- Under zero wind ($\bm W = 0$), `dirGlideRatio` equals `windlessGlideRatio` on $S^1$. -/
theorem dirGlideRatio_zero_wind (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
    (y : Plane) (z : ℝ) {aHat : Plane} (haHat : aHat ∈ unitCircle) :
    dirGlideRatio s vStall vNeverExceed 0 y z aHat =
      windlessGlideRatio s vStall vNeverExceed := by
  rw [dirGlideRatio_def, windlessGlideRatio_def]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, mem_allowedGroundSpeeds_iff, Pi.zero_apply, sub_zero,
    norm_airspeedVec, glideRatio_def]
  refine ⟨fun ⟨r, hr, ⟨hlo, hhi⟩, hv⟩ ↦ ?_, fun ⟨r, hr, hlo, hhi, hv⟩ ↦ ?_⟩ <;>
    (have hnr := norm_pos_smul_unitCircle hr haHat
     first | (rw [hnr] at hlo hhi hv; exact ⟨r, hr, hlo, hhi, hv⟩)
           | exact ⟨r, hr, by rw [hnr]; exact ⟨hlo, hhi⟩, by rw [hnr]; exact hv⟩)

/-- When `allowedAirspeeds` is nonempty and $s < 0$ is continuous on $[0, \infty)$,
`windlessGlideRatio` is strictly positive. -/
theorem windlessGlideRatio_pos (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    (hne : (allowedAirspeeds s vStall vNeverExceed).Nonempty) :
    0 < windlessGlideRatio s vStall vNeverExceed := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨r, hr, hrm⟩ : ∃ r > 0,
      vStall < √(r ^ 2 + (s r) ^ 2) ∧ √(r ^ 2 + (s r) ^ 2) < vNeverExceed := by
    by_cases ha0 : a₀ = 0
    · subst ha0; rw [mem_allowedAirspeeds_iff, norm_airspeedVec, norm_zero] at ha₀
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_Ioo.preimage (Real.continuous_sqrt.comp ((continuous_id.pow 2).add (hs.pow 2))))
        0 ha₀
      refine ⟨δ / 2, half_pos hδ, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
    · exact ⟨‖a₀‖, norm_pos_iff.mpr ha0,
        by simpa [norm_airspeedVec] using (mem_allowedAirspeeds_iff.mp ha₀)⟩
  have hu₀ : vec2 1 0 ∈ unitCircle := by simp [mem_unitCircle_iff, norm_vec2]
  rw [← dirGlideRatio_zero_wind s vStall vNeverExceed 0 0 hu₀, dirGlideRatio_def]
  have hnorm := norm_pos_smul_unitCircle hr hu₀
  have hadm_r : r • vec2 1 0 ∈ allowedGroundSpeeds s vStall vNeverExceed 0 (0, 0) := by
    rwa [mem_allowedGroundSpeeds_iff, Pi.zero_apply, sub_zero, norm_airspeedVec, hnorm]
  exact (div_pos hr (abs_pos.mpr (hneg r hr.le).ne) : 0 < r / |s r|).trans_le
    (le_csSup (bddAbove_dirGlideRatio_set (vStall := vStall) (vNeverExceed := vNeverExceed)
      (W := 0) hs hneg 0 0 (vec2 1 0))
      ⟨r, hr, hadm_r, by rw [glideRatio_def, Pi.zero_apply, sub_zero, hnorm]⟩)

/-- Dual-norm identity on $S^1 \subset \mathbb{R}^2$:
$\sup_{\hat{\bm a} \in S^1} \langle \bm p, \hat{\bm a}\rangle = \|\bm p\|$. -/
theorem iSup_unitCircle_inner_eq_norm (p : Plane) :
    (⨆ aHat : unitCircle, ⟪p, (aHat : Plane)⟫) = ‖p‖ := by
  have : Nonempty unitCircle := unitCircle_nonempty
  have hbdd : BddAbove (range fun aHat : unitCircle ↦ ⟪p, (aHat : Plane)⟫) :=
    ⟨‖p‖, fun _ ⟨aHat, h⟩ ↦ h ▸ inner_le_norm_of_mem_unitCircle p aHat.2⟩
  refine le_antisymm (ciSup_le fun aHat ↦ inner_le_norm_of_mem_unitCircle p aHat.2) ?_
  by_cases hp : p = 0
  · subst hp; simp
  · have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hin : ⟪p, ‖p‖⁻¹ • p⟫ = ‖p‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    exact hin ▸ le_ciSup hbdd ⟨‖p‖⁻¹ • p, norm_inv_smul_mem_unitCircle hpos⟩

private lemma iSup_mul_nonneg_const {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hbdd : BddAbove (range f)) {c : ℝ} (hc : 0 ≤ c) : (⨆ i, f i * c) = (⨆ i, f i) * c := by
  have ⟨B, hB⟩ := hbdd
  have hbm : BddAbove (range fun i ↦ f i * c) :=
    ⟨B * c, fun _ ⟨i, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_right (hB ⟨i, rfl⟩) hc⟩
  refine le_antisymm (ciSup_le fun i ↦ mul_le_mul_of_nonneg_right (le_ciSup hbdd i) hc) ?_
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp
  · rw [← le_div_iff₀ hcp]; exact ciSup_le fun i ↦ (le_div_iff₀ hcp).mpr (le_ciSup hbm i)

/-- When the directional glide ratio equals $g > 0$ on $S^1$, `IsGRRPHJBSolution` is equivalent to
the initial condition $U(\bm x_0) = 0$, the stationary eikonal equation
`NumericalAnalysis.IsStationaryEikonalOn (fun _ ↦ gConst) U (Ω \ {x₀})`, and the obstacle
constraint $h_{\min} \le z_0 - U$ on $\Omega$. -/
theorem isGRRPHJBSolution_const_iff_isStationaryEikonalOn
    {g : Plane → ℝ → Plane → ℝ} {gConst : ℝ} (hgConst : 0 < gConst)
    (hg : ∀ y z, ∀ aHat ∈ unitCircle, g y z aHat = gConst)
    (hMin : Plane → ℝ) (x₀ : Plane) (z₀ : ℝ) (Ω : Set Plane) (U : Plane → ℝ) :
    IsGRRPHJBSolution g hMin x₀ z₀ Ω U ↔
      U x₀ = 0 ∧ NumericalAnalysis.IsStationaryEikonalOn (fun _ ↦ gConst) U (Ω \ {x₀}) ∧
        ∀ y ∈ Ω, hMin y ≤ z₀ - U y := by
  have : Nonempty unitCircle := unitCircle_nonempty
  rw [isGRRPHJBSolution_def, NumericalAnalysis.isStationaryEikonalOn_iff]
  have hpde (y : Plane) :
      (⨆ aHat : unitCircle, ⟪gradient U y, (aHat : Plane)⟫ * g y (z₀ - U y) aHat) = 1 ↔
        ‖gradient U y‖ = 1 / gConst := by
    have hcongr : (fun aHat : unitCircle ↦ ⟪gradient U y, (aHat : Plane)⟫ * g y (z₀ - U y) aHat) =
        fun aHat : unitCircle ↦ ⟪gradient U y, (aHat : Plane)⟫ * gConst :=
      funext fun aHat ↦ by rw [hg y (z₀ - U y) aHat aHat.2]
    have hbdd : BddAbove (range fun aHat : unitCircle ↦ ⟪gradient U y, (aHat : Plane)⟫) :=
      ⟨‖gradient U y‖, fun _ ⟨aHat, h⟩ ↦ h ▸ inner_le_norm_of_mem_unitCircle _ aHat.2⟩
    rw [hcongr, iSup_mul_nonneg_const hbdd hgConst.le, iSup_unitCircle_inner_eq_norm,
      eq_div_iff hgConst.ne']
  exact ⟨fun ⟨h0, hh, hp⟩ ↦ ⟨h0, fun y hy ↦ ⟨(hp y hy).1, (hpde y).mp (hp y hy).2⟩, hh⟩,
    fun ⟨h0, hp, hh⟩ ↦ ⟨h0, hh, fun y hy ↦ ⟨(hp y hy).1, (hpde y).mpr (hp y hy).2⟩⟩⟩

/-- Windless eikonal front-propagation reduction: for zero wind ($\bm W = 0$), continuous negative
polar $s$, and nonempty admissible airspeeds, `IsGRRPHJBSolution` is equivalent to $U(\bm x_0) = 0$,
`NumericalAnalysis.IsStationaryEikonalOn` with speed `windlessGlideRatio s vStall vNeverExceed`,
and the obstacle constraint on $\Omega$. -/
theorem isGRRPHJBSolution_zero_wind_iff (hs : Continuous s) (hneg : ∀ v ≥ 0, s v < 0)
    (hne : (allowedAirspeeds s vStall vNeverExceed).Nonempty)
    (hMin : Plane → ℝ) (x₀ : Plane) (z₀ : ℝ) (Ω : Set Plane) (U : Plane → ℝ) :
    IsGRRPHJBSolution (dirGlideRatio s vStall vNeverExceed 0) hMin x₀ z₀ Ω U ↔
      U x₀ = 0 ∧
        NumericalAnalysis.IsStationaryEikonalOn
          (fun _ ↦ windlessGlideRatio s vStall vNeverExceed) U (Ω \ {x₀}) ∧
        ∀ y ∈ Ω, hMin y ≤ z₀ - U y :=
  isGRRPHJBSolution_const_iff_isStationaryEikonalOn (windlessGlideRatio_pos hs hneg hne)
    (fun y z _ haHat ↦ dirGlideRatio_zero_wind s vStall vNeverExceed y z haHat) hMin x₀ z₀ Ω U

end Papers.arxiv_2407_18056
