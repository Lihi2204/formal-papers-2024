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

public import Papers.arxiv_2401_00567.HardyFatou
public import Papers.arxiv_2401_00567.LrErgodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Shared Circle Transport and Hardy Boundary Helpers (`arXiv:2401.00567`, §3)

Provides the measure-preserving circle transport between `(circleMeasure, circleRot α)` on `ℝ`
and `(volume, rotU α)` on `UnitAddCircle`, together with `UnitAddCircle` arc-distance and
convergent-separation bounds, Hardy zero-evaluation invariance
(`hardy_eval_zero_invariant_of_tendstoLr`), and membership $(1 - z)^{-1} \in H^{\alpha}(\mathbb{D})$
($0 < \alpha < 1$).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_00567

section CircleTransportBridge

/-- Quotient projection $\mathbb{R} \to \mathbb{R}/\mathbb{Z}$ scaled by $(2\pi)^{-1}$. -/
@[expose] noncomputable def toU (t : ℝ) : UnitAddCircle :=
  ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- Fundamental-domain lift $\mathbb{R}/\mathbb{Z} \to (0, 2\pi]$. -/
@[expose] noncomputable def fromU (s : UnitAddCircle) : ℝ :=
  2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 s : ℝ)

/-- Circle rotation by $\alpha$ on `UnitAddCircle`. -/
@[expose] def rotU (α : ℝ) (s : UnitAddCircle) : UnitAddCircle :=
  s + (α : UnitAddCircle)

theorem toU_def (t : ℝ) : toU t = ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) := rfl

theorem fromU_def (s : UnitAddCircle) :
    fromU s = 2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) 0 s : ℝ) := rfl

theorem rotU_def (α : ℝ) (s : UnitAddCircle) : rotU α s = s + (α : UnitAddCircle) := rfl

theorem continuous_toU : Continuous toU :=
  (AddCircle.continuous_mk' _).comp (continuous_id.div_const _)

theorem measurable_toU : Measurable toU := continuous_toU.measurable

theorem measurable_fromU : Measurable fromU :=
  measurable_const.mul
    (continuous_subtype_val.measurable.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable)

theorem toU_periodic : Function.Periodic toU (2 * Real.pi) := fun t ↦ by
  dsimp [toU]
  rw [add_div, div_self Real.two_pi_pos.ne', AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem toU_fromU (s : UnitAddCircle) : toU (fromU s) = s := by
  dsimp [toU, fromU]
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', AddCircle.coe_equivIoc]

theorem fromU_toU_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)) :
    fromU (toU t) = t := by
  dsimp [fromU, toU]
  have ht1 : t / (2 * Real.pi) ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
    rw [Set.mem_Ioc] at ht ⊢
    refine ⟨div_pos ht.1 Real.two_pi_pos, ?_⟩
    rw [zero_add]; exact (div_le_one Real.two_pi_pos).mpr ht.2
  have heq : (AddCircle.equivIoc (1 : ℝ) 0 ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℝ) =
      t / (2 * Real.pi) :=
    congrArg Subtype.val (AddCircle.equivIoc_coe_eq ht1)
  rw [heq, mul_div_cancel₀ _ Real.two_pi_pos.ne']

theorem ae_fromU_toU : ∀ᵐ (t : ℝ) ∂circleMeasure, fromU (toU t) = t := by
  rw [ae_iff, circleMeasure_eq_zero_iff]
  have hemp : {t : ℝ | ¬ fromU (toU t) = t} ∩ Set.Ioc 0 (2 * Real.pi) = ∅ := by
    ext t
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 ↦ h1 (fromU_toU_of_mem_Ioc h2)
  rw [hemp, measure_empty]

theorem measurePreserving_toU : MeasurePreserving toU circleMeasure volume := by
  have hlin : MeasurePreserving (fun t : ℝ ↦ t / (2 * Real.pi))
      circleMeasure (volume.restrict (Set.Ioc 0 (0 + 1))) := by
    refine ⟨measurable_id.div_const _, ?_⟩
    ext s hs
    have hmeas_div : Measurable (fun t : ℝ ↦ t / (2 * Real.pi)) := measurable_id.div_const _
    rw [Measure.map_apply hmeas_div hs, circleMeasure_def, smul_apply,
      Measure.restrict_apply (hs.preimage hmeas_div), Measure.restrict_apply hs, smul_eq_mul]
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

theorem measurePreserving_fromU : MeasurePreserving fromU volume circleMeasure := by
  refine ⟨measurable_fromU, ?_⟩
  rw [← measurePreserving_toU.map_eq, Measure.map_map measurable_fromU measurable_toU]
  have hae : fromU ∘ toU =ᵐ[circleMeasure] id := ae_fromU_toU
  rw [Measure.map_congr hae, Measure.map_id]

theorem toCircle_toU (t : ℝ) :
    (AddCircle.toCircle (toU t) : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
  dsimp [toU]
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  congr 1; push_cast; field_simp [Real.two_pi_pos.ne']

theorem toCircle_fromU (s : UnitAddCircle) :
    Complex.exp ((fromU s : ℂ) * Complex.I) = (AddCircle.toCircle s : ℂ) := by
  rw [← toCircle_toU, toU_fromU]

theorem toU_circleRot (α t : ℝ) : toU (circleRot α t) = rotU α (toU t) := by
  obtain ⟨m, hm⟩ := exists_circleRot_eq_add_zsmul α t
  have hm0 : ((m : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp⟩
  dsimp [toU, rotU]
  rw [hm, add_div, add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
    mul_div_cancel_right₀ _ Real.two_pi_pos.ne', AddCircle.coe_add, AddCircle.coe_add, hm0,
    add_zero]

theorem circleRot_eq_fromU_rotU_toU (α t : ℝ) : circleRot α t = fromU (rotU α (toU t)) := by
  rw [← toU_circleRot α t, fromU_toU_of_mem_Ioc (circleRot_mem_Ioc α t)]

theorem circleRot_fromU (α : ℝ) (s : UnitAddCircle) :
    circleRot α (fromU s) = fromU (rotU α s) := by
  rw [circleRot_eq_fromU_rotU_toU, toU_fromU]

theorem toU_circleRot_iterate (α : ℝ) (k : ℕ) (t : ℝ) :
    toU ((circleRot α)^[k] t) = (rotU α)^[k] (toU t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toU_circleRot, ih]

theorem rotU_iterate_apply (α : ℝ) (k : ℕ) (s : UnitAddCircle) :
    (rotU α)^[k] s = s + ((k : ℝ) * α : ℝ) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; dsimp [rotU]
      rw [add_assoc, ← AddCircle.coe_add]; congr 2; push_cast; ring

theorem periodic_comp_fromU_toU {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f (2 * Real.pi)) (t : ℝ) : f (fromU (toU t)) = f t := by
  have h0 : (((fromU (toU t) - t) / (2 * Real.pi) : ℝ) : UnitAddCircle) = 0 := by
    rw [sub_div, AddCircle.coe_sub, show ((fromU (toU t) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      toU (fromU (toU t)) from rfl, toU_fromU, show ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      toU t from rfl, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  have heq : fromU (toU t) = t + (m : ℤ) • (2 * Real.pi) := by
    have hmul := congrArg (· * (2 * Real.pi)) hm
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul
    rw [zsmul_eq_mul] at hmul ⊢
    linarith
  rw [heq]
  exact hf.zsmul m t

theorem periodic_koopman_circleRot {E : Type*} {f : ℝ → E}
    (_hf : Function.Periodic f (2 * Real.pi)) (α : ℝ) :
    Function.Periodic (koopman (circleRot α) f) (2 * Real.pi) := fun t ↦ by
  simp only [koopman_apply, circleRot_periodic α t]

theorem periodic_koopman_circleRot_iterate {E : Type*} {f : ℝ → E}
    (hf : Function.Periodic f (2 * Real.pi)) (α : ℝ) (k : ℕ) :
    Function.Periodic ((koopman (circleRot α))^[k] f) (2 * Real.pi) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact periodic_koopman_circleRot ih α

theorem lrDist_koopman_circleRot {E : Type*} [NormedAddCommGroup E] (α r : ℝ)
    {f g : ℝ → E} (hf : Function.Periodic f (2 * Real.pi))
    (hg : Function.Periodic g (2 * Real.pi)) :
    lrDist circleMeasure r (koopman (circleRot α) f) (koopman (circleRot α) g) =
      lrDist circleMeasure r f g := by
  simp only [lrDist_apply, koopman_apply, periodic_comp_circleRot hf α,
    periodic_comp_circleRot hg α]
  have hper : Function.Periodic (fun t : ℝ ↦ ‖f t - g t‖ ^ r) (2 * Real.pi) := fun t ↦ by
    dsimp only; rw [hf t, hg t]
  exact integral_circleMeasure_add_const_of_periodic hper (2 * Real.pi * α)

theorem measurePreserving_rotU (α : ℝ) : MeasurePreserving (rotU α) volume volume := by
  have h := measurePreserving_add_right (volume : Measure UnitAddCircle) (α : UnitAddCircle)
  rwa [show (fun x : UnitAddCircle ↦ x + (α : UnitAddCircle)) = rotU α from rfl] at h

theorem ergodic_rotU_of_irrational {α : ℝ} (hα : Irrational α) : Ergodic (rotU α) volume := by
  have hord : addOrderOf (α : UnitAddCircle) = 0 := by
    rw [addOrderOf_eq_zero_iff]
    intro hfin
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
    obtain ⟨n, hn0, heq⟩ := hfin
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at heq
    obtain ⟨m, hm⟩ := heq
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hm
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    exact hα ⟨(m : ℚ) / (n : ℚ), by push_cast; exact (div_eq_iff hn_ne).mpr (by linarith)⟩
  have hErg : Ergodic (fun x : UnitAddCircle ↦ x + (α : UnitAddCircle)) volume :=
    AddCircle.ergodic_add_right.mpr hord
  rwa [show (fun x : UnitAddCircle ↦ x + (α : UnitAddCircle)) = rotU α from rfl] at hErg

theorem measurePreserving_circleRot (α : ℝ) :
    MeasurePreserving (circleRot α) circleMeasure circleMeasure :=
  measurePreserving_fromU.of_semiconj (measurePreserving_rotU α)
    (fun s ↦ (circleRot_fromU α s).symm) (measurable_circleRot α)

theorem ergodic_circleRot_of_irrational {α : ℝ} (hα : Irrational α) :
    Ergodic (circleRot α) circleMeasure :=
  measurePreserving_fromU.ergodic_of_ergodic_semiconj (ergodic_rotU_of_irrational hα)
    (measurable_circleRot α) (fun s ↦ (circleRot_fromU α s).symm)

theorem ae_koopman_circleRot_congr {E : Type*} {α : ℝ} {f g : ℝ → E}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hfg : f =ᵐ[circleMeasure] g) (k : ℕ) :
    (koopman (circleRot α))^[k] f =ᵐ[circleMeasure] (koopman (circleRot α))^[k] g := by
  have hp : ∀ t : ℝ, (f (t + 2 * Real.pi) = g (t + 2 * Real.pi)) ↔ (f t = g t) := fun t ↦ by
    rw [hf t, hg t]
  filter_upwards [ae_circleMeasure_add_const_of_periodic hp hfg (k * (2 * Real.pi * α))] with t ht
  rw [periodic_koopman_circleRot_iterate_eval hf α k t,
    periodic_koopman_circleRot_iterate_eval hg α k t]
  exact ht

theorem ae_pullback_toU {p : UnitAddCircle → Prop}
    (hp : ∀ᵐ s : UnitAddCircle ∂volume, p s) :
    ∀ᵐ t : ℝ ∂circleMeasure, p (toU t) := by
  let badU : Set UnitAddCircle := {s | ¬ p s}
  let N : Set UnitAddCircle := toMeasurable volume badU
  have hN_m : MeasurableSet N := measurableSet_toMeasurable volume badU
  have hpre_zero : circleMeasure (toU ⁻¹' N) = 0 := by
    rw [measurePreserving_toU.measure_preimage hN_m.nullMeasurableSet,
      measure_toMeasurable badU, ae_iff.mp hp]
  rw [ae_iff]
  exact measure_mono_null (fun _ ht ↦ subset_toMeasurable volume badU ht) hpre_zero

theorem memLr_cesaroAvg_circleHardy {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (α : ℝ) {f : ℝ → ℂ} (hf : MemCircleHardy r f) (hf_per : Function.Periodic f (2 * Real.pi))
    (N : ℕ) : MemLr circleMeasure r (cesaroAvg (circleRot α) N f) := by
  have hiter : ∀ k : ℕ, MemLr circleMeasure r ((koopman (circleRot α))^[k] f) := fun k ↦ by
    have hk_h : MemCircleHardy r ((koopman (circleRot α))^[k] f) := by
      induction k with
      | zero => exact hf
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact memCircleHardy_koopman ih (periodic_koopman_circleRot_iterate hf_per α k) α
    exact hardy_radial_memLr hr0 hk_h.choose_spec.1 hk_h.choose_spec.2.1 hk_h.choose_spec.2.2
  have hsum : MemLr circleMeasure r (fun t ↦ ∑ k ∈ Finset.range N,
      (koopman (circleRot α))^[k] f t) := by
    induction N with
    | zero => exact memLr_zero circleMeasure hr0
    | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add hr0 hr1 (hiter N)
  exact hsum.smul ((N : ℝ)⁻¹)

end CircleTransportBridge

section CircleDistanceAndDiophantine

/-- Canonical signed coordinate in `[-1/2, 1/2)` for a point on `UnitAddCircle`. -/
noncomputable def uCoord (s : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) s : ℝ)

/-- Distance to `0` on `UnitAddCircle` induced by `uCoord`, given by `|uCoord s|`. -/
noncomputable def uDist (s : UnitAddCircle) : ℝ :=
  |uCoord s|

theorem measurable_uCoord : Measurable uCoord :=
  continuous_subtype_val.measurable.comp
    (AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2))).measurable

theorem uCoord_mem (s : UnitAddCircle) : uCoord s ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) := by
  simpa only [uCoord, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
    (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) s).2

theorem coe_uCoord (s : UnitAddCircle) : (uCoord s : UnitAddCircle) = s :=
  AddCircle.coe_equivIco (a := -(1 / 2)) (y := s)

theorem uDist_le_half (s : UnitAddCircle) : uDist s ≤ 1 / 2 :=
  abs_le.mpr ⟨(uCoord_mem s).1, (uCoord_mem s).2.le⟩

theorem norm_one_sub_toCircle_eq (s : UnitAddCircle) :
    ‖1 - (AddCircle.toCircle s : ℂ)‖ = 2 * |Real.sin (Real.pi * uCoord s)| := by
  set u : ℝ := uCoord s
  have hto : (AddCircle.toCircle s : ℂ) = Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I) := by
    rw [← coe_uCoord s, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  rw [hto]
  have hsq : ‖1 - Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.sin (Real.pi * u)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos (2 * Real.pi * u) = 1 - 2 * (Real.sin (Real.pi * u)) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * u)
      rw [show 2 * (Real.pi * u) = 2 * Real.pi * u by ring] at h
      linarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    calc (1 - Real.cos (2 * Real.pi * u)) * (1 - Real.cos (2 * Real.pi * u)) +
          (-Real.sin (2 * Real.pi * u)) * (-Real.sin (2 * Real.pi * u))
        = 2 * (1 - Real.cos (2 * Real.pi * u)) := by nlinarith
      _ = 4 * (Real.sin (Real.pi * u)) ^ 2 := by rw [hcos]; ring
      _ = (2 * |Real.sin (Real.pi * u)|) ^ 2 := by rw [mul_pow, sq_abs]; ring
  exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp hsq

theorem four_mul_uDist_le_norm (s : UnitAddCircle) :
    4 * uDist s ≤ ‖1 - (AddCircle.toCircle s : ℂ)‖ := by
  rw [norm_one_sub_toCircle_eq, uDist]
  have habs_pi : |Real.pi * uCoord s| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [uDist_le_half s, show |uCoord s| = uDist s from rfl, Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin habs_pi
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2 / Real.pi * (Real.pi * |uCoord s|) = 2 * |uCoord s| by
      field_simp [Real.pi_pos.ne']] at hsin
  linarith

theorem norm_one_sub_toCircle_le (s : UnitAddCircle) :
    ‖1 - (AddCircle.toCircle s : ℂ)‖ ≤ 2 * Real.pi * uDist s := by
  rw [norm_one_sub_toCircle_eq, uDist]
  have hsin : |Real.sin (Real.pi * uCoord s)| ≤ Real.pi * |uCoord s| := by
    simpa [abs_mul, abs_of_pos Real.pi_pos] using Real.abs_sin_le_abs (x := Real.pi * uCoord s)
  linarith

theorem volume_uDist_lt_le (η : ℝ) :
    volume {s : UnitAddCircle | uDist s < η} ≤ ENNReal.ofReal (2 * η) := by
  rcases le_or_gt η 0 with hη0 | hη0
  · have hemp : {s : UnitAddCircle | uDist s < η} = ∅ := by
      ext s; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hη0.trans (abs_nonneg _)
    rw [hemp, measure_empty]; exact bot_le
  · have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol, show {s : UnitAddCircle | uDist s < η} = uCoord ⁻¹' Set.Ioo (-η) η by
        ext s; simp [uDist, abs_lt], ← Measure.map_apply measurable_uCoord measurableSet_Ioo]
    have hmap := TauCeti.Probability.map_coe_equivIco_haarAddCircle (T := (1 : ℝ)) (-(1 / 2))
    change (AddCircle.haarAddCircle : Measure UnitAddCircle).map uCoord =
      TauCeti.Probability.uniformMeasure (-(1 / 2)) (-(1 / 2) + 1) at hmap
    rw [hmap, TauCeti.Probability.uniformMeasure_apply,
      show (-(1 / 2) + 1 : ℝ) - -(1 / 2) = 1 by norm_num, ENNReal.ofReal_one, inv_one, one_mul]
    exact (measure_mono Set.inter_subset_left).trans_eq (by rw [Real.volume_Ioo]; congr 1; ring)

theorem uDist_coe_le (y : ℝ) : uDist (y : UnitAddCircle) ≤ |y| := by
  by_cases hy : |y| < 1 / 2
  · have hmem : y ∈ Set.Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
      have ha := abs_lt.mp hy; exact ⟨ha.1.le, by linarith [ha.2]⟩
    have heq : uCoord (y : UnitAddCircle) = y :=
      congrArg Subtype.val (AddCircle.equivIco_coe_eq hmem)
    rw [uDist, heq]
  · push Not at hy; exact (uDist_le_half _).trans hy

theorem uDist_add_coe_le (s : UnitAddCircle) (y : ℝ) :
    uDist (s + (y : UnitAddCircle)) ≤ uDist s + |y| := by
  have hcoe : s + (y : UnitAddCircle) = ((uCoord s + y : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_uCoord]
  rw [hcoe]
  exact (uDist_coe_le _).trans (abs_add_le _ _)

theorem uDist_sub_coe_ge (s : UnitAddCircle) (y : ℝ) :
    uDist s - |y| ≤ uDist (s + (y : UnitAddCircle)) := by
  have h := uDist_add_coe_le (s + (y : UnitAddCircle)) (-y)
  rw [add_assoc, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero, add_zero, abs_neg] at h
  linarith

theorem half_convergent_separation {α : ℝ} (n : ℕ) (hq : 2 ≤ (α.convergent n).den)
    {d : ℕ} (hd1 : 1 ≤ d) (hdR : d < (α.convergent n).den / 2) (m : ℤ) :
    1 / (6 * (((α.convergent n).den / 2 : ℕ) : ℝ)) ≤ |(d : ℝ) * α - (m : ℝ)| := by
  let q : ℕ := (α.convergent n).den
  let p : ℤ := (α.convergent n).num
  let R : ℕ := q / 2
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hcop : IsCoprime p (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [p, q, Int.gcd] using (α.convergent n).reduced)
  have hnz : (d : ℤ) * p - m * (q : ℤ) ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ (d : ℤ) := hcop.symm.dvd_of_dvd_mul_right ⟨m, by linarith⟩
    have hle := Int.le_of_dvd (Int.natCast_pos.mpr hd1) hdvd
    omega
  have hnum_ge : (1 : ℝ) ≤ |(d : ℝ) * (p : ℝ) - (m : ℝ) * (q : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(d : ℤ) * p - m * (q : ℤ)| := Int.one_le_abs hnz
    exact_mod_cast h1
  have hrat_ge : 1 / (q : ℝ) ≤ |(d : ℝ) * ((p : ℝ) / (q : ℝ)) - (m : ℝ)| := by
    have heq : (d : ℝ) * ((p : ℝ) / (q : ℝ)) - (m : ℝ) =
        ((d : ℝ) * (p : ℝ) - (m : ℝ) * (q : ℝ)) / (q : ℝ) := by field_simp [hq_pos.ne']
    rw [heq, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right hnum_ge hq_pos.le
  have herr : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    have h1 := Real.abs_sub_convergent_le α n; rw [Rat.cast_def] at h1
    have hmono : (q : ℝ) ≤ ((α.convergent (n + 1)).den : ℝ) := by
      exact_mod_cast Real.monotone_den_convergent α (Nat.le_succ n)
    refine h1.trans ?_; rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hmono hq_pos.le)
  have hdq : (2 : ℝ) * d < q := by exact_mod_cast (by omega : 2 * d < q)
  have hd_err : |(d : ℝ) * (α - (p : ℝ) / (q : ℝ))| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    calc (d : ℝ) * |α - (p : ℝ) / (q : ℝ)|
        ≤ ((q : ℝ) / 2) * (1 / ((q : ℝ) ^ 2)) :=
          mul_le_mul (by linarith) herr (abs_nonneg _) (by positivity)
      _ = 1 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne']
  have hadd : |(d : ℝ) * ((p : ℝ) / (q : ℝ)) - (m : ℝ)| ≤
      |(d : ℝ) * α - (m : ℝ)| + |(d : ℝ) * (α - (p : ℝ) / (q : ℝ))| := by
    have hid : (d : ℝ) * ((p : ℝ) / (q : ℝ)) - (m : ℝ) =
        ((d : ℝ) * α - (m : ℝ)) + (-( (d : ℝ) * (α - (p : ℝ) / (q : ℝ)))) := by ring
    rw [hid, ← abs_neg ((d : ℝ) * (α - (p : ℝ) / (q : ℝ)))]
    exact abs_add_le _ _
  have hq_le_3R : (q : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast (by omega : q ≤ 3 * R)
  calc 1 / (6 * (R : ℝ)) ≤ 1 / (2 * (q : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne']; ring
    _ ≤ |(d : ℝ) * α - (m : ℝ)| := by linarith

theorem sum_inv_pred_mul_le (M : ℕ) :
    ∑ j ∈ Finset.Ico 2 (M + 1), (((j - 1 : ℕ) : ℝ) * (j : ℝ))⁻¹ ≤ 1 := by
  have hind : ∀ N : ℕ, 1 ≤ N →
      ∑ j ∈ Finset.Ico 2 (N + 1), (((j - 1 : ℕ) : ℝ) * (j : ℝ))⁻¹ = 1 - (N : ℝ)⁻¹ := by
    intro N hN; induction N with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le hN with h1 | hk1
        · have hk0 : k = 0 := by omega
          subst hk0; simp
        · have hk1' : 1 ≤ k := by omega
          rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), ih hk1']
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Nat.add_sub_cancel]; push_cast
          field_simp [hk0, hk1_ne]; ring
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · rw [hind M (Nat.one_le_iff_ne_zero.mpr hM0)]
    linarith [show (0 : ℝ) ≤ (M : ℝ)⁻¹ by positivity]

end CircleDistanceAndDiophantine

section HardyZeroAndSingularHelpers

theorem ae_exp_circle_ne_one :
    ∀ᵐ t : ℝ ∂circleMeasure, Complex.exp ((t : ℂ) * Complex.I) ≠ 1 := by
  rw [ae_iff, circleMeasure_eq_zero_iff]
  have hsub : {t : ℝ | ¬ Complex.exp ((t : ℂ) * Complex.I) ≠ 1} ∩ Set.Ioc 0 (2 * Real.pi) ⊆
      {2 * Real.pi} := by
    rintro t ⟨ht, ht_ioc⟩
    simp only [Set.mem_ofPred_eq, not_not, mem_singleton_iff] at ht ⊢
    rw [Complex.exp_eq_one_iff] at ht
    obtain ⟨n, hn⟩ := ht
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.intCast_im,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have htn : t = (n : ℝ) * (2 * Real.pi) := by linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      by_contra hle; push Not at hle
      have := mul_nonpos_of_nonpos_of_nonneg hle Real.two_pi_pos.le
      linarith [ht_ioc.1]
    have hn1 : (1 : ℤ) ≤ n := Int.cast_pos.mp hn0
    have hn_le1 : n ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
      have : 2 * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h2 Real.two_pi_pos.le
      linarith [ht_ioc.2, Real.two_pi_pos]
    have hn_eq : n = 1 := le_antisymm hn_le1 hn1
    subst hn_eq; simpa using htn
  exact measure_mono_null hsub (measure_singleton _)

theorem ae_exp_circle_shift_ne_one (α : ℝ) (N : ℕ) :
    ∀ᵐ t : ℝ ∂circleMeasure, ∀ k ∈ Finset.range N,
      Complex.exp (((circleRot α)^[k] t : ℂ) * Complex.I) ≠ 1 := by
  refine (eventually_all_finset (Finset.range N)).mpr fun k _ ↦ ?_
  have hp : ∀ t : ℝ, (Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) ≠ 1) ↔
      (Complex.exp ((t : ℂ) * Complex.I) ≠ 1) := fun t ↦ by rw [exp_circle_periodic]
  filter_upwards [ae_circleMeasure_add_const_of_periodic hp ae_exp_circle_ne_one
    ((k : ℝ) * (2 * Real.pi * α))] with t ht
  rw [exp_circleRot_iterate]
  exact ht

theorem re_one_sub_exp_inv_eq_half {t : ℝ}
    (hne : Complex.exp ((t : ℂ) * Complex.I) ≠ 1) :
    ((1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹).re = 1 / 2 := by
  have hcos_ne1 : Real.cos t ≠ 1 := by
    intro hcos
    have hsin0 : Real.sin t = 0 := by
      have := Real.sin_sq_add_cos_sq t
      rw [hcos, one_pow] at this
      exact sq_eq_zero_iff.mp (by linarith)
    apply hne
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin0]
    simp
  have h1m_pos : 0 < 1 - Real.cos t := sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one t) hcos_ne1)
  have hns : Complex.normSq (1 - Complex.exp ((t : ℂ) * Complex.I)) = 2 * (1 - Real.cos t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [Complex.inv_re, hns]
  simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  field_simp [h1m_pos.ne']

theorem one_sub_inv_diff :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball 0 1) := by
  refine ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).inv fun z hz h0 ↦ ?_
  have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
  have hn := mem_ball_zero_iff.mp hz; rw [hz1, norm_one] at hn; linarith

theorem one_sub_inv_radial_lim : ∀ᵐ (t : ℝ) ∂circleMeasure,
    Tendsto (fun R : ℝ ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹)) := by
  filter_upwards [ae_exp_circle_ne_one] with t ht
  have hden : 1 - ((1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
    simpa using sub_ne_zero.mpr ht.symm
  have hc : ContinuousAt (fun R : ℝ ↦ (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹) 1 :=
    (continuousAt_const.sub
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).inv₀ hden
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

theorem one_sub_inv_inHardySpace {α_exp : ℝ} (h0 : 0 < α_exp) (h1 : α_exp < 1) :
    Complex.InHardySpace α_exp (fun z : ℂ ↦ (1 - z)⁻¹) := by
  let dom : ℝ → ℝ := fun t ↦
    (2 : ℝ) ^ α_exp + (Real.pi : ℝ) ^ α_exp * (t ^ (-α_exp) + (2 * Real.pi - t) ^ (-α_exp))
  have hdom_int : IntervalIntegrable dom volume 0 (2 * Real.pi) := by
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α_exp)) volume 0 (2 * Real.pi) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (2 * Real.pi - t) ^ (-α_exp)) volume 0
        (2 * Real.pi) := by
      simpa [sub_self, sub_zero] using (hint1.comp_sub_left (2 * Real.pi)).symm
    exact intervalIntegrable_const.add ((hint1.add hint2).const_mul _)
  let C : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), dom t
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t ht ↦ by
    dsimp [dom]
    have ht0 : 0 ≤ t ^ (-α_exp) := Real.rpow_nonneg ht.1 _
    have ht1 : 0 ≤ (2 * Real.pi - t) ^ (-α_exp) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
    positivity
  refine (Complex.inHardySpace_iff_exists_bound h0).mpr ⟨C, hC0, fun ρ hρ ↦ ?_⟩
  have hcont_ρ : Continuous fun t : ℝ ↦
      ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ^ α_exp := by
    have hne : ∀ t : ℝ, 1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := fun t h0eq ↦ by
      have h1eq : (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h0eq).symm
      have hn := congrArg norm h1eq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hn
      linarith [hρ.2]
    exact ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹).norm).rpow_const fun _ ↦ Or.inr h0.le
  have hpt_le : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ^ α_exp ≤ dom t := by
    intro t ht
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    have hnorm_le : ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ≤
        max 2 ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) := by
      by_cases hρ_half : ρ < 1 / 2
      · have hlow : 1 / 2 ≤ ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
          calc 1 / 2 ≤ 1 - ρ := by linarith
            _ = ‖(1 : ℂ)‖ - ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
            _ ≤ ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := norm_sub_norm_le _ _
        rw [norm_inv]
        exact (inv_anti₀ (by positivity) hlow).trans (by norm_num)
      · push Not at hρ_half
        have hsq : 2 * (Real.sin (t / 2)) ^ 2 ≤
            ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
            zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero]
          have hcos_sin : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
            have h := Real.cos_two_mul (t / 2)
            rw [mul_div_cancel₀ _ two_ne_zero] at h
            linarith [Real.sin_sq_add_cos_sq (t / 2)]
          have h1id : (1 - ρ * Real.cos t) ^ 2 + (0 - ρ * Real.sin t) ^ 2 =
              (1 - ρ) ^ 2 + 4 * ρ * (Real.sin (t / 2)) ^ 2 := by
            calc (1 - ρ * Real.cos t) ^ 2 + (0 - ρ * Real.sin t) ^ 2
                = 1 - 2 * ρ * Real.cos t + ρ ^ 2 * ((Real.sin t) ^ 2 + (Real.cos t) ^ 2) := by
                  ring
              _ = 1 - 2 * ρ * (1 - 2 * (Real.sin (t / 2)) ^ 2) + ρ ^ 2 * 1 := by
                  rw [Real.sin_sq_add_cos_sq, hcos_sin]
              _ = (1 - ρ) ^ 2 + 4 * ρ * (Real.sin (t / 2)) ^ 2 := by ring
          rw [sq, sq] at h1id
          nlinarith [sq_nonneg (1 - ρ), sq_nonneg (Real.sin (t / 2))]
        have hlow : Real.sqrt 2 * Real.sin (t / 2) ≤
            ‖1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ :=
          le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt zero_le_two]; exact hsq) (norm_nonneg _)
        rw [norm_inv]
        exact (inv_anti₀ (by positivity) hlow).trans (le_max_right _ _)
    have h1 : ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ^ α_exp ≤
        (max 2 ((Real.sqrt 2 * Real.sin (t / 2))⁻¹)) ^ α_exp :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_le h0.le
    have hmax_le : (max 2 ((Real.sqrt 2 * Real.sin (t / 2))⁻¹)) ^ α_exp ≤
        (2 : ℝ) ^ α_exp + ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) ^ α_exp := by
      rcases le_total 2 ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) with hle | hle
      · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) α_exp]
      · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (inv_nonneg.mpr
          (mul_nonneg (Real.sqrt_nonneg 2) hsin_pos.le)) α_exp]
    have hsin_low : (Real.pi)⁻¹ * min t (2 * Real.pi - t) ≤ Real.sqrt 2 * Real.sin (t / 2) := by
      have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      rcases le_total t Real.pi with hle | hle
      · have hj := Real.mul_le_sin (x := t / 2) (by linarith [ht.1]) (by linarith)
        rw [min_eq_left (by linarith)]
        calc (Real.pi)⁻¹ * t = 1 * (2 / Real.pi * (t / 2)) := by ring
          _ ≤ Real.sqrt 2 * Real.sin (t / 2) :=
              mul_le_mul hsq2_ge1 hj (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
                (by linarith [ht.1])) (Real.sqrt_nonneg 2)
      · have hj := Real.mul_le_sin (x := Real.pi - t / 2) (by linarith [ht.2]) (by linarith)
        rw [Real.sin_pi_sub] at hj
        rw [min_eq_right (by linarith)]
        calc (Real.pi)⁻¹ * (2 * Real.pi - t) = 1 * (2 / Real.pi * (Real.pi - t / 2)) := by ring
          _ ≤ Real.sqrt 2 * Real.sin (t / 2) :=
              mul_le_mul hsq2_ge1 hj (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
                (by linarith [ht.2])) (Real.sqrt_nonneg 2)
    have hmin_pos : 0 < min t (2 * Real.pi - t) := lt_min ht.1 (by linarith [ht.2])
    have hterm2 : ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) ^ α_exp ≤
        Real.pi ^ α_exp * (t ^ (-α_exp) + (2 * Real.pi - t) ^ (-α_exp)) := by
      have hinv_le : (Real.sqrt 2 * Real.sin (t / 2))⁻¹ ≤
          Real.pi * (min t (2 * Real.pi - t))⁻¹ := by
        calc (Real.sqrt 2 * Real.sin (t / 2))⁻¹
            ≤ ((Real.pi)⁻¹ * min t (2 * Real.pi - t))⁻¹ :=
              inv_anti₀ (mul_pos (inv_pos.mpr Real.pi_pos) hmin_pos) hsin_low
          _ = Real.pi * (min t (2 * Real.pi - t))⁻¹ := by rw [mul_inv, inv_inv]
      calc ((Real.sqrt 2 * Real.sin (t / 2))⁻¹) ^ α_exp
          ≤ (Real.pi * (min t (2 * Real.pi - t))⁻¹) ^ α_exp :=
            Real.rpow_le_rpow (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg 2) hsin_pos.le))
              hinv_le h0.le
        _ = Real.pi ^ α_exp * (min t (2 * Real.pi - t)) ^ (-α_exp) := by
            rw [Real.mul_rpow Real.pi_pos.le (inv_nonneg.mpr hmin_pos.le),
              Real.inv_rpow hmin_pos.le, Real.rpow_neg hmin_pos.le]
        _ ≤ Real.pi ^ α_exp * (t ^ (-α_exp) + (2 * Real.pi - t) ^ (-α_exp)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg Real.pi_pos.le _)
            rcases le_total t (2 * Real.pi - t) with hle | hle
            · rw [min_eq_left hle]
              linarith [Real.rpow_nonneg (show 0 ≤ 2 * Real.pi - t by linarith [ht.2]) (-α_exp)]
            · rw [min_eq_right hle]; linarith [Real.rpow_nonneg ht.1.le (-α_exp)]
    dsimp [dom]; linarith
  have hint_le : ∫ t in (0 : ℝ)..(2 * Real.pi),
      ‖(1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))⁻¹‖ ^ α_exp ≤ C := by
    refine intervalIntegral.integral_mono_ae_restrict Real.two_pi_pos.le
      (hcont_ρ.intervalIntegrable _ _) hdom_int ?_
    have hdiff : ∀ᵐ t ∂volume.restrict (Icc 0 (2 * Real.pi)), t ≠ 0 ∧ t ≠ 2 * Real.pi :=
      ae_restrict_of_ae ((ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp)))
    filter_upwards [ae_restrict_mem measurableSet_Icc, hdiff] with t ht ⟨ht0, ht2pi⟩
    exact hpt_le t ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht2pi⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC0, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal hcont_ρ.integrableOn_Ioc
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hint_le
  refine (lintegral_mono fun t ↦ ?_).trans hint_le
  rw [circleMap_zero, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h0.le, ofReal_norm]

theorem inHardySpace_rotate {r : ℝ} (hr0 : 0 < r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hFH : Complex.InHardySpace r F)
    (β : ℝ) : Complex.InHardySpace r (fun z ↦ F (Complex.exp ((β : ℂ) * Complex.I) * z)) := by
  obtain ⟨C, hC0, hC⟩ := (Complex.inHardySpace_iff_exists_bound hr0).mp hFH
  refine (Complex.inHardySpace_iff_exists_bound hr0).mpr ⟨C, hC0, fun ρ hρ ↦ ?_⟩
  have hcongr : ∀ t : ℝ, F (Complex.exp ((β : ℂ) * Complex.I) * circleMap 0 ρ t) =
      F (circleMap 0 ρ (t + β)) := fun t ↦ by
    simp only [circleMap_zero]
    congr 1
    calc Complex.exp ((β : ℂ) * Complex.I) * ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        = (ρ : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I)) := by
          ring
      _ = (ρ : ℂ) * Complex.exp (((t + β : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hcongr]
  have hper : Function.Periodic (fun t : ℝ ↦ ‖F (circleMap 0 ρ t)‖ ^ r) (2 * Real.pi) :=
    fun t ↦ by
      dsimp only
      have hc : circleMap 0 ρ (t + 2 * Real.pi) = circleMap 0 ρ t := by
        simp only [circleMap_zero]; congr 1; exact exp_circle_periodic t
      rw [hc]
  have hcont : Continuous fun t : ℝ ↦ ‖F (circleMap 0 ρ t)‖ ^ r := by
    have hsub : ∀ t : ℝ, circleMap 0 ρ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
      rw [circleMap_zero, mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
    exact ((hF.continuousOn.comp_continuous (by fun_prop) hsub).norm).rpow_const
      fun _ ↦ Or.inr hr0.le
  have hrew : ∀ s : ℝ, ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F (circleMap 0 ρ (t + s))‖ₑ ^ r =
      ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 ρ (t + s))‖ ^ r) :=
    fun s ↦ by
      have hcs : Continuous fun t : ℝ ↦ ‖F (circleMap 0 ρ (t + s))‖ ^ r :=
        hcont.comp (continuous_id.add continuous_const)
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ofReal_integral_eq_lintegral_ofReal hcs.integrableOn_Ioc
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, ofReal_norm]
  have hrew0 := hrew 0
  simp only [add_zero] at hrew0
  rw [hrew β, show ∫ t in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 ρ (t + β))‖ ^ r =
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖F (circleMap 0 ρ t)‖ ^ r from by
    have h1 := integral_circleMeasure_add_const_of_periodic hper β
    rw [integral_circleMeasure_real_eq, integral_circleMeasure_real_eq,
      mul_right_inj' (inv_ne_zero Real.two_pi_pos.ne')] at h1
    exact h1, ← hrew0]
  exact hC ρ hρ

theorem hardy_eval_zero_invariant_of_tendstoLr {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {α : ℝ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hFH : Complex.InHardySpace r F) {f : ℝ → ℂ}
    (hf_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)))
    (hf_per : Function.Periodic f (2 * Real.pi)) {a : ℂ}
    (htend : TendstoLr circleMeasure r (cesaroAvg (circleRot α) · f) (fun _ ↦ a)) :
    a = F 0 := by
  let ω : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hωk_pow : ∀ (k : ℕ) (z : ℂ),
      Complex.exp (((k : ℝ) * (2 * Real.pi * α) : ℝ) * Complex.I) * z = ω ^ k * z := fun k z ↦ by
    congr 1; simp only [ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hterm_hardy : ∀ k : ℕ,
      DifferentiableOn ℂ (fun z ↦ F (ω ^ k * z)) (Metric.ball 0 1) ∧
      Complex.InHardySpace r (fun z ↦ F (ω ^ k * z)) ∧
      ∀ᵐ (t : ℝ) ∂circleMeasure,
        Tendsto (fun R : ℝ ↦ F (ω ^ k * ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
          (nhdsWithin 1 (Set.Iio 1)) (nhds ((koopman (circleRot α))^[k] f t)) := by
    intro k
    have hmap : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω ^ k * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
      exact mem_ball_zero_iff.mp hz
    have hdiff := hF.comp ((differentiableOn_const _).mul differentiableOn_id) hmap
    have hH : Complex.InHardySpace r (fun z ↦ F (ω ^ k * z)) := by
      simpa only [hωk_pow k] using inHardySpace_rotate hr0 hF hFH ((k : ℝ) * (2 * Real.pi * α))
    have hper_p : ∀ t : ℝ,
        Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (f (t + 2 * Real.pi))) ↔
        Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := fun t ↦ by
      simp_rw [exp_circle_periodic, hf_per t]
    refine ⟨hdiff, hH, ?_⟩
    filter_upwards [ae_circleMeasure_add_const_of_periodic hper_p hf_rad
      ((k : ℝ) * (2 * Real.pi * α))] with t ht
    have hcongr : (fun R : ℝ ↦ F (ω ^ k * ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))) =
        fun R : ℝ ↦ F ((R : ℂ) * Complex.exp
          (((t + (k : ℝ) * (2 * Real.pi * α) : ℝ) : ℂ) * Complex.I)) := by
      ext R; congr 1; rw [← hωk_pow k, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcongr, periodic_koopman_circleRot_iterate_eval hf_per α k t]; exact ht
  have hbound_N : ∀ N : ℕ, 1 ≤ N →
      ‖F 0 - a‖ ^ r ≤ lrDist circleMeasure r (cesaroAvg (circleRot α) N f) (fun _ ↦ a) := by
    intro N hN1
    let S_N : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range N, F (ω ^ k * z)
    have hS_diff : DifferentiableOn ℂ S_N (Metric.ball 0 1) :=
      DifferentiableOn.fun_sum fun k _ ↦ (hterm_hardy k).1
    have hS_H : Complex.InHardySpace r S_N := by
      have hind : ∀ M : ℕ,
          DifferentiableOn ℂ (fun z ↦ ∑ k ∈ Finset.range M, F (ω ^ k * z)) (Metric.ball 0 1) ∧
          Complex.InHardySpace r (fun z ↦ ∑ k ∈ Finset.range M, F (ω ^ k * z)) := by
        intro M; induction M with
        | zero => exact ⟨differentiableOn_const 0, Complex.inHardySpace_const hr0 0⟩
        | succ M ih =>
            have heq : (fun z ↦ ∑ k ∈ Finset.range (M + 1), F (ω ^ k * z)) =
                fun z ↦ (∑ k ∈ Finset.range M, F (ω ^ k * z)) + F (ω ^ M * z) := by
              ext z; exact Finset.sum_range_succ _ M
            rw [heq]
            exact ⟨ih.1.add (hterm_hardy M).1, ih.2.add (hterm_hardy M).2.1 ih.1.continuousOn⟩
      exact (hind N).2
    let H_N : ℂ → ℂ := fun z ↦ ((N : ℝ)⁻¹ : ℂ) * S_N z - a
    have hH_diff : DifferentiableOn ℂ H_N (Metric.ball 0 1) :=
      ((differentiableOn_const _).mul hS_diff).sub (differentiableOn_const a)
    have hH_H : Complex.InHardySpace r H_N := (hS_H.const_mul ((N : ℝ)⁻¹ : ℂ)).sub_const a
    have hH_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
        Tendsto (fun R : ℝ ↦ H_N ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (cesaroAvg (circleRot α) N f t - a)) := by
      have hall := (eventually_all_finset (Finset.range N)).mpr fun k _ ↦ (hterm_hardy k).2.2
      filter_upwards [hall] with t ht
      have hsum_t : Tendsto (fun R : ℝ ↦ S_N ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (∑ k ∈ Finset.range N, (koopman (circleRot α))^[k] f t)) := by
        have hind : ∀ M : ℕ, (∀ k ∈ Finset.range M,
            Tendsto (fun R : ℝ ↦ F (ω ^ k * ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
              (nhdsWithin 1 (Set.Iio 1)) (nhds ((koopman (circleRot α))^[k] f t))) →
            Tendsto (fun R : ℝ ↦
              ∑ k ∈ Finset.range M, F (ω ^ k * ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
              (nhdsWithin 1 (Set.Iio 1))
              (nhds (∑ k ∈ Finset.range M, (koopman (circleRot α))^[k] f t)) := by
          intro M; induction M with
          | zero => intro _; simp
          | succ M ih =>
              intro hM
              have h1 := ih fun k hk ↦ hM k (Finset.mem_range_succ_iff.mpr
                (Finset.mem_range.mp hk).le)
              have h2 := hM M (Finset.mem_range.mpr (Nat.lt_succ_self M))
              simpa [Finset.sum_range_succ] using h1.add h2
        exact hind N ht
      simpa [H_N, cesaroAvg_apply, Complex.real_smul] using
        (tendsto_const_nhds.mul hsum_t).sub tendsto_const_nhds
    have hM_nn : 0 ≤ lrDist circleMeasure r (cesaroAvg (circleRot α) N f) (fun _ ↦ a) :=
      lrDist_nonneg _ _ _ _
    set M : ℝ := (lrDist circleMeasure r (cesaroAvg (circleRot α) N f) (fun _ ↦ a)) ^ (1 / r)
    have hM0 : 0 ≤ M := Real.rpow_nonneg hM_nn _
    have hM_disk : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖H_N ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ r ≤ M ^ r := by
      intro ρ hρ
      have hle := hardy_disk_mean_le_boundary hr0 hr1 hH_diff hH_H hH_rad hρ.1 hρ.2
      have hMr : M ^ r = lrDist circleMeasure r (cesaroAvg (circleRot α) N f) (fun _ ↦ a) := by
        rw [← Real.rpow_mul hM_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
      simpa [hMr, lrDist_sub_zero] using hle
    have hpt0 := hardy_pointwise_bound hr0 hr1 hH_diff hM0 hM_disk (z := 0) (R := 0)
      (by simp) zero_lt_one
    have hH0 : H_N 0 = F 0 - a := by
      simp only [H_N, S_N, mul_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      rw [Complex.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    rw [hH0, sub_zero, Real.one_rpow, div_one] at hpt0
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hpt0 hr0.le
    rwa [← Real.rpow_mul hM_nn, one_div_mul_cancel hr0.ne', Real.rpow_one] at hpow
  have hle0 : ‖F 0 - a‖ ^ r ≤ 0 :=
    ge_of_tendsto htend.tendsto_lrDist (eventually_ge_atTop 1 |>.mono fun N hN ↦ hbound_N N hN)
  have hnorm0 : ‖F 0 - a‖ = 0 := by
    by_contra hne
    linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) r]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

end HardyZeroAndSingularHelpers

end Papers.arxiv_2401_00567
