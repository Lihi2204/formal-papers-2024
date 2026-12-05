module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_01884.SturmLiouvilleExtremal
public import Papers.arxiv_2408_01884.TranscendentalRoot

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Optimal Power-Weighted Integral Hardy Inequalities on Finite Intervals

This module formalizes Lemma 2.2 (`\lb{l2.2}`) and Theorem 2.3 (`\lb{t2.3}`) from Section 2 of
Fritz Gesztesy and Michael M. H. Pang, *Optimal Power-Weighted Birman--Hardy--Rellich-type
Inequalities on Finite Intervals and Annuli* (`arXiv:2408.01884`), together with their unified
all-`α` extensions valid across all four parameter regimes of `optimalIntegralHardyConst`, under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».integrableOn_norm_of_integrableOn_sq`,
  `Papers.«arxiv-2408.01884».intervalIntegrable_norm_of_integrableOn_sq`:
  integrability of `‖f‖` on bounded intervals for square-integrable `f`.
* `Papers.«arxiv-2408.01884».integralHardy_ineq_unit_allAlpha`,
  `Papers.«arxiv-2408.01884».integrableOn_sq_optimalIntegralHardyExtremal_unit`,
  `Papers.«arxiv-2408.01884».integralHardy_equality_extremal_unit_allAlpha`,
  `Papers.«arxiv-2408.01884».integralHardyConst_unit_optimal_allAlpha`,
  `Papers.«arxiv-2408.01884».integralHardy_ineq_unit`,
  `Papers.«arxiv-2408.01884».integrableOn_sq_tanHardyExtremal_unit`,
  `Papers.«arxiv-2408.01884».integralHardy_equality_extremal_unit`,
  `Papers.«arxiv-2408.01884».integralHardyConst_unit_optimal`:
  power-weighted integral Hardy inequality on `(1, b)`, equality attainment, and constant
  optimality.
* `Papers.«arxiv-2408.01884».integralHardy_ineq_allAlpha`,
  `Papers.«arxiv-2408.01884».integrableOn_sq_optimalIntegralHardyExtremal`,
  `Papers.«arxiv-2408.01884».integralHardy_equality_extremal_allAlpha`,
  `Papers.«arxiv-2408.01884».integralHardyConst_optimal_allAlpha`,
  `Papers.«arxiv-2408.01884».integralHardy_ineq`,
  `Papers.«arxiv-2408.01884».integrableOn_sq_tanHardyExtremal`,
  `Papers.«arxiv-2408.01884».integralHardy_equality_extremal`,
  `Papers.«arxiv-2408.01884».integralHardyConst_optimal`:
  power-weighted integral Hardy inequality on `(a, b)` for `0 < a < b`, equality attainment,
  and optimality via scaling.

## Source correspondence

* Lemma `\lb{l2.2}` (eqs. `\lb{2.12}`--`\lb{2.20}`): `integralHardy_ineq_unit`,
  `integrableOn_sq_tanHardyExtremal_unit`, `integralHardy_equality_extremal_unit`,
  `integralHardyConst_unit_optimal`, and all-`α` versions.
* Theorem `\lb{t2.3}` (eqs. `\lb{1.1}`--`\lb{1.3}`, `\lb{2.21}`--`\lb{2.23}`):
  `integralHardy_ineq`, `integrableOn_sq_tanHardyExtremal`, `integralHardy_equality_extremal`,
  `integralHardyConst_optimal`, and all-`α` versions.

## Formalization Notes

* Consistent with `TranscendentalRoot.lean`, the trigonometric root equation `\lb{2.4}` (resp.
  `\lb{2.21}`) admits a unique solution if and only if `(α - 1) * log (b / a) < 2`. The exact
  statements of Lemma `\lb{l2.2}` and Theorem `\lb{t2.3}` hold under this sharp threshold, and
  the `_allAlpha` counterparts extend every inequality, equality, and optimality claim
  unconditionally to all `α : ℝ` using `optimalIntegralHardyConst` and
  `optimalIntegralHardyExtremal`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_01884

/-! ### Analytic and measure-theoretic helpers -/

private lemma sq_le_mul_of_quad_nonneg {A B C : ℝ} (hA : 0 ≤ A)
    (h : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A - 2 * lam * B + C) : B ^ 2 ≤ A * C := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · have hB : B = 0 := by
      by_contra hB
      have hval := h ((C + 1) / (2 * B))
      have hrew : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB]
      linarith
    simp [hB]
  · have hval := h (B / A)
    have hrew : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']
      ring
    rw [hrew, div_nonneg_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma continuousOn_rpow_Icc {a b : ℝ} (ha : 0 < a) (r : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ r) (Icc a b) :=
  continuousOn_id.rpow_const fun _ hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne'

/-- Every square-integrable function on a bounded open interval `(a, b)` is integrable on
`(a, b)`. -/
theorem integrableOn_norm_of_integrableOn_sq {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
    {f : ℝ → 𝕜} (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo a b) volume) :
    IntegrableOn (fun x ↦ ‖f x‖) (Ioo a b) volume := by
  have haesm : AEStronglyMeasurable (fun x ↦ ‖f x‖) (volume.restrict (Ioo a b)) := by
    have hfn : (fun x ↦ ‖f x‖) = fun x ↦ Real.sqrt (‖f x‖ ^ 2) :=
      funext fun x ↦ (Real.sqrt_sq (norm_nonneg (f x))).symm
    rw [hfn]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  refine (h1.add hf).mono' haesm (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg (f x))]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - 1)]

/-- Every square-integrable function on `(a, b)` with `a ≤ b` has interval-integrable norm on
`a..b`. -/
theorem intervalIntegrable_norm_of_integrableOn_sq {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → 𝕜} (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo a b) volume) :
    IntervalIntegrable (fun x ↦ ‖f x‖) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (integrableOn_norm_of_integrableOn_sq hf)

private lemma integrableOn_mul_of_continuousOn_Icc {a b : ℝ} {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hh : IntegrableOn h (Ioo a b) volume) :
    IntegrableOn (fun x ↦ g x * h x) (Ioo a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hCnn : 0 ≤ max C 0 := le_max_right C 0
  have haesm : AEStronglyMeasurable (fun x ↦ g x * h x) (volume.restrict (Ioo a b)) :=
    (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.mul
      hh.aestronglyMeasurable
  refine (hh.norm.const_mul (max C 0)).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC x (Ioo_subset_Icc_self hx)).trans (le_max_left C 0))
    (norm_nonneg (h x))

private lemma cauchy_schwarz_weight {𝕜 : Type*} [RCLike 𝕜] {a x : ℝ} (hax : a ≤ x)
    {f : ℝ → 𝕜} {w : ℝ → ℝ} (hf : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioo a x) volume)
    (hw_cont : ContinuousOn w (Icc a x)) (hw_pos : ∀ t ∈ Icc a x, 0 < w t) :
    (∫ t in a..x, ‖f t‖) ^ 2 ≤
      (∫ s in a..x, w s) * (∫ t in a..x, ‖f t‖ ^ 2 / w t) := by
  have hint_w : IntervalIntegrable w volume a x := hw_cont.intervalIntegrable_of_Icc hax
  have hint_f : IntervalIntegrable (fun t ↦ ‖f t‖) volume a x :=
    intervalIntegrable_norm_of_integrableOn_sq hax hf
  have hinv_cont : ContinuousOn (fun t ↦ (w t)⁻¹) (Icc a x) :=
    hw_cont.inv₀ fun t ht ↦ (hw_pos t ht).ne'
  have hint_fw : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2 / w t) volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hax]
    simpa only [div_eq_mul_inv, mul_comm (‖f _‖ ^ 2)] using
      integrableOn_mul_of_continuousOn_Icc hinv_cont hf
  have hA_nn : 0 ≤ ∫ s in a..x, w s :=
    intervalIntegral.integral_nonneg hax fun t ht ↦ (hw_pos t ht).le
  refine sq_le_mul_of_quad_nonneg hA_nn fun lam ↦ ?_
  have hpt : ∀ t ∈ Icc a x, 0 ≤ lam ^ 2 * w t - 2 * lam * ‖f t‖ + ‖f t‖ ^ 2 / w t := by
    intro t ht
    have hwt : 0 < w t := hw_pos t ht
    have hrew : lam ^ 2 * w t - 2 * lam * ‖f t‖ + ‖f t‖ ^ 2 / w t =
        (lam * w t - ‖f t‖) ^ 2 / w t := by
      field_simp [hwt.ne']
      ring
    rw [hrew]
    exact div_nonneg (sq_nonneg _) hwt.le
  have hint_comb : 0 ≤ ∫ t in a..x, (lam ^ 2 * w t - 2 * lam * ‖f t‖ + ‖f t‖ ^ 2 / w t) :=
    intervalIntegral.integral_nonneg hax hpt
  have hlin : ∫ t in a..x, (lam ^ 2 * w t - 2 * lam * ‖f t‖ + ‖f t‖ ^ 2 / w t) =
      lam ^ 2 * (∫ s in a..x, w s) - 2 * lam * (∫ t in a..x, ‖f t‖) +
        (∫ t in a..x, ‖f t‖ ^ 2 / w t) := by
    rw [intervalIntegral.integral_add
        ((hint_w.const_mul (lam ^ 2)).sub (hint_f.const_mul (2 * lam))) hint_fw,
      intervalIntegral.integral_sub (hint_w.const_mul (lam ^ 2)) (hint_f.const_mul (2 * lam)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

private lemma lintegral_swap_extremal {α b : ℝ} (hb : 1 < b) {h : ℝ → ℝ}
    (hh_meas : AEMeasurable h (volume.restrict (Ioo 1 b)))
    (hh_nn : ∀ t ∈ Ioo 1 b, 0 ≤ h t) :
    ∫⁻ x in Ioo 1 b,
      ENNReal.ofReal (x ^ (α - 2) * ∫ s in (1 : ℝ)..x, |optimalIntegralHardyExtremal α 1 b s|) *
        ∫⁻ t in Ioo 1 x, ENNReal.ofReal (h t) =
    ∫⁻ t in Ioo 1 b,
      ENNReal.ofReal ((optimalIntegralHardyConst α 1 b)⁻¹ * t ^ α *
        |optimalIntegralHardyExtremal α 1 b t| * h t) := by
  let y₀ : ℝ → ℝ := fun t ↦ |optimalIntegralHardyExtremal α 1 b t|
  let w : ℝ → ℝ := fun x ↦ x ^ (α - 2) * ∫ s in (1 : ℝ)..x, y₀ s
  have hy₀_cont : ContinuousOn y₀ (Icc 1 b) :=
    (continuousOn_optimalIntegralHardyExtremal α b).abs
  have hy₀_int : IntervalIntegrable y₀ volume 1 b := hy₀_cont.intervalIntegrable_of_Icc hb.le
  have hprim_cont : ContinuousOn (fun x ↦ ∫ s in (1 : ℝ)..x, y₀ s) (Icc 1 b) := by
    simpa only [uIcc_of_le hb.le] using
      intervalIntegral.continuousOn_primitive_interval' hy₀_int
        (by rw [uIcc_of_le hb.le]; exact left_mem_Icc.mpr hb.le)
  have hw_cont : ContinuousOn w (Icc 1 b) :=
    (continuousOn_rpow_Icc zero_lt_one (α - 2)).mul hprim_cont
  have hw_nn : ∀ x ∈ Icc 1 b, 0 ≤ w x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hx.1).le _)
      (intervalIntegral.integral_nonneg hx.1 fun s _ ↦ abs_nonneg _)
  have hw_meas : AEMeasurable w (volume.restrict (Ioo 1 b)) :=
    (hw_cont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  let μ : Measure ℝ := volume.restrict (Ioo 1 b)
  let F : ℝ → ℝ → ℝ≥0∞ :=
    fun x t ↦ ({p : ℝ × ℝ | p.2 < p.1}).indicator
      (fun p ↦ ENNReal.ofReal (w p.1) * ENNReal.ofReal (h p.2)) (x, t)
  have hF_meas : AEMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (w p.1)) (μ.prod μ) :=
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hw_meas).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h p.2)) (μ.prod μ) :=
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hh_meas).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact (h1.mul h2).indicator hset
  have hswap := MeasureTheory.lintegral_lintegral_swap hF_meas
  have hlhs : ∫⁻ x, ∫⁻ t, F x t ∂μ ∂μ =
      ∫⁻ x in Ioo 1 b, ENNReal.ofReal (w x) * ∫⁻ t in Ioo 1 x, ENNReal.ofReal (h t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hinner : ∀ t, F x t =
        ENNReal.ofReal (w x) * (Iio x).indicator (fun t ↦ ENNReal.ofReal (h t)) t := by
      intro t
      by_cases htx : t < x
      · simp [F, htx]
      · simp [F, htx]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hcap : Iio x ∩ Ioo 1 b = Ioo 1 x := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_trans h2 hx.2⟩⟩
    rw [hcap]
  have hrhs : ∫⁻ t, ∫⁻ x, F x t ∂μ ∂μ =
      ∫⁻ t in Ioo 1 b, ENNReal.ofReal ((optimalIntegralHardyConst α 1 b)⁻¹ * t ^ α *
        y₀ t * h t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hinner : ∀ x, F x t =
        ENNReal.ofReal (h t) * (Ioi t).indicator (fun x ↦ ENNReal.ofReal (w x)) x := by
      intro x
      by_cases htx : t < x
      · simp [F, htx, mul_comm]
      · simp [F, htx]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hcap : Ioi t ∩ Ioo 1 b = Ioo t b := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_trans ht.1 h1, h2⟩⟩
    rw [hcap]
    have hw_int : IntegrableOn w (Ioo t b) volume :=
      (hw_cont.mono (Icc_subset_Icc ht.1.le le_rfl)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hw_ae : 0 ≤ᵐ[volume.restrict (Ioo t b)] w :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <|
        Filter.Eventually.of_forall fun x hx ↦ hw_nn x ⟨(lt_trans ht.1 hx.1).le, hx.2.le⟩
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hw_int hw_ae,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.2.le]
    have hdouble := optimalIntegralHardyExtremal_abs_double_integral (α := α) hb
      ⟨ht.1.le, ht.2.le⟩
    change ENNReal.ofReal (h t) * ENNReal.ofReal (∫ x in t..b, w x) = _
    rw [hdouble, ← ENNReal.ofReal_mul (hh_nn t ht)]
    congr 1
    ring
  rw [← hlhs, hswap, hrhs]

private lemma integral_Ioo_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Ioo a b, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_Ioo_comp_mul_left {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) :
    IntegrableOn (fun t ↦ g (a * t)) (Ioo 1 (b / a)) volume := by
  have h1 : 1 ≤ b / a := ((one_lt_div ha).mpr hab).le
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le h1]
  have hint : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hg
  have hcomp := hint.comp_mul_left (c := a)
  simpa only [div_self ha.ne'] using hcomp

private lemma integral_lhs_scale {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ℝ → 𝕜) :
    ∫ t in Ioo 1 (b / a), t ^ (α - 2) * (∫ s in (1 : ℝ)..t, ‖h (a * s)‖) ^ 2 =
      a ^ (-α) * a⁻¹ * ∫ x in Ioo a b, x ^ (α - 2) * (∫ u in a..x, ‖h u‖) ^ 2 := by
  have h1 : 1 < b / a := (one_lt_div ha).mpr hab
  rw [integral_Ioo_eq_intervalIntegral h1.le, integral_Ioo_eq_intervalIntegral hab.le]
  have hcongr : ∫ t in (1 : ℝ)..(b / a), t ^ (α - 2) * (∫ s in (1 : ℝ)..t, ‖h (a * s)‖) ^ 2 =
      ∫ t in (1 : ℝ)..(b / a),
        a ^ (-α) * ((a * t) ^ (α - 2) * (∫ u in a..(a * t), ‖h u‖) ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le h1.le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hinner : ∫ s in (1 : ℝ)..t, ‖h (a * s)‖ = a⁻¹ * ∫ u in a..(a * t), ‖h u‖ := by
      simpa only [smul_eq_mul, mul_one] using
        intervalIntegral.integral_comp_mul_left (f := fun u ↦ ‖h u‖) ha.ne' (a := (1 : ℝ)) (b := t)
    rw [hinner, mul_pow, Real.mul_rpow ha.le ht0.le]
    have hpow : a ^ (-α) * a ^ (α - 2) = (a⁻¹) ^ 2 := by
      rw [← Real.rpow_add ha, show -α + (α - 2) = -(2 : ℝ) by ring, Real.rpow_neg ha.le,
        Real.rpow_two, inv_pow]
    calc t ^ (α - 2) * ((a⁻¹) ^ 2 * (∫ u in a..(a * t), ‖h u‖) ^ 2)
        = (a⁻¹) ^ 2 * (t ^ (α - 2) * (∫ u in a..(a * t), ‖h u‖) ^ 2) := by ring
      _ = (a ^ (-α) * a ^ (α - 2)) * (t ^ (α - 2) * (∫ u in a..(a * t), ‖h u‖) ^ 2) := by
          rw [hpow]
      _ = a ^ (-α) * (a ^ (α - 2) * t ^ (α - 2) * (∫ u in a..(a * t), ‖h u‖) ^ 2) := by ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun x ↦ x ^ (α - 2) * (∫ u in a..x, ‖h u‖) ^ 2) ha.ne' (a := (1 : ℝ)) (b := b / a)
  rw [smul_eq_mul, mul_one, mul_div_cancel₀ _ ha.ne'] at hsub
  rw [hsub, mul_assoc]

private lemma integral_rhs_scale {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ℝ → 𝕜) :
    ∫ t in Ioo 1 (b / a), t ^ α * ‖h (a * t)‖ ^ 2 =
      a ^ (-α) * a⁻¹ * ∫ x in Ioo a b, x ^ α * ‖h x‖ ^ 2 := by
  have h1 : 1 < b / a := (one_lt_div ha).mpr hab
  rw [integral_Ioo_eq_intervalIntegral h1.le, integral_Ioo_eq_intervalIntegral hab.le]
  have hcongr : ∫ t in (1 : ℝ)..(b / a), t ^ α * ‖h (a * t)‖ ^ 2 =
      ∫ t in (1 : ℝ)..(b / a), a ^ (-α) * ((a * t) ^ α * ‖h (a * t)‖ ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le h1.le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    rw [Real.mul_rpow ha.le ht0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha,
      neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun x ↦ x ^ α * ‖h x‖ ^ 2) ha.ne' (a := (1 : ℝ)) (b := b / a)
  rw [smul_eq_mul, mul_one, mul_div_cancel₀ _ ha.ne'] at hsub
  rw [hsub, mul_assoc]

/-! ### Part 1: Integral Hardy inequality on `(1, b)` and unified all-`α` extension -/

/-- Unified power-weighted integral Hardy inequality on `(1, b)` valid for every real exponent
`α : ℝ` and every `f ∈ L²((1, b); 𝕜)`. -/
theorem integralHardy_ineq_unit_allAlpha {𝕜 : Type*} [RCLike 𝕜] {α b : ℝ} (hb : 1 < b)
    {f : ℝ → 𝕜} (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo 1 b) volume) :
    optimalIntegralHardyConst α 1 b *
      ∫ x in Ioo 1 b, x ^ (α - 2) * (∫ t in (1 : ℝ)..x, ‖f t‖) ^ 2 ≤
        ∫ x in Ioo 1 b, x ^ α * ‖f x‖ ^ 2 := by
  let y₀ : ℝ → ℝ := fun t ↦ |optimalIntegralHardyExtremal α 1 b t|
  let h : ℝ → ℝ := fun t ↦ ‖f t‖ ^ 2 / y₀ t
  have hLpos : 0 < optimalIntegralHardyConst α 1 b := optimalIntegralHardyConst_pos zero_lt_one hb
  have hy₀_cont : ContinuousOn y₀ (Icc 1 b) :=
    (continuousOn_optimalIntegralHardyExtremal α b).abs
  have hy₀_pos : ∀ t ∈ Ico 1 b, 0 < y₀ t := fun t ht ↦
    abs_pos.mpr (optimalIntegralHardyExtremal_ne_zero hb ht)
  have hh_meas : AEMeasurable h (volume.restrict (Ioo 1 b)) :=
    hf.aemeasurable.div ((hy₀_cont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
  have hh_nn : ∀ t ∈ Ioo 1 b, 0 ≤ h t := fun t ht ↦
    div_nonneg (sq_nonneg _) (hy₀_pos t ⟨ht.1.le, ht.2⟩).le
  have hswap := lintegral_swap_extremal (α := α) hb hh_meas hh_nn
  have hlhs_le :
      ∫⁻ x in Ioo 1 b, ENNReal.ofReal (x ^ (α - 2) * (∫ t in (1 : ℝ)..x, ‖f t‖) ^ 2) ≤
      ∫⁻ x in Ioo 1 b,
        ENNReal.ofReal (x ^ (α - 2) * ∫ s in (1 : ℝ)..x, y₀ s) *
          ∫⁻ t in Ioo 1 x, ENNReal.ofReal (h t) := by
    refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hsub : Icc 1 x ⊆ Ico 1 b := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    have hy₀_x_cont : ContinuousOn y₀ (Icc 1 x) :=
      hy₀_cont.mono (Icc_subset_Icc le_rfl hx.2.le)
    have hy₀_x_pos : ∀ t ∈ Icc 1 x, 0 < y₀ t := fun t ht ↦ hy₀_pos t (hsub ht)
    have hf_x : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Ioo 1 x) volume :=
      hf.mono_set (Ioo_subset_Ioo le_rfl hx.2.le)
    have hcs := cauchy_schwarz_weight hx.1.le hf_x hy₀_x_cont hy₀_x_pos
    have hh_x_int : IntegrableOn h (Ioo 1 x) volume := by
      have hinv : ContinuousOn (fun t ↦ (y₀ t)⁻¹) (Icc 1 x) :=
        hy₀_x_cont.inv₀ fun t ht ↦ (hy₀_x_pos t ht).ne'
      simpa only [h, div_eq_mul_inv, mul_comm (‖f _‖ ^ 2)] using
        integrableOn_mul_of_continuousOn_Icc hinv hf_x
    have hh_x_ae : 0 ≤ᵐ[volume.restrict (Ioo 1 x)] h :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <|
        Filter.Eventually.of_forall fun t ht ↦ hh_nn t ⟨ht.1, lt_trans ht.2 hx.2⟩
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh_x_int hh_x_ae,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le]
    have hw_nn : 0 ≤ x ^ (α - 2) * ∫ s in (1 : ℝ)..x, y₀ s :=
      mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx.1).le _)
        (intervalIntegral.integral_nonneg hx.1.le fun s _ ↦ abs_nonneg _)
    rw [← ENNReal.ofReal_mul hw_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hcs
      (Real.rpow_nonneg (lt_trans zero_lt_one hx.1).le (α - 2))
    linarith
  have hrhs_eq :
      ∫⁻ t in Ioo 1 b,
        ENNReal.ofReal ((optimalIntegralHardyConst α 1 b)⁻¹ * t ^ α * y₀ t * h t) =
      ∫⁻ t in Ioo 1 b,
        ENNReal.ofReal ((optimalIntegralHardyConst α 1 b)⁻¹ * (t ^ α * ‖f t‖ ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hne : y₀ t ≠ 0 := (hy₀_pos t ⟨ht.1.le, ht.2⟩).ne'
    congr 1
    dsimp [h]
    field_simp [hne]
  have hle_enn :
      ∫⁻ x in Ioo 1 b, ENNReal.ofReal (x ^ (α - 2) * (∫ t in (1 : ℝ)..x, ‖f t‖) ^ 2) ≤
      ∫⁻ t in Ioo 1 b,
        ENNReal.ofReal ((optimalIntegralHardyConst α 1 b)⁻¹ * (t ^ α * ‖f t‖ ^ 2)) :=
    hlhs_le.trans (hswap.trans hrhs_eq).le
  have hlhs_int :
      IntegrableOn (fun x ↦ x ^ (α - 2) * (∫ t in (1 : ℝ)..x, ‖f t‖) ^ 2) (Ioo 1 b) volume := by
    have hprim : ContinuousOn (fun x ↦ ∫ t in (1 : ℝ)..x, ‖f t‖) (Icc 1 b) := by
      simpa only [uIcc_of_le hb.le] using
        intervalIntegral.continuousOn_primitive_interval'
          (intervalIntegrable_norm_of_integrableOn_sq hb.le hf)
          (by rw [uIcc_of_le hb.le]; exact left_mem_Icc.mpr hb.le)
    exact ((continuousOn_rpow_Icc zero_lt_one (α - 2)).mul (hprim.pow 2)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hlhs_ae :
      0 ≤ᵐ[volume.restrict (Ioo 1 b)] fun x ↦ x ^ (α - 2) * (∫ t in (1 : ℝ)..x, ‖f t‖) ^ 2 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr <|
      Filter.Eventually.of_forall fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx.1).le _) (sq_nonneg _)
  have hrhs_int_base : IntegrableOn (fun t ↦ t ^ α * ‖f t‖ ^ 2) (Ioo 1 b) volume :=
    integrableOn_mul_of_continuousOn_Icc (continuousOn_rpow_Icc zero_lt_one α) hf
  have hrhs_int :
      IntegrableOn (fun t ↦ (optimalIntegralHardyConst α 1 b)⁻¹ * (t ^ α * ‖f t‖ ^ 2))
        (Ioo 1 b) volume :=
    hrhs_int_base.const_mul _
  have hrhs_ae :
      0 ≤ᵐ[volume.restrict (Ioo 1 b)]
        fun t ↦ (optimalIntegralHardyConst α 1 b)⁻¹ * (t ^ α * ‖f t‖ ^ 2) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr <|
      Filter.Eventually.of_forall fun t ht ↦
        mul_nonneg (inv_nonneg.mpr hLpos.le)
          (mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one ht.1).le _) (sq_nonneg _))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hlhs_int hlhs_ae,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_ae,
    MeasureTheory.integral_const_mul] at hle_enn
  have hrhs_nn : 0 ≤ (optimalIntegralHardyConst α 1 b)⁻¹ * ∫ t in Ioo 1 b, t ^ α * ‖f t‖ ^ 2 := by
    refine mul_nonneg (inv_nonneg.mpr hLpos.le) ?_
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one ht.1).le _) (sq_nonneg _)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_enn
  have hmul := mul_le_mul_of_nonneg_left hreal hLpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hmul

/-- The unified extremal function `optimalIntegralHardyExtremal α 1 b` belongs to `L²((1, b))`. -/
theorem integrableOn_sq_optimalIntegralHardyExtremal_unit (α b : ℝ) :
    IntegrableOn (fun x ↦ ‖optimalIntegralHardyExtremal α 1 b x‖ ^ 2) (Ioo 1 b) volume :=
  (((continuousOn_optimalIntegralHardyExtremal α b).norm).pow 2).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

/-- Equality holds in `integralHardy_ineq_unit_allAlpha` for `optimalIntegralHardyExtremal α 1 b`.
-/
theorem integralHardy_equality_extremal_unit_allAlpha {α b : ℝ} (hb : 1 < b) :
    optimalIntegralHardyConst α 1 b *
      ∫ x in Ioo 1 b, x ^ (α - 2) *
        (∫ t in (1 : ℝ)..x, ‖optimalIntegralHardyExtremal α 1 b t‖) ^ 2 =
      ∫ x in Ioo 1 b, x ^ α * ‖optimalIntegralHardyExtremal α 1 b x‖ ^ 2 := by
  let y₀ : ℝ → ℝ := fun t ↦ |optimalIntegralHardyExtremal α 1 b t|
  have hLpos : 0 < optimalIntegralHardyConst α 1 b := optimalIntegralHardyConst_pos zero_lt_one hb
  have hy₀_cont : ContinuousOn y₀ (Icc 1 b) :=
    (continuousOn_optimalIntegralHardyExtremal α b).abs
  have hy₀_meas : AEMeasurable y₀ (volume.restrict (Ioo 1 b)) :=
    (hy₀_cont.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hswap := lintegral_swap_extremal (α := α) hb hy₀_meas fun t _ ↦ abs_nonneg _
  have hlhs_eq :
      ∫⁻ x in Ioo 1 b, ENNReal.ofReal (x ^ (α - 2) * (∫ t in (1 : ℝ)..x, y₀ t) ^ 2) =
      ∫⁻ x in Ioo 1 b,
        ENNReal.ofReal (x ^ (α - 2) * ∫ s in (1 : ℝ)..x, y₀ s) *
          ∫⁻ t in Ioo 1 x, ENNReal.ofReal (y₀ t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hy₀_x_int : IntegrableOn y₀ (Ioo 1 x) volume :=
      (hy₀_cont.mono (Icc_subset_Icc le_rfl hx.2.le)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hy₀_x_ae : 0 ≤ᵐ[volume.restrict (Ioo 1 x)] y₀ :=
      Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hy₀_x_int hy₀_x_ae,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le]
    have hw_nn : 0 ≤ x ^ (α - 2) * ∫ s in (1 : ℝ)..x, y₀ s :=
      mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx.1).le _)
        (intervalIntegral.integral_nonneg hx.1.le fun _ _ ↦ abs_nonneg _)
    rw [← ENNReal.ofReal_mul hw_nn]
    congr 1
    ring
  have hrhs_eq :
      ∫⁻ t in Ioo 1 b,
        ENNReal.ofReal ((optimalIntegralHardyConst α 1 b)⁻¹ * t ^ α * y₀ t * y₀ t) =
      ∫⁻ t in Ioo 1 b,
        ENNReal.ofReal ((optimalIntegralHardyConst α 1 b)⁻¹ * (t ^ α * y₀ t ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    congr 1
    ring
  have heq_enn := hlhs_eq.trans (hswap.trans hrhs_eq)
  have hprim : ContinuousOn (fun x ↦ ∫ t in (1 : ℝ)..x, y₀ t) (Icc 1 b) := by
    simpa only [uIcc_of_le hb.le] using
      intervalIntegral.continuousOn_primitive_interval'
        (hy₀_cont.intervalIntegrable_of_Icc hb.le)
        (by rw [uIcc_of_le hb.le]; exact left_mem_Icc.mpr hb.le)
  have hlhs_int :
      IntegrableOn (fun x ↦ x ^ (α - 2) * (∫ t in (1 : ℝ)..x, y₀ t) ^ 2) (Ioo 1 b) volume :=
    ((continuousOn_rpow_Icc zero_lt_one (α - 2)).mul (hprim.pow 2)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hlhs_ae :
      0 ≤ᵐ[volume.restrict (Ioo 1 b)] fun x ↦ x ^ (α - 2) * (∫ t in (1 : ℝ)..x, y₀ t) ^ 2 :=
    (ae_restrict_iff' measurableSet_Ioo).mpr <|
      Filter.Eventually.of_forall fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx.1).le _) (sq_nonneg _)
  have hrhs_int :
      IntegrableOn (fun t ↦ (optimalIntegralHardyConst α 1 b)⁻¹ * (t ^ α * y₀ t ^ 2))
        (Ioo 1 b) volume :=
    ((continuousOn_rpow_Icc zero_lt_one α).mul (hy₀_cont.pow 2)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self |>.const_mul _
  have hrhs_ae :
      0 ≤ᵐ[volume.restrict (Ioo 1 b)]
        fun t ↦ (optimalIntegralHardyConst α 1 b)⁻¹ * (t ^ α * y₀ t ^ 2) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr <|
      Filter.Eventually.of_forall fun t ht ↦
        mul_nonneg (inv_nonneg.mpr hLpos.le)
          (mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one ht.1).le _) (sq_nonneg _))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hlhs_int hlhs_ae,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_ae,
    MeasureTheory.integral_const_mul] at heq_enn
  have hlhs_nn : 0 ≤ ∫ x in Ioo 1 b, x ^ (α - 2) * (∫ t in (1 : ℝ)..x, y₀ t) ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one hx.1).le _) (sq_nonneg _)
  have hrhs_nn : 0 ≤ (optimalIntegralHardyConst α 1 b)⁻¹ * ∫ t in Ioo 1 b, t ^ α * y₀ t ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hLpos.le) <|
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one ht.1).le _) (sq_nonneg _)
  have hreal := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp heq_enn
  have hmul := congr_arg (optimalIntegralHardyConst α 1 b * ·) hreal
  rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hmul
  simpa only [y₀, Real.norm_eq_abs] using hmul

private lemma extremal_unit_lhs_pos {α b : ℝ} (hb : 1 < b) :
    0 < ∫ x in Ioo 1 b, x ^ (α - 2) *
      (∫ t in (1 : ℝ)..x, ‖optimalIntegralHardyExtremal α 1 b t‖) ^ 2 := by
  have hLpos : 0 < optimalIntegralHardyConst α 1 b := optimalIntegralHardyConst_pos zero_lt_one hb
  have hrhs_pos : 0 < ∫ x in Ioo 1 b, x ^ α * ‖optimalIntegralHardyExtremal α 1 b x‖ ^ 2 := by
    let g : ℝ → ℝ := fun x ↦ x ^ α * ‖optimalIntegralHardyExtremal α 1 b x‖ ^ 2
    have hg_cont : ContinuousOn g (Icc 1 b) :=
      (continuousOn_rpow_Icc zero_lt_one α).mul
        (((continuousOn_optimalIntegralHardyExtremal α b).norm).pow 2)
    have hg_int : IntegrableOn g (Ioo 1 b) volume :=
      hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hg_pos : ∀ x ∈ Ioo 1 b, 0 < g x := fun x hx ↦
      mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx.1) _)
        (sq_pos_of_pos (norm_pos_iff.mpr
          (optimalIntegralHardyExtremal_ne_zero hb ⟨hx.1.le, hx.2⟩)))
    have hg_ae : 0 ≤ᵐ[volume.restrict (Ioo 1 b)] g :=
      (ae_restrict_iff' measurableSet_Ioo).mpr <|
        Filter.Eventually.of_forall fun x hx ↦ (hg_pos x hx).le
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hg_ae hg_int]
    have hsupp : Ioo 1 b ⊆ Function.support g := fun x hx ↦ (hg_pos x hx).ne'
    rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_eq_right.mpr hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)
  rw [← integralHardy_equality_extremal_unit_allAlpha hb] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos hLpos.le

/-- Optimality of `optimalIntegralHardyConst α 1 b` in the power-weighted integral Hardy
inequality on `(1, b)` for every `α : ℝ`. -/
theorem integralHardyConst_unit_optimal_allAlpha {𝕜 : Type*} [RCLike 𝕜] {α b L : ℝ}
    (hb : 1 < b)
    (hL : ∀ f : ℝ → 𝕜, IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo 1 b) volume →
      L * ∫ x in Ioo 1 b, x ^ (α - 2) * (∫ t in (1 : ℝ)..x, ‖f t‖) ^ 2 ≤
        ∫ x in Ioo 1 b, x ^ α * ‖f x‖ ^ 2) :
    L ≤ optimalIntegralHardyConst α 1 b := by
  let f : ℝ → 𝕜 := fun x ↦ (optimalIntegralHardyExtremal α 1 b x : 𝕜)
  have hnorm : ∀ x, ‖f x‖ = ‖optimalIntegralHardyExtremal α 1 b x‖ := fun x ↦ by
    simp [f, Real.norm_eq_abs]
  have hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo 1 b) volume := by
    simpa only [hnorm] using integrableOn_sq_optimalIntegralHardyExtremal_unit α b
  have hineq := hL f hf
  simp_rw [hnorm] at hineq
  rw [← integralHardy_equality_extremal_unit_allAlpha hb] at hineq
  exact le_of_mul_le_mul_right hineq (extremal_unit_lhs_pos hb)

/-- Optimal power-weighted integral Hardy inequality on `(1, b)` in the subcritical trigonometric
regime `α ≠ 1`, `(α - 1) * log b < 2`. -/
theorem integralHardy_ineq_unit {𝕜 : Type*} [RCLike 𝕜] {α b : ℝ} (hb : 1 < b) (hα : α ≠ 1)
    (hcond : (α - 1) * Real.log b < 2) {f : ℝ → 𝕜}
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo 1 b) volume) :
    ((1 - α) ^ 2 / 4 + tanHardyRoot α 1 b ^ 2) *
      ∫ x in Ioo 1 b, x ^ (α - 2) * (∫ t in (1 : ℝ)..x, ‖f t‖) ^ 2 ≤
        ∫ x in Ioo 1 b, x ^ α * ‖f x‖ ^ 2 := by
  have hcond' : (α - 1) * Real.log (b / 1) < 2 := by simpa using hcond
  rw [← optimalIntegralHardyConst_eq_tan hα hcond']
  exact integralHardy_ineq_unit_allAlpha hb hf

/-- Membership of the trigonometric extremal `tanHardyExtremal α 1 C₀` in `L²((1, b))`. -/
theorem integrableOn_sq_tanHardyExtremal_unit (α C₀ b : ℝ) :
    IntegrableOn (fun x ↦ ‖tanHardyExtremal α 1 C₀ x‖ ^ 2) (Ioo 1 b) volume :=
  (((continuousOn_tanHardyExtremal α C₀ b).norm).pow 2).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

/-- Equality attainment in `integralHardy_ineq_unit` for
`tanHardyExtremal α 1 (tanHardyRoot α 1 b)`. -/
theorem integralHardy_equality_extremal_unit {α b : ℝ} (hb : 1 < b) (hα : α ≠ 1)
    (hcond : (α - 1) * Real.log b < 2) :
    ((1 - α) ^ 2 / 4 + tanHardyRoot α 1 b ^ 2) *
      ∫ x in Ioo 1 b, x ^ (α - 2) *
        (∫ t in (1 : ℝ)..x, ‖tanHardyExtremal α 1 (tanHardyRoot α 1 b) t‖) ^ 2 =
      ∫ x in Ioo 1 b, x ^ α * ‖tanHardyExtremal α 1 (tanHardyRoot α 1 b) x‖ ^ 2 := by
  have hcond' : (α - 1) * Real.log (b / 1) < 2 := by simpa using hcond
  have hconst := optimalIntegralHardyConst_eq_tan hα hcond'
  have hext : ∀ x, optimalIntegralHardyExtremal α 1 b x =
      tanHardyExtremal α 1 (tanHardyRoot α 1 b) x :=
    optimalIntegralHardyExtremal_eq_tan hα hcond'
  simpa only [hconst, hext] using integralHardy_equality_extremal_unit_allAlpha (α := α) hb

/-- Optimality of `(1 - α) ^ 2 / 4 + tanHardyRoot α 1 b ^ 2` in the power-weighted integral Hardy
inequality on `(1, b)`. -/
theorem integralHardyConst_unit_optimal {𝕜 : Type*} [RCLike 𝕜] {α b L : ℝ} (hb : 1 < b)
    (hα : α ≠ 1) (hcond : (α - 1) * Real.log b < 2)
    (hL : ∀ f : ℝ → 𝕜, IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioo 1 b) volume →
      L * ∫ x in Ioo 1 b, x ^ (α - 2) * (∫ t in (1 : ℝ)..x, ‖f t‖) ^ 2 ≤
        ∫ x in Ioo 1 b, x ^ α * ‖f x‖ ^ 2) :
    L ≤ (1 - α) ^ 2 / 4 + tanHardyRoot α 1 b ^ 2 := by
  have hcond' : (α - 1) * Real.log (b / 1) < 2 := by simpa using hcond
  rw [← optimalIntegralHardyConst_eq_tan hα hcond']
  exact integralHardyConst_unit_optimal_allAlpha hb hL

/-! ### Part 2: Integral Hardy inequality on `(a, b)` via scaling -/

/-- Unified power-weighted integral Hardy inequality on `(a, b)` valid for every `0 < a < b`,
every `α : ℝ`, and every `h ∈ L²((a, b); 𝕜)`. -/
theorem integralHardy_ineq_allAlpha {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a)
    (hab : a < b) {h : ℝ → 𝕜} (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    optimalIntegralHardyConst α a b *
      ∫ x in Ioo a b, x ^ (α - 2) * (∫ t in a..x, ‖h t‖) ^ 2 ≤
        ∫ x in Ioo a b, x ^ α * ‖h x‖ ^ 2 := by
  have h1 : 1 < b / a := (one_lt_div ha).mpr hab
  have hhat : IntegrableOn (fun t ↦ ‖h (a * t)‖ ^ 2) (Ioo 1 (b / a)) volume :=
    integrableOn_Ioo_comp_mul_left ha hab hh
  have hineq := integralHardy_ineq_unit_allAlpha (α := α) h1 hhat
  rw [← optimalIntegralHardyConst_div_one ha, integral_lhs_scale ha hab h,
    integral_rhs_scale ha hab h] at hineq
  have hfac : 0 < a ^ (-α) * a⁻¹ := mul_pos (Real.rpow_pos_of_pos ha _) (inv_pos.mpr ha)
  have hrew : optimalIntegralHardyConst α a b *
      (a ^ (-α) * a⁻¹ * ∫ x in Ioo a b, x ^ (α - 2) * (∫ u in a..x, ‖h u‖) ^ 2) =
      (a ^ (-α) * a⁻¹) * (optimalIntegralHardyConst α a b *
        ∫ x in Ioo a b, x ^ (α - 2) * (∫ u in a..x, ‖h u‖) ^ 2) := by ring
  rw [hrew] at hineq
  exact le_of_mul_le_mul_left hineq hfac

/-- The unified extremal function `optimalIntegralHardyExtremal α a b` belongs to `L²((a, b))`
for `0 < a`. -/
theorem integrableOn_sq_optimalIntegralHardyExtremal {α a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x ↦ ‖optimalIntegralHardyExtremal α a b x‖ ^ 2) (Ioo a b) volume := by
  have hcont : ContinuousOn (optimalIntegralHardyExtremal α a b) (Icc a b) := by
    have hfn : optimalIntegralHardyExtremal α a b =
        fun x ↦ optimalIntegralHardyExtremal α 1 (b / a) (x / a) :=
      funext fun _ ↦ optimalIntegralHardyExtremal_scale ha
    rw [hfn]
    refine (continuousOn_optimalIntegralHardyExtremal α (b / a)).comp
      (continuousOn_id.div_const a) fun x hx ↦ ?_
    exact ⟨(one_le_div ha).mpr hx.1, (div_le_div_iff_of_pos_right ha).mpr hx.2⟩
  exact (hcont.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Equality holds in `integralHardy_ineq_allAlpha` for `optimalIntegralHardyExtremal α a b`. -/
theorem integralHardy_equality_extremal_allAlpha {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    optimalIntegralHardyConst α a b *
      ∫ x in Ioo a b, x ^ (α - 2) *
        (∫ t in a..x, ‖optimalIntegralHardyExtremal α a b t‖) ^ 2 =
      ∫ x in Ioo a b, x ^ α * ‖optimalIntegralHardyExtremal α a b x‖ ^ 2 := by
  have h1 : 1 < b / a := (one_lt_div ha).mpr hab
  have heq := integralHardy_equality_extremal_unit_allAlpha (α := α) h1
  have hscale : ∀ t, optimalIntegralHardyExtremal α a b (a * t) =
      optimalIntegralHardyExtremal α 1 (b / a) t := fun t ↦ by
    rw [optimalIntegralHardyExtremal_scale ha, mul_div_cancel_left₀ t ha.ne']
  simp_rw [← hscale] at heq
  rw [← optimalIntegralHardyConst_div_one ha,
    integral_lhs_scale ha hab (optimalIntegralHardyExtremal α a b),
    integral_rhs_scale ha hab (optimalIntegralHardyExtremal α a b)] at heq
  have hfac : a ^ (-α) * a⁻¹ ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos ha _) (inv_pos.mpr ha)).ne'
  have hrew : optimalIntegralHardyConst α a b *
      (a ^ (-α) * a⁻¹ * ∫ x in Ioo a b, x ^ (α - 2) *
        (∫ u in a..x, ‖optimalIntegralHardyExtremal α a b u‖) ^ 2) =
      (a ^ (-α) * a⁻¹) * (optimalIntegralHardyConst α a b *
        ∫ x in Ioo a b, x ^ (α - 2) *
          (∫ u in a..x, ‖optimalIntegralHardyExtremal α a b u‖) ^ 2) := by ring
  rw [hrew] at heq
  exact mul_left_cancel₀ hfac heq

/-- Optimality of `optimalIntegralHardyConst α a b` in the power-weighted integral Hardy
inequality on `(a, b)` for every `0 < a < b` and `α : ℝ`. -/
theorem integralHardyConst_optimal_allAlpha {𝕜 : Type*} [RCLike 𝕜] {α a b L : ℝ} (ha : 0 < a)
    (hab : a < b)
    (hL : ∀ h : ℝ → 𝕜, IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume →
      L * ∫ x in Ioo a b, x ^ (α - 2) * (∫ t in a..x, ‖h t‖) ^ 2 ≤
        ∫ x in Ioo a b, x ^ α * ‖h x‖ ^ 2) :
    L ≤ optimalIntegralHardyConst α a b := by
  have h1 : 1 < b / a := (one_lt_div ha).mpr hab
  rw [optimalIntegralHardyConst_div_one ha]
  refine integralHardyConst_unit_optimal_allAlpha (𝕜 := 𝕜) h1 fun f hf ↦ ?_
  let h : ℝ → 𝕜 := fun x ↦ f (x / a)
  have hhat : ∀ t, h (a * t) = f t := fun t ↦ by simp [h, mul_div_cancel_left₀ t ha.ne']
  have hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    have hint : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 1 (b / a) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h1.le).mpr hf
    have hcomp := hint.comp_mul_left (c := a⁻¹)
    simpa only [h, one_div, inv_inv, div_inv_eq_mul, one_mul, div_mul_cancel₀ _ ha.ne',
      inv_mul_eq_div] using hcomp
  have hineq := hL h hh
  have hfac : 0 < a ^ (-α) * a⁻¹ := mul_pos (Real.rpow_pos_of_pos ha _) (inv_pos.mpr ha)
  have hmul := mul_le_mul_of_nonneg_left hineq hfac.le
  have hlhs := integral_lhs_scale (α := α) ha hab h
  have hrhs := integral_rhs_scale (α := α) ha hab h
  simp_rw [hhat] at hlhs hrhs
  rw [hlhs, hrhs]
  linarith

/-- Optimal power-weighted integral Hardy inequality on `(a, b)` for `0 < a < b`, `α ≠ 1`, and
`IsTanHardyRoot α a b β`. -/
theorem integralHardy_ineq {𝕜 : Type*} [RCLike 𝕜] {α a b β : ℝ} (ha : 0 < a) (hab : a < b)
    (hα : α ≠ 1) (hβ : IsTanHardyRoot α a b β) {h : ℝ → 𝕜}
    (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    ((1 - α) ^ 2 / 4 + β ^ 2) *
      ∫ x in Ioo a b, x ^ (α - 2) * (∫ t in a..x, ‖h t‖) ^ 2 ≤
        ∫ x in Ioo a b, x ^ α * ‖h x‖ ^ 2 := by
  have hcond : (α - 1) * Real.log (b / a) < 2 :=
    (exists_isTanHardyRoot_iff ha hab hα).mp ⟨β, hβ⟩
  have hroot : tanHardyRoot α a b = β := tanHardyRoot_eq_of_isTanHardyRoot ha hab hα hβ
  rw [← hroot, ← optimalIntegralHardyConst_eq_tan hα hcond]
  exact integralHardy_ineq_allAlpha ha hab hh

/-- Membership of the trigonometric extremal `tanHardyExtremal α a β` in `L²((a, b))` for
`0 < a`. -/
theorem integrableOn_sq_tanHardyExtremal {α a b β : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x ↦ ‖tanHardyExtremal α a β x‖ ^ 2) (Ioo a b) volume := by
  have hcont : ContinuousOn (tanHardyExtremal α a β) (Icc a b) := by
    have hfn : tanHardyExtremal α a β = fun x ↦ tanHardyExtremal α 1 β (x / a) :=
      funext fun _ ↦ tanHardyExtremal_scale α a β _
    rw [hfn]
    refine (continuousOn_tanHardyExtremal α β (b / a)).comp (continuousOn_id.div_const a)
      fun x hx ↦ ⟨(one_le_div ha).mpr hx.1, (div_le_div_iff_of_pos_right ha).mpr hx.2⟩
  exact (hcont.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Equality attainment in `integralHardy_ineq` for `tanHardyExtremal α a β`. -/
theorem integralHardy_equality_extremal {α a b β : ℝ} (ha : 0 < a) (hab : a < b)
    (hα : α ≠ 1) (hβ : IsTanHardyRoot α a b β) :
    ((1 - α) ^ 2 / 4 + β ^ 2) *
      ∫ x in Ioo a b, x ^ (α - 2) * (∫ t in a..x, ‖tanHardyExtremal α a β t‖) ^ 2 =
      ∫ x in Ioo a b, x ^ α * ‖tanHardyExtremal α a β x‖ ^ 2 := by
  have hcond : (α - 1) * Real.log (b / a) < 2 :=
    (exists_isTanHardyRoot_iff ha hab hα).mp ⟨β, hβ⟩
  have hroot : tanHardyRoot α a b = β := tanHardyRoot_eq_of_isTanHardyRoot ha hab hα hβ
  have hconst : optimalIntegralHardyConst α a b = (1 - α) ^ 2 / 4 + β ^ 2 := by
    rw [optimalIntegralHardyConst_eq_tan hα hcond, hroot]
  have hext : ∀ x, optimalIntegralHardyExtremal α a b x = tanHardyExtremal α a β x := fun x ↦ by
    rw [optimalIntegralHardyExtremal_eq_tan hα hcond, hroot]
  simpa only [hconst, hext] using integralHardy_equality_extremal_allAlpha (α := α) ha hab

/-- Optimality of `(1 - α) ^ 2 / 4 + β ^ 2` in the power-weighted integral Hardy inequality on
`(a, b)`. -/
theorem integralHardyConst_optimal {𝕜 : Type*} [RCLike 𝕜] {α a b β L : ℝ} (ha : 0 < a)
    (hab : a < b) (hα : α ≠ 1) (hβ : IsTanHardyRoot α a b β)
    (hL : ∀ h : ℝ → 𝕜, IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume →
      L * ∫ x in Ioo a b, x ^ (α - 2) * (∫ t in a..x, ‖h t‖) ^ 2 ≤
        ∫ x in Ioo a b, x ^ α * ‖h x‖ ^ 2) :
    L ≤ (1 - α) ^ 2 / 4 + β ^ 2 := by
  have hcond : (α - 1) * Real.log (b / a) < 2 :=
    (exists_isTanHardyRoot_iff ha hab hα).mp ⟨β, hβ⟩
  have hroot : tanHardyRoot α a b = β := tanHardyRoot_eq_of_isTanHardyRoot ha hab hα hβ
  rw [← hroot, ← optimalIntegralHardyConst_eq_tan hα hcond]
  exact integralHardyConst_optimal_allAlpha ha hab hL

end Papers.arxiv_2408_01884
