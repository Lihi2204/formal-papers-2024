module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Mendelson, Grigoris Paouris, Roman
   Vershynin, "Can we spot a fake?", arXiv:2410.18880 (v2), https://arxiv.org/abs/2410.18880.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Maurey–Samson Convex Concentration on `[0, 1]ⁿ` (`arXiv:2410.18880v2`, Section 4)

This module proves the dimension-free Maurey–Samson infimal-convolution MGF and lower-tail
concentration inequalities for continuous convex Lipschitz functions on product probability spaces
supported on `[0, 1]ⁿ` (used in Theorem 4.2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_18880

private lemma sq_pos_one_sub_le_two_mul_kl {t : ℝ} (ht : 0 ≤ t) :
    (max 0 (1 - t)) ^ 2 ≤ 2 * (t * Real.log t - t + 1) := by
  by_cases ht1 : 1 ≤ t
  · rw [max_eq_left (by linarith)]
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hinv_log : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at hinv_log
    have hmul : t * (-Real.log t) ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv_log ht
    have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
    linarith
  · push Not at ht1
    rw [max_eq_right (by linarith)]
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    let g : ℝ → ℝ := fun s ↦ 2 * (s * Real.log s - s + 1) - (1 - s) ^ 2
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      refine ContinuousOn.sub ?_ (by fun_prop)
      refine continuousOn_const.mul (ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id)
        continuousOn_const)
      exact Real.continuous_mul_log.continuousOn
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) := by
      rw [interior_Icc]
      intro s hs
      have hs0 : s ≠ 0 := hs.1.ne'
      have hd1 : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log s + s * s⁻¹) s :=
        (hasDerivAt_id s).mul (Real.hasDerivAt_log hs0)
      have hd2 : HasDerivAt (fun x ↦ (1 - x) ^ 2) (↑2 * (1 - s) ^ (2 - 1) * (0 - 1)) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2
      exact (((hd1.sub (hasDerivAt_id s)).add (hasDerivAt_const s (1 : ℝ))).const_mul 2
        |>.sub hd2).differentiableAt.differentiableWithinAt
    have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont hg_diff fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hs0 : s ≠ 0 := hs.1.ne'
      have hd1 : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log s + s * s⁻¹) s :=
        (hasDerivAt_id s).mul (Real.hasDerivAt_log hs0)
      have hd2 : HasDerivAt (fun x ↦ (1 - x) ^ 2) (↑2 * (1 - s) ^ (2 - 1) * (0 - 1)) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2
      have hdg : HasDerivAt g
          (2 * (1 * Real.log s + s * s⁻¹ - 1 + 0) - ↑2 * (1 - s) ^ (2 - 1) * (0 - 1)) s :=
        ((hd1.sub (hasDerivAt_id s)).add (hasDerivAt_const s (1 : ℝ))).const_mul 2
          |>.sub hd2
      rw [hdg.deriv]
      have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
      have hlog : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs.1
      nlinarith
    have hle := hg_anti ⟨ht_pos.le, ht1.le⟩ ⟨zero_le_one, le_rfl⟩ ht1.le
    dsimp [g] at hle
    simp only [Real.log_one, mul_zero, zero_sub, neg_add_cancel, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
    linarith

private def unitIntervalInfConv (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun z : ℝ ↦ φ z + (1 / 2) * (x - z) ^ 2) '' Set.Icc 0 1)

private lemma exists_isMinOn_unitIntervalInfConv {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    ∃ z₀ ∈ Set.Icc (0 : ℝ) 1,
      unitIntervalInfConv φ x = φ z₀ + (1 / 2) * (x - z₀) ^ 2 := by
  have hcont : Continuous (fun z : ℝ ↦ φ z + (1 / 2) * (x - z) ^ 2) := by fun_prop
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont.continuousOn
  refine ⟨z₀, hz₀_mem, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨φ z₀ + (1 / 2) * (x - z₀) ^ 2, by rintro _ ⟨z, hz, rfl⟩; exact hz₀_min hz⟩
      ⟨z₀, hz₀_mem, rfl⟩
  · exact le_csInf ⟨φ z₀ + (1 / 2) * (x - z₀) ^ 2, ⟨z₀, hz₀_mem, rfl⟩⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact hz₀_min hz)

private lemma unitIntervalInfConv_le {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalInfConv φ x ≤ φ z + (1 / 2) * (x - z) ^ 2 := by
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := exists_isMinOn_unitIntervalInfConv hφ x
  refine csInf_le ⟨φ z₀ + (1 / 2) * (x - z₀) ^ 2, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  have hcont : Continuous (fun u : ℝ ↦ φ u + (1 / 2) * (x - u) ^ 2) := by fun_prop
  obtain ⟨z₁, hz₁_mem, hz₁_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont.continuousOn
  have h01 : φ z₀ + (1 / 2) * (x - z₀) ^ 2 = φ z₁ + (1 / 2) * (x - z₁) ^ 2 := by
    rw [← hz₀_eq]
    exact le_antisymm (csInf_le ⟨φ z₁ + (1 / 2) * (x - z₁) ^ 2,
      by rintro _ ⟨u, hu, rfl⟩; exact hz₁_min hu⟩ ⟨z₁, hz₁_mem, rfl⟩)
      (le_csInf ⟨φ z₁ + (1 / 2) * (x - z₁) ^ 2, ⟨z₁, hz₁_mem, rfl⟩⟩
        (by rintro _ ⟨u, hu, rfl⟩; exact hz₁_min hu))
  rw [h01]; exact hz₁_min hw

private lemma continuous_unitIntervalInfConv {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (unitIntervalInfConv φ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let δ : ℝ := min 1 (ε / (|x| + 4))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  rw [Real.dist_eq] at hx' ⊢
  have hdiff_bound : ∀ a b : ℝ, |a - x| < 1 → |a - b| < 1 →
      unitIntervalInfConv φ a - unitIntervalInfConv φ b ≤ (|x| + 3) * |a - b| := by
    intro a b ha hab
    obtain ⟨zb, hzb, hzb_eq⟩ := exists_isMinOn_unitIntervalInfConv hφ b
    have hle := unitIntervalInfConv_le hφ a hzb
    have hsq : (a - zb) ^ 2 - (b - zb) ^ 2 = (a - b) * (a + b - 2 * zb) := by ring
    have hab_sum : |a + b - 2 * zb| ≤ 2 * (|x| + 3) := by
      have ha_abs : |a| ≤ |x| + 1 := by
        have := abs_sub_abs_le_abs_sub a x; linarith
      have hb_abs : |b| ≤ |x| + 2 := by
        have hbx : |b - x| ≤ |b - a| + |a - x| := by
          simpa using abs_add_le (b - a) (a - x)
        have hba : |b - a| < 1 := by rwa [abs_sub_comm]
        have := abs_sub_abs_le_abs_sub b x; linarith
      have hzb_abs : |zb| ≤ 1 := abs_le.mpr ⟨by linarith [hzb.1], hzb.2⟩
      calc |a + b - 2 * zb| ≤ |a| + |b| + 2 * |zb| := by
            calc |a + b - 2 * zb| ≤ |a + b| + |2 * zb| := abs_sub _ _
              _ ≤ |a| + |b| + 2 * |zb| := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_add_le a b]
        _ ≤ (|x| + 1) + (|x| + 2) + 2 * 1 := by linarith
        _ ≤ 2 * (|x| + 3) := by linarith
    have hprod : (a - b) * (a + b - 2 * zb) ≤ |a - b| * (2 * (|x| + 3)) := by
      calc (a - b) * (a + b - 2 * zb) ≤ |(a - b) * (a + b - 2 * zb)| := le_abs_self _
        _ = |a - b| * |a + b - 2 * zb| := abs_mul _ _
        _ ≤ |a - b| * (2 * (|x| + 3)) :=
            mul_le_mul_of_nonneg_left hab_sum (abs_nonneg _)
    linarith
  have hxx' : |x' - x| < 1 := lt_of_lt_of_le hx' (min_le_left _ _)
  have hx'x : |x - x'| < 1 := by rwa [abs_sub_comm]
  have h1 := hdiff_bound x' x hxx' hxx'
  have h2 := hdiff_bound x x' (by simp) hx'x
  rw [abs_sub_comm x x'] at h2
  have hmul : (|x| + 3) * |x' - x| < ε := by
    have hle1 : |x' - x| ≤ ε / (|x| + 4) := le_of_lt (lt_of_lt_of_le hx' (min_le_right _ _))
    calc (|x| + 3) * |x' - x| ≤ (|x| + 3) * (ε / (|x| + 4)) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ < (|x| + 4) * (ε / (|x| + 4)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- One-dimensional Maurey–Samson infimal-convolution inequality on `[0, 1]`: for any probability
measure `μ` supported on `[0, 1]` and any continuous convex function `φ : ℝ → ℝ`,
`∫ x, exp (-φ x) ∂μ ≤ exp (-∫ x, unitIntervalInfConv φ x ∂μ)`. -/
private lemma unitIntervalInfConv_exp_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_conv : ConvexOn ℝ (Set.Icc 0 1) φ) :
    ∫ x, Real.exp (-φ x) ∂μ ≤ Real.exp (-∫ x, unitIntervalInfConv φ x ∂μ) := by
  have hint_exp : Integrable (fun x ↦ Real.exp (-φ x)) μ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Real.continuous_exp.comp hφ_cont.neg).continuousOn
    refine (integrable_const M).mono'
      (by fun_prop : Measurable fun x ↦ Real.exp (-φ x)).aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hM x hx
  have hint_φ : Integrable φ μ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
    refine (integrable_const M).mono' hφ_cont.aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    exact hM x hx
  have hint_Q : Integrable (unitIntervalInfConv φ) μ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_unitIntervalInfConv hφ_cont).continuousOn
    refine (integrable_const M).mono'
      (continuous_unitIntervalInfConv hφ_cont).aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    exact hM x hx
  set Z : ℝ := ∫ x, Real.exp (-φ x) ∂μ
  have hZ_pos : 0 < Z := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_exp]
    have hsupp_eq : Function.support (fun x ↦ Real.exp (-φ x)) = Set.univ := by
      ext x; simp [Function.mem_support, (Real.exp_pos _).ne']
    rw [hsupp_eq, measure_univ]
    exact zero_lt_one
  let h : ℝ → ℝ := fun x ↦ Real.exp (-φ x) / Z
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hh_int : Integrable h μ := hint_exp.div_const Z
  have hh_one : ∫ x, h x ∂μ = 1 := by
    simp only [h, integral_div, Z, div_self hZ_pos.ne']
  have hlog_h : ∀ x, h x * Real.log (h x) = -φ x * h x - h x * Real.log Z := by
    intro x
    have hpos : 0 < h x := div_pos (Real.exp_pos _) hZ_pos
    rw [show h x = Real.exp (-φ x) / Z from rfl, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne',
      Real.log_exp]
    ring
  have hint_hφ : Integrable (fun x ↦ φ x * h x) μ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
    refine (hh_int.const_mul M).mono'
      (hφ_cont.mul (by fun_prop : Continuous h)).aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg x)]
    exact mul_le_mul_of_nonneg_right (hM x hx) (hh_nonneg x)
  have hint_hQ : Integrable (fun x ↦ unitIntervalInfConv φ x * h x) μ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_unitIntervalInfConv hφ_cont).continuousOn
    refine (hh_int.const_mul M).mono'
      ((continuous_unitIntervalInfConv hφ_cont).mul
        (by fun_prop : Continuous h)).aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg x)]
    exact mul_le_mul_of_nonneg_right (hM x hx) (hh_nonneg x)
  let w : ℝ → ℝ := fun x ↦ max 0 (h x - 1)
  have hw_nonneg : ∀ x, 0 ≤ w x := fun _ ↦ le_max_left _ _
  have hw_cont : Continuous w :=
    continuous_const.max ((by fun_prop : Continuous h).sub continuous_const)
  have hw_le_h : ∀ x, w x ≤ h x := fun x ↦ max_le (hh_nonneg x) (by linarith)
  have hw_int : Integrable w μ :=
    hh_int.mono' hw_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hw_nonneg x)]; exact hw_le_h x)
  have hp_eq : ∫ x, w x ∂μ = ∫ x, max 0 (1 - h x) ∂μ := by
    have hfun : (fun x ↦ w x - max 0 (1 - h x)) = fun x ↦ h x - 1 := by
      ext x; dsimp [w]; rcases le_total 1 (h x) with h1 | h1
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hint_neg : Integrable (fun x ↦ max 0 (1 - h x)) μ := by
      refine ((integrable_const (1 : ℝ)).add hh_int).mono'
        (continuous_const.max
          (continuous_const.sub (by fun_prop : Continuous h))).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      change max 0 (1 - h x) ≤ 1 + h x
      exact max_le (by linarith [hh_nonneg x]) (by linarith [hh_nonneg x])
    have hsub := integral_sub hw_int hint_neg
    rw [hfun, integral_sub hh_int (integrable_const 1), hh_one, integral_const,
      probReal_univ, one_smul] at hsub
    linarith
  let p : ℝ := ∫ x, w x ∂μ
  have hp_nonneg : 0 ≤ p := integral_nonneg hw_nonneg
  let c₀ : ℝ := if p = 0 then 0 else (∫ y, φ y * w y ∂μ) / p
  have hp_c₀ : p * c₀ = ∫ y, φ y * w y ∂μ := by
    dsimp [c₀]; split_ifs with hp0
    · rw [hp0, zero_mul]
      have hw0 : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hw_nonneg hw_int).mp hp0
      have hφw0 : (fun y ↦ φ y * w y) =ᵐ[μ] 0 := by
        filter_upwards [hw0] with y hy; simp [hy]
      symm; exact integral_eq_zero_of_ae hφw0
    · exact mul_div_cancel₀ _ hp0
  have hQ_bound : ∀ᵐ x ∂μ,
      unitIntervalInfConv φ x ≤
        max 0 (1 - h x) * c₀ + min 1 (h x) * φ x + (1 / 2) * (max 0 (1 - h x)) ^ 2 := by
    have h1_min : ∀ x, 1 - min 1 (h x) = max 0 (1 - h x) := fun x ↦ by
      rcases le_total 1 (h x) with h1 | h1
      · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_right (by linarith)]
    by_cases hp0 : p = 0
    · have hw0 : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hw_nonneg hw_int).mp hp0
      have hint_neg : Integrable (fun x ↦ max 0 (1 - h x)) μ := by
        refine ((integrable_const (1 : ℝ)).add hh_int).mono'
          (continuous_const.max
            (continuous_const.sub (by fun_prop : Continuous h))).aestronglyMeasurable ?_
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        change max 0 (1 - h x) ≤ 1 + h x
        exact max_le (by linarith [hh_nonneg x]) (by linarith [hh_nonneg x])
      have hmax0 : (fun x ↦ max 0 (1 - h x)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ le_max_left _ _) hint_neg).mp
          (hp_eq.symm.trans hp0)
      filter_upwards [hsupp, hw0, hmax0] with x hx hwx hmx
      have hwx0 : w x = 0 := hwx
      have hmx0 : max 0 (1 - h x) = 0 := hmx
      have hmin1 : min 1 (h x) = 1 := by
        have h1 : 1 - min 1 (h x) = 0 := (h1_min x).trans hmx0
        linarith
      have h1 : unitIntervalInfConv φ x ≤ φ x + (1 / 2) * (x - x) ^ 2 :=
        unitIntervalInfConv_le hφ_cont x hx
      rw [hmx0, hmin1]
      linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
      let ν : Measure ℝ := μ.withDensity fun y ↦ ENNReal.ofReal (w y / p)
      have hdens_meas : Measurable (fun y ↦ ENNReal.ofReal (w y / p)) :=
        (hw_cont.div_const p).measurable.ennreal_ofReal
      have hdens_lt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (w x / p) < ∞ :=
        Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      have hν_univ : ν Set.univ = 1 := by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal (hw_int.div_const p)
            (Filter.Eventually.of_forall fun y ↦ div_nonneg (hw_nonneg y) hp_pos.le),
          integral_div, show ∫ y, w y ∂μ = p from rfl, div_self hp_pos.ne', ENNReal.ofReal_one]
      have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
      have hν_supp : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_withDensity_iff hdens_meas]
        filter_upwards [hsupp] with y hy _; exact hy
      have hint_wy : Integrable (fun y ↦ w y * y) μ := by
        refine hw_int.mono' (hw_cont.mul continuous_id).aestronglyMeasurable ?_
        filter_upwards [hsupp] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg y), abs_of_nonneg hy.1]
        simpa using mul_le_mul_of_nonneg_left hy.2 (hw_nonneg y)
      have hν_id_int : Integrable id ν := by
        rw [integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt_top]
        simp only [id_eq]
        have hfun : (fun y ↦ (ENNReal.ofReal (w y / p)).toReal • y) =
            fun y ↦ (1 / p) * (w y * y) := by
          ext y
          rw [ENNReal.toReal_ofReal (div_nonneg (hw_nonneg y) hp_pos.le), smul_eq_mul]
          ring
        rw [hfun]; exact hint_wy.const_mul _
      have hint_φw : Integrable (fun y ↦ φ y * w y) μ := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
        refine (hw_int.const_mul M).mono' (hφ_cont.mul hw_cont).aestronglyMeasurable ?_
        filter_upwards [hsupp] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg y)]
        exact mul_le_mul_of_nonneg_right (hM y hy) (hw_nonneg y)
      have hν_φ_int : Integrable φ ν := by
        rw [integrable_withDensity_iff_integrable_smul' hdens_meas hdens_lt_top]
        have hfun : (fun y ↦ (ENNReal.ofReal (w y / p)).toReal • φ y) =
            fun y ↦ (1 / p) * (φ y * w y) := by
          ext y
          rw [ENNReal.toReal_ofReal (div_nonneg (hw_nonneg y) hp_pos.le), smul_eq_mul]
          ring
        rw [hfun]; exact hint_φw.const_mul _
      set m : ℝ := (∫ y, w y * y ∂μ) / p
      have hm_eq : ∫ y, y ∂ν = m := by
        rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top]
        have hfun : (fun y ↦ (ENNReal.ofReal (w y / p)).toReal • y) =
            fun y ↦ (w y * y) / p := by
          ext y
          rw [ENNReal.toReal_ofReal (div_nonneg (hw_nonneg y) hp_pos.le), smul_eq_mul]
          ring
        rw [hfun, integral_div]
      have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hm_eq]
        refine ⟨integral_nonneg_of_ae (hν_supp.mono fun _ hy ↦ hy.1), ?_⟩
        calc ∫ y, y ∂ν ≤ ∫ _, (1 : ℝ) ∂ν :=
              integral_mono_ae hν_id_int (integrable_const 1) (hν_supp.mono fun _ hy ↦ hy.2)
          _ = 1 := by simp [probReal_univ]
      have hc₀_val : c₀ = (∫ y, φ y * w y ∂μ) / p := by dsimp [c₀]; split_ifs; rfl
      have hjensen : φ m ≤ c₀ := by
        have h := hφ_conv.map_integral_le hφ_cont.continuousOn isClosed_Icc
          hν_supp hν_id_int hν_φ_int
        rw [hm_eq] at h
        rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top] at h
        have hfun : (fun y ↦ (ENNReal.ofReal (w y / p)).toReal • φ y) =
            fun y ↦ (φ y * w y) / p := by
          ext y
          rw [ENNReal.toReal_ofReal (div_nonneg (hw_nonneg y) hp_pos.le), smul_eq_mul]
          ring
        rw [hfun, integral_div, ← hc₀_val] at h
        exact h
      filter_upwards [hsupp] with x hx
      set α : ℝ := min 1 (h x)
      have hα0 : 0 ≤ α := le_min zero_le_one (hh_nonneg x)
      have hα1 : α ≤ 1 := min_le_left 1 (h x)
      set z : ℝ := (1 - α) * m + α * x
      have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 :=
        (convex_Icc (0 : ℝ) 1) hm_mem hx (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
      have hφz : φ z ≤ (1 - α) * φ m + α * φ x :=
        hφ_conv.2 hm_mem hx (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
      have hxz : x - z = (1 - α) * (x - m) := by dsimp [z]; ring
      have hxm_sq : (x - m) ^ 2 ≤ 1 := by
        have hdiff : |x - m| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hx.1, hm_mem.2], by linarith [hx.2, hm_mem.1]⟩
        have habs_sq : |x - m| ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rw [sq_abs] at habs_sq
        linarith
      calc unitIntervalInfConv φ x
          ≤ φ z + (1 / 2) * (x - z) ^ 2 := unitIntervalInfConv_le hφ_cont x hz_mem
        _ ≤ ((1 - α) * φ m + α * φ x) + (1 / 2) * ((1 - α) ^ 2 * (x - m) ^ 2) := by
              rw [hxz, mul_pow]; linarith
        _ ≤ ((1 - α) * c₀ + α * φ x) + (1 / 2) * ((1 - α) ^ 2 * 1) := by
              have ht1 : (1 - α) * φ m ≤ (1 - α) * c₀ :=
                mul_le_mul_of_nonneg_left hjensen (sub_nonneg.mpr hα1)
              have ht2 : (1 - α) ^ 2 * (x - m) ^ 2 ≤ (1 - α) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hxm_sq (sq_nonneg _)
              linarith
        _ = max 0 (1 - h x) * c₀ + min 1 (h x) * φ x + (1 / 2) * (max 0 (1 - h x)) ^ 2 := by
              have h1α : 1 - α = max 0 (1 - h x) := h1_min x
              rw [h1α]; dsimp [α]; ring
  have hint_max_neg : Integrable (fun x ↦ max 0 (1 - h x)) μ := by
    refine ((integrable_const (1 : ℝ)).add hh_int).mono'
      (continuous_const.max
        (continuous_const.sub (by fun_prop : Continuous h))).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    have hhx := hh_nonneg x
    change max 0 (1 - h x) ≤ 1 + h x
    exact max_le (by linarith) (by linarith)
  have hint_min : Integrable (fun x ↦ min 1 (h x) * φ x) μ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
    refine (integrable_const M).mono'
      ((continuous_const.min (by fun_prop : Continuous h)).mul hφ_cont).aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min zero_le_one (hh_nonneg x))]
    calc min 1 (h x) * |φ x| ≤ 1 * M :=
          mul_le_mul (min_le_left _ _) (hM x hx) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hint_sq : Integrable (fun x ↦ (1 / 2) * (max 0 (1 - h x)) ^ 2) μ := by
    refine (integrable_const (1 / 2 : ℝ)).mono'
      (continuous_const.mul ((continuous_const.max
        (continuous_const.sub (by fun_prop : Continuous h))).pow 2)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have h0 : 0 ≤ max 0 (1 - h x) := le_max_left _ _
    have h1 : max 0 (1 - h x) ≤ 1 := max_le zero_le_one (by linarith [hh_nonneg x])
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : (max 0 (1 - h x)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
    linarith
  have hint_kl : Integrable (fun x ↦ h x * Real.log (h x) - h x + 1) μ := by
    have hfun : (fun x ↦ h x * Real.log (h x) - h x + 1) =
        fun x ↦ -(φ x * h x) - (Real.log Z + 1) * h x + 1 := by
      ext x; rw [hlog_h x]; ring
    rw [hfun]
    exact ((hint_hφ.neg).sub (hh_int.const_mul _)).add (integrable_const 1)
  have hint_rhs : Integrable (fun x ↦
      max 0 (1 - h x) * c₀ + min 1 (h x) * φ x + (1 / 2) * (max 0 (1 - h x)) ^ 2) μ :=
    ((hint_max_neg.mul_const c₀).add hint_min).add hint_sq
  have hQ_int1 : ∫ x, unitIntervalInfConv φ x ∂μ ≤
      ∫ x, (max 0 (1 - h x) * c₀ + min 1 (h x) * φ x + (1 / 2) * (max 0 (1 - h x)) ^ 2) ∂μ :=
    integral_mono_ae hint_Q hint_rhs hQ_bound
  have h_decomp : (∫ x, (max 0 (1 - h x) * c₀ + min 1 (h x) * φ x) ∂μ) = ∫ x, φ x * h x ∂μ := by
    rw [integral_add (hint_max_neg.mul_const c₀) hint_min, integral_mul_const,
      ← hp_eq, show ∫ x, w x ∂μ = p from rfl, hp_c₀]
    have hsplit : (fun x ↦ φ x * w x + min 1 (h x) * φ x) = fun x ↦ φ x * h x := by
      ext x; dsimp [w]; rcases le_total 1 (h x) with h1 | h1
      · rw [max_eq_right (by linarith), min_eq_left h1]; ring
      · rw [max_eq_left (by linarith), min_eq_right h1]; ring
    have hint_φw : Integrable (fun y ↦ φ y * w y) μ := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
      refine (hw_int.const_mul M).mono' (hφ_cont.mul hw_cont).aestronglyMeasurable ?_
      filter_upwards [hsupp] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg y)]
      exact mul_le_mul_of_nonneg_right (hM y hy) (hw_nonneg y)
    rw [← integral_add hint_φw hint_min, hsplit]
  have h_sq_kl : ∫ x, (1 / 2) * (max 0 (1 - h x)) ^ 2 ∂μ ≤
      ∫ x, (h x * Real.log (h x) - h x + 1) ∂μ :=
    integral_mono hint_sq hint_kl fun x ↦ by linarith [sq_pos_one_sub_le_two_mul_kl (hh_nonneg x)]
  have h_kl_eval : ∫ x, (h x * Real.log (h x) - h x + 1) ∂μ =
      -(∫ x, φ x * h x ∂μ) - Real.log Z := by
    have hfun : (fun x ↦ h x * Real.log (h x) - h x + 1) =
        fun x ↦ (-(φ x * h x) - (Real.log Z + 1) * h x) + 1 := by
      ext x; rw [hlog_h x]; ring
    have hint_neg_hφ : Integrable (fun x ↦ -(φ x * h x)) μ := hint_hφ.neg
    have hint_lin : Integrable (fun x ↦ -(φ x * h x) - (Real.log Z + 1) * h x) μ :=
      hint_neg_hφ.sub (hh_int.const_mul (Real.log Z + 1))
    rw [hfun, integral_add hint_lin (integrable_const (1 : ℝ)),
      integral_sub hint_neg_hφ (hh_int.const_mul (Real.log Z + 1)), integral_neg,
      integral_const_mul, hh_one, integral_const, probReal_univ, one_smul]
    ring
  have hint12 : Integrable (fun x ↦ max 0 (1 - h x) * c₀ + min 1 (h x) * φ x) μ :=
    (hint_max_neg.mul_const c₀).add hint_min
  rw [integral_add hint12 hint_sq, h_decomp] at hQ_int1
  have hQ_le_neg_log : ∫ x, unitIntervalInfConv φ x ∂μ ≤ -Real.log Z := by linarith
  calc Z = Real.exp (Real.log Z) := (Real.exp_log hZ_pos).symm
    _ ≤ Real.exp (-∫ x, unitIntervalInfConv φ x ∂μ) :=
          Real.exp_le_exp.mpr (by linarith)

private def stepInfConv {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℝ) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  unitIntervalInfConv (fun s ↦ g (Fin.cons s y)) t

private lemma continuous_stepInfConv {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ stepInfConv g p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨y₀, t₀⟩ ε hε
  let K : Set ((Fin n → ℝ) × ℝ) := Metric.closedBall y₀ 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_closedBall y₀ 1 |>.prod isCompact_Icc
  have hg_pair : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ g (Fin.cons p.2 p.1)) :=
    hg.comp (continuous_pi fun i ↦ Fin.cases continuous_snd (fun j ↦ (continuous_apply j).comp
      continuous_fst) i)
  obtain ⟨δ₁, hδ₁_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hg_pair.continuousOn) (ε / 2) (half_pos hε)
  have hcont_y₀ : Continuous (fun s ↦ g (Fin.cons s y₀)) :=
    hg.comp (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.mp
    (continuous_unitIntervalInfConv hcont_y₀) t₀ (ε / 2) (half_pos hε)
  let δ : ℝ := min 1 (min (δ₁ / 2) δ₂)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hδ₁_pos) hδ₂_pos)
  refine ⟨δ, hδ_pos, fun ⟨y, t⟩ hyt ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hyt
  have hy_ball : y ∈ Metric.closedBall y₀ 1 :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hyt.1 (min_le_left _ _)))
  have hy₀_ball : y₀ ∈ Metric.closedBall y₀ 1 := Metric.mem_closedBall_self zero_le_one
  have h_unif_y : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |g (Fin.cons s y) - g (Fin.cons s y₀)| < ε / 2 := by
    intro s hs
    have hd : dist (y, s) (y₀, s) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      calc dist y y₀ < δ := hyt.1
        _ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        _ < δ₁ := half_lt_self hδ₁_pos
    simpa [Real.dist_eq] using huc (y, s) ⟨hy_ball, hs⟩ (y₀, s) ⟨hy₀_ball, hs⟩ hd
  have hcont_y : Continuous (fun s ↦ g (Fin.cons s y)) :=
    hg.comp (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
  have hstep1 : |stepInfConv g y t - stepInfConv g y₀ t| ≤ ε / 2 := by
    rw [abs_le]; constructor
    · rw [neg_le_sub_iff_le_add]
      obtain ⟨s₁, hs₁, hs₁_eq⟩ := exists_isMinOn_unitIntervalInfConv hcont_y t
      have hle := unitIntervalInfConv_le hcont_y₀ t hs₁
      dsimp [stepInfConv] at *
      linarith [(abs_lt.mp (h_unif_y s₁ hs₁)).1]
    · rw [tsub_le_iff_right]
      obtain ⟨s₀, hs₀, hs₀_eq⟩ := exists_isMinOn_unitIntervalInfConv hcont_y₀ t
      have hle := unitIntervalInfConv_le hcont_y t hs₀
      dsimp [stepInfConv] at *
      linarith [(abs_lt.mp (h_unif_y s₀ hs₀)).2]
  have hstep2 : |stepInfConv g y₀ t - stepInfConv g y₀ t₀| < ε / 2 := by
    have ht_dist : dist t t₀ < δ₂ :=
      lt_of_lt_of_le hyt.2 ((min_le_right _ _).trans (min_le_right _ _))
    simpa [stepInfConv, Real.dist_eq] using hδ₂ t ht_dist
  rw [Real.dist_eq]
  calc |stepInfConv g y t - stepInfConv g y₀ t₀|
      ≤ |stepInfConv g y t - stepInfConv g y₀ t| +
          |stepInfConv g y₀ t - stepInfConv g y₀ t₀| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma continuous_integral_stepInfConv {n : ℕ} {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hsupp₀ : ∀ᵐ t ∂μ₀, t ∈ Set.Icc (0 : ℝ) 1) {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : Continuous g) :
    Continuous (fun y : Fin n → ℝ ↦ ∫ t, stepInfConv g y t ∂μ₀) := by
  rw [continuous_iff_seqContinuous]
  intro u y₀ hu
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  let K : Set ((Fin n → ℝ) × ℝ) := Metric.closedBall y₀ 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_closedBall y₀ 1 |>.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (continuous_stepInfConv hg).continuousOn
  rw [← Filter.tendsto_add_atTop_iff_nat N]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun k ↦ ((continuous_stepInfConv hg).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_const M) ?_ ?_
  · intro k
    filter_upwards [hsupp₀] with t ht
    have hdist : dist (u (k + N)) y₀ ≤ 1 := le_of_lt (hN (k + N) (Nat.le_add_left N k))
    exact hM (u (k + N), t) ⟨Metric.mem_closedBall.mpr hdist, ht⟩
  · filter_upwards [hsupp₀] with t _
    have hu_shift : Filter.Tendsto (fun k ↦ u (k + N)) Filter.atTop (nhds y₀) :=
      (Filter.tendsto_add_atTop_iff_nat N).mpr hu
    let F : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ stepInfConv g p.1 p.2
    have hF : Continuous F := continuous_stepInfConv hg
    have hcomp : (fun k ↦ stepInfConv g (u (k + N)) t) = F ∘ fun k ↦ (u (k + N), t) := rfl
    rw [hcomp]
    have hprod : Filter.Tendsto (fun k ↦ (u (k + N), t)) Filter.atTop (nhds (y₀, t)) := by
      rw [nhds_prod_eq]
      exact hu_shift.prodMk (tendsto_const_nhds (x := t))
    exact (hF.tendsto (y₀, t)).comp hprod

private lemma convexOn_integral_stepInfConv {n : ℕ} {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hsupp₀ : ∀ᵐ t ∂μ₀, t ∈ Set.Icc (0 : ℝ) 1) {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg_cont : Continuous g)
    (hg_conv : ConvexOn ℝ (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) g) :
    ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
      (fun y : Fin n → ℝ ↦ ∫ t, stepInfConv g y t ∂μ₀) := by
  refine ⟨convex_pi fun _ _ ↦ convex_Icc _ _, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hy_comb : a • y₁ + b • y₂ ∈ Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 :=
    (convex_pi fun _ _ ↦ convex_Icc _ _) hy₁ hy₂ ha hb hab
  have hint : ∀ y : Fin n → ℝ, Integrable (fun t ↦ stepInfConv g y t) μ₀ := by
    intro y
    have hcont_y : Continuous (fun t ↦ stepInfConv g y t) :=
      (continuous_stepInfConv hg_cont).comp (continuous_const.prodMk continuous_id)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_y.continuousOn
    refine (integrable_const M).mono' hcont_y.aestronglyMeasurable ?_
    filter_upwards [hsupp₀] with t ht; exact hM t ht
  have hcont₁ : Continuous (fun s ↦ g (Fin.cons s y₁)) :=
    hg_cont.comp (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
  have hcont₂ : Continuous (fun s ↦ g (Fin.cons s y₂)) :=
    hg_cont.comp (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
  have hcont_c : Continuous (fun s ↦ g (Fin.cons s (a • y₁ + b • y₂))) :=
    hg_cont.comp (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
  have hpw : ∀ᵐ t ∂μ₀, stepInfConv g (a • y₁ + b • y₂) t ≤
      a * stepInfConv g y₁ t + b * stepInfConv g y₂ t := by
    filter_upwards [hsupp₀] with t _
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := exists_isMinOn_unitIntervalInfConv hcont₁ t
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := exists_isMinOn_unitIntervalInfConv hcont₂ t
    set s : ℝ := a * s₁ + b * s₂
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hs₁ hs₂ ha hb hab
    have hcons₁ : Fin.cons s₁ y₁ ∈ Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1 := by
      intro i _; refine Fin.cases hs₁ (fun j ↦ hy₁ j (Set.mem_univ j)) i
    have hcons₂ : Fin.cons s₂ y₂ ∈ Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1 := by
      intro i _; refine Fin.cases hs₂ (fun j ↦ hy₂ j (Set.mem_univ j)) i
    have hcons_eq : Fin.cons s (a • y₁ + b • y₂) = a • Fin.cons s₁ y₁ + b • Fin.cons s₂ y₂ := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp [s]
      · intro j; simp
    have hg_le : g (Fin.cons s (a • y₁ + b • y₂)) ≤
        a * g (Fin.cons s₁ y₁) + b * g (Fin.cons s₂ y₂) := by
      rw [hcons_eq]; exact hg_conv.2 hcons₁ hcons₂ ha hb hab
    have hsq_le : (t - s) ^ 2 ≤ a * (t - s₁) ^ 2 + b * (t - s₂) ^ 2 := by
      have hts : t - s = a * (t - s₁) + b * (t - s₂) := by
        dsimp [s]
        calc t - (a * s₁ + b * s₂) = (a + b) * t - (a * s₁ + b * s₂) := by rw [hab, one_mul]
          _ = a * (t - s₁) + b * (t - s₂) := by ring
      have hdiff : a * (t - s₁) ^ 2 + b * (t - s₂) ^ 2 - (a * (t - s₁) + b * (t - s₂)) ^ 2 =
          a * b * ((t - s₁) - (t - s₂)) ^ 2 := by
        calc a * (t - s₁) ^ 2 + b * (t - s₂) ^ 2 - (a * (t - s₁) + b * (t - s₂)) ^ 2
            = (a + b) * (a * (t - s₁) ^ 2 + b * (t - s₂) ^ 2) -
                (a * (t - s₁) + b * (t - s₂)) ^ 2 := by rw [hab, one_mul]
          _ = a * b * ((t - s₁) - (t - s₂)) ^ 2 := by ring
      have hnonneg : 0 ≤ a * b * ((t - s₁) - (t - s₂)) ^ 2 := by positivity
      rw [hts]; linarith
    have hle := unitIntervalInfConv_le hcont_c t hs_mem
    calc stepInfConv g (a • y₁ + b • y₂) t
        ≤ g (Fin.cons s (a • y₁ + b • y₂)) + (1 / 2) * (t - s) ^ 2 := hle
      _ ≤ (a * g (Fin.cons s₁ y₁) + b * g (Fin.cons s₂ y₂)) +
            (1 / 2) * (a * (t - s₁) ^ 2 + b * (t - s₂) ^ 2) := by linarith
      _ = a * (g (Fin.cons s₁ y₁) + (1 / 2) * (t - s₁) ^ 2) +
            b * (g (Fin.cons s₂ y₂) + (1 / 2) * (t - s₂) ^ 2) := by ring
      _ = a * stepInfConv g y₁ t + b * stepInfConv g y₂ t := by
            dsimp [stepInfConv]; rw [hs₁_eq, hs₂_eq]
  calc ∫ t, stepInfConv g (a • y₁ + b • y₂) t ∂μ₀
      ≤ ∫ t, (a * stepInfConv g y₁ t + b * stepInfConv g y₂ t) ∂μ₀ :=
        integral_mono_ae (hint _) (((hint y₁).const_mul a).add ((hint y₂).const_mul b)) hpw
    _ = a * ∫ t, stepInfConv g y₁ t ∂μ₀ + b * ∫ t, stepInfConv g y₂ t ∂μ₀ := by
        rw [integral_add ((hint y₁).const_mul a) ((hint y₂).const_mul b),
          integral_const_mul, integral_const_mul]

private def boxInfConv {m : ℕ} (g : (Fin m → ℝ) → ℝ) (z : Fin m → ℝ) : ℝ :=
  sInf ((fun w : Fin m → ℝ ↦ g w + (1 / 2) * ∑ i, (z i - w i) ^ 2) ''
    (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1))

private lemma exists_isMinOn_boxInfConv {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : Continuous g)
    (z : Fin m → ℝ) :
    ∃ w₀ ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1),
      boxInfConv g z = g w₀ + (1 / 2) * ∑ i, (z i - w₀ i) ^ 2 := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun w : Fin m → ℝ ↦ g w + (1 / 2) * ∑ i, (z i - w i) ^ 2) := by
    fun_prop
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hbox.exists_isMinOn
    ⟨fun _ ↦ (0 : ℝ), fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ hcont.continuousOn
  refine ⟨w₀, hw₀_mem, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨g w₀ + (1 / 2) * ∑ i, (z i - w₀ i) ^ 2,
      by rintro _ ⟨w, hw, rfl⟩; exact hw₀_min hw⟩ ⟨w₀, hw₀_mem, rfl⟩
  · exact le_csInf ⟨g w₀ + (1 / 2) * ∑ i, (z i - w₀ i) ^ 2, ⟨w₀, hw₀_mem, rfl⟩⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hw₀_min hw)

private lemma boxInfConv_le {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : Continuous g)
    (z : Fin m → ℝ) {w : Fin m → ℝ}
    (hw : w ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :
    boxInfConv g z ≤ g w + (1 / 2) * ∑ i, (z i - w i) ^ 2 := by
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := exists_isMinOn_boxInfConv hg z
  have hbox : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun v : Fin m → ℝ ↦ g v + (1 / 2) * ∑ i, (z i - v i) ^ 2) := by
    fun_prop
  obtain ⟨w₁, hw₁_mem, hw₁_min⟩ := hbox.exists_isMinOn
    ⟨fun _ ↦ (0 : ℝ), fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ hcont.continuousOn
  have h01 : g w₀ + (1 / 2) * ∑ i, (z i - w₀ i) ^ 2 = g w₁ + (1 / 2) * ∑ i, (z i - w₁ i) ^ 2 := by
    rw [← hw₀_eq]
    exact le_antisymm (csInf_le ⟨g w₁ + (1 / 2) * ∑ i, (z i - w₁ i) ^ 2,
      by rintro _ ⟨v, hv, rfl⟩; exact hw₁_min hv⟩ ⟨w₁, hw₁_mem, rfl⟩)
      (le_csInf ⟨g w₁ + (1 / 2) * ∑ i, (z i - w₁ i) ^ 2, ⟨w₁, hw₁_mem, rfl⟩⟩
        (by rintro _ ⟨v, hv, rfl⟩; exact hw₁_min hv))
  refine csInf_le ⟨g w₀ + (1 / 2) * ∑ i, (z i - w₀ i) ^ 2, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [h01]; exact hw₁_min hv

private lemma continuous_boxInfConv {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (boxInfConv g) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  let C : ℝ := (m : ℝ) * (‖z₀‖ + 2)
  have hC_nonneg : 0 ≤ C := by positivity
  let δ : ℝ := min 1 (ε / (C + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  have hdist1 : dist z z₀ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hdiff : ∀ a b : Fin m → ℝ, dist a z₀ ≤ 1 → dist b z₀ ≤ 1 →
      boxInfConv g a - boxInfConv g b ≤ C * dist a b := by
    intro a b ha hb
    obtain ⟨wb, hwb, hwb_eq⟩ := exists_isMinOn_boxInfConv hg b
    have hle := boxInfConv_le hg a hwb
    have hsum_le : |(∑ i, (a i - wb i) ^ 2) - (∑ i, (b i - wb i) ^ 2)| ≤
        2 * C * dist a b := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin m, ((a i - wb i) ^ 2 - (b i - wb i) ^ 2)|
          ≤ ∑ i : Fin m, |(a i - wb i) ^ 2 - (b i - wb i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, 2 * (‖z₀‖ + 2) * dist a b := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have habi : |a i - b i| ≤ dist a b := by
              rw [← Real.dist_eq]; exact dist_le_pi_dist a b i
            have hai : |a i| ≤ ‖z₀‖ + 1 := by
              have h1 : |a i - z₀ i| ≤ 1 := by
                rw [← Real.dist_eq]; exact (dist_le_pi_dist a z₀ i).trans ha
              have h2 : |z₀ i| ≤ ‖z₀‖ := norm_le_pi_norm z₀ i
              linarith [abs_sub_abs_le_abs_sub (a i) (z₀ i)]
            have hbi : |b i| ≤ ‖z₀‖ + 1 := by
              have h1 : |b i - z₀ i| ≤ 1 := by
                rw [← Real.dist_eq]; exact (dist_le_pi_dist b z₀ i).trans hb
              have h2 : |z₀ i| ≤ ‖z₀‖ := norm_le_pi_norm z₀ i
              linarith [abs_sub_abs_le_abs_sub (b i) (z₀ i)]
            have hwbi : |wb i| ≤ 1 := abs_le.mpr
              ⟨by linarith [(hwb i (Set.mem_univ i)).1], (hwb i (Set.mem_univ i)).2⟩
            have hsum_abs : |(a i - wb i) + (b i - wb i)| ≤ 2 * (‖z₀‖ + 2) := by
              calc |(a i - wb i) + (b i - wb i)|
                  ≤ |a i - wb i| + |b i - wb i| := abs_add_le _ _
                _ ≤ (|a i| + |wb i|) + (|b i| + |wb i|) :=
                    add_le_add (abs_sub _ _) (abs_sub _ _)
                _ ≤ 2 * (‖z₀‖ + 2) := by linarith
            have hfac : (a i - wb i) ^ 2 - (b i - wb i) ^ 2 =
                (a i - b i) * ((a i - wb i) + (b i - wb i)) := by ring
            rw [hfac, abs_mul]
            calc |a i - b i| * |(a i - wb i) + (b i - wb i)|
                ≤ dist a b * (2 * (‖z₀‖ + 2)) :=
                  mul_le_mul habi hsum_abs (abs_nonneg _) dist_nonneg
              _ = 2 * (‖z₀‖ + 2) * dist a b := by ring
        _ = 2 * C * dist a b := by simp [C, Finset.sum_const, Finset.card_univ]; ring
    have h1 := (abs_le.mp hsum_le).2
    linarith
  have h1 := hdiff z z₀ hdist1.le (by simp)
  have h2 := hdiff z₀ z (by simp) hdist1.le
  rw [dist_comm z₀ z] at h2
  rw [Real.dist_eq, abs_lt]
  have hlt : C * dist z z₀ < ε := by
    have hle1 : dist z z₀ ≤ ε / (C + 1) := le_of_lt (lt_of_lt_of_le hz (min_le_right _ _))
    calc C * dist z z₀ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hle1 hC_nonneg
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma ae_pi_mem_unitCube {m : ℕ} (ν : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hsupp : ∀ i, ∀ᵐ x ∂ν i, x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(Measure.pi ν), x ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
  have hcoord : ∀ i : Fin m, ∀ᵐ x ∂(Measure.pi ν), x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hmp_i : MeasurePreserving (fun x : Fin m → ℝ ↦ x i) (Measure.pi ν) (ν i) :=
      measurePreserving_eval ν i
    have hi := hsupp i
    rw [← hmp_i.map_eq] at hi
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hi
  filter_upwards [Filter.eventually_all.mpr hcoord] with x hx i _; exact hx i

/-- Dimension-free `n`-coordinate Maurey–Samson MGF bound on `[0, 1]ⁿ`: for any continuous convex
`L`-Lipschitz function `f : (Fin n → ℝ) → ℝ` on `[0, 1]ⁿ` and `lam ≥ 0`,
`∫ x, exp (-lam * (f x - ∫ y, f y ∂(Measure.pi μ))) ∂(Measure.pi μ) ≤ exp (lam^2 * L^2 / 2)`. -/
private lemma pi_unitInterval_exp_sub_mean_le {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (0 : ℝ) 1)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_conv : ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) f)
    {L : ℝ}
    (hf_lip : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
        |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (-lam * (f x - ∫ y, f y ∂(Measure.pi μ))) ∂(Measure.pi μ) ≤
      Real.exp (lam ^ 2 * L ^ 2 / 2) := by
  have hind : ∀ (m : ℕ) (ν : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ∀ᵐ x ∂ν i, x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (g : (Fin m → ℝ) → ℝ), Continuous g →
        ConvexOn ℝ (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) g →
        ∫ x, Real.exp (-g x) ∂(Measure.pi ν) ≤
          Real.exp (-∫ z, boxInfConv g z ∂(Measure.pi ν)) := by
    intro m
    induction m with
    | zero =>
      intro ν _ _ g _ _
      have hsub : ∀ x : Fin 0 → ℝ, x = Fin.elim0 := fun x ↦ Subsingleton.elim x Fin.elim0
      have hbox_eq : ∀ z : Fin 0 → ℝ, boxInfConv g z = g Fin.elim0 := by
        intro z
        have himg : ((fun w : Fin 0 → ℝ ↦ g w + (1 / 2) * ∑ i, (z i - w i) ^ 2) ''
            (Set.univ.pi fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1)) = {g Fin.elim0} := by
          ext r; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨w, _, rfl⟩; rw [hsub w]; simp
          · rintro rfl; exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
        rw [boxInfConv, himg, csInf_singleton]
      simp_rw [hbox_eq]
      have hconst1 : (fun x : Fin 0 → ℝ ↦ Real.exp (-g x)) = fun _ ↦ Real.exp (-g Fin.elim0) := by
        ext x; rw [hsub x]
      rw [hconst1, integral_const, integral_const, probReal_univ, one_smul, one_smul]
    | succ m ih =>
      intro ν _ hsupp_ν g hg_cont hg_conv
      have : ∀ i : Fin m, IsProbabilityMeasure (Fin.tail ν i) :=
        fun i ↦ inferInstanceAs (IsProbabilityMeasure (ν i.succ))
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi (Fin.tail ν))) :=
        measurePreserving_piFinSuccAbove ν 0
      have he_symm : ∀ p : ℝ × (Fin m → ℝ), e.symm p = Fin.cons p.1 p.2 := by
        intro p; ext i; refine Fin.cases (by simp [e]) (fun j ↦ by simp [e]) i
      have hsupp_tail : ∀ i : Fin m, ∀ᵐ y ∂Fin.tail ν i, y ∈ Set.Icc (0 : ℝ) 1 :=
        fun i ↦ hsupp_ν i.succ
      let ψ : (Fin m → ℝ) → ℝ := fun y ↦ ∫ t, stepInfConv g y t ∂(ν 0)
      have hψ_cont : Continuous ψ := continuous_integral_stepInfConv (hsupp_ν 0) hg_cont
      have hψ_conv : ConvexOn ℝ (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ψ :=
        convexOn_integral_stepInfConv (hsupp_ν 0) hg_cont hg_conv
      have h_box_comp : IsCompact (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hsupp_pi : ∀ᵐ x ∂(Measure.pi ν),
          x ∈ Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1 :=
        ae_pi_mem_unitCube ν hsupp_ν
      have hsupp_m : ∀ᵐ y ∂(Measure.pi (Fin.tail ν)),
          y ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 :=
        ae_pi_mem_unitCube (Fin.tail ν) hsupp_tail
      have hint_exp_g : Integrable (fun x ↦ Real.exp (-g x)) (Measure.pi ν) := by
        obtain ⟨Me, hMe⟩ := h_box_comp.exists_bound_of_continuousOn
          (Real.continuous_exp.comp hg_cont.neg).continuousOn
        refine (integrable_const Me).mono'
          (Real.continuous_exp.comp hg_cont.neg).aestronglyMeasurable ?_
        filter_upwards [hsupp_pi] with x hx; exact hMe x hx
      have hint_prod_exp : Integrable
          (fun p : ℝ × (Fin m → ℝ) ↦ Real.exp (-g (Fin.cons p.1 p.2)))
          ((ν 0).prod (Measure.pi (Fin.tail ν))) := by
        have h1 : Integrable ((fun x ↦ Real.exp (-g x)) ∘ e.symm)
            ((ν 0).prod (Measure.pi (Fin.tail ν))) :=
          (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_exp_g
        simpa only [Function.comp_def, he_symm] using h1
      have h_fub : ∫ x, Real.exp (-g x) ∂(Measure.pi ν) =
          ∫ y, (∫ t, Real.exp (-g (Fin.cons t y)) ∂(ν 0)) ∂(Measure.pi (Fin.tail ν)) := by
        rw [← hmp.symm.integral_comp' (fun x ↦ Real.exp (-g x))]
        simp_rw [he_symm]
        exact integral_prod_symm _ hint_prod_exp
      have h_step1 : ∫ x, Real.exp (-g x) ∂(Measure.pi ν) ≤
          ∫ y, Real.exp (-ψ y) ∂(Measure.pi (Fin.tail ν)) := by
        rw [h_fub]
        have hint_inner : Integrable (fun y ↦ ∫ t, Real.exp (-g (Fin.cons t y)) ∂(ν 0))
            (Measure.pi (Fin.tail ν)) :=
          hint_prod_exp.integral_prod_right
        have hint_ψ_exp : Integrable (fun y ↦ Real.exp (-ψ y)) (Measure.pi (Fin.tail ν)) := by
          have hbox_m : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
            isCompact_univ_pi fun _ ↦ isCompact_Icc
          obtain ⟨Mψ, hMψ⟩ := hbox_m.exists_bound_of_continuousOn
            (Real.continuous_exp.comp hψ_cont.neg).continuousOn
          refine (integrable_const Mψ).mono'
            (Real.continuous_exp.comp hψ_cont.neg).aestronglyMeasurable ?_
          filter_upwards [hsupp_m] with y hy; exact hMψ y hy
        refine integral_mono_ae hint_inner hint_ψ_exp ?_
        filter_upwards [hsupp_m] with y hy
        have hcont_s : Continuous (fun s ↦ g (Fin.cons s y)) :=
          hg_cont.comp (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
        have hconv_s : ConvexOn ℝ (Set.Icc 0 1) (fun s ↦ g (Fin.cons s y)) := by
          refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
          have hc₁ : Fin.cons s₁ y ∈ Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1 :=
            fun i _ ↦ Fin.cases hs₁ (fun j ↦ hy j (Set.mem_univ j)) i
          have hc₂ : Fin.cons s₂ y ∈ Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1 :=
            fun i _ ↦ Fin.cases hs₂ (fun j ↦ hy j (Set.mem_univ j)) i
          have hcons_ab : Fin.cons (a * s₁ + b * s₂) y =
              a • Fin.cons s₁ y + b • Fin.cons s₂ y := by
            ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
            simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            calc y j = (a + b) * y j := by rw [hab, one_mul]
              _ = a * y j + b * y j := by ring
          change g (Fin.cons (a * s₁ + b * s₂) y) ≤
            a * g (Fin.cons s₁ y) + b * g (Fin.cons s₂ y)
          rw [hcons_ab]; exact hg_conv.2 hc₁ hc₂ ha hb hab
        exact unitIntervalInfConv_exp_le (hsupp_ν 0) hcont_s hconv_s
      have h_ih := ih (Fin.tail ν) hsupp_tail ψ hψ_cont hψ_conv
      have hbox_m : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hint_Qall : Integrable (boxInfConv g) (Measure.pi ν) := by
        obtain ⟨Mq, hMq⟩ := h_box_comp.exists_bound_of_continuousOn
          (continuous_boxInfConv hg_cont).continuousOn
        refine (integrable_const Mq).mono' (continuous_boxInfConv hg_cont).aestronglyMeasurable ?_
        filter_upwards [hsupp_pi] with z hz; exact hMq z hz
      have hint_Qψ : Integrable (boxInfConv ψ) (Measure.pi (Fin.tail ν)) := by
        obtain ⟨Mq, hMq⟩ := hbox_m.exists_bound_of_continuousOn
          (continuous_boxInfConv hψ_cont).continuousOn
        refine (integrable_const Mq).mono' (continuous_boxInfConv hψ_cont).aestronglyMeasurable ?_
        filter_upwards [hsupp_m] with z' hz'; exact hMq z' hz'
      have hint_prod_Q : Integrable
          (fun p : ℝ × (Fin m → ℝ) ↦ boxInfConv g (Fin.cons p.1 p.2))
          ((ν 0).prod (Measure.pi (Fin.tail ν))) := by
        have h1 : Integrable (boxInfConv g ∘ e.symm) ((ν 0).prod (Measure.pi (Fin.tail ν))) :=
          (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_Qall
        simpa only [Function.comp_def, he_symm] using h1
      have h_step2 : ∫ z, boxInfConv g z ∂(Measure.pi ν) ≤
          ∫ z', boxInfConv ψ z' ∂(Measure.pi (Fin.tail ν)) := by
        rw [← hmp.symm.integral_comp' (boxInfConv g)]
        simp_rw [he_symm]
        rw [integral_prod_symm _ hint_prod_Q]
        have hint_inner : Integrable (fun z' ↦ ∫ t, boxInfConv g (Fin.cons t z') ∂(ν 0))
            (Measure.pi (Fin.tail ν)) :=
          hint_prod_Q.integral_prod_right
        refine integral_mono_ae hint_inner hint_Qψ ?_
        filter_upwards [hsupp_m] with z' _
        obtain ⟨w', hw'_mem, hw'_eq⟩ := exists_isMinOn_boxInfConv hψ_cont z'
        have hint_s0 : Integrable (fun t ↦ stepInfConv g w' t) (ν 0) := by
          have hcont_w' : Continuous (fun t ↦ stepInfConv g w' t) :=
            (continuous_stepInfConv hg_cont).comp (continuous_const.prodMk continuous_id)
          obtain ⟨Ms, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_w'.continuousOn
          refine (integrable_const Ms).mono' hcont_w'.aestronglyMeasurable ?_
          filter_upwards [hsupp_ν 0] with t ht; exact hMs t ht
        have hint_lhs_t : Integrable (fun t ↦ boxInfConv g (Fin.cons t z')) (ν 0) := by
          have hcont_z' : Continuous (fun t ↦ boxInfConv g (Fin.cons t z')) :=
            (continuous_boxInfConv hg_cont).comp
              (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
          obtain ⟨Ml, hMl⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_z'.continuousOn
          refine (integrable_const Ml).mono' hcont_z'.aestronglyMeasurable ?_
          filter_upwards [hsupp_ν 0] with t ht; exact hMl t ht
        have hpw_t : ∀ᵐ t ∂(ν 0), boxInfConv g (Fin.cons t z') ≤
            stepInfConv g w' t + (1 / 2) * ∑ i, (z' i - w' i) ^ 2 := by
          filter_upwards [hsupp_ν 0] with t _
          have hcont_s : Continuous (fun s ↦ g (Fin.cons s w')) :=
            hg_cont.comp
              (continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i)
          obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := exists_isMinOn_unitIntervalInfConv hcont_s t
          have hw_cons : Fin.cons s₀ w' ∈ Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1 :=
            fun i _ ↦ Fin.cases hs₀_mem (fun j ↦ hw'_mem j (Set.mem_univ j)) i
          have hle := boxInfConv_le hg_cont (Fin.cons t z') hw_cons
          rw [Fin.sum_univ_succ] at hle
          simp only [Fin.cons_zero, Fin.cons_succ] at hle
          dsimp [stepInfConv]
          linarith
        calc ∫ t, boxInfConv g (Fin.cons t z') ∂(ν 0)
            ≤ ∫ t, (stepInfConv g w' t + (1 / 2) * ∑ i, (z' i - w' i) ^ 2) ∂(ν 0) :=
              integral_mono_ae hint_lhs_t (hint_s0.add (integrable_const _)) hpw_t
          _ = ψ w' + (1 / 2) * ∑ i, (z' i - w' i) ^ 2 := by
              rw [integral_add hint_s0 (integrable_const _), integral_const,
                probReal_univ, one_smul]
          _ = boxInfConv ψ z' := hw'_eq.symm
      exact h_step1.trans (h_ih.trans (Real.exp_le_exp.mpr (neg_le_neg h_step2)))
  have hbox_n : IsCompact (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsupp_n : ∀ᵐ x ∂(Measure.pi μ), x ∈ Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 :=
    ae_pi_mem_unitCube μ hsupp
  have hint_f : Integrable f (Measure.pi μ) := by
    obtain ⟨Mf, hMf⟩ := hbox_n.exists_bound_of_continuousOn hf_cont.continuousOn
    refine (integrable_const Mf).mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards [hsupp_n] with x hx; exact hMf x hx
  set m_f : ℝ := ∫ y, f y ∂(Measure.pi μ)
  let g : (Fin n → ℝ) → ℝ := fun x ↦ lam * (f x - m_f)
  have hg_cont : Continuous g := continuous_const.mul (hf_cont.sub continuous_const)
  have hg_conv : ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) g := by
    refine ⟨convex_pi fun _ _ ↦ convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    change lam * (f (a • x + b • y) - m_f) ≤
      a * (lam * (f x - m_f)) + b * (lam * (f y - m_f))
    have h1 : f (a • x + b • y) ≤ a * f x + b * f y := hf_conv.2 hx hy ha hb hab
    have h2 : a * (f x - m_f) + b * (f y - m_f) = (a * f x + b * f y) - (a + b) * m_f := by ring
    rw [hab, one_mul] at h2
    calc lam * (f (a • x + b • y) - m_f)
        ≤ lam * ((a * f x + b * f y) - m_f) := mul_le_mul_of_nonneg_left (by linarith) hlam
      _ = lam * (a * (f x - m_f) + b * (f y - m_f)) := by rw [h2]
      _ = a * (lam * (f x - m_f)) + b * (lam * (f y - m_f)) := by ring
  have hQ_lower : ∀ z ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      g z - lam ^ 2 * L ^ 2 / 2 ≤ boxInfConv g z := by
    intro z hz
    obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := exists_isMinOn_boxInfConv hg_cont z
    rw [hw₀_eq]
    have hlip_zw : f z - f w₀ ≤ L * Real.sqrt (∑ i, (z i - w₀ i) ^ 2) :=
      (abs_le.mp (hf_lip z hz w₀ hw₀_mem)).2
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (z i - w₀ i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    set d : ℝ := Real.sqrt (∑ i : Fin n, (z i - w₀ i) ^ 2)
    have hd_sq : d ^ 2 = ∑ i : Fin n, (z i - w₀ i) ^ 2 := Real.sq_sqrt hsum_nonneg
    have hquad : 0 ≤ (1 / 2) * (d - lam * L) ^ 2 := by positivity
    dsimp [g]
    have h1 : lam * (f z - f w₀) ≤ lam * (L * d) :=
      mul_le_mul_of_nonneg_left hlip_zw hlam
    linarith [show (1 / 2) * (d - lam * L) ^ 2 =
      (1 / 2) * d ^ 2 - lam * (L * d) + lam ^ 2 * L ^ 2 / 2 by ring]
  have hint_g : Integrable g (Measure.pi μ) := (hint_f.sub (integrable_const m_f)).const_mul lam
  have hint_Qg : Integrable (boxInfConv g) (Measure.pi μ) := by
    obtain ⟨Mq, hMq⟩ := hbox_n.exists_bound_of_continuousOn
      (continuous_boxInfConv hg_cont).continuousOn
    refine (integrable_const Mq).mono' (continuous_boxInfConv hg_cont).aestronglyMeasurable ?_
    filter_upwards [hsupp_n] with z hz; exact hMq z hz
  have hQg_int : ∫ z, (g z - lam ^ 2 * L ^ 2 / 2) ∂(Measure.pi μ) ≤
      ∫ z, boxInfConv g z ∂(Measure.pi μ) :=
    integral_mono_ae (hint_g.sub (integrable_const _)) hint_Qg
      (hsupp_n.mono fun z hz ↦ hQ_lower z hz)
  have hg_zero : ∫ z, g z ∂(Measure.pi μ) = 0 := by
    simp only [g, integral_const_mul, integral_sub hint_f (integrable_const m_f),
      integral_const, probReal_univ, one_smul, show ∫ y, f y ∂(Measure.pi μ) = m_f from rfl,
      sub_self, mul_zero]
  rw [integral_sub hint_g (integrable_const _), hg_zero, integral_const, probReal_univ,
    one_smul, zero_sub] at hQg_int
  have hmain := hind n μ hsupp g hg_cont hg_conv
  calc ∫ x, Real.exp (-lam * (f x - m_f)) ∂(Measure.pi μ)
      = ∫ x, Real.exp (-g x) ∂(Measure.pi μ) := by simp only [g, neg_mul]
    _ ≤ Real.exp (-∫ z, boxInfConv g z ∂(Measure.pi μ)) := hmain
    _ ≤ Real.exp (lam ^ 2 * L ^ 2 / 2) := Real.exp_le_exp.mpr (by linarith)

/-- Lower-tail concentration about the expectation on `[0, 1]ⁿ` for continuous convex `L`-Lipschitz
functions: `(Measure.pi μ).real {x | f x ≤ 𝔼[f] - s} ≤ exp (-s² / (2 L²))` for `s ≥ 0`. -/
theorem convex_lipschitz_unitCube_lower_tail {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∈ Set.Icc (0 : ℝ) 1)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_conv : ConvexOn ℝ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) f)
    {L : ℝ} (hL_pos : 0 < L)
    (hf_lip : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
        |f x - f y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi μ).real {x | f x ≤ ∫ y, f y ∂(Measure.pi μ) - s} ≤
      Real.exp (-(s ^ 2) / (2 * L ^ 2)) := by
  set P := Measure.pi μ
  set m_f : ℝ := ∫ y, f y ∂P
  set lam : ℝ := s / L ^ 2
  have hlam : 0 ≤ lam := div_nonneg hs (sq_nonneg L)
  have hbox_n : IsCompact (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsupp_n : ∀ᵐ x ∂P, x ∈ Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 :=
    ae_pi_mem_unitCube μ hsupp
  have hint_exp : Integrable (fun x ↦ Real.exp (-lam * (f x - m_f))) P := by
    obtain ⟨Me, hMe⟩ := hbox_n.exists_bound_of_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul (hf_cont.sub continuous_const))).continuousOn
    refine (integrable_const Me).mono'
      (Real.continuous_exp.comp
        (continuous_const.mul (hf_cont.sub continuous_const))).aestronglyMeasurable ?_
    filter_upwards [hsupp_n] with x hx; exact hMe x hx
  set E_s : Set (Fin n → ℝ) := {x | f x ≤ m_f - s}
  have hEs_meas : MeasurableSet E_s :=
    (isClosed_le hf_cont continuous_const).measurableSet
  have hmarkov : Real.exp (lam * s) * P.real E_s ≤
      ∫ x, Real.exp (-lam * (f x - m_f)) ∂P := by
    calc Real.exp (lam * s) * P.real E_s
        = ∫ _ in E_s, Real.exp (lam * s) ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in E_s, Real.exp (-lam * (f x - m_f)) ∂P := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P E_s))
              hint_exp.integrableOn hEs_meas fun x hx ↦ ?_
            rw [Real.exp_le_exp]
            have h1 : s ≤ m_f - f x := by linarith [show f x ≤ m_f - s from hx]
            calc lam * s ≤ lam * (m_f - f x) := mul_le_mul_of_nonneg_left h1 hlam
              _ = -lam * (f x - m_f) := by ring
      _ ≤ ∫ x, Real.exp (-lam * (f x - m_f)) ∂P :=
            setIntegral_le_integral hint_exp
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hmgf := pi_unitInterval_exp_sub_mean_le μ hsupp hf_cont hf_conv hf_lip hlam
  have hcomb : Real.exp (lam * s) * P.real E_s ≤ Real.exp (lam ^ 2 * L ^ 2 / 2) :=
    hmarkov.trans hmgf
  have halg : -lam * s + lam ^ 2 * L ^ 2 / 2 = -(s ^ 2) / (2 * L ^ 2) := by
    dsimp [lam]; field_simp [hL_pos.ne']; ring
  calc P.real E_s
      = Real.exp (-lam * s) * (Real.exp (lam * s) * P.real E_s) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-lam * s) * Real.exp (lam ^ 2 * L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
    _ = Real.exp (-lam * s + lam ^ 2 * L ^ 2 / 2) := (Real.exp_add _ _).symm
    _ = Real.exp (-(s ^ 2) / (2 * L ^ 2)) := by rw [halg]

end Papers.arxiv_2410_18880
