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

public import Papers.arxiv_2408_07043.Symmetries

import PaperLib.Analysis.PDE.RealLineHelmholtz.Resolvent
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Auxiliary Decay Integrability, Continuity, and Virial Differentiation Helpers

This file supplies reusable analytic lemmas supporting the weak decay theorems for the `b`-family:

1. Improper ray integrability of `(t * (log t) ^ p)⁻¹` on `(a, ∞)` for `a > 1` and `p > 1`
   (including integer powers `p ≥ 2`).
2. Elementary logarithmic lower bounds, two-sided quadratic exponential moment evaluations,
   `|y * sech² y| ≤ 1`, monotone-bounded convergence, and frequent-smallness / `√` `liminf`
   criteria from tail non-integrability.
3. Continuity of weighted `H¹(ℝ)` integral functionals and `L²(ℝ)` differentiability plus
   bounds and spatial `C¹` estimates for the critical `c = 2 / 3` virial functional
   `virialTwoThirdsFun`.

## Main declarations

* `Papers.«arxiv-2408.07043».integrableOn_inv_mul_log_rpow_Ioi`
* `Papers.«arxiv-2408.07043».integrableOn_inv_mul_log_pow_Ioi`
* `Papers.«arxiv-2408.07043».abs_mul_sechSqWeight_le_one`
* `Papers.«arxiv-2408.07043».one_lt_log_of_three_le`,
  `Papers.«arxiv-2408.07043».two_lt_log_of_ten_le`
* `Papers.«arxiv-2408.07043».integrable_sq_mul_exp_neg_mul_abs`,
  `Papers.«arxiv-2408.07043».integral_sq_mul_exp_neg_mul_abs`
* `Papers.«arxiv-2408.07043».frequently_le_of_not_integrableOn`,
  `Papers.«arxiv-2408.07043».liminf_sqrt_eq_zero_of_frequently_le`,
  `Papers.«arxiv-2408.07043».monotoneOn_tendsto_atTop_of_bddAbove`
* `Papers.«arxiv-2408.07043».continuousOn_integral_weight_lp_sq`,
  `Papers.«arxiv-2408.07043».continuousOn_integral_weight_h1_sq`
* `Papers.«arxiv-2408.07043».virialTwoThirdsFun`,
  `Papers.«arxiv-2408.07043».virialTwoThirdsFun_def`,
  `Papers.«arxiv-2408.07043».abs_virialTwoThirdsFun_le`,
  `Papers.«arxiv-2408.07043».hasDerivAt_virialExpWeightL2`,
  `Papers.«arxiv-2408.07043».spatial_c1_virial_weight`,
  `Papers.«arxiv-2408.07043».integrable_bFamilyFlux_abs_le`

## Source correspondence

* `preprint.tex`: logarithmic decay integrability and critical
  `c = 2 / 3` virial estimates in Sections 1 and 3.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory RealLineHelmholtz Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! ### Improper integrability of `(t * (log t)^p)⁻¹` on `(a, ∞)` (`1 < a`, `1 < p`) -/

/-- For `p > 1` and `a > 1`, `t ↦ (t * (Real.log t) ^ p)⁻¹` is integrable on `Ioi a`. -/
theorem integrableOn_inv_mul_log_rpow_Ioi {p a : ℝ} (hp : 1 < p) (ha : 1 < a) :
    IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ p)⁻¹) (Ioi a) volume := by
  let g : ℝ → ℝ := fun t ↦ -(p - 1)⁻¹ * (Real.log t) ^ (1 - p)
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hderiv : ∀ t ∈ Ici a, HasDerivAt g ((t * (Real.log t) ^ p)⁻¹) t := fun t ht ↦ by
    have ht1 : 1 < t := ha.trans_le (mem_Ici.mp ht)
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hrpow : HasDerivAt (fun x ↦ (Real.log x) ^ (1 - p))
        (t⁻¹ * (1 - p) * (Real.log t) ^ ((1 - p) - 1)) t :=
      (Real.hasDerivAt_log ht0.ne').rpow_const (Or.inl hlog_pos.ne')
    refine (hrpow.const_mul (-(p - 1)⁻¹)).congr_deriv ?_
    rw [show (1 - p) - 1 = -p by ring, Real.rpow_neg hlog_pos.le]
    have hcoeff : -(p - 1)⁻¹ * (1 - p) = 1 := by field_simp [hp1_pos.ne']; ring
    calc -(p - 1)⁻¹ * (t⁻¹ * (1 - p) * ((Real.log t) ^ p)⁻¹)
        = (-(p - 1)⁻¹ * (1 - p)) * (t⁻¹ * ((Real.log t) ^ p)⁻¹) := by ring
      _ = (t * (Real.log t) ^ p)⁻¹ := by rw [hcoeff, one_mul, mul_inv_rev, mul_comm t⁻¹]
  have hnonneg : ∀ t ∈ Ioi a, 0 ≤ (t * (Real.log t) ^ p)⁻¹ := fun t ht ↦ by
    have ht1 : 1 < t := ha.trans (mem_Ioi.mp ht)
    exact inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans ht1).le
      (Real.rpow_nonneg (Real.log_pos ht1).le _))
  have htend : Tendsto g atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ (Real.log t) ^ (-(p - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp1_pos).comp Real.tendsto_log_atTop
    have hpow' : Tendsto (fun t : ℝ ↦ (Real.log t) ^ (1 - p)) atTop (𝓝 0) :=
      hpow.congr fun t ↦ by congr 1; ring
    simpa only [mul_zero] using hpow'.const_mul (-(p - 1)⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend

/-- Natural-power specialization of `integrableOn_inv_mul_log_rpow_Ioi`: for `n ≥ 2` and
`a > 1`, `t ↦ (t * (Real.log t) ^ n)⁻¹` is integrable on `Ioi a`. -/
theorem integrableOn_inv_mul_log_pow_Ioi {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ n)⁻¹) (Ioi a) volume := by
  have hp : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  simpa only [Real.rpow_natCast] using integrableOn_inv_mul_log_rpow_Ioi hp ha

/-! ### Logarithmic bounds, quadratic exponential moments, and `liminf` helpers -/

/-- Logarithmic lower bound `1 < Real.log t` for `3 ≤ t`. -/
theorem one_lt_log_of_three_le {t : ℝ} (ht : 3 ≤ t) : 1 < Real.log t := by
  have h2 := Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le ht)
  rwa [Real.log_exp] at h2

/-- Logarithmic lower bound `2 < Real.log t` for `10 ≤ t`. -/
theorem two_lt_log_of_ten_le {t : ℝ} (ht : 10 ≤ t) : 2 < Real.log t := by
  have hexp2 : Real.exp 2 < 10 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) (hexp2.trans_le ht)
  rwa [Real.log_exp] at hlog

/-- Uniform weight bound `|y * sech² y| ≤ 1` for all `y : ℝ`. -/
theorem abs_mul_sechSqWeight_le_one (y : ℝ) : |y * sechSqWeight y| ≤ 1 := by
  rw [abs_mul, sechSqWeight_def, abs_of_pos (sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos y)))]
  have h1 : 1 + |y| ≤ Real.exp |y| := by linarith [Real.add_one_le_exp |y|]
  have h2 : Real.exp |y| / 2 ≤ Real.cosh y := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|y|)]
  have h4 : |y| ≤ ((1 + |y|) / 2) ^ 2 := by nlinarith [sq_nonneg (|y| - 1)]
  have h5 : |y| ≤ (Real.cosh y) ^ 2 := h4.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  calc |y| * (Real.cosh y)⁻¹ ^ 2 = |y| / (Real.cosh y) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    _ ≤ (Real.cosh y) ^ 2 / (Real.cosh y) ^ 2 := div_le_div_of_nonneg_right h5 (sq_nonneg _)
    _ = 1 := div_self (pow_ne_zero 2 (Real.cosh_pos y).ne')

/-- Integrability of `x ↦ x ^ 2 * exp (-(a * |x|))` on `ℝ` for `0 < a`. -/
theorem integrable_sq_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(a * |x|))) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-(a * |x|))) (Ioi 0) volume :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 ha).congr_fun
      (fun x hx ↦ by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-(a * |x|))) (Iio 0) volume := by
    have hcomp := hpos.comp_neg
    rw [Set.neg_Ioi, neg_zero] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by dsimp only; rw [neg_sq, abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ,
    show (univ : Set ℝ) = Iio 0 ∪ {0} ∪ Ioi 0 by
      ext x; rcases lt_trichotomy x 0 with h | rfl | h <;> simp [*]]
  exact (hneg.union (integrableOn_singleton (hx := by simp))).union hpos

/-- Exact evaluation `∫ x, x ^ 2 * exp (-(a * |x|)) = 4 / a ^ 3` for `0 < a`. -/
theorem integral_sq_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(a * |x|)) = 4 / a ^ 3 := by
  have heq : (fun x : ℝ ↦ x ^ 2 * Real.exp (-(a * |x|))) =
      fun x ↦ |x| ^ 2 * Real.exp (-(a * |x|)) := by ext x; rw [sq_abs]
  rw [heq, integral_comp_abs (f := fun y : ℝ ↦ y ^ 2 * Real.exp (-(a * y))),
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 ha]
  norm_num [Nat.factorial]; ring

/-- Tail non-integrability of `w` combined with integrability of `w * f` implies `f ≤ ε`
frequently as `t → ∞` for every `ε > 0`. -/
theorem frequently_le_of_not_integrableOn {f w : ℝ → ℝ} {a : ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi a)))
    (hw_nonneg : ∀ t ∈ Ioi a, 0 ≤ w t)
    (hw_not : ∀ b, a ≤ b → ¬ IntegrableOn w (Ioi b) volume)
    (hwf_int : IntegrableOn (fun t ↦ w t * f t) (Ioi a) volume) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, f t ≤ ε := by
  intro ε hε
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨M, hM⟩ := eventually_atTop.mp hnot
  set b : ℝ := max a M
  have hwf_b : IntegrableOn (fun t ↦ w t * f t) (Ioi b) volume :=
    hwf_int.mono_set (Ioi_subset_Ioi (le_max_left a M))
  have hw_meas_b : AEStronglyMeasurable w (volume.restrict (Ioi b)) :=
    hw_meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (le_max_left a M)) le_rfl)
  refine hw_not b (le_max_left a M) ((hwf_b.const_mul ε⁻¹).mono' hw_meas_b ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hbt : b < t := mem_Ioi.mp ht
  have hft : ε < f t := not_le.mp (hM t ((le_max_right a M).trans hbt.le))
  have hwt : 0 ≤ w t := hw_nonneg t ((le_max_left a M).trans_lt hbt)
  rw [Real.norm_of_nonneg hwt]
  calc w t = ε⁻¹ * (w t * ε) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * (w t * f t) := by gcongr

/-- If `f ≥ 0` eventually and `f ≤ δ` frequently for all `δ > 0`, then `Real.sqrt ∘ f` is
cobounded under `(· ≥ ·)` along `atTop` and `liminf (Real.sqrt ∘ f) = 0`. -/
theorem liminf_sqrt_eq_zero_of_frequently_le {f : ℝ → ℝ}
    (hf_nonneg : ∀ᶠ t in atTop, 0 ≤ f t)
    (hfreq : ∀ δ > 0, ∃ᶠ t in atTop, f t ≤ δ) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ Real.sqrt (f t)) ∧
      Filter.liminf (fun t ↦ Real.sqrt (f t)) atTop = 0 := by
  refine liminf_eq_zero_of_frequently_lt (.of_forall fun _ ↦ Real.sqrt_nonneg _) fun ε hε ↦ ?_
  refine ((hfreq (ε ^ 2) (sq_pos_of_pos hε)).and_eventually hf_nonneg).mono fun t ⟨ht, _⟩ ↦ ?_
  exact (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_sq hε.le)

/-- Any function monotone and bounded above on `[T₀, ∞)` converges to a finite limit at `+∞`. -/
theorem monotoneOn_tendsto_atTop_of_bddAbove {g : ℝ → ℝ} {T₀ M : ℝ}
    (hmono : MonotoneOn g (Ici T₀)) (hbd : ∀ t ∈ Ici T₀, g t ≤ M) :
    ∃ l : ℝ, Tendsto g atTop (𝓝 l) := by
  let g_ext : ℝ → ℝ := fun t ↦ g (max t T₀)
  have hmono_ext : Monotone g_ext := fun x y hxy ↦
    hmono (mem_Ici.mpr (le_max_right x T₀)) (mem_Ici.mpr (le_max_right y T₀))
      (max_le_max hxy le_rfl)
  obtain ⟨l, hl⟩ := (tendsto_atTop_of_monotone hmono_ext).resolve_left fun htop ↦ by
    obtain ⟨t, ht⟩ := (htop.eventually_ge_atTop (M + 1)).exists
    exact absurd (ht.trans (hbd _ (le_max_right t T₀))) (by linarith)
  refine ⟨l, hl.congr' ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with t ht
  dsimp only [g_ext]; rw [max_eq_left ht]

/-! ### Continuity of weighted `H¹(ℝ)` integrals -/

private lemma integral_sq_sub_lp_le (a c : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, |a x ^ 2 - c x ^ 2| ≤ (‖a‖ + ‖c‖) * ‖a - c‖ := by
  have hint : Integrable (fun x : ℝ ↦ |(a - c) x| * |(a + c) x|) volume :=
    (Lp.memLp (a - c)).norm.integrable_mul (Lp.memLp (a + c)).norm
  have hle : ∫ x : ℝ, |a x ^ 2 - c x ^ 2| ≤ ∫ x : ℝ, |(a - c) x| * |(a + c) x| := by
    refine integral_mono_ae ((integrable_lp_two_sq a).sub (integrable_lp_two_sq c)).abs hint ?_
    filter_upwards [Lp.coeFn_sub a c, Lp.coeFn_add a c] with x hs ha
    rw [hs, ha, Pi.sub_apply, Pi.add_apply, ← abs_mul,
      show (a x - c x) * (a x + c x) = a x ^ 2 - c x ^ 2 by ring]
  let a' : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp (a - c)).norm.toLp fun x ↦ ‖(a - c) x‖
  let b' : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp (a + c)).norm.toLp fun x ↦ ‖(a + c) x‖
  have ha_eq : ‖a'‖ = ‖a - c‖ := by
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_norm (fun x ↦ ((a - c) x : ℝ)) (Lp.aestronglyMeasurable _)]
  have hb_eq : ‖b'‖ = ‖a + c‖ := by
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_norm (fun x ↦ ((a + c) x : ℝ)) (Lp.aestronglyMeasurable _)]
  have heq : inner ℝ a' b' = ∫ x : ℝ, |(a - c) x| * |(a + c) x| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp (a - c)).norm.coeFn_toLp,
      (Lp.memLp (a + c)).norm.coeFn_toLp] with x hx hy
    rw [hx, hy, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  refine hle.trans (((heq ▸ ha_eq ▸ hb_eq ▸ real_inner_le_norm a' b')).trans ?_)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_add_le a c) (norm_nonneg _)

/-- Continuity of `t ↦ ∫ x, W t x * (T (u t) x) ^ 2` on `S ⊆ [0, ∞)` for any bounded linear
map `T : H¹(ℝ) →L[ℝ] L²(ℝ)` when `u` is continuous on `S`, `|W t x| ≤ 1`, and `t ↦ W t x` is
continuous on `S`. -/
theorem continuousOn_integral_weight_lp_sq {S : Set ℝ} (hS : S ⊆ Ici 0)
    (T : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hu : ContinuousOn u (Ici 0))
    {W : ℝ → ℝ → ℝ} (hW_meas : ∀ t ∈ S, AEStronglyMeasurable (W t) volume)
    (hW_bd : ∀ t ∈ S, ∀ x : ℝ, |W t x| ≤ 1)
    (hW_cont : ∀ x : ℝ, ContinuousOn (fun t ↦ W t x) S) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, W t x * (T (u t) x) ^ 2) S := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let f : ℝ → ℝ → ℝ := fun t x ↦ (T (u t) x) ^ 2
  have hf_int : ∀ t : ℝ, Integrable (f t) volume := fun t ↦ integrable_lp_two_sq (T (u t))
  have hWf_int : ∀ t ∈ S, Integrable (fun x ↦ W t x * f t x) volume := fun t ht ↦
    (hf_int t).bdd_mul (hW_meas t ht) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hW_bd t ht x)
  have hdiff_bound : ∀ t ∈ S,
      ‖(∫ x : ℝ, W t x * f t x) - ∫ x : ℝ, W t₀ x * f t₀ x‖ ≤
        (∫ x : ℝ, |f t x - f t₀ x|) + |∫ x : ℝ, (W t x - W t₀ x) * f t₀ x| := fun t ht ↦ by
    have hW_t_f0 : Integrable (fun x ↦ W t x * f t₀ x) volume :=
      (hf_int t₀).bdd_mul (hW_meas t ht) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hW_bd t ht x)
    have hsplit : (∫ x : ℝ, W t x * f t x) - ∫ x : ℝ, W t₀ x * f t₀ x =
        (∫ x : ℝ, W t x * (f t x - f t₀ x)) + ∫ x : ℝ, (W t x - W t₀ x) * f t₀ x := by
      have hi1 : Integrable (fun x ↦ W t x * (f t x - f t₀ x)) volume :=
        ((hWf_int t ht).sub hW_t_f0).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
      have hi2 : Integrable (fun x ↦ (W t x - W t₀ x) * f t₀ x) volume :=
        (hW_t_f0.sub (hWf_int t₀ ht₀)).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
      rw [← integral_add hi1 hi2, ← integral_sub (hWf_int t ht) (hWf_int t₀ ht₀)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; ring
    have hb1 : |∫ x : ℝ, W t x * (f t x - f t₀ x)| ≤ ∫ x : ℝ, |f t x - f t₀ x| := by
      calc |∫ x : ℝ, W t x * (f t x - f t₀ x)|
          ≤ ∫ x : ℝ, |W t x * (f t x - f t₀ x)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ W t x * (f t x - f t₀ x))
        _ ≤ ∫ x : ℝ, |f t x - f t₀ x| := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              ((hf_int t).sub (hf_int t₀)).abs (.of_forall fun x ↦ ?_)
            dsimp only; rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hW_bd t ht x)
    rw [hsplit, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add hb1 le_rfl)
  have hlim1 : Tendsto (fun t ↦ ∫ x : ℝ, |f t x - f t₀ x|) (𝓝[S] t₀) (𝓝 0) := by
    have hu_t0 : Tendsto u (𝓝[S] t₀) (𝓝 (u t₀)) := (hu.mono hS) t₀ ht₀
    have hc : Tendsto (fun t ↦ T (u t)) (𝓝[S] t₀) (𝓝 (T (u t₀))) :=
      (T.continuous.tendsto (u t₀)).comp hu_t0
    have hl2_lim : Tendsto (fun t ↦ (‖T (u t)‖ + ‖T (u t₀)‖) * ‖T (u t) - T (u t₀)‖)
        (𝓝[S] t₀) (𝓝 0) := by
      simpa only [mul_zero] using
        ((hc.norm.add tendsto_const_nhds).mul (tendsto_iff_norm_sub_tendsto_zero.mp hc))
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun t ↦ integral_sq_sub_lp_le (T (u t)) (T (u t₀))) hl2_lim
  have hlim2 : Tendsto (fun t ↦ |∫ x : ℝ, (W t x - W t₀ x) * f t₀ x|) (𝓝[S] t₀) (𝓝 0) := by
    have hdom : Tendsto (fun t ↦ ∫ x : ℝ, (W t x - W t₀ x) * f t₀ x) (𝓝[S] t₀) (𝓝 0) := by
      rw [← integral_zero (α := ℝ) (μ := volume) (G := ℝ)]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * f t₀ x) ?_ ?_
        ((hf_int t₀).const_mul 2) ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ((hW_meas t ht).sub (hW_meas t₀ ht₀)).mul (hf_int t₀).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards with x
        have hf0 : 0 ≤ f t₀ x := sq_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [hW_bd t ht x, hW_bd t₀ ht₀ x])) hf0
      · filter_upwards with x
        have hc : Tendsto (fun t ↦ W t x - W t₀ x) (𝓝[S] t₀) (𝓝 0) := by
          simpa only [sub_self] using (hW_cont x t₀ ht₀).sub_const (W t₀ x)
        simpa only [zero_mul] using hc.mul_const (f t₀ x)
    simpa only [abs_zero] using hdom.abs
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall hdiff_bound)
    (by simpa only [add_zero] using hlim1.add hlim2)

/-- Continuity of `t ↦ ∫ x, W t x * ((u(t, x))² + (u'(t, x))²)` on a set `S ⊆ [0, ∞)` when
`u` is continuous on `S`, `W t` is bounded by `1`, and `t ↦ W t x` is continuous on `S`. -/
theorem continuousOn_integral_weight_h1_sq {S : Set ℝ} (hS : S ⊆ Ici 0)
    {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} (hu : ContinuousOn u (Ici 0))
    {W : ℝ → ℝ → ℝ} (hW_meas : ∀ t ∈ S, AEStronglyMeasurable (W t) volume)
    (hW_bd : ∀ t ∈ S, ∀ x : ℝ, |W t x| ≤ 1)
    (hW_cont : ∀ x : ℝ, ContinuousOn (fun t ↦ W t x) S) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ, W t x * ((h1ValueL (u t) x) ^ 2 + (h1DerivL (u t) x) ^ 2)) S := by
  have h1 := continuousOn_integral_weight_lp_sq hS h1ValueL hu hW_meas hW_bd hW_cont
  have h2 := continuousOn_integral_weight_lp_sq hS h1DerivL hu hW_meas hW_bd hW_cont
  refine (h1.add h2).congr fun t ht ↦ ?_
  have hi1 : Integrable (fun x : ℝ ↦ W t x * (h1ValueL (u t) x) ^ 2) volume :=
    (integrable_h1ValueL_sq (u t)).bdd_mul (hW_meas t ht)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hW_bd t ht x)
  have hi2 : Integrable (fun x : ℝ ↦ W t x * (h1DerivL (u t) x) ^ 2) volume :=
    (integrable_h1DerivL_sq (u t)).bdd_mul (hW_meas t ht)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hW_bd t ht x)
  rw [Pi.add_apply, ← integral_add hi1 hi2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; ring

/-! ### Critical `c = 2 / 3` virial functional, `L²` differentiability, and virial inequality -/

/-- Critical virial functional for `Theorem \ref{TH3}` (`c = 2 / 3`, `η(t) = t ^ (2 / 3)`):
`M(t) = (μ_{2/3}(t))⁻¹ ∫ expAbsSigned(x / λ_{2/3}(t)) expAbsWeight(x / t^(2/3)) u(t, x) dx`. -/
def virialTwoThirdsFun (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) : ℝ :=
  (scaleMu (2 / 3) t)⁻¹ *
    ∫ x : ℝ, expAbsSigned (x / scaleLambda (2 / 3) t) *
      expAbsWeight (x / t ^ (2 / 3 : ℝ)) * h1ValueL (u t) x

/-- Definitional formula for `Papers.«arxiv-2408.07043».virialTwoThirdsFun`. -/
theorem virialTwoThirdsFun_def (u : ℝ → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ) :
    virialTwoThirdsFun u t = (scaleMu (2 / 3) t)⁻¹ *
      ∫ x : ℝ, expAbsSigned (x / scaleLambda (2 / 3) t) *
        expAbsWeight (x / t ^ (2 / 3 : ℝ)) * h1ValueL (u t) x := by
  unfold virialTwoThirdsFun; rfl

theorem norm_sq_lp_two_eq_integral (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

theorem sq_expAbsWeight_div (x η : ℝ) (hη : 0 < η) :
    (expAbsWeight (x / η)) ^ 2 = Real.exp (-((2 / η) * |x|)) := by
  rw [expAbsWeight_def, ← Real.exp_nat_mul, abs_div, abs_of_pos hη]
  congr 1; push_cast; ring

theorem sq_expAbsSigned_le_one (y : ℝ) : (expAbsSigned y) ^ 2 ≤ 1 := by
  rw [← sq_abs]
  nlinarith [abs_expAbsSigned_le_one y, abs_nonneg (expAbsSigned y)]

theorem abs_expAbsSigned_mul_expAbsWeight_le (a b x : ℝ) :
    |expAbsSigned (x / a) * expAbsWeight (x / b)| ≤ expAbsWeight (x / b) := by
  rw [abs_mul, abs_of_nonneg (expAbsWeight_nonneg _)]
  exact mul_le_of_le_one_left (expAbsWeight_nonneg _) (abs_expAbsSigned_le_one _)

theorem expAbsWeight_mul_le_one (a b x : ℝ) :
    expAbsWeight (x / a) * expAbsWeight (x / b) ≤ 1 := by
  have h1 := expAbsWeight_le_one (x / a)
  have h2 := expAbsWeight_le_one (x / b)
  nlinarith [expAbsWeight_nonneg (x / a), expAbsWeight_nonneg (x / b)]

theorem integrable_mul_expAbsWeight_mul {f : ℝ → ℝ} (hf : Integrable f volume) (a b : ℝ) :
    Integrable (fun x : ℝ ↦ expAbsWeight (x / a) * expAbsWeight (x / b) * f x) volume := by
  have hm : Continuous fun x : ℝ ↦ expAbsWeight (x / a) * expAbsWeight (x / b) :=
    (continuous_expAbsWeight.comp (continuous_id.div_const a)).mul
      (continuous_expAbsWeight.comp (continuous_id.div_const b))
  exact hf.bdd_mul hm.aestronglyMeasurable (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (expAbsWeight_nonneg _) (expAbsWeight_nonneg _))]
    exact expAbsWeight_mul_le_one a b x)

theorem memLp_two_expAbsWeight_div {η : ℝ} (hη : 0 < η) :
    MemLp (fun x : ℝ ↦ expAbsWeight (x / η)) 2 volume := by
  have hc : Continuous fun x : ℝ ↦ expAbsWeight (x / η) :=
    continuous_expAbsWeight.comp (continuous_id.div_const η)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  exact (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 2 / η)).congr
    (.of_forall fun x ↦ (sq_expAbsWeight_div x η hη).symm)

private lemma integral_sq_expAbsWeight_div {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, (expAbsWeight (x / η)) ^ 2 = η := by
  have heq : (fun x : ℝ ↦ (expAbsWeight (x / η)) ^ 2) =
      fun x : ℝ ↦ Real.exp (-((2 / η) * |x|)) := funext fun x ↦ sq_expAbsWeight_div x η hη
  rw [heq, TauCeti.integral_exp_neg_mul_abs (by positivity)]
  field_simp [hη.ne']

/-- Uniform bound `|virialTwoThirdsFun u t| ≤ C / (Real.log t) ^ 2` for `t > 1` whenever
`‖u t‖ ≤ C`. -/
theorem abs_virialTwoThirdsFun_le {u : ℝ → W1p (volume : Measure ℝ) ⊤ 2} {C : ℝ}
    (hbd : ∀ t, 0 ≤ t → ‖u t‖ ≤ C) {t : ℝ} (ht : 1 < t) :
    |virialTwoThirdsFun u t| ≤ C / (Real.log t) ^ 2 := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hη : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hμ : 0 < scaleMu (2 / 3) t := scaleMu_pos (2 / 3) ht
  let wfn : ℝ → ℝ := fun x ↦
    expAbsSigned (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ))
  have hw_cont : Continuous wfn :=
    (continuous_expAbsSigned.comp (continuous_id.div_const _)).mul
      (continuous_expAbsWeight.comp (continuous_id.div_const _))
  have hw_mem : MemLp wfn 2 volume :=
    (memLp_two_expAbsWeight_div hη).mono' hw_cont.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_expAbsSigned_mul_expAbsWeight_le _ _ x)
  let W : Lp ℝ 2 (volume : Measure ℝ) := hw_mem.toLp wfn
  have hW_norm_sq : ‖W‖ ^ 2 ≤ t ^ (2 / 3 : ℝ) := by
    rw [norm_sq_lp_two_eq_integral, ← integral_sq_expAbsWeight_div hη]
    refine integral_mono_ae (integrable_lp_two_sq W)
      ((memLp_two_iff_integrable_sq (memLp_two_expAbsWeight_div hη).aestronglyMeasurable).mp
        (memLp_two_expAbsWeight_div hη)) ?_
    filter_upwards [hw_mem.coeFn_toLp] with x hx
    rw [hx, sq_le_sq, abs_of_nonneg (expAbsWeight_nonneg _)]
    exact abs_expAbsSigned_mul_expAbsWeight_le _ _ x
  have hW_norm : ‖W‖ ≤ t ^ (1 / 3 : ℝ) := by
    have hrt : Real.sqrt (t ^ (2 / 3 : ℝ)) = t ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; norm_num
    have hsqrt := (Real.sqrt_le_sqrt hW_norm_sq).trans_eq hrt
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hint_eq : ∫ x : ℝ, wfn x * h1ValueL (u t) x = inner ℝ W (h1ValueL (u t)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hw_mem.coeFn_toLp).mono fun x hx ↦ ?_)
    dsimp only [W]; rw [hx]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hint_le : |∫ x : ℝ, wfn x * h1ValueL (u t) x| ≤ t ^ (1 / 3 : ℝ) * C := by
    rw [hint_eq]
    calc |inner ℝ W (h1ValueL (u t))|
        ≤ ‖W‖ * ‖h1ValueL (u t)‖ := abs_real_inner_le_norm W (h1ValueL (u t))
      _ ≤ t ^ (1 / 3 : ℝ) * C :=
          mul_le_mul hW_norm ((norm_h1ValueL_le (u t)).trans (hbd t ht0.le))
            (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
  rw [virialTwoThirdsFun_def, abs_mul, abs_inv, abs_of_pos hμ]
  calc (scaleMu (2 / 3) t)⁻¹ * |∫ x : ℝ, wfn x * h1ValueL (u t) x|
      ≤ (scaleMu (2 / 3) t)⁻¹ * (t ^ (1 / 3 : ℝ) * C) := by gcongr
    _ = C / (Real.log t) ^ 2 := by
        rw [scaleMu_def, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
        field_simp [(Real.rpow_pos_of_pos ht0 _).ne']

private lemma hasDerivAt_virialExpWeight_pt (x : ℝ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt
      (fun r : ℝ ↦ expAbsSigned (x / scaleLambda (2 / 3) r) * expAbsWeight (x / r ^ (2 / 3 : ℝ)))
      (-(s ^ ((2 / 3 : ℝ) - 1) / Real.log s * (2 / 3 - 1 / Real.log s) / scaleLambda (2 / 3) s) *
          (x / scaleLambda (2 / 3) s) * expAbsWeight (x / scaleLambda (2 / 3) s) *
          expAbsWeight (x / s ^ (2 / 3 : ℝ)) +
        (2 / 3 : ℝ) * s⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) s) *
          (|x| / s ^ (2 / 3 : ℝ)) * expAbsWeight (x / s ^ (2 / 3 : ℝ))) s := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hlam : 0 < scaleLambda (2 / 3) s := scaleLambda_pos (2 / 3) hs
  have hη : 0 < s ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hs0 _
  let lam' : ℝ := (s ^ ((2 / 3 : ℝ) - 1) / Real.log s) * (2 / 3 - 1 / Real.log s)
  have hd_arg1 : HasDerivAt (fun r : ℝ ↦ x / scaleLambda (2 / 3) r)
      (-(lam' / scaleLambda (2 / 3) s) * (x / scaleLambda (2 / 3) s)) s := by
    refine ((hasDerivAt_const s x).div (hasDerivAt_scaleLambda (2 / 3) hs) hlam.ne').congr_deriv ?_
    dsimp only [lam']; simp only [zero_mul, zero_sub]; field_simp [hlam.ne']
  have hd1 : HasDerivAt (fun r : ℝ ↦ expAbsSigned (x / scaleLambda (2 / 3) r))
      (-(lam' / scaleLambda (2 / 3) s) * (x / scaleLambda (2 / 3) s) *
        expAbsWeight (x / scaleLambda (2 / 3) s)) s :=
    ((hasDerivAt_expAbsSigned (x / scaleLambda (2 / 3) s)).comp s hd_arg1).congr_deriv (by ring)
  have hd_eta : HasDerivAt (fun r : ℝ ↦ r ^ (2 / 3 : ℝ))
      ((2 / 3 : ℝ) * s ^ ((2 / 3 : ℝ) - 1)) s := by
    simpa only [one_mul] using (hasDerivAt_id' s).rpow_const (Or.inl hs0.ne')
  have hd_arg2 : HasDerivAt (fun r : ℝ ↦ -(|x| / r ^ (2 / 3 : ℝ)))
      ((2 / 3 : ℝ) * s⁻¹ * (|x| / s ^ (2 / 3 : ℝ))) s := by
    refine (((hasDerivAt_const s |x|).div hd_eta hη.ne').neg).congr_deriv ?_
    simp only [zero_mul, zero_sub]
    have hpow : s ^ ((2 / 3 : ℝ) - 1) = s ^ (2 / 3 : ℝ) * s⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs0]; ring_nf
    rw [hpow]; field_simp [hη.ne', hs0.ne']
  have hev_exp : (fun r : ℝ ↦ expAbsWeight (x / r ^ (2 / 3 : ℝ))) =ᶠ[𝓝 s]
      fun r : ℝ ↦ Real.exp (-(|x| / r ^ (2 / 3 : ℝ))) := by
    filter_upwards [eventually_gt_nhds hs] with r hr
    rw [expAbsWeight_def, abs_div, abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hr) _)]
  have hd2 : HasDerivAt (fun r : ℝ ↦ expAbsWeight (x / r ^ (2 / 3 : ℝ)))
      ((2 / 3 : ℝ) * s⁻¹ * (|x| / s ^ (2 / 3 : ℝ)) * expAbsWeight (x / s ^ (2 / 3 : ℝ))) s := by
    refine (hd_arg2.exp.congr_of_eventuallyEq hev_exp).congr_deriv ?_
    rw [expAbsWeight_def, abs_div, abs_of_pos hη]; ring
  exact (hd1.mul hd2).congr_deriv (by dsimp only [lam']; ring)

private lemma virialExpWeightDeriv_pt_le {r : ℝ} (hr : 1 < r) (x : ℝ) :
    let l' := (r ^ ((2 / 3 : ℝ) - 1) / Real.log r) * (2 / 3 - 1 / Real.log r)
    |-(l' / scaleLambda (2 / 3) r) * (x / scaleLambda (2 / 3) r) *
          expAbsWeight (x / scaleLambda (2 / 3) r) * expAbsWeight (x / r ^ (2 / 3 : ℝ)) +
        (2 / 3 : ℝ) * r⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) r) *
          (|x| / r ^ (2 / 3 : ℝ)) * expAbsWeight (x / r ^ (2 / 3 : ℝ))| ≤
      (|l' / scaleLambda (2 / 3) r| / scaleLambda (2 / 3) r +
        (2 / 3 : ℝ) * r⁻¹ / r ^ (2 / 3 : ℝ)) * |x| * expAbsWeight (x / r ^ (2 / 3 : ℝ)) := by
  intro l'
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlam_r : 0 < scaleLambda (2 / 3) r := scaleLambda_pos (2 / 3) hr
  have hη_r : 0 < r ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hb1 : |-(l' / scaleLambda (2 / 3) r) * (x / scaleLambda (2 / 3) r) *
        expAbsWeight (x / scaleLambda (2 / 3) r) * expAbsWeight (x / r ^ (2 / 3 : ℝ))| ≤
      (|l' / scaleLambda (2 / 3) r| / scaleLambda (2 / 3) r) * |x| *
        expAbsWeight (x / r ^ (2 / 3 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div x, abs_of_pos hlam_r,
      abs_of_nonneg (expAbsWeight_nonneg _), abs_of_nonneg (expAbsWeight_nonneg _)]
    have h1 : |l' / scaleLambda (2 / 3) r| * (|x| / scaleLambda (2 / 3) r) *
          expAbsWeight (x / scaleLambda (2 / 3) r) ≤
        (|l' / scaleLambda (2 / 3) r| / scaleLambda (2 / 3) r) * |x| := by
      have hw1 := expAbsWeight_le_one (x / scaleLambda (2 / 3) r)
      have hnn : 0 ≤ |l' / scaleLambda (2 / 3) r| * (|x| / scaleLambda (2 / 3) r) := by positivity
      calc |l' / scaleLambda (2 / 3) r| * (|x| / scaleLambda (2 / 3) r) *
            expAbsWeight (x / scaleLambda (2 / 3) r)
          ≤ |l' / scaleLambda (2 / 3) r| * (|x| / scaleLambda (2 / 3) r) * 1 :=
            mul_le_mul_of_nonneg_left hw1 hnn
        _ = (|l' / scaleLambda (2 / 3) r| / scaleLambda (2 / 3) r) * |x| := by ring
    exact mul_le_mul_of_nonneg_right h1 (expAbsWeight_nonneg _)
  have hb2 : |(2 / 3 : ℝ) * r⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) r) *
        (|x| / r ^ (2 / 3 : ℝ)) * expAbsWeight (x / r ^ (2 / 3 : ℝ))| ≤
      ((2 / 3 : ℝ) * r⁻¹ / r ^ (2 / 3 : ℝ)) * |x| * expAbsWeight (x / r ^ (2 / 3 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), abs_of_pos (inv_pos.mpr hr0),
      abs_div |x|, abs_abs, abs_of_pos hη_r, abs_of_nonneg (expAbsWeight_nonneg _)]
    have h2 : (2 / 3 : ℝ) * r⁻¹ * |expAbsSigned (x / scaleLambda (2 / 3) r)| *
          (|x| / r ^ (2 / 3 : ℝ)) ≤ ((2 / 3 : ℝ) * r⁻¹ / r ^ (2 / 3 : ℝ)) * |x| := by
      have hs := abs_expAbsSigned_le_one (x / scaleLambda (2 / 3) r)
      have hnn1 : 0 ≤ (2 / 3 : ℝ) * r⁻¹ := by positivity
      have hnn2 : 0 ≤ |x| / r ^ (2 / 3 : ℝ) := by positivity
      calc (2 / 3 : ℝ) * r⁻¹ * |expAbsSigned (x / scaleLambda (2 / 3) r)| * (|x| / r ^ (2 / 3 : ℝ))
          ≤ (2 / 3 : ℝ) * r⁻¹ * 1 * (|x| / r ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hnn1) hnn2
        _ = ((2 / 3 : ℝ) * r⁻¹ / r ^ (2 / 3 : ℝ)) * |x| := by ring
    exact mul_le_mul_of_nonneg_right h2 (expAbsWeight_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
  ring

private lemma memLp_two_virialExpWeight_deriv (t : ℝ) (ht : 1 < t) :
    let lam' : ℝ := (t ^ ((2 / 3 : ℝ) - 1) / Real.log t) * (2 / 3 - 1 / Real.log t)
    MemLp (fun x : ℝ ↦
      -(lam' / scaleLambda (2 / 3) t) * (x / scaleLambda (2 / 3) t) *
          expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) +
        (2 / 3 : ℝ) * t⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) t) *
          (|x| / t ^ (2 / 3 : ℝ)) * expAbsWeight (x / t ^ (2 / 3 : ℝ))) 2 volume := by
  intro lam'
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hηt : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hc : Continuous fun x : ℝ ↦
      -(lam' / scaleLambda (2 / 3) t) * (x / scaleLambda (2 / 3) t) *
          expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) +
        (2 / 3 : ℝ) * t⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) t) *
          (|x| / t ^ (2 / 3 : ℝ)) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) :=
    (((continuous_const.mul (continuous_id.div_const _)).mul
      (continuous_expAbsWeight.comp (continuous_id.div_const _))).mul
      (continuous_expAbsWeight.comp (continuous_id.div_const _))).add
      (((continuous_const.mul (continuous_expAbsSigned.comp (continuous_id.div_const _))).mul
        (continuous_abs.div_const _)).mul
        (continuous_expAbsWeight.comp (continuous_id.div_const _)))
  let C₀ : ℝ :=
    |lam' / scaleLambda (2 / 3) t| / scaleLambda (2 / 3) t + (2 / 3 : ℝ) * t⁻¹ / t ^ (2 / 3 : ℝ)
  have hdom : Integrable
      (fun x : ℝ ↦ C₀ ^ 2 * (x ^ 2 * Real.exp (-((2 / t ^ (2 / 3 : ℝ)) * |x|)))) volume :=
    (integrable_sq_mul_exp_neg_mul_abs (by positivity)).const_mul _
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (hdom.mono' (hc.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |-(lam' / scaleLambda (2 / 3) t) * (x / scaleLambda (2 / 3) t) *
          expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) +
        (2 / 3 : ℝ) * t⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) t) *
          (|x| / t ^ (2 / 3 : ℝ)) * expAbsWeight (x / t ^ (2 / 3 : ℝ))| ^ 2
      ≤ (C₀ * |x| * expAbsWeight (x / t ^ (2 / 3 : ℝ))) ^ 2 := by
        gcongr; exact virialExpWeightDeriv_pt_le ht x
    _ = C₀ ^ 2 * (x ^ 2 * Real.exp (-((2 / t ^ (2 / 3 : ℝ)) * |x|))) := by
        rw [mul_pow, mul_pow, sq_abs, sq_expAbsWeight_div x (t ^ (2 / 3 : ℝ)) hηt]; ring

private lemma virialExpWeightDeriv_Icc_le {t : ℝ} (ht : 10 < t) :
    let lam_min : ℝ := (t - 1) ^ (2 / 3 : ℝ) / Real.log (t + 1)
    let B_lam : ℝ := (t - 1)⁻¹ * (2 / 3 + (Real.log 3)⁻¹)
    let K : ℝ := B_lam / lam_min + ((2 / 3 : ℝ) * (t - 1)⁻¹) / (t - 1) ^ (2 / 3 : ℝ)
    ∀ r ∈ Icc (t - 1) (t + 1), ∀ x : ℝ,
      |-( (r ^ ((2 / 3 : ℝ) - 1) / Real.log r) * (2 / 3 - 1 / Real.log r) /
            scaleLambda (2 / 3) r) * (x / scaleLambda (2 / 3) r) *
          expAbsWeight (x / scaleLambda (2 / 3) r) * expAbsWeight (x / r ^ (2 / 3 : ℝ)) +
        (2 / 3 : ℝ) * r⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) r) *
          (|x| / r ^ (2 / 3 : ℝ)) * expAbsWeight (x / r ^ (2 / 3 : ℝ))| ≤
      K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) := by
  intro lam_min B_lam K r hr x
  have hη_max : 0 < (t + 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have ht1_pos : 0 < t - 1 := by linarith
  have hlog_t1 : 0 < Real.log (t + 1) := Real.log_pos (by linarith)
  have hr3 : 3 ≤ r := by linarith [hr.1]
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_r_ge : Real.log 3 ≤ Real.log r := Real.log_le_log (by norm_num) hr3
  have hlog_r_pos : 0 < Real.log r := hlog3.trans_le hlog_r_ge
  have hlam_ge : lam_min ≤ scaleLambda (2 / 3) r := by
    rw [scaleLambda_def]
    exact div_le_div₀ (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_rpow (by linarith) hr.1 (by norm_num)) hlog_r_pos
      (Real.log_le_log hr0 hr.2)
  have hlam_min_pos : 0 < lam_min :=
    div_pos (Real.rpow_pos_of_pos ht1_pos _) hlog_t1
  have hη_ge : (t - 1) ^ (2 / 3 : ℝ) ≤ r ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hr.1 (by norm_num)
  have hη_le : r ^ (2 / 3 : ℝ) ≤ (t + 1) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hr0.le hr.2 (by norm_num)
  have hl'_le : |(r ^ ((2 / 3 : ℝ) - 1) / Real.log r) * (2 / 3 - 1 / Real.log r) /
        scaleLambda (2 / 3) r| ≤ B_lam := by
    have hpow : r ^ ((2 / 3 : ℝ) - 1) / r ^ (2 / 3 : ℝ) = r⁻¹ := by
      rw [← Real.rpow_sub hr0]; ring_nf; exact Real.rpow_neg_one r
    have heq : (r ^ ((2 / 3 : ℝ) - 1) / Real.log r) * (2 / 3 - 1 / Real.log r) /
          scaleLambda (2 / 3) r = r⁻¹ * (2 / 3 - 1 / Real.log r) := by
      rw [scaleLambda_def]
      calc (r ^ ((2 / 3 : ℝ) - 1) / Real.log r) * (2 / 3 - 1 / Real.log r) /
            (r ^ (2 / 3 : ℝ) / Real.log r)
          = (r ^ ((2 / 3 : ℝ) - 1) / r ^ (2 / 3 : ℝ)) * (2 / 3 - 1 / Real.log r) := by
            field_simp [hlog_r_pos.ne']
        _ = r⁻¹ * (2 / 3 - 1 / Real.log r) := by rw [hpow]
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hr0)]
    have hmid : |2 / 3 - 1 / Real.log r| ≤ 2 / 3 + (Real.log 3)⁻¹ := by
      have hinv : |1 / Real.log r| ≤ (Real.log 3)⁻¹ := by
        rw [one_div, abs_inv, abs_of_pos hlog_r_pos]
        exact (inv_le_inv₀ hlog_r_pos hlog3).mpr hlog_r_ge
      linarith [abs_sub (2 / 3 : ℝ) (1 / Real.log r),
        abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    exact mul_le_mul ((inv_le_inv₀ hr0 ht1_pos).mpr hr.1) hmid (abs_nonneg _)
      (inv_nonneg.mpr ht1_pos.le)
  have hK_le :
      |(r ^ ((2 / 3 : ℝ) - 1) / Real.log r) * (2 / 3 - 1 / Real.log r) /
          scaleLambda (2 / 3) r| / scaleLambda (2 / 3) r +
        (2 / 3 : ℝ) * r⁻¹ / r ^ (2 / 3 : ℝ) ≤ K :=
    add_le_add (div_le_div₀ (by positivity) hl'_le hlam_min_pos hlam_ge)
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ hr0 ht1_pos).mpr hr.1) (by norm_num))
        (Real.rpow_pos_of_pos ht1_pos _) hη_ge)
  have hexp_le :
      expAbsWeight (x / r ^ (2 / 3 : ℝ)) ≤ expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) := by
    rw [expAbsWeight_def, expAbsWeight_def, abs_div, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hr0 _), abs_of_pos hη_max]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (abs_nonneg x)
      (Real.rpow_pos_of_pos hr0 _) hη_le))
  have hK_nn : 0 ≤ K := by dsimp only [K, B_lam]; positivity
  refine (virialExpWeightDeriv_pt_le hr1 x).trans ?_
  calc (|(r ^ ((2 / 3 : ℝ) - 1) / Real.log r) * (2 / 3 - 1 / Real.log r) /
          scaleLambda (2 / 3) r| / scaleLambda (2 / 3) r +
        (2 / 3 : ℝ) * r⁻¹ / r ^ (2 / 3 : ℝ)) * |x| * expAbsWeight (x / r ^ (2 / 3 : ℝ))
      ≤ K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hK_le (abs_nonneg x)) hexp_le
          (expAbsWeight_nonneg _) (mul_nonneg hK_nn (abs_nonneg x))

private lemma tendsto_sq_slope_virialExpWeightL2 {t : ℝ} (ht : 10 < t)
    (w : ℝ → ℝ → ℝ)
    (hw_eq : ∀ r x, w r x =
      expAbsSigned (x / scaleLambda (2 / 3) r) * expAbsWeight (x / r ^ (2 / 3 : ℝ)))
    (hw_mem : ∀ r : ℝ, 1 < r → MemLp (w r) 2 volume)
    (W : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hW_eq : ∀ r : ℝ, 1 < r → (W r : ℝ → ℝ) =ᵐ[volume] w r)
    (w' : ℝ → ℝ)
    (hw'_eq : ∀ x, w' x =
      -((t ^ ((2 / 3 : ℝ) - 1) / Real.log t * (2 / 3 - 1 / Real.log t)) /
          scaleLambda (2 / 3) t) * (x / scaleLambda (2 / 3) t) *
          expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) +
        (2 / 3 : ℝ) * t⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) t) *
          (|x| / t ^ (2 / 3 : ℝ)) * expAbsWeight (x / t ^ (2 / 3 : ℝ)))
    (hw'_mem : MemLp w' 2 volume)
    (W' : Lp ℝ 2 (volume : Measure ℝ))
    (hW'_eq : (W' : ℝ → ℝ) =ᵐ[volume] w') :
    Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (W (t + h) - W t) - W'‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have ht1 : 1 < t := by linarith
  have hη_max : 0 < (t + 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  let lam_min : ℝ := (t - 1) ^ (2 / 3 : ℝ) / Real.log (t + 1)
  let B_lam : ℝ := (t - 1)⁻¹ * (2 / 3 + (Real.log 3)⁻¹)
  let K : ℝ := B_lam / lam_min + ((2 / 3 : ℝ) * (t - 1)⁻¹) / (t - 1) ^ (2 / 3 : ℝ)
  have hderiv_I := virialExpWeightDeriv_Icc_le ht
  have heq_int : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖h⁻¹ • (W (t + h) - W t) - W'‖ ^ 2 =
        ∫ x : ℝ, (h⁻¹ * (w (t + h) x - w t x) - w' x) ^ 2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 one_pos)]
      with h hh
    have hh1 : |h| ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hh
    have hth1 : 1 < t + h := by linarith [neg_le_abs h, abs_le.mp hh1]
    rw [norm_sq_lp_two_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (W (t + h) - W t)) W',
      Lp.coeFn_smul h⁻¹ (W (t + h) - W t), Lp.coeFn_sub (W (t + h)) (W t),
      hW_eq (t + h) hth1, hW_eq t ht1, hW'_eq] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6]
  let dom : ℝ → ℝ := fun x ↦
    4 * K ^ 2 * (x ^ 2 * Real.exp (-((2 / (t + 1) ^ (2 / 3 : ℝ)) * |x|)))
  have hdom_int : Integrable dom volume :=
    (integrable_sq_mul_exp_neg_mul_abs (by positivity)).const_mul _
  have hdom_tend : Tendsto
      (fun h : ℝ ↦ ∫ x : ℝ, (h⁻¹ * (w (t + h) x - w t x) - w' x) ^ 2)
      (𝓝[≠] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 one_pos)]
        with h hh
      have hh1 : |h| ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hh
      have hth1 : 1 < t + h := by linarith [neg_le_abs h, abs_le.mp hh1]
      exact ((((hw_mem (t + h) hth1).aestronglyMeasurable.sub
        (hw_mem t ht1).aestronglyMeasurable).const_mul h⁻¹).sub
        hw'_mem.aestronglyMeasurable).pow 2
    · filter_upwards [Filter.inter_mem
          (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 one_pos))
          self_mem_nhdsWithin] with h ⟨hh, hh_ne⟩
      have hh1 : |h| ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hh
      have hth_mem : t + h ∈ Icc (t - 1) (t + 1) := by
        rcases abs_le.mp hh1 with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      have ht_mem : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hfn : (fun s ↦ w s x) = fun s ↦
          expAbsSigned (x / scaleLambda (2 / 3) s) * expAbsWeight (x / s ^ (2 / 3 : ℝ)) :=
        funext fun s ↦ hw_eq s x
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (f := fun s ↦ w s x) (C := K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)))
        (fun r hr ↦ by
          have hr1 : 1 < r := by linarith [(mem_Icc.mp hr).1]
          rw [hfn]
          exact (hasDerivAt_virialExpWeight_pt x hr1).differentiableAt)
        (fun r hr ↦ by
          have hr1 : 1 < r := by linarith [(mem_Icc.mp hr).1]
          rw [hfn, (hasDerivAt_virialExpWeight_pt x hr1).deriv, Real.norm_eq_abs]
          exact hderiv_I r hr x)
        (convex_Icc (t - 1) (t + 1)) ht_mem hth_mem
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmv
      have hslope_le : |h⁻¹ * (w (t + h) x - w t x)| ≤
          K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) := by
        rw [abs_mul, abs_inv]
        calc |h|⁻¹ * |w (t + h) x - w t x|
            ≤ |h|⁻¹ * (K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) * |h|) := by
              gcongr
          _ = K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) := by
              field_simp [abs_ne_zero.mpr hh_ne]
      have htot : |h⁻¹ * (w (t + h) x - w t x) - w' x| ≤
          2 * K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) := by
        have hw'le : |w' x| ≤ K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) := by
          rw [hw'_eq x]; exact hderiv_I t ht_mem x
        calc |h⁻¹ * (w (t + h) x - w t x) - w' x|
            ≤ |h⁻¹ * (w (t + h) x - w t x)| + |w' x| := abs_sub _ _
          _ ≤ 2 * K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ)) := by linarith
      calc |h⁻¹ * (w (t + h) x - w t x) - w' x| ^ 2
          ≤ (2 * K * |x| * expAbsWeight (x / (t + 1) ^ (2 / 3 : ℝ))) ^ 2 := by gcongr
        _ = dom x := by
            dsimp only [dom]
            rw [mul_pow, mul_pow, mul_pow, sq_abs,
              sq_expAbsWeight_div x ((t + 1) ^ (2 / 3 : ℝ)) hη_max]; ring
    · filter_upwards with x
      have hd := hasDerivAt_virialExpWeight_pt x ht1
      have hfn : (fun s ↦ w s x) = fun s ↦
          expAbsSigned (x / scaleLambda (2 / 3) s) * expAbsWeight (x / s ^ (2 / 3 : ℝ)) :=
        funext fun s ↦ hw_eq s x
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hfn ▸ hd)
      have hslope' : Tendsto (fun h : ℝ ↦ h⁻¹ * (w (t + h) x - w t x)) (𝓝[≠] 0)
          (𝓝 (w' x)) := by
        rw [hw'_eq x]; simpa only [smul_eq_mul] using hslope
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hslope'.sub_const (w' x)).pow 2
  rw [integral_zero] at hdom_tend
  exact hdom_tend.congr' (heq_int.mono fun _ h ↦ h.symm)

/-- `L²(ℝ)` differentiability of the critical virial weight curve
`r ↦ expAbsSigned(· / λ_{2/3}(r)) * expAbsWeight(· / r^{2/3})` at any `t > 10`. -/
theorem hasDerivAt_virialExpWeightL2 {t : ℝ} (ht : 10 < t) :
    let w : ℝ → ℝ → ℝ := fun r x ↦
      expAbsSigned (x / scaleLambda (2 / 3) r) * expAbsWeight (x / r ^ (2 / 3 : ℝ))
    let lam' : ℝ := (t ^ ((2 / 3 : ℝ) - 1) / Real.log t) * (2 / 3 - 1 / Real.log t)
    let w' : ℝ → ℝ := fun x ↦
      -(lam' / scaleLambda (2 / 3) t) * (x / scaleLambda (2 / 3) t) *
          expAbsWeight (x / scaleLambda (2 / 3) t) * expAbsWeight (x / t ^ (2 / 3 : ℝ)) +
        (2 / 3 : ℝ) * t⁻¹ * expAbsSigned (x / scaleLambda (2 / 3) t) *
          (|x| / t ^ (2 / 3 : ℝ)) * expAbsWeight (x / t ^ (2 / 3 : ℝ))
    ∃ (W : ℝ → Lp ℝ 2 (volume : Measure ℝ)) (W' : Lp ℝ 2 (volume : Measure ℝ)),
      (∀ r : ℝ, 1 < r → (W r : ℝ → ℝ) =ᵐ[volume] w r) ∧
      ((W' : ℝ → ℝ) =ᵐ[volume] w') ∧
      HasDerivAt W W' t := by
  intro w lam' w'
  have ht1 : 1 < t := by linarith
  have hw_mem : ∀ r : ℝ, 1 < r → MemLp (w r) 2 volume := fun r hr ↦ by
    have hηr : 0 < r ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hr) _
    have hc : Continuous (w r) :=
      (continuous_expAbsSigned.comp (continuous_id.div_const _)).mul
        (continuous_expAbsWeight.comp (continuous_id.div_const _))
    refine (memLp_two_expAbsWeight_div hηr).mono' hc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_expAbsSigned_mul_expAbsWeight_le _ _ x
  let W : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun r ↦
    if hr : 1 < r then (hw_mem r hr).toLp (w r) else 0
  have hw'_mem : MemLp w' 2 volume := memLp_two_virialExpWeight_deriv t ht1
  let W' : Lp ℝ 2 (volume : Measure ℝ) := hw'_mem.toLp w'
  have hW_eq : ∀ r : ℝ, 1 < r → (W r : ℝ → ℝ) =ᵐ[volume] w r := fun r hr ↦ by
    dsimp only [W]; rw [dite_eq_left hr]; exact (hw_mem r hr).coeFn_toLp
  refine ⟨W, W', hW_eq, hw'_mem.coeFn_toLp, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend := tendsto_sq_slope_virialExpWeightL2 ht w (fun _ _ ↦ rfl) hw_mem W hW_eq w'
    (fun _ ↦ rfl) hw'_mem W' hw'_mem.coeFn_toLp
  have hsqrt : Tendsto (fun h : ℝ ↦ Real.sqrt (‖h⁻¹ • (W (t + h) - W t) - W'‖ ^ 2))
      (𝓝[≠] 0) (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun h ↦ Real.sqrt_sq (norm_nonneg _)

/-- Spatial `C¹` derivative and uniform bounds for the virial weight
`x ↦ expAbsSigned (x / lam) * expAbsWeight (x / eta)`. -/
theorem spatial_c1_virial_weight (lam eta : ℝ) (hlam : 0 < lam) (heta : 0 < eta) :
    let φ : ℝ → ℝ := fun x ↦ expAbsSigned (x / lam) * expAbsWeight (x / eta)
    let φ' : ℝ → ℝ := fun x ↦
      lam⁻¹ * expAbsWeight (x / lam) * expAbsWeight (x / eta) +
        eta⁻¹ * expAbsSigned (x / lam) * expAbsWeightDeriv (x / eta)
    (∀ x : ℝ, HasDerivAt φ (φ' x) x) ∧ Continuous φ' ∧
      (∀ x : ℝ, |φ x| ≤ 1) ∧ (∀ x : ℝ, |φ' x| ≤ lam⁻¹ + eta⁻¹) := by
  intro φ φ'
  refine ⟨fun x ↦ ?_, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : φ 0 = 0 := by simp [φ]
      have hφ'0 : φ' 0 = lam⁻¹ := by simp [φ']
      rw [hφ'0]
      have hd_s : HasDerivAt (fun y : ℝ ↦ expAbsSigned (y / lam)) lam⁻¹ 0 :=
        ((hasDerivAt_expAbsSigned (0 / lam)).comp 0 ((hasDerivAt_id 0).div_const lam)).congr_deriv
          (by simp)
      have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd_s
      have hc_w : Tendsto (fun h : ℝ ↦ expAbsWeight ((0 + h) / eta)) (𝓝[≠] 0) (𝓝 1) := by
        have hc : Continuous fun h : ℝ ↦ expAbsWeight ((0 + h) / eta) :=
          continuous_expAbsWeight.comp ((continuous_const.add continuous_id).div_const eta)
        simpa only [add_zero, zero_div, expAbsWeight_zero] using
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have heq : (fun h : ℝ ↦ h⁻¹ • (φ (0 + h) - φ 0)) =
          fun h : ℝ ↦ (h⁻¹ • (expAbsSigned ((0 + h) / lam) - expAbsSigned (0 / lam))) *
            expAbsWeight ((0 + h) / eta) := by
        ext h; simp only [φ, h0, zero_div, expAbsSigned_zero, sub_zero, smul_eq_mul]; ring
      rw [heq]; simpa only [mul_one] using hsl.mul hc_w
    · have hd1 : HasDerivAt (fun y : ℝ ↦ expAbsSigned (y / lam))
          (lam⁻¹ * expAbsWeight (x / lam)) x :=
        ((hasDerivAt_expAbsSigned (x / lam)).comp x
          ((hasDerivAt_id x).div_const lam)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun y : ℝ ↦ expAbsWeight (y / eta))
          (eta⁻¹ * expAbsWeightDeriv (x / eta)) x :=
        ((hasDerivAt_expAbsWeight_of_ne_zero (div_ne_zero hx heta.ne')).comp x
          ((hasDerivAt_id x).div_const eta)).congr_deriv (by ring)
      exact (hd1.mul hd2).congr_deriv (by dsimp only [φ']; ring)
  · rw [continuous_iff_continuousAt]
    intro x
    have hc1 : Continuous fun y : ℝ ↦ lam⁻¹ * expAbsWeight (y / lam) * expAbsWeight (y / eta) :=
      (continuous_const.mul (continuous_expAbsWeight.comp (continuous_id.div_const lam))).mul
        (continuous_expAbsWeight.comp (continuous_id.div_const eta))
    refine hc1.continuousAt.add ?_
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, show eta⁻¹ * expAbsSigned (0 / lam) * expAbsWeightDeriv (0 / eta) = 0 by
        simp, tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun y : ℝ ↦ eta⁻¹ * |expAbsSigned (y / lam)|) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun y : ℝ ↦ eta⁻¹ * |expAbsSigned (y / lam)| :=
          continuous_const.mul (continuous_expAbsSigned.comp (continuous_id.div_const lam)).abs
        simpa only [zero_div, expAbsSigned_zero, abs_zero, mul_zero] using hc.tendsto 0
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr heta)]
      calc eta⁻¹ * |expAbsSigned (y / lam)| * |expAbsWeightDeriv (y / eta)|
          ≤ eta⁻¹ * |expAbsSigned (y / lam)| * 1 := by
            gcongr; exact (abs_expAbsWeightDeriv_le _).trans (expAbsWeight_le_one _)
        _ = eta⁻¹ * |expAbsSigned (y / lam)| := mul_one _
    · rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hev : ∀ᶠ y in 𝓝 x,
            eta⁻¹ * expAbsSigned (y / lam) * expAbsWeightDeriv (y / eta) =
              eta⁻¹ * expAbsSigned (y / lam) * Real.exp (y / eta) := by
          filter_upwards [eventually_lt_nhds hlt] with y hy
          have hy' : y / eta < 0 := div_neg_of_neg_of_pos hy heta
          rw [expAbsWeightDeriv_def, abs_of_neg hy', neg_neg]
          simp [hy']
        have hc : Continuous fun y : ℝ ↦ eta⁻¹ * expAbsSigned (y / lam) * Real.exp (y / eta) :=
          (continuous_const.mul (continuous_expAbsSigned.comp (continuous_id.div_const lam))).mul
            (Real.continuous_exp.comp (continuous_id.div_const eta))
        exact hc.continuousAt.congr (Filter.EventuallyEq.symm hev)
      · have hev : ∀ᶠ y in 𝓝 x,
            eta⁻¹ * expAbsSigned (y / lam) * expAbsWeightDeriv (y / eta) =
              -(eta⁻¹ * expAbsSigned (y / lam) * Real.exp (-(y / eta))) := by
          filter_upwards [eventually_gt_nhds hgt] with y hy
          have hy' : 0 < y / eta := div_pos hy heta
          rw [expAbsWeightDeriv_def, abs_of_pos hy']
          simp [hy']
        have hc : Continuous fun y : ℝ ↦
            -(eta⁻¹ * expAbsSigned (y / lam) * Real.exp (-(y / eta))) :=
          ((continuous_const.mul (continuous_expAbsSigned.comp (continuous_id.div_const lam))).mul
            (Real.continuous_exp.comp (continuous_id.div_const eta).neg)).neg
        exact hc.continuousAt.congr (Filter.EventuallyEq.symm hev)
  · exact (abs_expAbsSigned_mul_expAbsWeight_le lam eta x).trans (expAbsWeight_le_one _)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hlam),
        abs_of_nonneg (expAbsWeight_nonneg _), abs_of_nonneg (expAbsWeight_nonneg _)]
      have h12 : expAbsWeight (x / lam) * expAbsWeight (x / eta) ≤ 1 :=
        expAbsWeight_mul_le_one lam eta x
      nlinarith [inv_pos.mpr hlam]
    · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr heta), mul_assoc]
      have h1 := abs_expAbsSigned_le_one (x / lam)
      have h2 := (abs_expAbsWeightDeriv_le (x / eta)).trans (expAbsWeight_le_one (x / eta))
      have hb : |expAbsSigned (x / lam)| * |expAbsWeightDeriv (x / eta)| ≤ 1 := by
        nlinarith [abs_nonneg (expAbsSigned (x / lam)), abs_nonneg (expAbsWeightDeriv (x / eta))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr heta.le) hb

/-- Global `L¹(ℝ)` flux bound `∫ |F_b(u)| ≤ (1/2 + |b/2| + |(3-b)/2|) ‖u‖_{H¹}²`. -/
theorem integrable_bFamilyFlux_abs_le (b : ℝ) (v : W1p (volume : Measure ℝ) ⊤ 2) :
    ∫ x : ℝ, |bFamilyFlux b v x| ≤ (1 / 2 + |b / 2| + |(3 - b) / 2|) * ‖v‖ ^ 2 := by
  have hi1 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (h1ValueL v x) ^ 2) volume :=
    (integrable_h1ValueL_sq v).const_mul (1 / 2 : ℝ)
  have hi2 : Integrable (bFamilyPotential b v) volume := integrable_bFamilyPotential b v
  have h1 : ∫ x : ℝ, |(1 / 2 : ℝ) * (h1ValueL v x) ^ 2| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have heq : (fun x : ℝ ↦ |(1 / 2 : ℝ) * (h1ValueL v x) ^ 2|) =
        fun x ↦ (1 / 2 : ℝ) * (h1ValueL v x) ^ 2 := by
      ext x; exact abs_of_nonneg (by positivity)
    rw [heq, integral_const_mul, ← norm_sq_lp_two_eq_integral]
    have hsq : ‖h1ValueL v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_h1ValueL_le v) 2
    linarith
  have h2 : ∫ x : ℝ, |bFamilyPotential b v x| ≤ (|b / 2| + |(3 - b) / 2|) * ‖v‖ ^ 2 := by
    have hpot_eq : bFamilyPotential b v = helmholtzConv1D (bFamilyDensity b v) :=
      funext (bFamilyPotential_def b v)
    have heLp :
        eLpNorm (bFamilyPotential b v) 1 volume ≤ eLpNorm (bFamilyDensity b v) 1 volume := by
      rw [hpot_eq]
      exact eLpNorm_helmholtzConv1D_le_of_integrable
        (integrable_bFamilyDensity b v).aestronglyMeasurable le_rfl
    have hle_den : ∫ x : ℝ, |bFamilyPotential b v x| ≤ ∫ x : ℝ, |bFamilyDensity b v x| := by
      have hm1 : (eLpNorm (bFamilyPotential b v) 1 volume).toReal =
          ∫ x : ℝ, |bFamilyPotential b v x| := by
        rw [eLpNorm_one_eq_lintegral_eNorm hi2.aestronglyMeasurable]
        simp_rw [Real.eNorm_eq_ofReal_abs]
        rw [← ofReal_integral_eq_lintegral_ofReal hi2.abs (.of_forall fun _ ↦ abs_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
      have hm2 : (eLpNorm (bFamilyDensity b v) 1 volume).toReal =
          ∫ x : ℝ, |bFamilyDensity b v x| := by
        have hd := integrable_bFamilyDensity b v
        rw [eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable]
        simp_rw [Real.eNorm_eq_ofReal_abs]
        rw [← ofReal_integral_eq_lintegral_ofReal hd.abs (.of_forall fun _ ↦ abs_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
      rw [← hm1, ← hm2]
      exact ENNReal.toReal_mono
        (memLp_one_iff_integrable.mpr (integrable_bFamilyDensity b v)).eLpNorm_ne_top heLp
    have hv_sq : ∫ x : ℝ, (h1ValueL v x) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← norm_sq_lp_two_eq_integral]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_h1ValueL_le v) 2
    have hd_sq : ∫ x : ℝ, (h1DerivL v x) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← norm_sq_lp_two_eq_integral]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_h1DerivL_le v) 2
    have hi_sum := ((integrable_h1ValueL_sq v).const_mul |b / 2|).add
      ((integrable_h1DerivL_sq v).const_mul |(3 - b) / 2|)
    refine hle_den.trans ?_
    calc ∫ x : ℝ, |bFamilyDensity b v x|
        ≤ ∫ x : ℝ, |b / 2| * (h1ValueL v x) ^ 2 + |(3 - b) / 2| * (h1DerivL v x) ^ 2 := by
          refine integral_mono (integrable_bFamilyDensity b v).abs hi_sum fun x ↦ ?_
          rw [bFamilyDensity_def]
          refine (abs_add_le _ _).trans_eq ?_
          simp only [abs_mul, abs_sq]
      _ = |b / 2| * (∫ x : ℝ, (h1ValueL v x) ^ 2) +
            |(3 - b) / 2| * (∫ x : ℝ, (h1DerivL v x) ^ 2) := by
          rw [integral_add ((integrable_h1ValueL_sq v).const_mul _)
              ((integrable_h1DerivL_sq v).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ |b / 2| * ‖v‖ ^ 2 + |(3 - b) / 2| * ‖v‖ ^ 2 := by gcongr
      _ = (|b / 2| + |(3 - b) / 2|) * ‖v‖ ^ 2 := by ring
  calc ∫ x : ℝ, |bFamilyFlux b v x|
      ≤ ∫ x : ℝ, |(1 / 2 : ℝ) * (h1ValueL v x) ^ 2| + |bFamilyPotential b v x| := by
        refine integral_mono (integrable_bFamilyFlux b v).abs (hi1.abs.add hi2.abs) fun x ↦ ?_
        dsimp only; rw [bFamilyFlux_def]; exact abs_add_le _ _
    _ = (∫ x : ℝ, |(1 / 2 : ℝ) * (h1ValueL v x) ^ 2|) + ∫ x : ℝ, |bFamilyPotential b v x| :=
        integral_add hi1.abs hi2.abs
    _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 + (|b / 2| + |(3 - b) / 2|) * ‖v‖ ^ 2 := add_le_add h1 h2
    _ = (1 / 2 + |b / 2| + |(3 - b) / 2|) * ‖v‖ ^ 2 := by ring

end Papers.arxiv_2408_07043
