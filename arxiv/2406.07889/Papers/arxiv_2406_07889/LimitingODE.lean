module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import PaperLib.Analysis.ODE.MonotoneWeightGronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Deterministic Limiting ODE Trajectory and Integral Uniqueness

Properties of the limiting deterministic trajectory `x_t = limitingODE x₀ θ t = x₀ exp (∫ 0..t, θ)`
solving `dx_t = θ(t) x_t dt` with `x_0 = x₀` on `[0, T]`, together with bounded-measurable interval
integrability and exponential Lipschitz helpers shared downstream.

## Main declarations

* `Papers.«arxiv-2406.07889».abs_integral_le_mul_of_bdd` and
  `Papers.«arxiv-2406.07889».intervalIntegrable_of_aestronglyMeasurable_bdd`:
  interval-integral norm bound and integrability for bounded a.e. strongly measurable functions.
* `Papers.«arxiv-2406.07889».lipschitzOnWith_exp_Icc`: explicit Lipschitz constant `exp (L * T)`
  for `Real.exp` on `[-(L * T), L * T]`.
* `Papers.«arxiv-2406.07889».limitingODE_pos`, `Papers.«arxiv-2406.07889».limitingODE_nonneg`,
  `Papers.«arxiv-2406.07889».limitingODE_bound`,
  `Papers.«arxiv-2406.07889».limitingODE_lower_bound`: positivity and exponential bounds.
* `Papers.«arxiv-2406.07889».abs_limitingODE_sub_le`,
  `Papers.«arxiv-2406.07889».limitingODE_lipschitzOn`,
  `Papers.«arxiv-2406.07889».limitingODE_continuousOn`: uniform Lipschitz regularity on `[0, T]`.
* `Papers.«arxiv-2406.07889».limitingODE_eq_integral` and
  `Papers.«arxiv-2406.07889».eq_limitingODE_of_eq_integral`: integral equation and Grönwall
  uniqueness.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 3 (equation (3.2)) and
  Section 6 (lower bound `x_t ≥ x₀ exp (-L t)`).

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Real

namespace Papers.arxiv_2406_07889

/-! ### Bounded measurable integral and exponential Lipschitz helpers -/

/-- Absolute interval integral bound for any function bounded by `L` on `[a, b]`. -/
theorem abs_integral_le_mul_of_bdd {θ : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hθ : ∀ s ∈ Icc a b, |θ s| ≤ L) :
    |∫ s in a..b, θ s| ≤ L * (b - a) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ a (left_mem_Icc.mpr hab))
  by_cases hint : IntervalIntegrable θ volume a b
  · calc |∫ s in a..b, θ s|
        ≤ ∫ s in a..b, |θ s| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in a..b, L :=
          intervalIntegral.integral_mono_on hab hint.abs intervalIntegrable_const fun s hs ↦
            hθ s hs
      _ = L * (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  · rw [intervalIntegral.integral_undef hint, abs_zero]
    exact mul_nonneg hL (sub_nonneg.mpr hab)

/-- Interval integrability on `[a, b]` for a.e. strongly measurable bounded functions. -/
theorem intervalIntegrable_of_aestronglyMeasurable_bdd {θ : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc a b)))
    (hθ_bdd : ∀ s ∈ Icc a b, |θ s| ≤ L) :
    IntervalIntegrable θ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hfin : volume (Icc a b) ≠ ⊤ := measure_Icc_lt_top.ne
  refine (integrableOn_const hfin (C := L)).mono' hθ_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa [Real.norm_eq_abs] using hθ_bdd s hs

/-- `Real.exp` is Lipschitz on `[-(L * T), L * T]` with constant `Real.exp (L * T)`. -/
theorem lipschitzOnWith_exp_Icc {L T : ℝ} :
    LipschitzOnWith (Real.toNNReal (Real.exp (L * T))) Real.exp (Icc (-(L * T)) (L * T)) := by
  refine (convex_Icc (-(L * T)) (L * T)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (Real.exp_pos x).le,
    Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr hx.2

/-! ### Limiting ODE positivity, bounds, regularity, and uniqueness -/

/-- Strict positivity of `limitingODE` whenever the initial value `x₀` is positive. -/
theorem limitingODE_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (θ : ℝ → ℝ) (t : ℝ) :
    0 < limitingODE x₀ θ t := by
  rw [limitingODE_apply]
  exact mul_pos hx₀ (Real.exp_pos _)

/-- Nonnegativity of `limitingODE` whenever `0 ≤ x₀`. -/
theorem limitingODE_nonneg {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (θ : ℝ → ℝ) (t : ℝ) :
    0 ≤ limitingODE x₀ θ t := by
  rw [limitingODE_apply]
  exact mul_nonneg hx₀ (Real.exp_pos _).le

/-- Exponential upper bound for `limitingODE` on `[0, T]` when `|θ| ≤ L` on `[0, T]`. -/
theorem limitingODE_bound {x₀ T L t : ℝ} {θ : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hθ : ∀ s ∈ Icc 0 T, |θ s| ≤ L) :
    |limitingODE x₀ θ t| ≤ |x₀| * Real.exp (L * t) := by
  have hint_le : ∫ s in (0 : ℝ)..t, θ s ≤ L * t := by
    have habs := abs_integral_le_mul_of_bdd ht.1 fun s hs ↦ hθ s ⟨hs.1, hs.2.trans ht.2⟩
    simpa only [sub_zero] using (abs_le.mp habs).2
  rw [limitingODE_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (abs_nonneg x₀)

/-- Exponential lower bound for `limitingODE` on `[0, T]` when `0 ≤ x₀` and `|θ| ≤ L` on `[0, T]`.
-/
theorem limitingODE_lower_bound {x₀ T L t : ℝ} {θ : ℝ → ℝ} (hx₀ : 0 ≤ x₀) (ht : t ∈ Icc 0 T)
    (hθ : ∀ s ∈ Icc 0 T, |θ s| ≤ L) :
    x₀ * Real.exp (-L * t) ≤ limitingODE x₀ θ t := by
  have hint_ge : -L * t ≤ ∫ s in (0 : ℝ)..t, θ s := by
    have habs := abs_integral_le_mul_of_bdd ht.1 fun s hs ↦ hθ s ⟨hs.1, hs.2.trans ht.2⟩
    simpa only [sub_zero, neg_mul] using (abs_le.mp habs).1
  rw [limitingODE_apply]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_ge) hx₀

/-- Uniform Lipschitz inequality for `limitingODE` on `[0, T]` when `θ` is bounded and a.e.
strongly measurable on `[0, T]`. -/
theorem abs_limitingODE_sub_le {x₀ T L : ℝ} {θ : ℝ → ℝ} (hT : 0 ≤ T)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |limitingODE x₀ θ s - limitingODE x₀ θ t| ≤ |x₀| * L * Real.exp (L * T) * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [abs_sub_comm] using this ht hs (le_of_not_ge hst)
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ_bdd 0 (left_mem_Icc.mpr hT))
  have hint : IntervalIntegrable θ volume 0 T :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd
  have hints : IntervalIntegrable θ volume 0 s :=
    hint.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2)
  have hintt : IntervalIntegrable θ volume 0 t :=
    hint.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  let I : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, θ u
  have hI_diff : |I t - I s| ≤ L * |t - s| := by
    have hsub : I t - I s = ∫ u in s..t, θ u :=
      intervalIntegral.integral_interval_sub_left hintt hints
    rw [hsub, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_integral_le_mul_of_bdd hst fun u hu ↦ hθ_bdd u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hIs_mem : I s ∈ Icc (-(L * T)) (L * T) :=
    abs_le.mp ((abs_integral_le_mul_of_bdd hs.1 fun u hu ↦
      hθ_bdd u ⟨hu.1, hu.2.trans hs.2⟩).trans (by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left hs.2 hL))
  have hIt_mem : I t ∈ Icc (-(L * T)) (L * T) :=
    abs_le.mp ((abs_integral_le_mul_of_bdd ht.1 fun u hu ↦
      hθ_bdd u ⟨hu.1, hu.2.trans ht.2⟩).trans (by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 hL))
  have hexp_sub : |Real.exp (I s) - Real.exp (I t)| ≤ Real.exp (L * T) * |I s - I t| := by
    have hdist := (lipschitzOnWith_exp_Icc (L := L) (T := T)).dist_le_mul
      (I s) hIs_mem (I t) hIt_mem
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (Real.exp_pos _).le] at hdist
  rw [limitingODE_apply, limitingODE_apply, ← mul_sub, abs_mul]
  calc |x₀| * |Real.exp (I s) - Real.exp (I t)|
      ≤ |x₀| * (Real.exp (L * T) * |I s - I t|) :=
        mul_le_mul_of_nonneg_left hexp_sub (abs_nonneg x₀)
    _ ≤ |x₀| * (Real.exp (L * T) * (L * |s - t|)) := by
        rw [abs_sub_comm (I s), abs_sub_comm s t]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hI_diff (Real.exp_pos _).le) (abs_nonneg x₀)
    _ = |x₀| * L * Real.exp (L * T) * |s - t| := by ring

/-- `limitingODE` is uniformly Lipschitz on `[0, T]` with constant `|x₀| * L * exp (L * T)`. -/
theorem limitingODE_lipschitzOn {x₀ T L : ℝ} {θ : ℝ → ℝ} (hT : 0 ≤ T)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) :
    LipschitzOnWith (Real.toNNReal (|x₀| * L * Real.exp (L * T)))
      (limitingODE x₀ θ) (Icc 0 T) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ_bdd 0 (left_mem_Icc.mpr hT))
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  exact abs_limitingODE_sub_le hT hθ_meas hθ_bdd hs ht

/-- Continuity of `limitingODE` on `[0, T]` for bounded measurable `θ`. -/
theorem limitingODE_continuousOn {x₀ T L : ℝ} {θ : ℝ → ℝ} (hT : 0 ≤ T)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) :
    ContinuousOn (limitingODE x₀ θ) (Icc 0 T) :=
  (limitingODE_lipschitzOn hT hθ_meas hθ_bdd).continuousOn

private lemma limitingODE_absolutelyContinuousOnInterval {x₀ T L : ℝ} {θ : ℝ → ℝ} (hT : 0 ≤ T)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) :
    AbsolutelyContinuousOnInterval (limitingODE x₀ θ) 0 T := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ_bdd 0 (left_mem_Icc.mpr hT))
  have hint : IntervalIntegrable θ volume 0 T :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd
  have hF_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) 0 T :=
    hint.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
  have hF_maps : MapsTo (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) (uIcc 0 T) (Icc (-(L * T)) (L * T)) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact abs_le.mp ((abs_integral_le_mul_of_bdd ht.1 fun s hs ↦
      hθ_bdd s ⟨hs.1, hs.2.trans ht.2⟩).trans (by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 hL))
  have hcomp : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, θ s)) 0 T :=
    (lipschitzOnWith_exp_Icc (L := L) (T := T)).comp_absolutelyContinuousOnInterval hF_maps hF_ac
  simpa only [limitingODE_def] using hcomp.const_mul x₀

/-- Integral equation satisfied by `limitingODE` for any bounded a.e. strongly measurable `θ`:
`limitingODE x₀ θ t = x₀ + ∫ s in 0..t, θ s * limitingODE x₀ θ s`. -/
theorem limitingODE_eq_integral {x₀ T L t : ℝ} {θ : ℝ → ℝ} (hT : 0 ≤ T)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) (ht : t ∈ Icc 0 T) :
    limitingODE x₀ θ t = x₀ + ∫ s in (0 : ℝ)..t, θ s * limitingODE x₀ θ s := by
  have hint : IntervalIntegrable θ volume 0 T :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd
  have hx_ac : AbsolutelyContinuousOnInterval (limitingODE x₀ θ) 0 t :=
    (limitingODE_absolutelyContinuousOnInterval hT hθ_meas hθ_bdd).mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hftc := hx_ac.integral_deriv_eq_sub
  rw [limitingODE_zero] at hftc
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
      deriv (limitingODE x₀ θ) s = θ s * limitingODE x₀ θ s := by
    filter_upwards [hint.ae_hasDerivAt_integral] with s hs hst
    have hs_mem : s ∈ uIcc 0 T := by
      rw [uIcc_of_le hT]
      rw [uIoc_of_le ht.1] at hst
      exact ⟨hst.1.le, hst.2.trans ht.2⟩
    have hsF : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, θ τ) (θ s) s :=
      hs hs_mem 0 (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
    have hsx : HasDerivAt (limitingODE x₀ θ) (θ s * limitingODE x₀ θ s) s := by
      rw [limitingODE_def]
      have hcomp := ((Real.hasDerivAt_exp _).comp s hsF).const_mul x₀
      refine hcomp.congr_deriv ?_
      dsimp only
      ring
    exact hsx.deriv
  rw [intervalIntegral.integral_congr_ae hae] at hftc
  linarith

/-- Uniqueness of continuous solutions to the limiting integral equation on `[0, T]` via
Grönwall comparison. -/
theorem eq_limitingODE_of_eq_integral {x₀ T L : ℝ} {θ x : ℝ → ℝ} (hT : 0 ≤ T)
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Icc 0 T)))
    (hθ_bdd : ∀ s ∈ Icc 0 T, |θ s| ≤ L) (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, θ s * x s) :
    ∀ t ∈ Icc 0 T, x t = limitingODE x₀ θ t := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ_bdd 0 (left_mem_Icc.mpr hT))
  have hODE_cont : ContinuousOn (limitingODE x₀ θ) (Icc 0 T) :=
    limitingODE_continuousOn hT hθ_meas hθ_bdd
  let u : ℝ → ℝ := fun t ↦ |x t - limitingODE x₀ θ t|
  have hu_cont : ContinuousOn u (Icc 0 T) := (hx_cont.sub hODE_cont).abs
  have hint_prod (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s ↦ θ s * f s) volume 0 t := by
    have hθ_int : IntervalIntegrable θ volume 0 t :=
      (intervalIntegrable_of_aestronglyMeasurable_bdd hT hθ_meas hθ_bdd).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    exact hθ_int.mul_continuousOn (by
      rw [uIcc_of_le ht.1]; exact hf_cont.mono (Icc_subset_Icc_right ht.2))
  have hgron_le : ∀ t ∈ Icc 0 T, u t ≤ (0 : ℝ) + L * ∫ s in (0 : ℝ)..t, u s := by
    intro t ht
    have hsub_eq : x t - limitingODE x₀ θ t =
        ∫ s in (0 : ℝ)..t, θ s * (x s - limitingODE x₀ θ s) := by
      rw [hx_eq t ht, limitingODE_eq_integral hT hθ_meas hθ_bdd ht]
      have h1 := hint_prod x hx_cont ht
      have h2 := hint_prod (limitingODE x₀ θ) hODE_cont ht
      rw [show (x₀ + ∫ s in (0 : ℝ)..t, θ s * x s) -
            (x₀ + ∫ s in (0 : ℝ)..t, θ s * limitingODE x₀ θ s) =
            (∫ s in (0 : ℝ)..t, θ s * x s) - ∫ s in (0 : ℝ)..t, θ s * limitingODE x₀ θ s by ring,
        ← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    have hsub_int : IntervalIntegrable (fun s ↦ θ s * (x s - limitingODE x₀ θ s)) volume 0 t :=
      hint_prod (fun s ↦ x s - limitingODE x₀ θ s) (hx_cont.sub hODE_cont) ht
    have hu_int : IntervalIntegrable u volume 0 t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]; exact hu_cont.mono (Icc_subset_Icc_right ht.2))
    calc u t = |∫ s in (0 : ℝ)..t, θ s * (x s - limitingODE x₀ θ s)| := by
            dsimp only [u]; rw [hsub_eq]
      _ ≤ ∫ s in (0 : ℝ)..t, |θ s * (x s - limitingODE x₀ θ s)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, L * u s :=
          intervalIntegral.integral_mono_on ht.1 hsub_int.abs (hu_int.const_mul L) fun s hs ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hθ_bdd s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _)
      _ = (0 : ℝ) + L * ∫ s in (0 : ℝ)..t, u s := by
          rw [zero_add, intervalIntegral.integral_const_mul]
  have hgron := ODE.le_mul_exp_mul_sub_of_le_add_mul_integral_of_init_nonneg
    hu_cont continuousOn_const monotoneOn_const continuousOn_const monotoneOn_const
    (fun _ _ ↦ hL) le_rfl hgron_le
  intro t ht
  have hut0 : u t ≤ 0 := by simpa using hgron t ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hut0 (abs_nonneg _)))

end Papers.arxiv_2406_07889
