module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2404_11902.HMinus

import PaperLib.Analysis.MellinTransform.Differential
import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Mellin Transforms on $\mathcal{H}_-$ and Polynomial Vertical Lower Bounds for $\zeta(s)$

This module develops the Mellin-analytic machinery for $F \in \mathcal{H}_-$ and the polynomial
lower bound for $\zeta(s)$ near $\mathrm{Re}\,s = 1$ used in Sections 1 and 2 of Xian-Jin Li,
*"On the spectrum of a differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`):

## Main declarations

* `mellinConvergent_of_isHMinus`, `analyticOnNhd_mellin_of_isHMinus`,
  `mellin_eulerDiffOp_of_isHMinus`: entire analyticity and Euler operational identity for
  `mellin F` when `IsHMinus F`.
* `norm_pow_mul_norm_mellin_of_isHMinus`, `verticalIntegrable_mellin_of_isHMinus`,
  `mellinInv_mellin_of_isHMinus`: rapid vertical decay and classical Mellin inversion on
  $\mathcal{H}_-$.
* `exists_norm_riemannZeta_ge_of_one_lt_re`, `exists_inv_norm_riemannZeta_le_of_one_le_re`:
  polynomial vertical lower bound on $\|\zeta(s)\|$ and upper bound
  $\|\zeta(s)\|^{-1} \le C (1 + |\mathrm{Im}\,s|)^5$ on $1 \le \mathrm{Re}\,s \le 2$ and in a
  shrinking neighborhood of $\mathrm{Re}\,s = 1$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Mellin Transforms and Vertical Decay on $\mathcal{H}_-$ -/

/-- Every `F` satisfying `IsHMinus F` has an everywhere convergent Mellin transform. -/
theorem mellinConvergent_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) (s : ℂ) :
    MellinConvergent F s := by
  have hloc : LocallyIntegrableOn F (Set.Ioi 0) :=
    ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd F).mp hF).2.1.continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  have htop : F =O[atTop] (· ^ (-(|s.re| + 2))) := by
    obtain ⟨C, _, hC⟩ := hF.norm_mul_rpow_le (|s.re| + 2)
    exact Asymptotics.IsBigO.of_bound C ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hx.le,
        le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx _)]
      exact hC x hx)
  have hbot : F =O[𝓝[>] 0] (· ^ (-(-|s.re| - 2))) := by
    obtain ⟨C, _, hC⟩ := hF.norm_mul_rpow_le (-|s.re| - 2)
    exact Asymptotics.IsBigO.of_bound C
      (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
        rw [show -(-|s.re| - 2) = |s.re| + 2 by ring,
          Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
          show x ^ (|s.re| + 2) = (x ^ (-|s.re| - 2))⁻¹ by
            rw [← Real.rpow_neg hx.le]; congr 1; ring,
          le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx _)]
        exact hC x hx)
  exact mellinConvergent_of_isBigO_rpow hloc htop (by linarith [le_abs_self s.re]) hbot
    (by linarith [neg_le_abs s.re])

/-- For `IsHMinus F`, `mellin F` is complex-analytic on all of `ℂ`. -/
theorem analyticOnNhd_mellin_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) :
    AnalyticOnNhd ℂ (mellin F) Set.univ := by
  intro s _
  have hloc : LocallyIntegrableOn F (Set.Ioi 0) :=
    ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd F).mp hF).2.1.continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  have htop : F =O[atTop] (· ^ (-(|s.re| + 1))) := by
    obtain ⟨C, _, hC⟩ := hF.norm_mul_rpow_le (|s.re| + 1)
    exact Asymptotics.IsBigO.of_bound C ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hx.le,
        le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx _)]
      exact hC x hx)
  have hbot : F =O[𝓝[>] 0] (· ^ (-(-|s.re| - 1))) := by
    obtain ⟨C, _, hC⟩ := hF.norm_mul_rpow_le (-|s.re| - 1)
    exact Asymptotics.IsBigO.of_bound C
      (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
        rw [show -(-|s.re| - 1) = |s.re| + 1 by ring,
          Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
          show x ^ (|s.re| + 1) = (x ^ (-|s.re| - 1))⁻¹ by
            rw [← Real.rpow_neg hx.le]; congr 1; ring,
          le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx _)]
        exact hC x hx)
  exact analyticOnNhd_mellin_verticalStrip hloc htop hbot s
    ⟨by linarith [neg_le_abs s.re], by linarith [le_abs_self s.re]⟩

/-- For `IsHMinus F`, `mellin F` is entire (`Differentiable ℂ (mellin F)`). -/
theorem differentiable_mellin_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) :
    Differentiable ℂ (mellin F) :=
  fun s ↦ (analyticOnNhd_mellin_of_isHMinus hF s trivial).differentiableAt

/-- Operational identity `mellin (eulerDiffOp F) s = s * mellin F s` for `IsHMinus F`. -/
theorem mellin_eulerDiffOp_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) (s : ℂ) :
    mellin (eulerDiffOp F) s = s * mellin F s := by
  have heq : Set.EqOn (eulerDiffOp F) (fun t : ℝ ↦ -eulerHomogOp F t) (Set.Ioi 0) :=
    fun t (ht : 0 < t) ↦ by
      dsimp only; rw [eulerDiffOp_apply_pos ht, eulerHomogOp_apply, Complex.real_smul]
  have hcongr : mellin (eulerDiffOp F) s = -mellin (eulerHomogOp F) s := by
    rw [mellin, mellin, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [heq ht]
  have hconv_hom : MellinConvergent (eulerHomogOp F) s :=
    (mellinConvergent_of_isHMinus (eulerDiffOp_mem_HMinus hF) s).neg.congr_fun
      (fun t ht ↦ by dsimp only [Pi.neg_apply]; rw [heq ht]; simp) measurableSet_Ioi
  rw [hcongr, mellin_eulerHomogOp (fun t ht ↦ (hF.differentiableAt_pos ht).differentiableWithinAt)
    (mellinConvergent_of_isHMinus hF s) hconv_hom, smul_eq_mul]
  ring

/-- Iterated Euler operational identity on $\mathcal{H}_-$. -/
theorem mellin_eulerDiffOp_iterate_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) (n : ℕ) (s : ℂ) :
    mellin (eulerDiffOp^[n] F) s = s ^ n * mellin F s := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (eulerDiffOp_mem_HMinus hF),
      mellin_eulerDiffOp_of_isHMinus hF s, pow_succ']; ring

private lemma eulerDiffOp_iterate_mem_HMinus {F : ℝ → ℂ} (hF : IsHMinus F) (k : ℕ) :
    IsHMinus (eulerDiffOp^[k] F) := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (eulerDiffOp_mem_HMinus hF)

private lemma eulerHomogOp_iterate_eqOn_Ioi {F : ℝ → ℂ} (k : ℕ) :
    Set.EqOn (eulerHomogOp^[k] F)
      (fun t : ℝ ↦ ((-1 : ℂ) ^ k) * (eulerDiffOp^[k] F) t) (Set.Ioi 0) := by
  induction k generalizing F with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    rw [eulerHomogOp_iterate_succ', Function.iterate_succ_apply]
    rw [eulerHomogOp_iterate_congr_open k isOpen_Ioi
      (g := ((-1 : ℂ) • eulerDiffOp F))
      (fun u hu ↦ by
        dsimp only [Pi.smul_apply]
        rw [eulerHomogOp_apply, eulerDiffOp_apply_pos hu, Complex.real_smul, smul_eq_mul]; ring) ht,
      eulerHomogOp_iterate_const_smul, Pi.smul_apply, smul_eq_mul, ih ht]
    dsimp only; rw [pow_succ']; ring

private lemma mellinConvergent_eulerHomogOp_iterate_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F)
    (k : ℕ) (σ : ℝ) : MellinConvergent (eulerHomogOp^[k] F) σ :=
  IntegrableOn.congr_fun
    ((mellinConvergent_of_isHMinus (eulerDiffOp_iterate_mem_HMinus hF k) σ).smul
      ((-1 : ℂ) ^ k))
    (fun t ht ↦ by
      dsimp only [Pi.smul_apply]
      rw [smul_comm]; congr 1; exact (eulerHomogOp_iterate_eqOn_Ioi k ht).symm) measurableSet_Ioi

private lemma differentiableOn_eulerHomogOp_iterate_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F)
    (k : ℕ) : DifferentiableOn ℝ (eulerHomogOp^[k] F) (Set.Ioi 0) := fun t ht ↦ by
  have hev : eulerHomogOp^[k] F =ᶠ[𝓝 t] fun u : ℝ ↦ ((-1 : ℂ) ^ k) * (eulerDiffOp^[k] F) u :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ eulerHomogOp_iterate_eqOn_Ioi k hu
  exact (DifferentiableAt.const_mul
    ((eulerDiffOp_iterate_mem_HMinus hF k).differentiableAt_pos ht) _).congr_of_eventuallyEq
      hev |>.differentiableWithinAt

/-- Rapid polynomial vertical decay of `mellin F (σ + i y)` for `IsHMinus F`. -/
theorem norm_pow_mul_norm_mellin_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) (σ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ n *
        ‖mellin F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C := by
  refine ⟨max (mellinL1Norm (eulerHomogOp^[n] F) σ) 1, by positivity, fun y ↦ ?_⟩
  exact (norm_pow_mul_norm_mellin_vertical_le
    (fun k _ ↦ differentiableOn_eulerHomogOp_iterate_of_isHMinus hF k)
    (fun k _ ↦ mellinConvergent_eulerHomogOp_iterate_of_isHMinus hF k σ) y).trans
      (le_max_left _ _)

/-- Vertical integrability of `mellin F` along every vertical line `Re s = σ` for `IsHMinus F`. -/
theorem verticalIntegrable_mellin_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) (σ : ℝ) :
    Complex.VerticalIntegrable (mellin F) σ :=
  verticalIntegrable_mellin_of_eulerHomogOp_two
    (differentiableOn_eulerHomogOp_iterate_of_isHMinus hF 0)
    (differentiableOn_eulerHomogOp_iterate_of_isHMinus hF 1)
    (mellinConvergent_eulerHomogOp_iterate_of_isHMinus hF 0 σ)
    (mellinConvergent_eulerHomogOp_iterate_of_isHMinus hF 1 σ)
    (mellinConvergent_eulerHomogOp_iterate_of_isHMinus hF 2 σ)

/-- Pointwise Mellin inversion `mellinInv σ (mellin F) x = F x` on `(0, ∞)` for `IsHMinus F`. -/
theorem mellinInv_mellin_of_isHMinus {F : ℝ → ℂ} (hF : IsHMinus F) (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ (mellin F) x = F x :=
  mellinInv_mellin_eq_of_eulerHomogOp_two
    (differentiableOn_eulerHomogOp_iterate_of_isHMinus hF 0)
    (differentiableOn_eulerHomogOp_iterate_of_isHMinus hF 1)
    (mellinConvergent_eulerHomogOp_iterate_of_isHMinus hF 0 σ)
    (mellinConvergent_eulerHomogOp_iterate_of_isHMinus hF 1 σ)
    (mellinConvergent_eulerHomogOp_iterate_of_isHMinus hF 2 σ) hx

/-! ### 2. Polynomial Lower Bound for $\zeta(s)$ on $1 \le \mathrm{Re}\,s \le 2$ -/

private lemma three_four_one_riemannZeta {x y : ℝ} (hx : 0 < x) :
    (1 : ℝ) ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
      ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 *
      ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one
    (N := 1) (χ := (1 : DirichletCharacter ℂ 1)) hx y
  simp only [DirichletCharacter.LFunctionTrivChar, one_pow,
    DirichletCharacter.LFunction_modOne_eq, norm_mul, norm_pow] at h
  linarith

private lemma exists_norm_deriv_riemannZeta_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 3 / 2 → 3 / 4 ≤ |s.im| →
      ‖deriv riemannZeta s‖ ≤ C * (1 + |s.im|) := by
  refine ⟨24, by norm_num, fun s hre1 hre2 him ↦ ?_⟩
  have hball_ne1 : ∀ z ∈ Metric.closedBall s (1 / 4), z ≠ 1 := by
    intro z hz h1; subst h1
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have him' : |s.im| ≤ ‖(1 : ℂ) - s‖ := by
      simpa using Complex.abs_im_le_norm ((1 : ℂ) - s)
    linarith
  have hdiff : DiffContOnCl ℂ riemannZeta (Metric.ball s (1 / 4)) := by
    refine ⟨fun z hz ↦ (differentiableAt_riemannZeta
      (hball_ne1 z (Metric.ball_subset_closedBall hz))).differentiableWithinAt, ?_⟩
    rw [closure_ball s (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    exact fun z hz ↦ (differentiableAt_riemannZeta (hball_ne1 z hz)).continuousAt.continuousWithinAt
  have hbound : ∀ z ∈ Metric.sphere s (1 / 4), ‖riemannZeta z‖ ≤ 6 * (1 + |s.im|) := by
    intro z hz
    have hz_cl : z ∈ Metric.closedBall s (1 / 4) := Metric.sphere_subset_closedBall hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz_cl
    have hre_diff : |z.re - s.re| ≤ 1 / 4 :=
      (by simpa using Complex.abs_re_le_norm (z - s) : |z.re - s.re| ≤ ‖z - s‖).trans hz_cl
    have him_diff : |z.im - s.im| ≤ 1 / 4 :=
      (by simpa using Complex.abs_im_le_norm (z - s) : |z.im - s.im| ≤ ‖z - s‖).trans hz_cl
    have hz_re_lo : (1 / 2 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hz_re_hi : z.re ≤ 2 := by linarith [(abs_le.mp hre_diff).2]
    have hz_im_abs : |z.im| ≤ |s.im| + 1 / 4 := by
      calc |z.im| = |(z.im - s.im) + s.im| := by ring_nf
        _ ≤ |z.im - s.im| + |s.im| := abs_add_le _ _
        _ ≤ 1 / 4 + |s.im| := add_le_add_left him_diff |s.im|
        _ = |s.im| + 1 / 4 := by ring
    have hz1_ge : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have him_z : (1 / 2 : ℝ) ≤ |z.im| := by
        rcases le_abs.mp him with h | h
        · have : 1 / 2 ≤ z.im := by linarith [(abs_le.mp him_diff).1]
          exact this.trans (le_abs_self z.im)
        · have : z.im ≤ -(1 / 2) := by linarith [(abs_le.mp him_diff).2]
          linarith [neg_le_abs z.im]
      exact him_z.trans (by simpa using Complex.abs_im_le_norm (z - 1))
    have hz_norm : ‖z‖ ≤ 3 + |s.im| := by
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ = z.re + |z.im| := by rw [abs_of_pos (by linarith)]
        _ ≤ 2 + (|s.im| + 1 / 4) := add_le_add hz_re_hi hz_im_abs
        _ ≤ 3 + |s.im| := by linarith
    calc ‖riemannZeta z‖
        ≤ ‖z - 1‖⁻¹ + ‖z‖ / z.re :=
          ExplicitPrimeAbundancy.norm_riemannZeta_le_of_re_pos (by linarith) (hball_ne1 z
            (Metric.sphere_subset_closedBall hz))
      _ ≤ (1 / 2 : ℝ)⁻¹ + (3 + |s.im|) / (1 / 2) := by gcongr
      _ = 8 + 2 * |s.im| := by norm_num; ring
      _ ≤ 6 * (1 + |s.im|) := by linarith
  calc ‖deriv riemannZeta s‖
      ≤ (6 * (1 + |s.im|)) / (1 / 4) :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdiff hbound
    _ = 24 * (1 + |s.im|) := by ring

/-- Lower bound on `‖riemannZeta s‖` for `1 < s.re ≤ 2` and `3 / 4 ≤ |s.im|` via the `3-4-1`
trigonometric inequality. -/
theorem exists_norm_riemannZeta_ge_of_one_lt_re :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 3 / 4 ≤ |s.im| →
      c₀ * (s.re - 1) ^ ((3 : ℝ) / 4) * (1 + |s.im|) ^ (-(1 : ℝ) / 4) ≤ ‖riemannZeta s‖ := by
  refine ⟨(1 / 192 : ℝ) ^ ((1 : ℝ) / 4), Real.rpow_pos_of_pos (by norm_num) _,
    fun s hre1 hre2 him ↦ ?_⟩
  set x : ℝ := s.re - 1; have hx : 0 < x := sub_pos.mpr hre1
  set y : ℝ := s.im
  have hs_eq : (1 : ℂ) + (x : ℂ) + Complex.I * (y : ℂ) = s := by
    apply Complex.ext <;> simp [x, y]
  have h1 := three_four_one_riemannZeta (x := x) (y := y) hx
  rw [hs_eq] at h1
  have hzeta_real : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 2 / x := by
    have hre : 1 < (1 + (x : ℂ)).re := by simp [hx]
    have hle := RiemannZeta.norm_riemannZeta_le_one_add_inv hre
    simp only [add_re, one_re, ofReal_re, add_sub_cancel_left] at hle
    have hx1 : x ≤ 1 := by dsimp [x]; linarith
    have h1x : (1 : ℝ) ≤ 1 / x := (one_le_div hx).mpr hx1
    have h2x : 2 / x = 1 / x + 1 / x := by ring
    linarith
  have hzeta_2y : ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ))‖ ≤ 24 * (1 + |y|) := by
    have hre : (1 / 2 : ℝ) ≤ (1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)).re := by
      simp only [add_re, one_re, ofReal_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im,
        mul_one, sub_self, zero_mul, ofReal_im, add_zero]; linarith
    have him2 : (1 : ℝ) ≤ |(1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)).im| := by
      simp only [add_im, one_im, ofReal_im, add_zero, mul_im, re_ofNat, I_im, mul_one, im_ofNat,
        I_re, mul_zero, ofReal_re]
      rw [zero_add, zero_add, abs_mul, Nat.abs_ofNat]
      linarith
    have hle := RiemannZeta.norm_riemannZeta_le_of_half_le_re hre him2
    simp only [add_re, one_re, ofReal_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im,
      mul_one, sub_self, zero_mul, ofReal_im, add_zero, add_im, one_im, mul_im] at hle
    rw [zero_add, zero_add, abs_mul, Nat.abs_ofNat] at hle
    have hx1 : x ≤ 1 := by dsimp [x]; linarith
    linarith [abs_nonneg y]
  have hprod_le : (1 : ℝ) ≤ (2 / x) ^ 3 * ‖riemannZeta s‖ ^ 4 * (24 * (1 + |y|)) := by
    refine h1.trans (mul_le_mul ?_ hzeta_2y (norm_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzeta_real 3) (by positivity)
  have hpow4 : (1 / 192 : ℝ) * x ^ 3 * (1 + |y|)⁻¹ ≤ ‖riemannZeta s‖ ^ 4 := by
    have hx_ne : x ≠ 0 := hx.ne'
    have hy_pos : 0 < 1 + |y| := by positivity
    rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num] at hprod_le
    have hmul : x ^ 3 ≤ 192 * (1 + |y|) * ‖riemannZeta s‖ ^ 4 := by
      have h' := mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hx.le 3)
      have hident : x ^ 3 * (8 / x ^ 3 * ‖riemannZeta s‖ ^ 4 * (24 * (1 + |y|))) =
          192 * (1 + |y|) * ‖riemannZeta s‖ ^ 4 := by field_simp [hx_ne]; ring
      linarith [hident]
    rw [← div_eq_mul_inv, div_le_iff₀ hy_pos]
    linarith
  have hroot := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast ‖riemannZeta s‖ 4, ← Real.rpow_mul (norm_nonneg _),
    show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)] at hroot
  simpa [x, y, show (3 : ℝ) * 4⁻¹ = 3 / 4 by norm_num,
    show -(4 : ℝ)⁻¹ = -1 / 4 by norm_num] using hroot

/-- Polynomial vertical bound `‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ 5` on `1 ≤ s.re ≤ 2`
for `1 ≤ |s.im|`, and across a small neighborhood of the line `Re s = 1`. -/
theorem exists_inv_norm_riemannZeta_le_of_one_le_re :
    ∃ (C r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      (∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
        ‖riemannZeta s‖⁻¹ ≤ C * (1 + |s.im|) ^ 5) ∧
      (∀ (y : ℝ) (z : ℂ), 1 ≤ |y| → z ∈ Metric.closedBall ((1 : ℂ) + (y : ℂ) * Complex.I)
        (r₀ * (1 + |y|) ^ (-6 : ℝ)) →
        z ≠ 1 ∧ riemannZeta z ≠ 0 ∧ ‖riemannZeta z‖⁻¹ ≤ C * (1 + |y|) ^ 5) := by
  obtain ⟨c₀, hc₀, hge⟩ := exists_norm_riemannZeta_ge_of_one_lt_re
  obtain ⟨Cd, hCd, hderiv⟩ := exists_norm_deriv_riemannZeta_le
  let c₁ : ℝ := min (1 / 2) ((c₀ / (4 * Cd)) ^ (4 : ℝ))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let r₀ : ℝ := min (1 / 256) ((c₀ * c₁ ^ ((3 : ℝ) / 4)) / (256 * Cd))
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_quarter : r₀ ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  let C : ℝ := 32 / (c₀ * c₁ ^ ((3 : ℝ) / 4))
  have hC : 0 < C := by positivity
  have hlow_strip : ∀ (σ y : ℝ), 1 - (64 * r₀) * (1 + |y|) ^ (-6 : ℝ) ≤ σ → σ ≤ 2 →
      3 / 4 ≤ |y| →
      (c₀ * c₁ ^ ((3 : ℝ) / 4) / 2) * (1 + |y|) ^ (-4 : ℝ) ≤
        ‖riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    intro σ y hσ1 hσ2 hy1
    have hy_pos : 0 < 1 + |y| := by positivity
    have hy_ge1 : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
    have h64r_le : (64 * r₀) * (1 + |y|) ^ (-6 : ℝ) ≤ 1 / 4 := by
      have hr1 : r₀ ≤ 1 / 256 := min_le_left _ _
      calc (64 * r₀) * (1 + |y|) ^ (-6 : ℝ)
          ≤ (64 * (1 / 256)) * 1 := mul_le_mul (by linarith)
              (Real.rpow_le_one_of_one_le_of_nonpos hy_ge1 (by norm_num))
              (Real.rpow_nonneg hy_pos.le _) (by norm_num)
        _ = 1 / 4 := by norm_num
    let δ : ℝ := c₁ * (1 + |y|) ^ (-5 : ℝ)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_half : δ ≤ 1 / 2 := by
      calc δ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hy_ge1 (by norm_num)) hc₁.le
        _ ≤ 1 / 2 := by rw [mul_one]; exact min_le_left _ _
    let w₀ : ℂ := ((1 + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hw₀_ge : c₀ * c₁ ^ ((3 : ℝ) / 4) * (1 + |y|) ^ (-4 : ℝ) ≤ ‖riemannZeta w₀‖ := by
      have h0 := hge w₀ (by simp [w₀, hδ_pos]) (by simp [w₀]; linarith) (by simpa [w₀] using hy1)
      simp only [w₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_sub_cancel_left, add_im, mul_im, zero_add] at h0
      refine (le_of_eq ?_).trans h0
      dsimp [δ]
      rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hy_pos.le _), ← mul_assoc,
        mul_assoc (c₀ * c₁ ^ ((3 : ℝ) / 4)), ← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
      congr 2; ring
    rcases le_or_gt (1 + δ) σ with hσ_hi | hσ_lo
    · have h0 := hge ((σ : ℂ) + (y : ℂ) * Complex.I) (by simp; linarith) (by simp; linarith)
        (by simpa using hy1)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add] at h0
      have hmon : c₀ * δ ^ ((3 : ℝ) / 4) * (1 + |y|) ^ (-(1 : ℝ) / 4) ≤
          c₀ * (σ - 1) ^ ((3 : ℝ) / 4) * (1 + |y|) ^ (-(1 : ℝ) / 4) := by
        gcongr; linarith
      have heq_w : c₀ * c₁ ^ ((3 : ℝ) / 4) * (1 + |y|) ^ (-4 : ℝ) =
          c₀ * δ ^ ((3 : ℝ) / 4) * (1 + |y|) ^ (-(1 : ℝ) / 4) := by
        dsimp [δ]
        rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hy_pos.le _), ← mul_assoc,
          mul_assoc (c₀ * c₁ ^ ((3 : ℝ) / 4)), ← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
        congr 2; ring
      have hpos_bd : 0 < c₀ * c₁ ^ ((3 : ℝ) / 4) * (1 + |y|) ^ (-4 : ℝ) := by positivity
      linarith
    · let w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
      have hseg : ∀ u ∈ Set.uIcc σ (1 + δ),
          HasDerivAt (fun t : ℝ ↦ riemannZeta ((t : ℂ) + (y : ℂ) * Complex.I))
            (deriv riemannZeta ((u : ℂ) + (y : ℂ) * Complex.I)) u := by
        intro u _
        have hne1 : ((u : ℂ) + (y : ℂ) * Complex.I) ≠ 1 := by
          intro h; have := congrArg Complex.im h
          simp only [add_im, ofReal_im, mul_im, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add, one_im] at this
          subst this; norm_num at hy1
        simpa [Function.comp_def] using ((differentiableAt_riemannZeta hne1).hasDerivAt.comp u
          ((hasDerivAt_id u).ofReal_comp.add_const ((y : ℂ) * Complex.I)))
      have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg
        (ContinuousOn.intervalIntegrable fun u hu ↦ by
          rw [Set.uIcc_of_le hσ_lo.le] at hu
          have hne1 : ((u : ℂ) + (y : ℂ) * Complex.I) ≠ 1 := by
            intro h; have := congrArg Complex.im h
            simp only [add_im, ofReal_im, mul_im, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add, one_im] at this
            subst this; norm_num at hy1
          exact (((analyticOn_riemannZeta _ hne1).deriv.continuousAt).comp
            (f := fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I)
            hcont.continuousAt).continuousWithinAt)
      have hdiff_le : ‖riemannZeta w₀ - riemannZeta w‖ ≤
          (Cd * (1 + |y|)) * ((1 + δ) - σ) := by
        rw [← hftc]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := σ) (b := 1 + δ)
          fun u hu ↦ ?_).trans_eq (by rw [abs_of_pos (sub_pos.mpr hσ_lo)])
        rw [Set.uIoc_of_le hσ_lo.le] at hu
        have h0 := hderiv ((u : ℂ) + (y : ℂ) * Complex.I)
          (by simp; linarith [hu.1]) (by simp; linarith [hu.2]) (by simpa using hy1)
        simpa using h0
      have hstep_bd : (Cd * (1 + |y|)) * ((1 + δ) - σ) ≤
          (c₀ * c₁ ^ ((3 : ℝ) / 4) / 2) * (1 + |y|) ^ (-4 : ℝ) := by
        have hlen : (1 + δ) - σ ≤ δ + (64 * r₀) * (1 + |y|) ^ (-6 : ℝ) := by linarith
        have hterm1 : (Cd * (1 + |y|)) * δ ≤
            (c₀ * c₁ ^ ((3 : ℝ) / 4) / 4) * (1 + |y|) ^ (-4 : ℝ) := by
          have hc₁_le : c₁ ≤ (c₀ / (4 * Cd)) ^ (4 : ℝ) := min_le_right _ _
          have hc₁_pow : c₁ ^ ((1 : ℝ) / 4) ≤ c₀ / (4 * Cd) := by
            calc c₁ ^ ((1 : ℝ) / 4) ≤ ((c₀ / (4 * Cd)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) :=
                  Real.rpow_le_rpow hc₁.le hc₁_le (by norm_num)
              _ = c₀ / (4 * Cd) := by
                  rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
                    Real.rpow_one]
          have hc₁_mul : Cd * c₁ ≤ c₀ * c₁ ^ ((3 : ℝ) / 4) / 4 := by
            have h1' : c₁ = c₁ ^ ((1 : ℝ) / 4) * c₁ ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_add hc₁]; norm_num
            calc Cd * c₁ = Cd * c₁ ^ ((1 : ℝ) / 4) * c₁ ^ ((3 : ℝ) / 4) := by
                  conv_lhs => rw [h1']
                  ring
              _ ≤ Cd * (c₀ / (4 * Cd)) * c₁ ^ ((3 : ℝ) / 4) := by gcongr
              _ = c₀ * c₁ ^ ((3 : ℝ) / 4) / 4 := by field_simp [hCd.ne']
          have hy_pow : (1 + |y|) * (1 + |y|) ^ (-5 : ℝ) = (1 + |y|) ^ (-4 : ℝ) := by
            rw [← Real.rpow_one_add' hy_pos.le (by norm_num : (1 : ℝ) + (-5 : ℝ) ≠ 0)]
            congr 1; ring
          calc (Cd * (1 + |y|)) * δ
              = (Cd * c₁) * ((1 + |y|) * (1 + |y|) ^ (-5 : ℝ)) := by dsimp [δ]; ring
            _ ≤ (c₀ * c₁ ^ ((3 : ℝ) / 4) / 4) * (1 + |y|) ^ (-4 : ℝ) := by
                rw [hy_pow]; gcongr
        have hterm2 : (Cd * (1 + |y|)) * ((64 * r₀) * (1 + |y|) ^ (-6 : ℝ)) ≤
            (c₀ * c₁ ^ ((3 : ℝ) / 4) / 4) * (1 + |y|) ^ (-4 : ℝ) := by
          have hr₀_mul : Cd * (64 * r₀) ≤ c₀ * c₁ ^ ((3 : ℝ) / 4) / 4 := by
            have hr₀_le : r₀ ≤ (c₀ * c₁ ^ ((3 : ℝ) / 4)) / (256 * Cd) := min_le_right _ _
            calc Cd * (64 * r₀)
                ≤ Cd * (64 * ((c₀ * c₁ ^ ((3 : ℝ) / 4)) / (256 * Cd))) := by gcongr
              _ = c₀ * c₁ ^ ((3 : ℝ) / 4) / 4 := by field_simp [hCd.ne']; norm_num
          have hy_pow6 : (1 + |y|) * (1 + |y|) ^ (-6 : ℝ) ≤ (1 + |y|) ^ (-4 : ℝ) := by
            rw [← Real.rpow_one_add' hy_pos.le (by norm_num : (1 : ℝ) + (-6 : ℝ) ≠ 0)]
            exact Real.rpow_le_rpow_of_exponent_le hy_ge1 (by norm_num)
          calc (Cd * (1 + |y|)) * ((64 * r₀) * (1 + |y|) ^ (-6 : ℝ))
              = (Cd * (64 * r₀)) * ((1 + |y|) * (1 + |y|) ^ (-6 : ℝ)) := by ring
            _ ≤ (c₀ * c₁ ^ ((3 : ℝ) / 4) / 4) * (1 + |y|) ^ (-4 : ℝ) := by gcongr
        calc (Cd * (1 + |y|)) * ((1 + δ) - σ)
            ≤ (Cd * (1 + |y|)) * (δ + (64 * r₀) * (1 + |y|) ^ (-6 : ℝ)) := by gcongr
          _ = (Cd * (1 + |y|)) * δ +
                (Cd * (1 + |y|)) * ((64 * r₀) * (1 + |y|) ^ (-6 : ℝ)) := by ring
          _ ≤ (c₀ * c₁ ^ ((3 : ℝ) / 4) / 4) * (1 + |y|) ^ (-4 : ℝ) +
                (c₀ * c₁ ^ ((3 : ℝ) / 4) / 4) * (1 + |y|) ^ (-4 : ℝ) := add_le_add hterm1 hterm2
          _ = (c₀ * c₁ ^ ((3 : ℝ) / 4) / 2) * (1 + |y|) ^ (-4 : ℝ) := by ring
      have htri := norm_sub_norm_le (riemannZeta w₀) (riemannZeta w)
      linarith
  have hinv_of_low : ∀ (σ y : ℝ), 1 - (64 * r₀) * (1 + |y|) ^ (-6 : ℝ) ≤ σ → σ ≤ 2 →
      3 / 4 ≤ |y| →
      riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 ∧
        ‖riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖⁻¹ ≤ (C / 16) * (1 + |y|) ^ 4 := by
    intro σ y hσ1 hσ2 hy1
    have hy_pos : 0 < 1 + |y| := by positivity
    have hlow := hlow_strip σ y hσ1 hσ2 hy1
    have hlow_pos : 0 < (c₀ * c₁ ^ ((3 : ℝ) / 4) / 2) * (1 + |y|) ^ (-4 : ℝ) := by positivity
    refine ⟨norm_pos_iff.mp (hlow_pos.trans_le hlow), ?_⟩
    refine (inv_anti₀ hlow_pos hlow).trans_eq ?_
    rw [mul_inv, ← Real.rpow_neg hy_pos.le, neg_neg, inv_div]
    congr 1
    · dsimp [C]; field_simp [hc₀.ne', (Real.rpow_pos_of_pos hc₁ _).ne']; norm_num
    · norm_num
  refine ⟨C, r₀, hC, hr₀, hr₀_quarter, fun s hre1 hre2 him ↦ ?_, fun y z hy1 hz ↦ ?_⟩
  · have hs_eq : ((s.re : ℂ) + (s.im : ℂ) * Complex.I) = s := Complex.re_add_im s
    have hnonneg : 0 ≤ (64 * r₀) * (1 + |s.im|) ^ (-6 : ℝ) := by positivity
    have h1 := (hinv_of_low s.re s.im (by linarith) hre2 (by linarith)).2
    rw [hs_eq] at h1
    have hy_ge1 : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    have hpow45 : (1 + |s.im|) ^ 4 ≤ (1 + |s.im|) ^ 5 := pow_le_pow_right₀ hy_ge1 (by norm_num)
    have hnonneg4 : 0 ≤ C * (1 + |s.im|) ^ 4 := by positivity
    calc ‖riemannZeta s‖⁻¹ ≤ (C / 16) * (1 + |s.im|) ^ 4 := h1
      _ ≤ C * (1 + |s.im|) ^ 4 := by linarith
      _ ≤ C * (1 + |s.im|) ^ 5 := mul_le_mul_of_nonneg_left hpow45 hC.le
  · rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have hy_pos : 0 < 1 + |y| := by positivity
    have hy_ge1 : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
    have hr_le : r₀ * (1 + |y|) ^ (-6 : ℝ) ≤ 1 / 4 := by
      calc r₀ * (1 + |y|) ^ (-6 : ℝ) ≤ r₀ * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hy_ge1 (by norm_num)) hr₀.le
        _ ≤ 1 / 4 := by rw [mul_one]; exact hr₀_quarter
    have hre_diff : |z.re - 1| ≤ r₀ * (1 + |y|) ^ (-6 : ℝ) := by
      simpa using (Complex.abs_re_le_norm (z - ((1 : ℂ) + (y : ℂ) * Complex.I))).trans hz
    have him_diff : |z.im - y| ≤ r₀ * (1 + |y|) ^ (-6 : ℝ) := by
      simpa using (Complex.abs_im_le_norm (z - ((1 : ℂ) + (y : ℂ) * Complex.I))).trans hz
    have hzim_lo : 3 / 4 ≤ |z.im| := by
      rcases le_abs.mp hy1 with h | h
      · have : 3 / 4 ≤ z.im := by linarith [(abs_le.mp him_diff).1]
        exact this.trans (le_abs_self z.im)
      · have : z.im ≤ -(3 / 4) := by linarith [(abs_le.mp him_diff).2]
        linarith [neg_le_abs z.im]
    have hzim_hi : 1 + |z.im| ≤ 2 * (1 + |y|) := by
      calc 1 + |z.im| ≤ 1 + (|z.im - y| + |y|) := by
            gcongr; simpa using abs_add_le (z.im - y) y
        _ ≤ 1 + (1 / 4 + |y|) := by linarith
        _ ≤ 2 * (1 + |y|) := by linarith [abs_nonneg y]
    have hpow_cmp : (1 + |y|) ^ (-6 : ℝ) ≤ 64 * (1 + |z.im|) ^ (-6 : ℝ) := by
      have h0 : (2 * (1 + |y|)) ^ (-6 : ℝ) ≤ (1 + |z.im|) ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hzim_hi (by norm_num)
      rw [Real.mul_rpow (by norm_num) hy_pos.le,
        show (2 : ℝ) ^ (-6 : ℝ) = (1 / 64 : ℝ) by norm_num] at h0
      linarith
    have hr_cmp : r₀ * (1 + |y|) ^ (-6 : ℝ) ≤ (64 * r₀) * (1 + |z.im|) ^ (-6 : ℝ) := by
      calc r₀ * (1 + |y|) ^ (-6 : ℝ)
          ≤ r₀ * (64 * (1 + |z.im|) ^ (-6 : ℝ)) := mul_le_mul_of_nonneg_left hpow_cmp hr₀.le
        _ = (64 * r₀) * (1 + |z.im|) ^ (-6 : ℝ) := by ring
    have hzne1 : z ≠ 1 := by
      intro h; subst h; simp at hzim_lo; norm_num at hzim_lo
    have hz_eq : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
    have hlow := hinv_of_low z.re z.im (by linarith [(abs_le.mp hre_diff).1])
      (by linarith [(abs_le.mp hre_diff).2]) hzim_lo
    rw [hz_eq] at hlow
    refine ⟨hzne1, hlow.1, hlow.2.trans ?_⟩
    calc (C / 16) * (1 + |z.im|) ^ 4
        ≤ (C / 16) * (2 * (1 + |y|)) ^ 4 := by gcongr
      _ = C * (1 + |y|) ^ 4 := by ring
      _ ≤ C * (1 + |y|) ^ 5 := by
          have : (1 + |y|) ^ 4 ≤ (1 + |y|) ^ 5 := pow_le_pow_right₀ hy_ge1 (by norm_num)
          gcongr

end Papers.arxiv_2404_11902

