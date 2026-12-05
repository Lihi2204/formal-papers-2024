/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Akansha, "Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of
Bounded Variation", arXiv:2404.18723 (v1), https://arxiv.org/abs/2404.18723. Original paper
copyright (c) 2024 S. Akansha, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevQuadrature.Basic
public import Papers.arxiv_2404_18723.Preliminaries
public import Papers.arxiv_2404_18723.ChebyshevTVar
public import Papers.arxiv_2404_18723.DecayBounds
public import Papers.arxiv_2404_18723.ErrorEstimates

/-!
# Section 5: Numerical Comparison (`\label{sec:numericalcomdecayest}`)

This module formalizes Section 5 of S. Akansha,
*"Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of Bounded
Variation"* (`arXiv:2404.18723v1`), centered on **Example 5.1** (`\label{ex:decayest}`) and the
comparison between Majidian's and Xiang's Chebyshev coefficient decay and $L^1([-1, 1])$ error
estimates (**Figure 1** `\label{fig:deacyest}`).

## Main declarations

* `Papers.«arxiv-2404.18723».exampleG`, `Papers.«arxiv-2404.18723».exampleGDeriv`,
  `Papers.«arxiv-2404.18723».exampleGSecondDeriv`, `Papers.«arxiv-2404.18723».exampleGDerivIter`
* `Papers.«arxiv-2404.18723».exampleG_eq_integral_exampleGDeriv`,
  `Papers.«arxiv-2404.18723».exampleG_intervalChebyshevCoeff_eq`
* `Papers.«arxiv-2404.18723».chebyshevTVar_exampleGDeriv`,
  `Papers.«arxiv-2404.18723».toReal_chebyshevTVar_exampleGDeriv`
* `Papers.«arxiv-2404.18723».boundedVariationOn_exampleGDeriv`,
  `Papers.«arxiv-2404.18723».toReal_eVariationOn_exampleGDeriv`
* `Papers.«arxiv-2404.18723».exampleG_abs_intervalChebyshevCoeff_le_xiang`,
  `Papers.«arxiv-2404.18723».exampleG_abs_intervalChebyshevCoeff_le_majidian`
* `Papers.«arxiv-2404.18723».exampleG_l1_error_le_xiang`,
  `Papers.«arxiv-2404.18723».exampleG_eLpNorm_error_le_xiang`,
  `Papers.«arxiv-2404.18723».exampleG_l1_error_le_majidian`,
  `Papers.«arxiv-2404.18723».exampleG_eLpNorm_error_le_majidian`
* `Papers.«arxiv-2404.18723».exampleG_xiangDecayBound_lt_majidianDecayBound`,
  `Papers.«arxiv-2404.18723».exampleG_xiangErrBound_lt_majidianErrBound`,
  `Papers.«arxiv-2404.18723».exampleG_fig1b_xiangErrBound_lt_majidianErrBound`

## Source correspondence

`errestimates.tex` (`arXiv:2404.18723v1`, Section 5, lines 605–635):
* Example 5.1 (`\label{ex:decayest}`, lines 608–625): `exampleG`, `exampleGDeriv`,
  `exampleGSecondDeriv`, `chebyshevTVar_exampleGDeriv`, `toReal_chebyshevTVar_exampleGDeriv`,
  `boundedVariationOn_exampleGDeriv`, `toReal_eVariationOn_exampleGDeriv`,
  `exampleG_abs_intervalChebyshevCoeff_le_xiang`, `exampleG_abs_intervalChebyshevCoeff_le_majidian`,
  `exampleG_l1_error_le_xiang`, `exampleG_l1_error_le_majidian`.
* Figure 1 (`\label{fig:deacyest}`, lines 626–635):
  `exampleG_xiangDecayBound_lt_majidianDecayBound`, `exampleG_xiangErrBound_lt_majidianErrBound`,
  `exampleG_fig1b_xiangErrBound_lt_majidianErrBound`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial.Chebyshev Set Topology
open scoped Polynomial Real ENNReal

namespace Papers.arxiv_2404_18723

/-! ### Example 5.1 (`\label{ex:decayest}`): $g(t) = |t| / (t + 2)$ on $[-1, 1]$ -/

/-- Benchmark function $g(t) = |t| / (t + 2)$ on $[-1, 1]$ (Eq. 5.1 `\label{eq:decayestex}`). -/
noncomputable def exampleG (t : ℝ) : ℝ :=
  |t| / (t + 2)

/-- Right-continuous first derivative of $g(t) = |t| / (t + 2)$ on $[-1, 1]$:
$g'(t) = -2 / (t + 2)^2$ for $t < 0$ and $g'(t) = 2 / (t + 2)^2$ for $t \ge 0$. -/
noncomputable def exampleGDeriv (t : ℝ) : ℝ :=
  if t < 0 then -2 / (t + 2) ^ 2 else 2 / (t + 2) ^ 2

/-- Piecewise second derivative of $g(t) = |t| / (t + 2)$ on $[-1, 0)$ and $[0, 1]$:
$g''(t) = 4 / (t + 2)^3$ for $t < 0$ and $g''(t) = -4 / (t + 2)^3$ for $t \ge 0$. -/
noncomputable def exampleGSecondDeriv (t : ℝ) : ℝ :=
  if t < 0 then 4 / (t + 2) ^ 3 else -4 / (t + 2) ^ 3

/-- Derivative tower for $g(t) = |t| / (t + 2)$ up to order $k = 1$. -/
noncomputable def exampleGDerivIter : ℕ → ℝ → ℝ
  | 0 => exampleG
  | 1 => exampleGDeriv
  | _ => exampleGSecondDeriv

theorem exampleG_of_nonpos {t : ℝ} (ht : t ≤ 0) : exampleG t = -t / (t + 2) := by
  simp [exampleG, abs_of_nonpos ht]

theorem exampleG_of_nonneg {t : ℝ} (ht : 0 ≤ t) : exampleG t = t / (t + 2) := by
  simp [exampleG, abs_of_nonneg ht]

theorem exampleGDeriv_of_neg {t : ℝ} (ht : t < 0) : exampleGDeriv t = -2 / (t + 2) ^ 2 := by
  simp [exampleGDeriv, ht]

theorem exampleGDeriv_of_nonneg {t : ℝ} (ht : 0 ≤ t) : exampleGDeriv t = 2 / (t + 2) ^ 2 := by
  simp [exampleGDeriv, not_lt.mpr ht]

theorem exampleGSecondDeriv_of_neg {t : ℝ} (ht : t < 0) :
    exampleGSecondDeriv t = 4 / (t + 2) ^ 3 := by
  simp [exampleGSecondDeriv, ht]

theorem exampleGSecondDeriv_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    exampleGSecondDeriv t = -4 / (t + 2) ^ 3 := by
  simp [exampleGSecondDeriv, not_lt.mpr ht]

theorem continuousOn_exampleG : ContinuousOn exampleG (Set.Icc (-1 : ℝ) 1) := by
  unfold exampleG
  refine continuous_abs.continuousOn.div (continuous_id.add continuous_const).continuousOn ?_
  intro t ht
  linarith [ht.1]

private lemma hasDerivAt_neg_div_add_two {t : ℝ} (ht : t ≠ -2) :
    HasDerivAt (fun x : ℝ ↦ -x / (x + 2)) (-2 / (t + 2) ^ 2) t := by
  have hne : t + 2 ≠ 0 := by intro h; apply ht; linarith
  have hd := (hasDerivAt_id t).neg.div ((hasDerivAt_id t).add_const 2) hne
  refine hd.congr_deriv ?_
  simp only [Pi.neg_apply, id_eq]
  field_simp [hne]
  ring

private lemma hasDerivAt_pos_div_add_two {t : ℝ} (ht : t ≠ -2) :
    HasDerivAt (fun x : ℝ ↦ x / (x + 2)) (2 / (t + 2) ^ 2) t := by
  have hne : t + 2 ≠ 0 := by intro h; apply ht; linarith
  have hd := (hasDerivAt_id t).div ((hasDerivAt_id t).add_const 2) hne
  refine hd.congr_deriv ?_
  simp only [id_eq]
  field_simp [hne]
  ring

private lemma hasDerivAt_neg_two_div_sq {t : ℝ} (ht : t ≠ -2) :
    HasDerivAt (fun x : ℝ ↦ -2 / (x + 2) ^ 2) (4 / (t + 2) ^ 3) t := by
  have hne : t + 2 ≠ 0 := by intro h; apply ht; linarith
  have hsq_ne : (t + 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hpow : HasDerivAt (fun x : ℝ ↦ (x + 2) ^ 2) (2 * (t + 2) ^ 1 * 1) t :=
    ((hasDerivAt_id t).add_const 2).pow 2
  have hd := (hasDerivAt_const t (-2 : ℝ)).div hpow hsq_ne
  refine hd.congr_deriv ?_
  field_simp [hne]
  ring

private lemma hasDerivAt_pos_two_div_sq {t : ℝ} (ht : t ≠ -2) :
    HasDerivAt (fun x : ℝ ↦ 2 / (x + 2) ^ 2) (-4 / (t + 2) ^ 3) t := by
  have hne : t + 2 ≠ 0 := by intro h; apply ht; linarith
  have hsq_ne : (t + 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hpow : HasDerivAt (fun x : ℝ ↦ (x + 2) ^ 2) (2 * (t + 2) ^ 1 * 1) t :=
    ((hasDerivAt_id t).add_const 2).pow 2
  have hd := (hasDerivAt_const t (2 : ℝ)).div hpow hsq_ne
  refine hd.congr_deriv ?_
  field_simp [hne]
  ring

/-- Fundamental theorem of calculus for $g$ on $[-1, 1]$ with derivative `exampleGDeriv`. -/
theorem exampleG_eq_integral_exampleGDeriv :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      exampleG x - exampleG (-1) = ∫ t in (-1 : ℝ)..x, exampleGDeriv t := by
  have hcont_left : ContinuousOn (fun t : ℝ ↦ -2 / (t + 2) ^ 2) (Set.Icc (-1) 0) :=
    continuousOn_const.div (((continuous_id.add continuous_const).pow 2).continuousOn)
      fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
  have hcont_right : ContinuousOn (fun t : ℝ ↦ 2 / (t + 2) ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.div (((continuous_id.add continuous_const).pow 2).continuousOn)
      fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
  have hint_left : ∀ u v : ℝ, u ∈ Set.Icc (-1 : ℝ) 0 → v ∈ Set.Icc (-1 : ℝ) 0 →
      IntervalIntegrable exampleGDeriv volume u v := by
    intro u v hu hv
    have hsub : Set.uIcc u v ⊆ Set.uIcc (-1 : ℝ) 0 := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact Set.uIcc_subset_Icc hu hv
    have hint0 : IntervalIntegrable (fun t : ℝ ↦ -2 / (t + 2) ^ 2) volume u v :=
      (hcont_left.intervalIntegrable_of_Icc (by norm_num)).mono_set hsub
    refine hint0.congr_ae ?_
    have hae : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t ht hmem
    have ht_le : t ≤ 0 := (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0) ▸
      hsub (Set.uIoc_subset_uIcc hmem)).2
    rw [exampleGDeriv_of_neg (lt_of_le_of_ne ht_le ht)]
  have hftc_left : ∀ x ∈ Set.Icc (-1 : ℝ) 0,
      exampleG x - exampleG (-1) = ∫ t in (-1 : ℝ)..x, exampleGDeriv t := by
    intro x hx
    have hsub : Set.uIcc (-1 : ℝ) x ⊆ Set.uIcc (-1 : ℝ) 0 := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hx
    have hftc0 : ∫ t in (-1 : ℝ)..x, (-2 / (t + 2) ^ 2) =
        (-x / (x + 2)) - (-(-1 : ℝ) / ((-1 : ℝ) + 2)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -t / (t + 2))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hx.1] at ht
          exact hasDerivAt_neg_div_add_two (by linarith [ht.1]))
        ((hcont_left.intervalIntegrable_of_Icc (by norm_num)).mono_set hsub)
    rw [exampleG_of_nonpos hx.2, exampleG_of_nonpos (by norm_num), ← hftc0]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hae] with t ht hmem
    rw [Set.uIoc_of_le hx.1] at hmem
    rw [exampleGDeriv_of_neg (lt_of_le_of_ne (hmem.2.trans hx.2) ht)]
  intro x hx
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hftc_left x ⟨hx.1, hx0⟩
  · have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hx.2⟩
    have hint_right : IntervalIntegrable exampleGDeriv volume 0 x := by
      have hint0 : IntervalIntegrable (fun t : ℝ ↦ 2 / (t + 2) ^ 2) volume 0 x :=
        (hcont_right.intervalIntegrable_of_Icc (by norm_num)).mono_set hsub
      refine hint0.congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hx0.le] at ht
      exact (exampleGDeriv_of_nonneg ht.1.le).symm
    have hftc_right : exampleG x - exampleG 0 = ∫ t in (0 : ℝ)..x, exampleGDeriv t := by
      have hftc0 : ∫ t in (0 : ℝ)..x, (2 / (t + 2) ^ 2) =
          (x / (x + 2)) - ((0 : ℝ) / ((0 : ℝ) + 2)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t / (t + 2))
          (fun t ht ↦ by
            rw [Set.uIcc_of_le hx0.le] at ht
            exact hasDerivAt_pos_div_add_two (by linarith [ht.1]))
          ((hcont_right.intervalIntegrable_of_Icc (by norm_num)).mono_set hsub)
      rw [exampleG_of_nonneg hx0.le, exampleG_of_nonneg le_rfl, ← hftc0]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx0.le] at ht
      exact (exampleGDeriv_of_nonneg ht.1).symm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_left (-1) 0 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩) hint_right
    have h0 := hftc_left 0 ⟨by norm_num, le_rfl⟩
    linarith

/-! ### Integration-by-parts recurrence for $c_j(-1, 1; g)$ ($j \ge 1$) -/

private lemma affineMap_neg_one_one (t : ℝ) : affineMap (-1) 1 t = t := by
  rw [affineMap_def]
  ring

private lemma intervalIntegrable_exampleGDeriv_cos :
    IntervalIntegrable (fun θ : ℝ ↦ exampleGDeriv (Real.cos θ)) volume 0 Real.pi := by
  have h_le : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have h_ge : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont1 : ContinuousOn (fun θ : ℝ ↦ 2 / (Real.cos θ + 2) ^ 2)
      (Set.Icc 0 (Real.pi / 2)) :=
    continuousOn_const.div (((Real.continuous_cos.add continuous_const).pow 2).continuousOn)
      fun θ _ ↦ pow_ne_zero 2 (by linarith [Real.neg_one_le_cos θ])
  have hcont2 : ContinuousOn (fun θ : ℝ ↦ -2 / (Real.cos θ + 2) ^ 2)
      (Set.Icc (Real.pi / 2) Real.pi) :=
    continuousOn_const.div (((Real.continuous_cos.add continuous_const).pow 2).continuousOn)
      fun θ _ ↦ pow_ne_zero 2 (by linarith [Real.neg_one_le_cos θ])
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ exampleGDeriv (Real.cos θ))
      volume 0 (Real.pi / 2) := by
    refine (hcont1.intervalIntegrable_of_Icc h_le).congr fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le h_le] at hθ
    exact (exampleGDeriv_of_nonneg
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)).symm
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ exampleGDeriv (Real.cos θ)) volume
      (Real.pi / 2) Real.pi := by
    refine (hcont2.intervalIntegrable_of_Icc h_ge).congr fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le h_ge] at hθ
    have hcos_neg : Real.cos θ < 0 := by
      have h1 : Real.cos θ < Real.cos (Real.pi / 2) :=
        Real.strictAntiOn_cos ⟨h_le, h_ge⟩ ⟨h_le.trans hθ.1.le, hθ.2⟩ hθ.1
      rwa [Real.cos_pi_div_two] at h1
    exact (exampleGDeriv_of_neg hcos_neg).symm
  exact hint1.trans hint2

private lemma continuous_exampleG_cos : Continuous (fun θ : ℝ ↦ exampleG (Real.cos θ)) := by
  unfold exampleG
  exact (continuous_abs.comp Real.continuous_cos).div
    (Real.continuous_cos.add continuous_const) fun θ ↦ by linarith [Real.neg_one_le_cos θ]

/-- First-order Chebyshev coefficient recurrence for $g(t) = |t|/(t+2)$ on $[-1, 1]$ ($j \ge 1$):
$c_j(-1, 1; g) = \frac{1}{2j}\bigl(c_{j-1}(-1, 1; g') - c_{j+1}(-1, 1; g')\bigr)$. -/
theorem exampleG_intervalChebyshevCoeff_eq {j : ℕ} (hj : 1 ≤ j) :
    intervalChebyshevCoeff (-1) 1 exampleG j =
      (1 / (2 * (j : ℝ))) *
        (intervalChebyshevCoeff (-1) 1 exampleGDeriv (j - 1) -
          intervalChebyshevCoeff (-1) 1 exampleGDeriv (j + 1)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have h_le1 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have h_le2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have h_lt1 : (0 : ℝ) < Real.pi / 2 := by positivity
  have h_lt2 : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℝ := fun θ ↦ exampleG (Real.cos θ) * Real.sin ((j : ℝ) * θ)
  let F' : ℝ → ℝ := fun θ ↦
    -exampleGDeriv (Real.cos θ) * Real.sin θ * Real.sin ((j : ℝ) * θ) +
      (j : ℝ) * exampleG (Real.cos θ) * Real.cos ((j : ℝ) * θ)
  have hderiv_open : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, θ ≠ Real.pi / 2 →
      HasDerivAt F (F' θ) θ := by
    intro θ hθ hne_half
    have hsin_j : HasDerivAt (fun x : ℝ ↦ Real.sin ((j : ℝ) * x))
        (Real.cos ((j : ℝ) * θ) * (j : ℝ)) θ := by
      have hd := (Real.hasDerivAt_sin ((j : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (j : ℝ))
      simpa [Function.comp_def] using hd
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩
      have hg_eq : (fun x ↦ exampleG (Real.cos x)) =ᶠ[𝓝 θ]
          fun x ↦ Real.cos x / (Real.cos x + 2) := by
        filter_upwards [gt_mem_nhds hlt, lt_mem_nhds hθ.1] with x hx1 hx2
        exact exampleG_of_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩).le
      have hdg_cos : HasDerivAt (fun x ↦ Real.cos x / (Real.cos x + 2))
          ((2 / (Real.cos θ + 2) ^ 2) * (-Real.sin θ)) θ :=
        (hasDerivAt_pos_div_add_two (by linarith [Real.neg_one_le_cos θ])).comp θ
          (Real.hasDerivAt_cos θ)
      have hdg : HasDerivAt (fun x ↦ exampleG (Real.cos x))
          (exampleGDeriv (Real.cos θ) * (-Real.sin θ)) θ := by
        rw [exampleGDeriv_of_nonneg hcos_pos.le]
        exact hdg_cos.congr_of_eventuallyEq hg_eq
      refine (hdg.mul hsin_j).congr_deriv ?_
      dsimp only [F']; ring
    · have hcos_neg : Real.cos θ < 0 := by
        have h1 : Real.cos θ < Real.cos (Real.pi / 2) :=
          Real.strictAntiOn_cos ⟨h_le1, h_le2⟩ ⟨h_le1.trans hgt.le, hθ.2.le⟩ hgt
        rwa [Real.cos_pi_div_two] at h1
      have hg_eq : (fun x ↦ exampleG (Real.cos x)) =ᶠ[𝓝 θ]
          fun x ↦ -Real.cos x / (Real.cos x + 2) := by
        filter_upwards [lt_mem_nhds hgt, gt_mem_nhds hθ.2] with x hx1 hx2
        have hcx : Real.cos x < 0 := by
          have h1 : Real.cos x < Real.cos (Real.pi / 2) :=
            Real.strictAntiOn_cos ⟨h_le1, h_le2⟩ ⟨h_le1.trans hx1.le, hx2.le⟩ hx1
          rwa [Real.cos_pi_div_two] at h1
        exact exampleG_of_nonpos hcx.le
      have hdg_cos : HasDerivAt (fun x ↦ -Real.cos x / (Real.cos x + 2))
          ((-2 / (Real.cos θ + 2) ^ 2) * (-Real.sin θ)) θ :=
        (hasDerivAt_neg_div_add_two (by linarith [Real.neg_one_le_cos θ])).comp θ
          (Real.hasDerivAt_cos θ)
      have hdg : HasDerivAt (fun x ↦ exampleG (Real.cos x))
          (exampleGDeriv (Real.cos θ) * (-Real.sin θ)) θ := by
        rw [exampleGDeriv_of_neg hcos_neg]
        exact hdg_cos.congr_of_eventuallyEq hg_eq
      refine (hdg.mul hsin_j).congr_deriv ?_
      dsimp only [F']; ring
  have hF_cont : Continuous F :=
    continuous_exampleG_cos.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hF'_int : IntervalIntegrable F' volume 0 Real.pi := by
    have h1 : IntervalIntegrable
        (fun θ ↦ -exampleGDeriv (Real.cos θ) * Real.sin θ * Real.sin ((j : ℝ) * θ))
        volume 0 Real.pi := by
      have hmul : (fun θ ↦ -exampleGDeriv (Real.cos θ) * Real.sin θ * Real.sin ((j : ℝ) * θ)) =
          fun θ ↦ exampleGDeriv (Real.cos θ) * (-Real.sin θ * Real.sin ((j : ℝ) * θ)) := by
        ext θ; ring
      rw [hmul]
      exact intervalIntegrable_exampleGDeriv_cos.mul_continuousOn
        ((Real.continuous_sin.neg.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))) |>.continuousOn)
    have h2 : IntervalIntegrable (fun θ ↦ (j : ℝ) * exampleG (Real.cos θ) * Real.cos ((j : ℝ) * θ))
        volume 0 Real.pi :=
      ((continuous_const.mul continuous_exampleG_cos).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
        0 Real.pi
    exact h1.add h2
  have hsub1 : Set.uIcc (0 : ℝ) (Real.pi / 2) ⊆ Set.uIcc (0 : ℝ) Real.pi := by
    rw [Set.uIcc_of_le Real.pi_pos.le]
    exact Set.uIcc_subset_Icc ⟨le_rfl, Real.pi_pos.le⟩ ⟨h_le1, h_le2⟩
  have hsub2 : Set.uIcc (Real.pi / 2) Real.pi ⊆ Set.uIcc (0 : ℝ) Real.pi := by
    rw [Set.uIcc_of_le Real.pi_pos.le]
    exact Set.uIcc_subset_Icc ⟨h_le1, h_le2⟩ ⟨Real.pi_pos.le, le_rfl⟩
  have hftc1 : F (Real.pi / 2) - F 0 = ∫ θ in (0 : ℝ)..(Real.pi / 2), F' θ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h_lt1
      (fun θ hθ ↦ hderiv_open θ ⟨hθ.1, lt_of_lt_of_le hθ.2 h_le2⟩ hθ.2.ne)
      (hF'_int.mono_set hsub1)
      hF_cont.continuousAt.continuousWithinAt hF_cont.continuousAt.continuousWithinAt).symm
  have hftc2 : F Real.pi - F (Real.pi / 2) = ∫ θ in (Real.pi / 2)..Real.pi, F' θ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h_lt2
      (fun θ hθ ↦ hderiv_open θ ⟨lt_of_le_of_lt h_le1 hθ.1, hθ.2⟩ hθ.1.ne')
      (hF'_int.mono_set hsub2)
      hF_cont.continuousAt.continuousWithinAt hF_cont.continuousAt.continuousWithinAt).symm
  have hftc_tot : ∫ θ in (0 : ℝ)..Real.pi, F' θ = 0 := by
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hF'_int.mono_set hsub1) (hF'_int.mono_set hsub2)
    have hF0 : F 0 = 0 := by simp [F]
    have hFpi : F Real.pi = 0 := by simp [F]
    linarith
  have h_int_split :
      ∫ θ in (0 : ℝ)..Real.pi, F' θ =
        (∫ θ in (0 : ℝ)..Real.pi,
          (-exampleGDeriv (Real.cos θ) * Real.sin θ * Real.sin ((j : ℝ) * θ))) +
        ∫ θ in (0 : ℝ)..Real.pi,
          ((j : ℝ) * exampleG (Real.cos θ) * Real.cos ((j : ℝ) * θ)) := by
    refine intervalIntegral.integral_add ?_ ?_
    · have hmul : (fun θ ↦ -exampleGDeriv (Real.cos θ) * Real.sin θ * Real.sin ((j : ℝ) * θ)) =
          fun θ ↦ exampleGDeriv (Real.cos θ) * (-Real.sin θ * Real.sin ((j : ℝ) * θ)) := by
        ext θ; ring
      rw [hmul]
      exact intervalIntegrable_exampleGDeriv_cos.mul_continuousOn
        ((Real.continuous_sin.neg.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))) |>.continuousOn)
    · exact ((continuous_const.mul continuous_exampleG_cos).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable
        0 Real.pi
  have h_trig_id :
      (fun θ : ℝ ↦ -exampleGDeriv (Real.cos θ) * Real.sin θ * Real.sin ((j : ℝ) * θ)) =
      fun θ : ℝ ↦ (1 / 2 : ℝ) *
        (exampleGDeriv (Real.cos θ) * Real.cos (((j + 1 : ℕ) : ℝ) * θ) -
          exampleGDeriv (Real.cos θ) * Real.cos (((j - 1 : ℕ) : ℝ) * θ)) := by
    ext θ
    have h1 : (((j + 1 : ℕ) : ℝ) * θ) = (j : ℝ) * θ + θ := by push_cast; ring
    have h2 : (((j - 1 : ℕ) : ℝ) * θ) = (j : ℝ) * θ - θ := by
      rw [Nat.cast_sub hj, Nat.cast_one]; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  have hint_cos_plus : IntervalIntegrable
      (fun θ : ℝ ↦ exampleGDeriv (Real.cos θ) * Real.cos (((j + 1 : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    intervalIntegrable_exampleGDeriv_cos.mul_continuousOn
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  have hint_cos_minus : IntervalIntegrable
      (fun θ : ℝ ↦ exampleGDeriv (Real.cos θ) * Real.cos (((j - 1 : ℕ) : ℝ) * θ))
      volume 0 Real.pi :=
    intervalIntegrable_exampleGDeriv_cos.mul_continuousOn
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  have h_rel :
      (j : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, exampleG (Real.cos θ) * Real.cos ((j : ℝ) * θ) =
        (1 / 2 : ℝ) *
          ((∫ θ in (0 : ℝ)..Real.pi,
              exampleGDeriv (Real.cos θ) * Real.cos (((j - 1 : ℕ) : ℝ) * θ)) -
            ∫ θ in (0 : ℝ)..Real.pi,
              exampleGDeriv (Real.cos θ) * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) := by
    rw [h_int_split, h_trig_id, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hint_cos_plus hint_cos_minus,
      show (fun θ : ℝ ↦ (j : ℝ) * exampleG (Real.cos θ) * Real.cos ((j : ℝ) * θ)) =
        fun θ : ℝ ↦ (j : ℝ) * (exampleG (Real.cos θ) * Real.cos ((j : ℝ) * θ)) by ext θ; ring,
      intervalIntegral.integral_const_mul] at hftc_tot
    linarith
  rw [intervalChebyshevCoeff_eq_integral_cos (-1) 1,
    intervalChebyshevCoeff_eq_integral_cos (-1) 1,
    intervalChebyshevCoeff_eq_integral_cos (-1) 1]
  simp only [affineMap_neg_one_one]
  calc (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, exampleG (Real.cos θ) * Real.cos ((j : ℝ) * θ)
      = (1 / (2 * (j : ℝ))) * ((4 / Real.pi) *
          ((j : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, exampleG (Real.cos θ) * Real.cos ((j : ℝ) * θ))) := by
          field_simp [hj_pos.ne', Real.pi_ne_zero]
          ring
    _ = (1 / (2 * (j : ℝ))) *
          ((2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi,
              exampleGDeriv (Real.cos θ) * Real.cos (((j - 1 : ℕ) : ℝ) * θ)) -
            (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi,
              exampleGDeriv (Real.cos θ) * Real.cos (((j + 1 : ℕ) : ℝ) * θ))) := by
          rw [h_rel]; ring

/-! ### Exact values of $V_1^{\mathrm{Maj}} = 1 + 2\pi / \sqrt{3}$ and
$V_1^{\mathrm{Xiang}} = 25 / 9$ -/

private lemma hasDerivAt_weierstrass_arctan {θ : ℝ} (hθ0 : -Real.pi < θ) (hθpi : θ < Real.pi) :
    HasDerivAt (fun x : ℝ ↦ (4 / Real.sqrt 3) * Real.arctan (Real.tan (x / 2) / Real.sqrt 3))
      (2 / (2 + Real.cos θ)) θ := by
  have hhalf_mem : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hcos_half_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf_mem
  have hcos_half_ne : Real.cos (θ / 2) ≠ 0 := hcos_half_pos.ne'
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htan : HasDerivAt (fun x : ℝ ↦ Real.tan (x / 2) / Real.sqrt 3)
      ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2) / Real.sqrt 3) θ := by
    have hd1 := (Real.hasDerivAt_tan_of_mem_Ioo hhalf_mem).comp θ
      ((hasDerivAt_id θ).div_const 2)
    simpa [Function.comp_def] using hd1.div_const (Real.sqrt 3)
  have harctan := (htan.arctan).const_mul (4 / Real.sqrt 3)
  refine harctan.congr_deriv ?_
  have hcos_θ : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  have hsin_sq : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 :=
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (θ / 2))
  have hden1 : 1 + (Real.tan (θ / 2) / Real.sqrt 3) ^ 2 ≠ 0 := by positivity
  have hden2' : 2 + (2 * Real.cos (θ / 2) ^ 2 - 1) ≠ 0 := by linarith [Real.neg_one_le_cos θ]
  rw [Real.tan_eq_sin_div_cos, hcos_θ]
  field_simp [hcos_half_ne, hsqrt3_ne, hden1, hden2']
  rw [hsqrt3_sq, hsin_sq]
  ring

private lemma hasDerivAt_rational_trig_part (θ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        -2 * Real.sin x / (3 * (2 + Real.cos x) ^ 2) - 4 * Real.sin x / (3 * (2 + Real.cos x)))
      (4 / (2 + Real.cos θ) ^ 3 - 2 / (2 + Real.cos θ)) θ := by
  have hden : 2 + Real.cos θ ≠ 0 := by linarith [Real.neg_one_le_cos θ]
  have hd_cos : HasDerivAt (fun x : ℝ ↦ 2 + Real.cos x) (-Real.sin θ) θ :=
    (hasDerivAt_const θ (2 : ℝ)).add (Real.hasDerivAt_cos θ) |>.congr_deriv (by ring)
  have hd_sq : HasDerivAt (fun x : ℝ ↦ 3 * (2 + Real.cos x) ^ 2)
      (3 * (2 * (2 + Real.cos θ) ^ 1 * (-Real.sin θ))) θ :=
    (hd_cos.pow 2).const_mul 3
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 3 * (2 + Real.cos x)) (3 * (-Real.sin θ)) θ :=
    hd_cos.const_mul 3
  have hd1 : HasDerivAt (fun x : ℝ ↦ -2 * Real.sin x / (3 * (2 + Real.cos x) ^ 2))
      (((-2 * Real.cos θ) * (3 * (2 + Real.cos θ) ^ 2) -
        (-2 * Real.sin θ) * (3 * (2 * (2 + Real.cos θ) ^ 1 * (-Real.sin θ)))) /
        (3 * (2 + Real.cos θ) ^ 2) ^ 2) θ :=
    ((Real.hasDerivAt_sin θ).const_mul (-2 : ℝ)).div hd_sq (by positivity)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 4 * Real.sin x / (3 * (2 + Real.cos x)))
      (((4 * Real.cos θ) * (3 * (2 + Real.cos θ)) -
        (4 * Real.sin θ) * (3 * (-Real.sin θ))) /
        (3 * (2 + Real.cos θ)) ^ 2) θ :=
    ((Real.hasDerivAt_sin θ).const_mul (4 : ℝ)).div hd_lin (by positivity)
  refine (hd1.sub hd2).congr_deriv ?_
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 :=
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
  field_simp [hden]
  rw [hsin_sq]
  ring

private lemma integral_four_div_two_add_cos_cubed :
    ∫ θ in (0 : ℝ)..Real.pi, (4 / (2 + Real.cos θ) ^ 3) = 2 * Real.pi / Real.sqrt 3 := by
  let Φ : ℝ → ℝ := fun θ ↦
    -2 * Real.sin θ / (3 * (2 + Real.cos θ) ^ 2) - 4 * Real.sin θ / (3 * (2 + Real.cos θ)) +
      (4 / Real.sqrt 3) * Real.arctan (Real.tan (θ / 2) / Real.sqrt 3)
  have hcont_integrand : Continuous (fun θ : ℝ ↦ 4 / (2 + Real.cos θ) ^ 3) :=
    continuous_const.div (((continuous_const.add Real.continuous_cos).pow 3))
      fun θ ↦ pow_ne_zero 3 (by linarith [Real.neg_one_le_cos θ])
  have hΦ_deriv : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      HasDerivAt Φ (4 / (2 + Real.cos θ) ^ 3) θ := by
    intro θ hθ
    have hd := (hasDerivAt_rational_trig_part θ).add
      (hasDerivAt_weierstrass_arctan hθ.1 hθ.2)
    refine hd.congr_deriv ?_
    ring
  have h_eval_b : ∀ b ∈ Set.Ioo (0 : ℝ) Real.pi,
      ∫ θ in (0 : ℝ)..b, (4 / (2 + Real.cos θ) ^ 3) = Φ b := by
    intro b hb
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb.1
      (fun θ hθ ↦ hΦ_deriv θ ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans hb.2⟩)
      (hcont_integrand.intervalIntegrable 0 b)
      (hΦ_deriv 0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩).continuousAt.continuousWithinAt
      (hΦ_deriv b ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩).continuousAt.continuousWithinAt
    linarith
  have h_lim_lhs : Tendsto (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, (4 / (2 + Real.cos θ) ^ 3))
      (𝓝[<] Real.pi) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, (4 / (2 + Real.cos θ) ^ 3))) := by
    have hcont_prim : Continuous (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, (4 / (2 + Real.cos θ) ^ 3)) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hcont_integrand.intervalIntegrable a b) 0
    exact (hcont_prim.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
  have h_lim_rhs : Tendsto Φ (𝓝[<] Real.pi) (𝓝 (2 * Real.pi / Real.sqrt 3)) := by
    have h_rat : Tendsto (fun b : ℝ ↦
        -2 * Real.sin b / (3 * (2 + Real.cos b) ^ 2) - 4 * Real.sin b / (3 * (2 + Real.cos b)))
        (𝓝[<] Real.pi) (𝓝 0) := by
      have hcont_rat : Continuous (fun b : ℝ ↦
          -2 * Real.sin b / (3 * (2 + Real.cos b) ^ 2) - 4 * Real.sin b / (3 * (2 + Real.cos b))) :=
        ((continuous_const.mul Real.continuous_sin).div
          (continuous_const.mul ((continuous_const.add Real.continuous_cos).pow 2))
          fun x ↦ by
            have h : 0 < 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h.ne')).sub
          ((continuous_const.mul Real.continuous_sin).div
            (continuous_const.mul (continuous_const.add Real.continuous_cos))
            fun x ↦ by
              have h : 0 < 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
              exact mul_ne_zero (by norm_num) h.ne')
      have h0 : Tendsto (fun b : ℝ ↦
          -2 * Real.sin b / (3 * (2 + Real.cos b) ^ 2) - 4 * Real.sin b / (3 * (2 + Real.cos b)))
          (𝓝[<] Real.pi) (𝓝 (-2 * Real.sin Real.pi / (3 * (2 + Real.cos Real.pi) ^ 2) -
            4 * Real.sin Real.pi / (3 * (2 + Real.cos Real.pi)))) :=
        (hcont_rat.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    have h_half : Tendsto (fun b : ℝ ↦ b / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with b (hb : b < Real.pi)
      change b / 2 < Real.pi / 2
      linarith
    have h_cos_nhdsGT : Tendsto (fun u : ℝ ↦ Real.cos u) (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc := (Real.continuous_cos.continuousAt (x := Real.pi / 2)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
        simpa [Real.cos_pi_div_two] using hc
      · filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)]
          with u hu
        exact Real.cos_pos_of_mem_Ioo hu
    have h_tan_atTop : Tendsto (fun u : ℝ ↦ Real.tan u) (𝓝[<] (Real.pi / 2)) atTop := by
      simp_rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
      refine Filter.Tendsto.pos_mul_atTop (C := 1) zero_lt_one ?_
        (tendsto_inv_nhdsGT_zero.comp h_cos_nhdsGT)
      have hs : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
        simpa [Real.sin_pi_div_two] using
          (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
      simpa [div_eq_mul_inv] using hs
    have h_div_sqrt3 : Tendsto (fun b : ℝ ↦ Real.tan (b / 2) / Real.sqrt 3)
        (𝓝[<] Real.pi) atTop := by
      simp_rw [div_eq_mul_inv]
      exact Filter.Tendsto.atTop_mul_const
        (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) (h_tan_atTop.comp h_half)
    have h_arctan_lim : Tendsto (fun b : ℝ ↦
        (4 / Real.sqrt 3) * Real.arctan (Real.tan (b / 2) / Real.sqrt 3))
        (𝓝[<] Real.pi) (𝓝 (2 * Real.pi / Real.sqrt 3)) := by
      have h1 : Tendsto (fun b : ℝ ↦ Real.arctan (Real.tan (b / 2) / Real.sqrt 3))
          (𝓝[<] Real.pi) (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.comp h_div_sqrt3).mono_right nhdsWithin_le_nhds
      have h2 := h1.const_mul (4 / Real.sqrt 3)
      convert h2 using 2
      ring
    simpa [Φ] using h_rat.add h_arctan_lim
  have h_ev : (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, (4 / (2 + Real.cos θ) ^ 3)) =ᶠ[𝓝[<] Real.pi] Φ := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with b hb
    exact h_eval_b b hb
  have hnb : (𝓝[<] Real.pi).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact tendsto_nhds_unique (h_lim_lhs.congr' h_ev) h_lim_rhs

/-- Exact Chebyshev $T$-variation of $g'$ on $[-1, 1]$ for Example 5.1:
$\mathcal{V}_T(-1, 1; g') = \mathrm{ENNReal.ofReal}(1 + 2\pi / \sqrt{3})$. -/
theorem chebyshevTVar_exampleGDeriv :
    chebyshevTVar (-1) 1 exampleGDeriv = ENNReal.ofReal (1 + 2 * Real.pi / Real.sqrt 3) := by
  have hac : (-1 : ℝ) < 0 := by norm_num
  have hcb : (0 : ℝ) < 1 := by norm_num
  have hg₁_cont : ContinuousOn (fun t : ℝ ↦ -2 / (t + 2) ^ 2) (Set.Icc (-1) 0) :=
    continuousOn_const.div (((continuous_id.add continuous_const).pow 2).continuousOn)
      fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
  have hg'₁_cont : ContinuousOn (fun t : ℝ ↦ 4 / (t + 2) ^ 3) (Set.Icc (-1) 0) :=
    continuousOn_const.div (((continuous_id.add continuous_const).pow 3).continuousOn)
      fun t ht ↦ pow_ne_zero 3 (by linarith [ht.1])
  have hg₂_cont : ContinuousOn (fun t : ℝ ↦ 2 / (t + 2) ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.div (((continuous_id.add continuous_const).pow 2).continuousOn)
      fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
  have hg'₂_cont : ContinuousOn (fun t : ℝ ↦ -4 / (t + 2) ^ 3) (Set.Icc 0 1) :=
    continuousOn_const.div (((continuous_id.add continuous_const).pow 3).continuousOn)
      fun t ht ↦ pow_ne_zero 3 (by linarith [ht.1])
  obtain ⟨_, heq⟩ := chebyshevTVar_piecewise_jump_eq' hac hcb
    hg₁_cont hg'₁_cont
    (fun x hx ↦ by
      have hsubx : Set.uIcc (-1 : ℝ) x ⊆ Set.uIcc (-1 : ℝ) 0 := by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
        exact Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hx
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -2 / (t + 2) ^ 2)
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hx.1] at ht
          exact hasDerivAt_neg_two_div_sq (by linarith [ht.1]))
        ((hg'₁_cont.intervalIntegrable_of_Icc (by norm_num)).mono_set hsubx)
      exact hftc.symm)
    (fun x hx ↦ exampleGDeriv_of_neg hx.2)
    hg₂_cont hg'₂_cont
    (fun x hx ↦ by
      have hsubx : Set.uIcc (0 : ℝ) x ⊆ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hx
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ 2 / (t + 2) ^ 2)
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hx.1] at ht
          exact hasDerivAt_pos_two_div_sq (by linarith [ht.1]))
        ((hg'₂_cont.intervalIntegrable_of_Icc (by norm_num)).mono_set hsubx)
      exact hftc.symm)
    (fun x hx ↦ exampleGDeriv_of_nonneg hx.1)
  rw [heq]
  have hinv0 : affineInv (-1) 1 0 = 0 := by rw [affineInv_def]; norm_num
  have harccos0 : Real.arccos (0 : ℝ) = Real.pi / 2 := Real.arccos_zero
  rw [hinv0, harccos0]
  simp only [affineMap_neg_one_one]
  have h_jump_term :
      (2 / ((1 : ℝ) - -1)) * (Real.sqrt (1 - (0 : ℝ) ^ 2))⁻¹ *
        |(2 : ℝ) / ((0 : ℝ) + 2) ^ 2 - -2 / ((0 : ℝ) + 2) ^ 2| = 1 := by
    norm_num
  have h_abs1 : (fun θ : ℝ ↦ |(4 : ℝ) / (Real.cos θ + 2) ^ 3|) =
      fun θ : ℝ ↦ 4 / (2 + Real.cos θ) ^ 3 := by
    ext θ
    have hpos : 0 < Real.cos θ + 2 := by linarith [Real.neg_one_le_cos θ]
    rw [abs_of_pos (by positivity)]
    ring
  have h_abs2 : (fun θ : ℝ ↦ |(-4 : ℝ) / (Real.cos θ + 2) ^ 3|) =
      fun θ : ℝ ↦ 4 / (2 + Real.cos θ) ^ 3 := by
    ext θ
    have hpos : 0 < Real.cos θ + 2 := by linarith [Real.neg_one_le_cos θ]
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    ring
  rw [h_jump_term, h_abs2, h_abs1]
  have hcont_int : Continuous (fun θ : ℝ ↦ 4 / (2 + Real.cos θ) ^ 3) :=
    continuous_const.div (((continuous_const.add Real.continuous_cos).pow 3))
      fun θ ↦ pow_ne_zero 3 (by linarith [Real.neg_one_le_cos θ])
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_int.intervalIntegrable 0 (Real.pi / 2))
    (hcont_int.intervalIntegrable (Real.pi / 2) Real.pi)
  rw [hadj, integral_four_div_two_add_cos_cubed]

theorem toReal_chebyshevTVar_exampleGDeriv :
    (chebyshevTVar (-1) 1 exampleGDeriv).toReal = 1 + 2 * Real.pi / Real.sqrt 3 := by
  rw [chebyshevTVar_exampleGDeriv, ENNReal.toReal_ofReal (by positivity)]

private lemma eVariationOn_neg_eq (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (-f) s = eVariationOn f s := by
  unfold eVariationOn
  refine iSup_congr fun ⟨n, w, hw_mono, hw_mem⟩ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply, edist_dist, Real.dist_eq]
  congr 1
  rw [show -f (w (i + 1)) - -f (w i) = -(f (w (i + 1)) - f (w i)) by ring, abs_neg]

/-- Exact ordinary Jordan total variation of $g'$ on $[-1, 1]$ for Example 5.1:
$\mathrm{Var}_{[-1, 1]}(g') = \mathrm{ENNReal.ofReal}(25 / 9)$ (approximated as $2.7778$ in the
paper). -/
theorem eVariationOn_exampleGDeriv :
    eVariationOn exampleGDeriv (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal (25 / 9) := by
  have hmono : MonotoneOn exampleGDeriv (Set.Icc (-1 : ℝ) 0) := by
    intro x hx y hy hxy
    rcases lt_or_eq_of_le hy.2 with hy_lt | rfl
    · have hx_lt : x < 0 := lt_of_le_of_lt hxy hy_lt
      rw [exampleGDeriv_of_neg hx_lt, exampleGDeriv_of_neg hy_lt]
      have hx2 : 0 < x + 2 := by linarith [hx.1]
      have hsq : (x + 2) ^ 2 ≤ (y + 2) ^ 2 := by nlinarith
      have hdiv : 2 / (y + 2) ^ 2 ≤ 2 / (x + 2) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      simp only [neg_div]
      linarith
    · rw [exampleGDeriv_of_nonneg le_rfl]
      rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
      · rw [exampleGDeriv_of_neg hx_lt]
        have : -2 / (x + 2) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
        linarith [(by norm_num : (0 : ℝ) ≤ 2 / ((0 : ℝ) + 2) ^ 2)]
      · rw [exampleGDeriv_of_nonneg le_rfl]
  have hanti : AntitoneOn exampleGDeriv (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rw [exampleGDeriv_of_nonneg hx.1, exampleGDeriv_of_nonneg hy.1]
    have hx2 : 0 < x + 2 := by linarith [hx.1]
    have hsq : (x + 2) ^ 2 ≤ (y + 2) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
  have hv1 : eVariationOn exampleGDeriv (Set.Icc (-1 : ℝ) 0) = ENNReal.ofReal (5 / 2) := by
    have h := hmono.eVariationOn_eq (a := -1) (b := 0) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    rw [Set.inter_self] at h
    rw [h, exampleGDeriv_of_nonneg le_rfl, exampleGDeriv_of_neg (by norm_num)]
    congr 1; norm_num
  have hv2 : eVariationOn exampleGDeriv (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (5 / 18) := by
    have h : eVariationOn (-exampleGDeriv) (Set.Icc (0 : ℝ) 1 ∩ Set.Icc 0 1) =
        ENNReal.ofReal ((-exampleGDeriv) 1 - (-exampleGDeriv) 0) :=
      (hanti.neg).eVariationOn_eq (a := 0) (b := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    rw [Set.inter_self, eVariationOn_neg_eq] at h
    rw [h, Pi.neg_apply, Pi.neg_apply,
      exampleGDeriv_of_nonneg (by norm_num), exampleGDeriv_of_nonneg le_rfl]
    congr 1; norm_num
  have hadd := eVariationOn.Icc_add_Icc exampleGDeriv
    (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) (Set.mem_univ 0)
  rw [Set.univ_inter, Set.univ_inter, Set.univ_inter] at hadd
  rw [← hadd, hv1, hv2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1; norm_num

theorem boundedVariationOn_exampleGDeriv :
    BoundedVariationOn exampleGDeriv (Set.Icc (-1 : ℝ) 1) := by
  unfold BoundedVariationOn
  rw [eVariationOn_exampleGDeriv]
  exact ENNReal.ofReal_ne_top

theorem toReal_eVariationOn_exampleGDeriv :
    (eVariationOn exampleGDeriv (Set.Icc (-1 : ℝ) 1)).toReal = 25 / 9 := by
  rw [eVariationOn_exampleGDeriv, ENNReal.toReal_ofReal (by norm_num)]

/-! ### Sharpness comparison between Xiang's and Majidian's bounds (Figure 1) -/

private lemma four_lt_one_add_two_pi_div_sqrt_three :
    (4 : ℝ) < 1 + 2 * Real.pi / Real.sqrt 3 := by
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    have h1 : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hdiv : (3 : ℝ) < 2 * Real.pi / Real.sqrt 3 := by
    rw [lt_div_iff₀ hsqrt3_pos]
    nlinarith
  linarith

private lemma xiangDecayBound_one_neg_one_one (V : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    xiangDecayBound (-1) 1 V 1 j = 2 * V / (Real.pi * ((j : ℝ) - 1) * ((j : ℝ) + 1)) := by
  rw [xiangDecayBound_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_one,
    fallingProd_succ_right, fallingProd_zero, Nat.add_zero, Nat.cast_add]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjm1_ne : (j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hjp1_ne : (j : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hj_pos.ne', hjm1_ne, hjp1_ne, Real.pi_ne_zero]
  ring

private lemma majidianDecayBound_one_neg_one_one (V : ℝ) (j : ℕ) :
    majidianDecayBound (-1) 1 V 1 j = 2 * V / (Real.pi * ((j : ℝ) - 1) * ((j : ℝ) + 1)) := by
  have h := majidianDecayBound_odd (-1) 1 V 0 j
  simp only [Nat.mul_zero, zero_add] at h
  rw [h, majidianOddProd_def]
  simp only [Nat.cast_zero, neg_zero, zero_add]
  have hset : Finset.Icc (0 : ℤ) 1 = {0, 1} := rfl
  rw [hset, Finset.prod_pair (by decide : (0 : ℤ) ≠ 1)]
  push_cast
  ring

/-- **Figure 1(a) (`\label{fig:deacyest}`) unconditional strict sharpness for all $j \ge 2$**:
for $g(t) = |t| / (t + 2)$ on $[-1, 1]$ ($k = 1$), Xiang's decay bound with
$V_1^{\mathrm{Xiang}} = 25/9$ is strictly smaller than Majidian's decay bound with
$V_1^{\mathrm{Maj}} = 1 + 2\pi/\sqrt{3}$ for **every** $j \ge 2$ (covering Figure 1(a)'s
$j \in \{2, \dots, 30\}$). -/
theorem exampleG_xiangDecayBound_lt_majidianDecayBound {j : ℕ} (hj : 2 ≤ j) :
    xiangDecayBound (-1) 1 (25 / 9) 1 j <
      majidianDecayBound (-1) 1 (1 + 2 * Real.pi / Real.sqrt 3) 1 j := by
  rw [xiangDecayBound_one_neg_one_one _ hj, majidianDecayBound_one_neg_one_one]
  have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
  have hvmaj := four_lt_one_add_two_pi_div_sqrt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hj_pos : 0 < (j : ℝ) := by linarith
  have hjm1_pos : 0 < (j : ℝ) - 1 := by linarith
  have hjp1_pos : 0 < (j : ℝ) + 1 := by linarith
  have hden_pos : 0 < Real.pi * ((j : ℝ) - 1) * ((j : ℝ) + 1) := by positivity
  exact div_lt_div_of_pos_right (by linarith) hden_pos

private lemma exampleGDerivIter_ftc :
    ∀ r < 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      exampleGDerivIter r x - exampleGDerivIter r (-1) =
        ∫ t in (-1 : ℝ)..x, exampleGDerivIter (r + 1) t := by
  intro r hr x hx
  interval_cases r
  exact exampleG_eq_integral_exampleGDeriv x hx

private lemma exampleGDerivIter_intervalIntegrable :
    ∀ r < 1, IntervalIntegrable (exampleGDerivIter (r + 1)) volume (-1) 1 := by
  intro r hr
  interval_cases r
  exact boundedVariationOn_exampleGDeriv.intervalIntegrable
    (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).subset

private lemma exampleGDerivIter_intervalIntegrable_cos :
    ∀ r < 1,
      IntervalIntegrable (fun θ ↦ exampleGDerivIter (r + 1) (affineMap (-1) 1 (Real.cos θ)))
        volume 0 Real.pi := by
  intro r hr
  interval_cases r
  simpa only [exampleGDerivIter, affineMap_neg_one_one] using intervalIntegrable_exampleGDeriv_cos

private lemma continuousWithinAt_exampleGDeriv_neg_one :
    ContinuousWithinAt exampleGDeriv (Set.Icc (-1 : ℝ) 1) (-1) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ -2 / (t + 2) ^ 2) (-1) :=
    continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
      (pow_ne_zero 2 (by norm_num))
  have heq : exampleGDeriv =ᶠ[𝓝 (-1 : ℝ)] (fun t : ℝ ↦ -2 / (t + 2) ^ 2) := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    exact exampleGDeriv_of_neg ht
  exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt

private lemma continuousWithinAt_exampleGDeriv_one :
    ContinuousWithinAt exampleGDeriv (Set.Icc (-1 : ℝ) 1) 1 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ 2 / (t + 2) ^ 2) 1 :=
    continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
      (pow_ne_zero 2 (by norm_num))
  have heq : exampleGDeriv =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ ↦ 2 / (t + 2) ^ 2) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact exampleGDeriv_of_nonneg ht.le
  exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt

private lemma rightContinuous_exampleGDeriv :
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ContinuousWithinAt exampleGDeriv (Set.Ici x) x := by
  intro x hx
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hcont : ContinuousAt (fun t : ℝ ↦ -2 / (t + 2) ^ 2) x :=
      continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
        (pow_ne_zero 2 (by linarith [hx.1]))
    have heq : exampleGDeriv =ᶠ[𝓝 x] (fun t : ℝ ↦ -2 / (t + 2) ^ 2) := by
      filter_upwards [Iio_mem_nhds hx0] with t ht
      exact exampleGDeriv_of_neg ht
    exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt
  · have hcont : ContinuousAt (fun t : ℝ ↦ 2 / (t + 2) ^ 2) x :=
      continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
        (pow_ne_zero 2 (by linarith [hx.1]))
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (exampleGDeriv_of_nonneg hx0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact exampleGDeriv_of_nonneg (hx0.trans ht)

private lemma chebyshevTVar_exampleGDeriv_ne_top :
    chebyshevTVar (-1) 1 exampleGDeriv ≠ ⊤ := by
  rw [chebyshevTVar_exampleGDeriv]
  exact ENNReal.ofReal_ne_top

/-- **Example 5.1 Chebyshev coefficient decay bound (Xiang, Theorem 3.2)**:
for $g(t) = |t| / (t + 2)$ on $[-1, 1]$ and all $j \ge 2$,
$|c_j(-1, 1; g)| \le \mathbb{B}_j^{\mathrm{Xiang}}(-1, 1, 25/9, 1)$. -/
theorem exampleG_abs_intervalChebyshevCoeff_le_xiang {j : ℕ} (hj : 2 ≤ j) :
    |intervalChebyshevCoeff (-1) 1 exampleG j| ≤
      xiangDecayBound (-1) 1 (25 / 9) 1 j := by
  have h := (thm_decayc_jinV_k (by norm_num : (-1 : ℝ) < 1) rfl
    exampleGDerivIter_ftc exampleGDerivIter_intervalIntegrable
    exampleGDerivIter_intervalIntegrable_cos boundedVariationOn_exampleGDeriv).2
    le_rfl hj
  simpa only [exampleGDerivIter, toReal_eVariationOn_exampleGDeriv] using h

/-- **Example 5.1 Chebyshev coefficient decay bound (Majidian, Theorem 3.1)**:
for $g(t) = |t| / (t + 2)$ on $[-1, 1]$ and all $j \ge 2$,
$|c_j(-1, 1; g)| \le \mathbb{B}_j^{\mathrm{Maj}}(-1, 1, 1 + 2\pi/\sqrt{3}, 1)$. -/
theorem exampleG_abs_intervalChebyshevCoeff_le_majidian {j : ℕ} (hj : 2 ≤ j) :
    |intervalChebyshevCoeff (-1) 1 exampleG j| ≤
      majidianDecayBound (-1) 1 (1 + 2 * Real.pi / Real.sqrt 3) 1 j := by
  have h := thm_coeffbound (by norm_num : (-1 : ℝ) < 1) rfl
    exampleGDerivIter_ftc exampleGDerivIter_intervalIntegrable
    exampleGDerivIter_intervalIntegrable_cos boundedVariationOn_exampleGDeriv
    continuousWithinAt_exampleGDeriv_neg_one continuousWithinAt_exampleGDeriv_one
    rightContinuous_exampleGDeriv chebyshevTVar_exampleGDeriv_ne_top hj
  simpa only [exampleGDerivIter, toReal_chebyshevTVar_exampleGDeriv] using h

private lemma majidianPiProd_zero_eq_inv (α β : ℤ) (η : ℝ) :
    majidianPiProd 0 α β η = (∏ i ∈ Finset.Icc (0 : ℤ) (-α), (η + 2 * (i : ℝ) + (β : ℝ)))⁻¹ := by
  rw [majidianPiProd_def, majidianPiDenom_def]
  simp

private lemma majidianErrBound_one_neg_one_one_lt (V : ℝ) {n d : ℕ} (hdn : d < n) :
    majidianErrBound (-1) 1 V 1 n d =
      (4 * V / Real.pi) * ((1 / (d : ℝ)) + 1 / ((d : ℝ) + 1)) := by
  rw [majidianErrBound_def]
  simp only [hdn, ↓reduceIte, Nat.reduceDiv, Nat.reduceMod, one_ne_zero,
    majidianPiProd_zero_eq_inv, neg_zero]
  have hset0 : Finset.Icc (0 : ℤ) 0 = {0} := rfl
  rw [hset0, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_one, one_div]
  ring

private lemma xiangErrBound_one_neg_one_one_lt (V : ℝ) {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    xiangErrBound (-1) 1 V 1 n d =
      (4 * V / Real.pi) * ((1 / (d : ℝ)) + 1 / ((d : ℝ) + 1)) := by
  rw [xiangErrBound_def]
  simp only [hdn, ↓reduceIte]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_one, tsub_self,
    fallingProd_zero, Nat.add_zero, Nat.cast_add]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  field_simp [hd_pos.ne', Real.pi_ne_zero]
  ring

private lemma majidianErrBound_one_neg_one_one_ge (V : ℝ) {n d : ℕ} (hnd : n ≤ d) :
    majidianErrBound (-1) 1 V 1 n d =
      (6 * V / Real.pi) *
        ((1 / (((2 * n - d : ℕ) : ℝ) - 1)) + 1 / ((2 * n - d : ℕ) : ℝ)) := by
  have hge : ¬(d < n) := by omega
  rw [majidianErrBound_def]
  simp only [hge, ↓reduceIte, Nat.reduceDiv, Nat.reduceMod, one_ne_zero,
    majidianPiProd_zero_eq_inv, neg_zero]
  have hset0 : Finset.Icc (0 : ℤ) 0 = {0} := rfl
  rw [hset0, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_neg, Int.cast_one, one_div]
  ring

private lemma xiangErrBound_one_neg_one_one_ge (V : ℝ) {n d : ℕ} (hnd : n ≤ d) :
    xiangErrBound (-1) 1 V 1 n d =
      (6 * V / Real.pi) *
        ((1 / (((2 * n - d : ℕ) : ℝ) - 1)) + 1 / ((2 * n - d : ℕ) : ℝ)) := by
  have hge : ¬(d < n) := by omega
  rw [xiangErrBound_def]
  simp only [hge, ↓reduceIte]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_one, tsub_self,
    fallingProd_zero, Nat.add_zero, Nat.cast_add, add_sub_cancel_right]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Figure 1(b) (`\label{fig:deacyest}`) unconditional strict sharpness for $L^1([-1, 1])$ error
estimates**: for $g(t) = |t| / (t + 2)$ ($k = 1$), Xiang's $L^1$ error bound with
$V_1^{\mathrm{Xiang}} = 25/9$ is strictly smaller than Majidian's $L^1$ error bound with
$V_1^{\mathrm{Maj}} = 1 + 2\pi/\sqrt{3}$ for **every** $n \ge 2$ and $1 \le d \le 2n - 2$
(covering both $d < n$ and $d \ge n$). -/
theorem exampleG_xiangErrBound_lt_majidianErrBound {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * n - 2) :
    xiangErrBound (-1) 1 (25 / 9) 1 n d <
      majidianErrBound (-1) 1 (1 + 2 * Real.pi / Real.sqrt 3) 1 n d := by
  have hvmaj := four_lt_one_add_two_pi_div_sqrt_three
  have hv_lt : (25 / 9 : ℝ) < 1 + 2 * Real.pi / Real.sqrt 3 := by linarith
  by_cases hdn : d < n
  · rw [xiangErrBound_one_neg_one_one_lt _ hd1 hdn, majidianErrBound_one_neg_one_one_lt _ hdn]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hfac_pos : 0 < (1 / (d : ℝ)) + 1 / ((d : ℝ) + 1) := by positivity
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (by linarith) Real.pi_pos) hfac_pos
  · have hnd : n ≤ d := by omega
    have hη_nat : 2 ≤ 2 * n - d := by omega
    rw [xiangErrBound_one_neg_one_one_ge _ hnd, majidianErrBound_one_neg_one_one_ge _ hnd]
    have hη_ge2 : (2 : ℝ) ≤ ((2 * n - d : ℕ) : ℝ) := Nat.cast_le.mpr hη_nat
    have hfac_pos : 0 < (1 / (((2 * n - d : ℕ) : ℝ) - 1)) + 1 / ((2 * n - d : ℕ) : ℝ) := by
      have h1 : 0 < ((2 * n - d : ℕ) : ℝ) - 1 := by linarith
      have h2 : 0 < ((2 * n - d : ℕ) : ℝ) := by linarith
      positivity
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (by linarith) Real.pi_pos) hfac_pos

/-- **Figure 1(b) parameter-grid corollary**: for $n = 200$ and $d = 200 - 2^i$ with
$i \in \{1, 2, \dots, 7\}$, $\mathbb{T}_{200 - 2^i, 200}^{\mathrm{Xiang}} <
\mathbb{T}_{200 - 2^i, 200}^{\mathrm{Maj}}$. -/
theorem exampleG_fig1b_xiangErrBound_lt_majidianErrBound {i : ℕ} (_hi1 : 1 ≤ i) (hi7 : i ≤ 7) :
    xiangErrBound (-1) 1 (25 / 9) 1 200 (200 - 2 ^ i) <
      majidianErrBound (-1) 1 (1 + 2 * Real.pi / Real.sqrt 3) 1 200 (200 - 2 ^ i) := by
  have hpow_le : 2 ^ i ≤ 128 := by
    calc 2 ^ i ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hi7
      _ = 128 := by norm_num
  generalize 2 ^ i = p at hpow_le ⊢
  have hd1 : 1 ≤ 200 - p := by omega
  have hd2 : 200 - p ≤ 2 * 200 - 2 := by omega
  exact exampleG_xiangErrBound_lt_majidianErrBound hd1 hd2

/-- **Example 5.1 $L^1([-1, 1])$ error estimate (Xiang, Theorem 4.2)**:
for $g(t) = |t| / (t + 2)$ and $1 \le d \le 2n - 2$,
$\int_{-1}^{1} |g(x) - \mathsf{C}_{d, n}[g](x)|\,dx \le
\mathbb{T}_{d, n}^{\mathrm{Xiang}}(-1, 1, 25/9, 1)$. -/
theorem exampleG_l1_error_le_xiang {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * n - 2) :
    ∫ x in (-1 : ℝ)..1, |exampleG x - chebyshevApproxPartialSum (-1) 1 n exampleG d x| ≤
      xiangErrBound (-1) 1 (25 / 9) 1 n d := by
  have hn1 : 1 ≤ n := by omega
  have h := thm_errestxiang18 (by norm_num : (-1 : ℝ) < 1) le_rfl hn1 hd1 hd2 rfl
    exampleGDerivIter_ftc exampleGDerivIter_intervalIntegrable
    exampleGDerivIter_intervalIntegrable_cos boundedVariationOn_exampleGDeriv
  simpa only [exampleGDerivIter, toReal_eVariationOn_exampleGDeriv] using h

/-- **Example 5.1 $L^1([-1, 1])$ error estimate (Xiang, Theorem 4.2, `MeasureTheory.eLpNorm`)**:
for $g(t) = |t| / (t + 2)$ and $1 \le d \le 2n - 2$,
$\|g - \mathsf{C}_{d, n}[g]\|_{L^1([-1, 1])} \le
\mathbb{T}_{d, n}^{\mathrm{Xiang}}(-1, 1, 25/9, 1)$. -/
theorem exampleG_eLpNorm_error_le_xiang {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * n - 2) :
    (MeasureTheory.eLpNorm
      (fun x ↦ exampleG x - chebyshevApproxPartialSum (-1) 1 n exampleG d x) 1
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))).toReal ≤
      xiangErrBound (-1) 1 (25 / 9) 1 n d := by
  have hn1 : 1 ≤ n := by omega
  have h := thm_errestxiang18_eLpNorm (by norm_num : (-1 : ℝ) < 1) le_rfl hn1 hd1 hd2 rfl
    exampleGDerivIter_ftc exampleGDerivIter_intervalIntegrable
    exampleGDerivIter_intervalIntegrable_cos boundedVariationOn_exampleGDeriv
  simpa only [exampleGDerivIter, toReal_eVariationOn_exampleGDeriv] using h

/-- **Example 5.1 $L^1([-1, 1])$ error estimate (Majidian, Theorem 4.1)**:
for $g(t) = |t| / (t + 2)$, $n \ge 2$, and $1 \le d \le 2n - 2$,
$\int_{-1}^{1} |g(x) - \mathsf{C}_{d, n}[g](x)|\,dx \le
\mathbb{T}_{d, n}^{\mathrm{Maj}}(-1, 1, 1 + 2\pi/\sqrt{3}, 1)$. -/
theorem exampleG_l1_error_le_majidian {n d : ℕ} (hn2 : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2 * n - 2) :
    ∫ x in (-1 : ℝ)..1, |exampleG x - chebyshevApproxPartialSum (-1) 1 n exampleG d x| ≤
      majidianErrBound (-1) 1 (1 + 2 * Real.pi / Real.sqrt 3) 1 n d := by
  have h := thm_errestimate (by norm_num : (-1 : ℝ) < 1) le_rfl hn2 hd1 hd2 rfl
    exampleGDerivIter_ftc exampleGDerivIter_intervalIntegrable
    exampleGDerivIter_intervalIntegrable_cos boundedVariationOn_exampleGDeriv
    continuousWithinAt_exampleGDeriv_neg_one continuousWithinAt_exampleGDeriv_one
    rightContinuous_exampleGDeriv chebyshevTVar_exampleGDeriv_ne_top
  simpa only [exampleGDerivIter, toReal_chebyshevTVar_exampleGDeriv] using h

/-- **Example 5.1 $L^1([-1, 1])$ error estimate (Majidian, Theorem 4.1, `MeasureTheory.eLpNorm`)**:
for $g(t) = |t| / (t + 2)$, $n \ge 2$, and $1 \le d \le 2n - 2$,
$\|g - \mathsf{C}_{d, n}[g]\|_{L^1([-1, 1])} \le
\mathbb{T}_{d, n}^{\mathrm{Maj}}(-1, 1, 1 + 2\pi/\sqrt{3}, 1)$. -/
theorem exampleG_eLpNorm_error_le_majidian {n d : ℕ} (hn2 : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2 * n - 2) :
    (MeasureTheory.eLpNorm
      (fun x ↦ exampleG x - chebyshevApproxPartialSum (-1) 1 n exampleG d x) 1
      (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))).toReal ≤
      majidianErrBound (-1) 1 (1 + 2 * Real.pi / Real.sqrt 3) 1 n d := by
  have h := thm_errestimate_eLpNorm (by norm_num : (-1 : ℝ) < 1) le_rfl hn2 hd1 hd2 rfl
    exampleGDerivIter_ftc exampleGDerivIter_intervalIntegrable
    exampleGDerivIter_intervalIntegrable_cos boundedVariationOn_exampleGDeriv
    continuousWithinAt_exampleGDeriv_neg_one continuousWithinAt_exampleGDeriv_one
    rightContinuous_exampleGDeriv chebyshevTVar_exampleGDeriv_ne_top
  simpa only [exampleGDerivIter, toReal_chebyshevTVar_exampleGDeriv] using h

end Papers.arxiv_2404_18723

end
