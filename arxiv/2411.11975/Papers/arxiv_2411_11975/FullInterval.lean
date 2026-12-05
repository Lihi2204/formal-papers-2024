module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2411_11975.Basic
public import Papers.arxiv_2411_11975.ParabolicCriteria

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Full-Interval `[0, π]` Discrete Construction

This module constructs an explicit parabolic self-map of the upper half-plane `ℍ` of zero
hyperbolic step with Denjoy–Wolff point `∞` whose slope set is the full interval `[0, π]` for
every initial point `z ∈ ℍ`, via an alternating power-law series on `ℍ`.

## Main declarations

* `Papers.arxiv_2411_11975.exists_parabolic_zeroStep_slopeSet_full`

## Source correspondence

* Section 1 (`arXiv:2411.11975v1`): the limit case `[a, b] = [0, π]` of
  `\label{thm:arbitrary-slope}`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Real UpperHalfPlane

namespace Papers.arxiv_2411_11975

/-! ### Full-Interval `[0, π]` Discrete Construction -/

private def fullAlpha (k : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (k + 3)

private lemma fullAlpha_pos (k : ℕ) : 0 < fullAlpha k := by
  dsimp only [fullAlpha]; positivity

private lemma fullAlpha_le (k : ℕ) : fullAlpha k ≤ 1 / 8 := by
  dsimp only [fullAlpha]
  have h : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact one_div_le_one_div_of_le (by norm_num) h

private lemma fullAlpha_anti {l k : ℕ} (hlk : l ≤ k) : fullAlpha k ≤ fullAlpha l := by
  dsimp only [fullAlpha]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

private lemma two_mul_fullAlpha_le {l k : ℕ} (hlk : l < k) : 2 * fullAlpha k ≤ fullAlpha l := by
  dsimp only [fullAlpha]
  have h : 2 * (2 : ℝ) ^ (l + 3) ≤ (2 : ℝ) ^ (k + 3) := by
    calc 2 * (2 : ℝ) ^ (l + 3) = (2 : ℝ) ^ (l + 4) := by ring
      _ ≤ (2 : ℝ) ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h

private lemma fullAlpha_tendsto_zero : Tendsto fullAlpha atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 3)
  exact tendsto_const_nhds.div_atTop h

private def fullEps (k : ℕ) : ℝ :=
  fullAlpha k / (2 * Real.pi)

private lemma fullEps_pos (k : ℕ) : 0 < fullEps k := by
  dsimp only [fullEps]; exact div_pos (fullAlpha_pos k) (by positivity)

private lemma pi_mul_fullEps (k : ℕ) : Real.pi * fullEps k = fullAlpha k / 2 := by
  dsimp only [fullEps]; field_simp [Real.pi_pos.ne']

private lemma fullEps_le_half (k : ℕ) : fullEps k ≤ 1 / 2 := by
  dsimp only [fullEps]
  have hpi := Real.two_le_pi
  have hα := fullAlpha_le k
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma two_mul_fullEps_le {l k : ℕ} (hlk : l < k) : 2 * fullEps k ≤ fullEps l := by
  dsimp only [fullEps]
  have h := two_mul_fullAlpha_le hlk
  rw [show 2 * (fullAlpha k / (2 * Real.pi)) = (2 * fullAlpha k) / (2 * Real.pi) by ring]
  exact div_le_div_of_nonneg_right h (by positivity)

private def fullTheta (k : ℕ) : ℝ :=
  if Even k then fullAlpha k else Real.pi - fullAlpha k / 2

private lemma sin_fullAlpha_half_pos (k : ℕ) : 0 < Real.sin (fullAlpha k / 2) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by linarith [fullAlpha_pos k]) ?_
  linarith [fullAlpha_le k, Real.two_le_pi]

private lemma sin_fullAlpha_half_le_one (k : ℕ) : Real.sin (fullAlpha k / 2) ≤ 1 :=
  Real.sin_le_one _

private lemma sin_fullAlpha_half_anti {l k : ℕ} (hlk : l ≤ k) :
    Real.sin (fullAlpha k / 2) ≤ Real.sin (fullAlpha l / 2) := by
  refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
  · linarith [fullAlpha_pos k, Real.pi_pos]
  · linarith [fullAlpha_le l, Real.two_le_pi]
  · linarith [fullAlpha_anti hlk]

private lemma cos_fullAlpha_ge_half (k : ℕ) : 1 / 2 ≤ Real.cos (fullAlpha k) := by
  have h1 : Real.cos (Real.pi / 3) ≤ Real.cos (fullAlpha k) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨(fullAlpha_pos k).le, by linarith [fullAlpha_le k, Real.two_le_pi]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [fullAlpha_le k, Real.two_le_pi])
  rwa [Real.cos_pi_div_three] at h1

private def fullC (k : ℕ) : ℝ :=
  4 / Real.sin (fullAlpha k / 2)

private lemma fullC_ge_four (k : ℕ) : 4 ≤ fullC k := by
  dsimp only [fullC]
  rw [le_div_iff₀ (sin_fullAlpha_half_pos k)]
  linarith [sin_fullAlpha_half_le_one k]

private lemma fullC_pos (k : ℕ) : 0 < fullC k := by linarith [fullC_ge_four k]

private def fullAPair : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
      let prev := fullAPair k
      let ak := max 1 ((16 / fullAlpha (k + 1)) * (2 * fullC (k + 1)) ^ (fullEps (k + 1)) * prev.2)
      (ak, prev.2 + ak)

private def fullA (k : ℕ) : ℝ := (fullAPair k).1

private lemma fullA_ge_one (k : ℕ) : 1 ≤ fullA k := by
  cases k with
  | zero => simp [fullA, fullAPair]
  | succ k => simp [fullA, fullAPair]

private lemma fullA_pos (k : ℕ) : 0 < fullA k := by linarith [fullA_ge_one k]

private lemma fullAPair_snd_eq_sum (k : ℕ) :
    (fullAPair k).2 = ∑ l ∈ Finset.range (k + 1), fullA l := by
  induction k with
  | zero => simp [fullA, fullAPair]
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl

private lemma sum_fullA_le (k : ℕ) :
    ∑ l ∈ Finset.range k, fullA l ≤
      (fullAlpha k / 16) * fullA k / (2 * fullC k) ^ (fullEps k) := by
  cases k with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h1 : 0 < fullAlpha 0 := fullAlpha_pos 0
      have h2 : 0 < fullA 0 := fullA_pos 0
      have h3 : 0 < (2 * fullC 0) ^ (fullEps 0) :=
        Real.rpow_pos_of_pos (by linarith [fullC_pos 0]) _
      positivity
  | succ k =>
      rw [← fullAPair_snd_eq_sum k]
      have hα : 0 < fullAlpha (k + 1) := fullAlpha_pos (k + 1)
      have hpow : 0 < (2 * fullC (k + 1)) ^ (fullEps (k + 1)) :=
        Real.rpow_pos_of_pos (by linarith [fullC_pos (k + 1)]) _
      have hge : (16 / fullAlpha (k + 1)) * (2 * fullC (k + 1)) ^ (fullEps (k + 1)) *
          (fullAPair k).2 ≤ fullA (k + 1) := le_max_right _ _
      rw [le_div_iff₀ hpow]
      have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ fullAlpha (k + 1) / 16 by positivity)
      have hcancel : fullAlpha (k + 1) / 16 *
          (16 / fullAlpha (k + 1) * (2 * fullC (k + 1)) ^ (fullEps (k + 1)) * (fullAPair k).2) =
          (fullAPair k).2 * (2 * fullC (k + 1)) ^ (fullEps (k + 1)) := by
        field_simp [hα.ne']
      rwa [hcancel] at hmul

private def fullTailBudget (k : ℕ) (γ : ℝ) : ℝ :=
  (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) * fullA k /
    (2 * (fullC k * γ ^ 2)) ^ (fullEps k)

private lemma fullTailBudget_pos (k : ℕ) {γ : ℝ} (hγ : 0 < γ) : 0 < fullTailBudget k γ := by
  dsimp only [fullTailBudget]
  have h1 : 0 < fullAlpha k := fullAlpha_pos k
  have h2 : 0 < Real.sin (fullAlpha k / 2) := sin_fullAlpha_half_pos k
  have h3 : 0 < fullA k := fullA_pos k
  have h4 : 0 < (2 * (fullC k * γ ^ 2)) ^ (fullEps k) :=
    Real.rpow_pos_of_pos (by have := fullC_pos k; positivity) _
  positivity

private def fullGammaPair : ℕ → ℝ × ℝ
  | 0 =>
      let g0 := max (max 2 (4 * fullC 0)) ((fullA 0 / (1 / 2)) ^ (1 / fullEps 0))
      (g0, min (1 / 2) (fullTailBudget 0 g0))
  | k + 1 =>
      let prev := fullGammaPair k
      let gk := max (max (prev.1 ^ 2 + 2) (4 * fullC (k + 1)))
        ((fullA (k + 1) / (prev.2 / 2)) ^ (1 / fullEps (k + 1)))
      (gk, min (prev.2 / 2) (fullTailBudget (k + 1) gk))

private def fullGamma (k : ℕ) : ℝ := (fullGammaPair k).1

private def fullD (k : ℕ) : ℝ := (fullGammaPair k).2

private def fullR (k : ℕ) : ℝ := fullC k * (fullGamma k) ^ 2

private lemma fullGamma_ge_four_C (k : ℕ) : 4 * fullC k ≤ fullGamma k := by
  cases k with
  | zero => exact (le_max_right _ _).trans (le_max_left _ _)
  | succ k => exact (le_max_right _ _).trans (le_max_left _ _)

private lemma fullGamma_ge_sixteen (k : ℕ) : 16 ≤ fullGamma k := by
  linarith [fullGamma_ge_four_C k, fullC_ge_four k]

private lemma fullGamma_pos (k : ℕ) : 0 < fullGamma k := by linarith [fullGamma_ge_sixteen k]

private lemma fullGamma_succ_ge (k : ℕ) : (fullGamma k) ^ 2 + 2 ≤ fullGamma (k + 1) :=
  (le_max_left _ _).trans (le_max_left _ _)

private lemma fullD_pos (k : ℕ) : 0 < fullD k := by
  induction k with
  | zero =>
      dsimp only [fullD, fullGammaPair]
      refine lt_min (by norm_num) (fullTailBudget_pos 0 ?_)
      exact lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  | succ k ih =>
      dsimp only [fullD, fullGammaPair]
      refine lt_min (half_pos ih) (fullTailBudget_pos (k + 1) ?_)
      have h : (0 : ℝ) < 4 * fullC (k + 1) := by linarith [fullC_pos (k + 1)]
      exact h.trans_le ((le_max_right _ _).trans (le_max_left _ _))

private lemma fullD_le_pow (k : ℕ) : fullD k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero =>
      dsimp only [fullD, fullGammaPair]
      rw [zero_add, pow_one]
      exact min_le_left (1 / 2 : ℝ) _
  | succ k ih =>
      have h : fullD (k + 1) ≤ fullD k / 2 := min_le_left _ _
      rw [pow_succ']
      linarith

private lemma fullD_add_le_budget (m j : ℕ) :
    fullD (m + j) ≤ (1 / 2 : ℝ) ^ j * fullTailBudget m (fullGamma m) := by
  induction j with
  | zero =>
      simp only [add_zero, pow_zero, one_mul]
      cases m with
      | zero => exact min_le_right _ _
      | succ m => exact min_le_right _ _
  | succ j ih =>
      have h : fullD (m + j + 1) ≤ fullD (m + j) / 2 := min_le_left _ _
      rw [show m + (j + 1) = m + j + 1 by omega, pow_succ']
      linarith

private lemma div_rpow_le_of_ge_rpow {a B ε : ℝ} (γ : ℝ) (ha : 0 < a) (hB : 0 < B) (hε : 0 < ε)
    (hγ : (a / B) ^ (1 / ε) ≤ γ) : a / γ ^ ε ≤ B := by
  have hab_pos : 0 < a / B := div_pos ha hB
  have h1 : a / B ≤ γ ^ ε := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hab_pos.le _) hγ hε.le
    rw [← Real.rpow_mul hab_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
    exact hpow
  have hγ_pos : 0 < γ := (Real.rpow_pos_of_pos hab_pos _).trans_le hγ
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hγ_pos ε)]
  have h2 := mul_le_mul_of_nonneg_left h1 hB.le
  rwa [mul_div_cancel₀ _ hB.ne'] at h2

private lemma fullA_div_gamma_le_pow (k : ℕ) :
    fullA k / (fullGamma k) ^ (fullEps k) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  cases k with
  | zero =>
      rw [zero_add, pow_one]
      exact div_rpow_le_of_ge_rpow (fullGamma 0) (fullA_pos 0) (by norm_num : (0 : ℝ) < 1 / 2)
        (fullEps_pos 0) (le_max_right _ _)
  | succ k =>
      have h := div_rpow_le_of_ge_rpow (fullGamma (k + 1)) (fullA_pos (k + 1))
        (half_pos (fullD_pos k)) (fullEps_pos (k + 1)) (le_max_right _ _)
      have hD := fullD_le_pow k
      rw [pow_succ']
      linarith

private lemma fullA_div_gamma_tail (m j : ℕ) :
    fullA (m + 1 + j) / (fullGamma (m + 1 + j)) ^ (fullEps (m + 1 + j)) ≤
      (1 / 2 : ℝ) ^ (j + 1) * fullTailBudget m (fullGamma m) := by
  have heq : m + 1 + j = (m + j) + 1 := by omega
  rw [heq]
  have h := div_rpow_le_of_ge_rpow (fullGamma (m + j + 1)) (fullA_pos (m + j + 1))
    (half_pos (fullD_pos (m + j))) (fullEps_pos (m + j + 1)) (le_max_right _ _)
  have hD := fullD_add_le_budget m j
  rw [pow_succ']
  linarith

private lemma fullPrefix_bound (k : ℕ) :
    ∑ l ∈ Finset.range k, fullA l / (fullGamma k) ^ (fullEps l) ≤
      (fullAlpha k / 16) * fullA k / (2 * fullR k) ^ (fullEps k) := by
  have hγ_ge1 : 1 ≤ fullGamma k := by linarith [fullGamma_ge_sixteen k]
  have hγ_pos : 0 < fullGamma k := fullGamma_pos k
  have hC_pos : 0 < fullC k := fullC_pos k
  have hterm : ∀ l ∈ Finset.range k,
      fullA l / (fullGamma k) ^ (fullEps l) ≤
        fullA l / (fullGamma k) ^ (2 * fullEps k) := by
    intro l hl
    have hlk : l < k := Finset.mem_range.mp hl
    exact div_le_div_of_nonneg_left (fullA_pos l).le
      (Real.rpow_pos_of_pos hγ_pos _)
      (Real.rpow_le_rpow_of_exponent_le hγ_ge1 (two_mul_fullEps_le hlk))
  have hsum_le : ∑ l ∈ Finset.range k, fullA l / (fullGamma k) ^ (fullEps l) ≤
      (∑ l ∈ Finset.range k, fullA l) / (fullGamma k) ^ (2 * fullEps k) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hterm
  have hprod : (2 * fullC k) ^ (fullEps k) * (fullGamma k) ^ (2 * fullEps k) =
      (2 * fullR k) ^ (fullEps k) := by
    dsimp only [fullR]
    have hsq : (fullGamma k) ^ (2 * fullEps k) = ((fullGamma k) ^ 2) ^ (fullEps k) := by
      rw [Real.rpow_mul hγ_pos.le, Real.rpow_two]
    rw [hsq, ← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  calc ∑ l ∈ Finset.range k, fullA l / (fullGamma k) ^ (fullEps l)
      ≤ (∑ l ∈ Finset.range k, fullA l) / (fullGamma k) ^ (2 * fullEps k) := hsum_le
    _ ≤ ((fullAlpha k / 16) * fullA k / (2 * fullC k) ^ (fullEps k)) /
          (fullGamma k) ^ (2 * fullEps k) :=
        div_le_div_of_nonneg_right (sum_fullA_le k) (Real.rpow_nonneg hγ_pos.le _)
    _ = (fullAlpha k / 16) * fullA k / (2 * fullR k) ^ (fullEps k) := by
        rw [div_div, hprod]

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  have h := summable_geometric_two
  exact (h.mul_left (1 / 2)).congr fun k ↦ by rw [pow_succ']

private lemma tsum_half_pow_succ : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have h : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    funext fun k ↦ pow_succ' _ _
  rw [h, tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma fullTail_bound (k : ℕ) :
    ∑' j : ℕ, fullA (k + 1 + j) / (fullGamma (k + 1 + j)) ^ (fullEps (k + 1 + j)) ≤
      (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) * fullA k / (2 * fullR k) ^ (fullEps k) := by
  have hs1 : Summable (fun j : ℕ ↦
      fullA (k + 1 + j) / (fullGamma (k + 1 + j)) ^ (fullEps (k + 1 + j))) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ fullA_div_gamma_tail k j)
      (summable_half_pow_succ.mul_right _)
    exact div_nonneg (fullA_pos _).le (Real.rpow_nonneg (fullGamma_pos _).le _)
  calc ∑' j : ℕ, fullA (k + 1 + j) / (fullGamma (k + 1 + j)) ^ (fullEps (k + 1 + j))
      ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * fullTailBudget k (fullGamma k) :=
        hs1.tsum_le_tsum (fun j ↦ fullA_div_gamma_tail k j) (summable_half_pow_succ.mul_right _)
    _ = (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) * fullTailBudget k (fullGamma k) := tsum_mul_right
    _ = fullTailBudget k (fullGamma k) := by rw [tsum_half_pow_succ, one_mul]
    _ = (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) * fullA k / (2 * fullR k) ^ (fullEps k) :=
        rfl

private def fullTerm (k : ℕ) (z : ℂ) : ℂ :=
  (fullA k : ℂ) * Complex.exp ((fullTheta k : ℂ) * I) /
    (z + (fullGamma k : ℂ) * I) ^ (fullEps k : ℂ)

private def fullP (z : ℂ) : ℂ :=
  ∑' k : ℕ, fullTerm k z

private def fullMap (z : ℂ) : ℂ :=
  z + fullP z

private lemma fullTerm_shift_im_gt (k : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    fullGamma k < (z + (fullGamma k : ℂ) * I).im := by
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, I_im, mul_one]
  linarith [show 0 < z.im from hz]

private lemma fullTerm_shift_ne_zero (k : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    z + (fullGamma k : ℂ) * I ≠ 0 := fun h0 ↦ by
  have h := fullTerm_shift_im_gt k hz
  rw [h0, zero_im] at h
  linarith [fullGamma_pos k]

private lemma fullTerm_norm_eq (k : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖fullTerm k z‖ = fullA k / ‖z + (fullGamma k : ℂ) * I‖ ^ (fullEps k) :=
  polar_div_cpow_norm (fullA_pos k).le (fullTerm_shift_ne_zero k hz)

private lemma fullTerm_norm_le_gamma (k : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖fullTerm k z‖ ≤ fullA k / (fullGamma k) ^ (fullEps k) := by
  rw [fullTerm_norm_eq k hz]
  have hge : fullGamma k ≤ ‖z + (fullGamma k : ℂ) * I‖ :=
    (fullTerm_shift_im_gt k hz).le.trans ((le_abs_self _).trans (abs_im_le_norm _))
  exact div_le_div_of_nonneg_left (fullA_pos k).le
    (Real.rpow_pos_of_pos (fullGamma_pos k) _)
    (Real.rpow_le_rpow (fullGamma_pos k).le hge (fullEps_pos k).le)

private lemma fullTerm_norm_le_pow (k : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖fullTerm k z‖ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
  (fullTerm_norm_le_gamma k hz).trans (fullA_div_gamma_le_pow k)

private lemma summable_fullTerm_norm {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Summable (fun k ↦ ‖fullTerm k z‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ fullTerm_norm_le_pow k hz)
    summable_half_pow_succ

private lemma summable_fullTerm {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Summable (fun k ↦ fullTerm k z) :=
  (summable_fullTerm_norm hz).of_norm

private lemma fullTerm_eps_arg_bounds (k : ℕ) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 < fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I) ∧
      fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I) < fullAlpha k / 2 := by
  have hu_im : 0 < (z + (fullGamma k : ℂ) * I).im :=
    (fullGamma_pos k).trans (fullTerm_shift_im_gt k hz)
  have harg := arg_mem_Ioo_of_im_pos hu_im
  refine ⟨mul_pos (fullEps_pos k) harg.1, ?_⟩
  calc fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I)
      < fullEps k * Real.pi := mul_lt_mul_of_pos_left harg.2 (fullEps_pos k)
    _ = fullAlpha k / 2 := by rw [mul_comm, pi_mul_fullEps]

private lemma fullTerm_im_bounds (k : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Real.sin (fullAlpha k / 2) * ‖fullTerm k z‖ ≤ (fullTerm k z).im ∧
      (fullTerm k z).im ≤ fullAlpha k * ‖fullTerm k z‖ := by
  have hu_ne := fullTerm_shift_ne_zero k hz
  obtain ⟨heps_arg_pos, heps_arg_lt⟩ := fullTerm_eps_arg_bounds k hz
  rw [fullTerm_norm_eq k hz, fullTerm, polar_div_cpow_im hu_ne]
  have hnorm_nn : 0 ≤ fullA k / ‖z + (fullGamma k : ℂ) * I‖ ^ (fullEps k) :=
    div_nonneg (fullA_pos k).le (Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hev : Even k
  · have hθ : fullTheta k = fullAlpha k := by simp [fullTheta, hev]
    rw [hθ]
    have hlow : fullAlpha k / 2 ≤
        fullAlpha k - fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I) :=
      by linarith
    have hhi : fullAlpha k - fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I) ≤ fullAlpha k :=
      by linarith
    have hsin_low : Real.sin (fullAlpha k / 2) ≤
        Real.sin (fullAlpha k - fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [fullAlpha_pos k, Real.pi_pos])
        (by linarith [fullAlpha_le k, Real.two_le_pi]) hlow
    have hsin_hi : Real.sin (fullAlpha k - fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I)) ≤
        fullAlpha k :=
      (Real.sin_le (by linarith [fullAlpha_pos k])).trans hhi
    exact ⟨by nlinarith, by nlinarith⟩
  · have hθ : fullTheta k = Real.pi - fullAlpha k / 2 := by simp [fullTheta, hev]
    rw [hθ]
    set φ := fullAlpha k / 2 + fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I)
    have hrew : Real.pi - fullAlpha k / 2 - fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I) =
        Real.pi - φ := by dsimp only [φ]; ring
    rw [hrew, Real.sin_pi_sub]
    have hlow : fullAlpha k / 2 ≤ φ := by dsimp only [φ]; linarith
    have hhi : φ ≤ fullAlpha k := by dsimp only [φ]; linarith
    have hsin_low : Real.sin (fullAlpha k / 2) ≤ Real.sin φ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [fullAlpha_pos k, Real.pi_pos])
        (by linarith [fullAlpha_le k, Real.two_le_pi]) hlow
    have hsin_hi : Real.sin φ ≤ fullAlpha k :=
      (Real.sin_le (by linarith [fullAlpha_pos k])).trans hhi
    exact ⟨by nlinarith, by nlinarith⟩

private lemma fullTerm_re_even (k : ℕ) (hev : Even k) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (1 / 2 : ℝ) * ‖fullTerm k z‖ ≤ (fullTerm k z).re := by
  have hu_ne := fullTerm_shift_ne_zero k hz
  obtain ⟨heps_arg_pos, heps_arg_lt⟩ := fullTerm_eps_arg_bounds k hz
  rw [fullTerm_norm_eq k hz, fullTerm, polar_div_cpow_re hu_ne]
  have hnorm_nn : 0 ≤ fullA k / ‖z + (fullGamma k : ℂ) * I‖ ^ (fullEps k) :=
    div_nonneg (fullA_pos k).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hθ : fullTheta k = fullAlpha k := by simp [fullTheta, hev]
  rw [hθ]
  have hcos : 1 / 2 ≤
      Real.cos (fullAlpha k - fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I)) :=
    (cos_fullAlpha_ge_half k).trans (Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [fullAlpha_pos k], by linarith [fullAlpha_le k, Real.two_le_pi]⟩
      ⟨(fullAlpha_pos k).le, by linarith [fullAlpha_le k, Real.two_le_pi]⟩
      (by linarith))
  nlinarith

private lemma fullTerm_re_odd (k : ℕ) (hodd : ¬ Even k) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (fullTerm k z).re ≤ -(1 / 2 : ℝ) * ‖fullTerm k z‖ := by
  have hu_ne := fullTerm_shift_ne_zero k hz
  obtain ⟨heps_arg_pos, heps_arg_lt⟩ := fullTerm_eps_arg_bounds k hz
  rw [fullTerm_norm_eq k hz, fullTerm, polar_div_cpow_re hu_ne]
  have hnorm_nn : 0 ≤ fullA k / ‖z + (fullGamma k : ℂ) * I‖ ^ (fullEps k) :=
    div_nonneg (fullA_pos k).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hθ : fullTheta k = Real.pi - fullAlpha k / 2 := by simp [fullTheta, hodd]
  rw [hθ]
  set φ := fullAlpha k / 2 + fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I)
  have hrew : Real.pi - fullAlpha k / 2 - fullEps k * Complex.arg (z + (fullGamma k : ℂ) * I) =
      Real.pi - φ := by dsimp only [φ]; ring
  rw [hrew, Real.cos_pi_sub]
  have hcos : 1 / 2 ≤ Real.cos φ :=
    (cos_fullAlpha_ge_half k).trans (Real.strictAntiOn_cos.antitoneOn
      ⟨by dsimp only [φ]; linarith [fullAlpha_pos k],
        by dsimp only [φ]; linarith [fullAlpha_le k, Real.two_le_pi]⟩
      ⟨(fullAlpha_pos k).le, by linarith [fullAlpha_le k, Real.two_le_pi]⟩
      (by dsimp only [φ]; linarith))
  nlinarith

private lemma fullP_diff : DifferentiableOn ℂ fullP UpperHalfPlane.upperHalfPlaneSet := by
  have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (fullTerm k) UpperHalfPlane.upperHalfPlaneSet := by
    intro k
    refine (differentiableOn_const _).div ?_ ?_
    · intro z hz
      have hmem : z + (fullGamma k : ℂ) * I ∈ Complex.slitPlane :=
        Or.inr ((fullGamma_pos k).trans (fullTerm_shift_im_gt k hz)).ne'
      exact ((differentiableAt_id.add (differentiableAt_const _)).cpow_const
        hmem).differentiableWithinAt
    · intro z hz
      rw [Complex.cpow_def_of_ne_zero (fullTerm_shift_ne_zero k hz)]
      exact Complex.exp_ne_zero _
  have hpart_diff : ∀ N : ℕ, DifferentiableOn ℂ (fun z ↦ ∑ k ∈ Finset.range N, fullTerm k z)
      UpperHalfPlane.upperHalfPlaneSet := fun N ↦
    DifferentiableOn.fun_sum fun k _ ↦ hterm_diff k
  have hunif : TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, fullTerm k z) fullP atTop
      UpperHalfPlane.upperHalfPlaneSet := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1)) atTop (𝓝 0) := by
      have h := tendsto_tsum_compl_atTop_zero (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1))
      have heq : (fun N : ℕ ↦ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1)) =
          fun N : ℕ ↦ (1 / 2 : ℝ) ^ N := by
        ext N
        have h1 : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + N + 1)) =
            fun j : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (j + 1) := by
          ext j; rw [← pow_add]; congr 1; omega
        rw [h1, tsum_mul_left, tsum_half_pow_succ, mul_one]
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev := Metric.tendsto_nhds.mp htail_lim ε hε
    filter_upwards [hev] with N hN z hz
    have hsplit := (summable_fullTerm hz).sum_add_tsum_nat_add N
    have hsub : fullP z - ∑ k ∈ Finset.range N, fullTerm k z =
        ∑' j : ℕ, fullTerm (j + N) z := by
      dsimp only [fullP]; linear_combination hsplit.symm
    rw [dist_eq_norm, hsub]
    have hnorm_sum : Summable (fun j : ℕ ↦ ‖fullTerm (j + N) z‖) :=
      (summable_fullTerm_norm hz).comp_injective (add_left_injective N)
    have hbound : ‖∑' j : ℕ, fullTerm (j + N) z‖ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1) := by
      calc ‖∑' j : ℕ, fullTerm (j + N) z‖
          ≤ ∑' j : ℕ, ‖fullTerm (j + N) z‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1) :=
            hnorm_sum.tsum_le_tsum (fun j ↦ fullTerm_norm_le_pow (j + N) hz)
              (summable_half_pow_succ.comp_injective (add_left_injective N))
    have hN' : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + N + 1) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hN
      exact hN
    exact hbound.trans_lt hN'
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hpart_diff)
    UpperHalfPlane.isOpen_upperHalfPlaneSet

private lemma fullP_im_eq {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (fullP z).im = ∑' k : ℕ, (fullTerm k z).im := by
  simpa [fullP] using Complex.imCLM.map_tsum (summable_fullTerm hz)

private lemma fullP_re_eq {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (fullP z).re = ∑' k : ℕ, (fullTerm k z).re := by
  simpa [fullP] using Complex.reCLM.map_tsum (summable_fullTerm hz)

private lemma fullP_im_ge_term (k : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (fullTerm k z).im ≤ (fullP z).im := by
  rw [fullP_im_eq hz]
  have hs : Summable (fun l ↦ (fullTerm l z).im) :=
    (Complex.imCLM.summable (summable_fullTerm hz))
  have hnn : ∀ l, 0 ≤ (fullTerm l z).im := fun l ↦
    le_trans (mul_nonneg (sin_fullAlpha_half_pos l).le (norm_nonneg _))
      (fullTerm_im_bounds l hz).1
  exact hs.le_tsum k fun l _ ↦ hnn l

private lemma fullP_im_pos {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 < (fullP z).im := by
  have h0 := (fullTerm_im_bounds 0 hz).1
  have hnorm_pos : 0 < ‖fullTerm 0 z‖ := by
    rw [fullTerm_norm_eq 0 hz]
    exact div_pos (fullA_pos 0)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (fullTerm_shift_ne_zero 0 hz)) _)
  exact (mul_pos (sin_fullAlpha_half_pos 0) hnorm_pos).trans_le (h0.trans (fullP_im_ge_term 0 hz))

private lemma fullP_norm_le_one {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖fullP z‖ ≤ 1 := by
  calc ‖fullP z‖ ≤ ∑' k : ℕ, ‖fullTerm k z‖ := norm_tsum_le_tsum_norm (summable_fullTerm_norm hz)
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
        (summable_fullTerm_norm hz).tsum_le_tsum (fun k ↦ fullTerm_norm_le_pow k hz)
          summable_half_pow_succ
    _ = 1 := tsum_half_pow_succ

private lemma fullTerm_norm_ge_on_ball (k : ℕ) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (hball : ‖z‖ ≤ fullR k) :
    fullA k / (2 * fullR k) ^ (fullEps k) ≤ ‖fullTerm k z‖ := by
  rw [fullTerm_norm_eq k hz]
  have hR_ge : fullGamma k ≤ fullR k := by
    dsimp only [fullR]
    have hC := fullC_ge_four k
    have hγ := fullGamma_ge_sixteen k
    nlinarith
  have hnorm_le : ‖z + (fullGamma k : ℂ) * I‖ ≤ 2 * fullR k := by
    calc ‖z + (fullGamma k : ℂ) * I‖ ≤ ‖z‖ + ‖(fullGamma k : ℂ) * I‖ := norm_add_le _ _
      _ = ‖z‖ + fullGamma k := by
          rw [norm_mul, Complex.norm_real, norm_I, mul_one,
            Real.norm_of_nonneg (fullGamma_pos k).le]
      _ ≤ fullR k + fullR k := add_le_add hball hR_ge
      _ = 2 * fullR k := by ring
  exact div_le_div_of_nonneg_left (fullA_pos k).le
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (fullTerm_shift_ne_zero k hz)) _)
    (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (fullEps_pos k).le)

private lemma fullP_abs_re_le_on_ball (k : ℕ) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (hball : ‖z‖ ≤ fullR k) :
    |(fullP z).re| ≤ (2 / Real.sin (fullAlpha k / 2)) * (fullP z).im := by
  have hsn : Summable (fun l ↦ ‖fullTerm l z‖) := summable_fullTerm_norm hz
  have hsplit := hsn.sum_add_tsum_nat_add (k + 1)
  have hsin_pos : 0 < Real.sin (fullAlpha k / 2) := sin_fullAlpha_half_pos k
  have hpref : ∑ l ∈ Finset.range (k + 1), ‖fullTerm l z‖ ≤
      (1 / Real.sin (fullAlpha k / 2)) * (fullP z).im := by
    have h1 : Real.sin (fullAlpha k / 2) * ∑ l ∈ Finset.range (k + 1), ‖fullTerm l z‖ ≤
        ∑ l ∈ Finset.range (k + 1), (fullTerm l z).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact (mul_le_mul_of_nonneg_right (sin_fullAlpha_half_anti hlk) (norm_nonneg _)).trans
        (fullTerm_im_bounds l hz).1
    have h2 : ∑ l ∈ Finset.range (k + 1), (fullTerm l z).im ≤ (fullP z).im := by
      rw [fullP_im_eq hz]
      have hs := Complex.imCLM.summable (summable_fullTerm hz)
      have hnn : ∀ l, 0 ≤ (fullTerm l z).im := fun l ↦
        le_trans (mul_nonneg (sin_fullAlpha_half_pos l).le (norm_nonneg _))
          (fullTerm_im_bounds l hz).1
      exact hs.sum_le_tsum (Finset.range (k + 1)) fun l _ ↦ hnn l
    rw [one_div_mul_eq_div, le_div_iff₀ hsin_pos, mul_comm]
    exact h1.trans h2
  have htail : ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖ ≤
      (1 / Real.sin (fullAlpha k / 2)) * (fullP z).im := by
    have hsj : Summable (fun j : ℕ ↦ ‖fullTerm (j + (k + 1)) z‖) :=
      hsn.comp_injective (add_left_injective (k + 1))
    have hsg : Summable (fun j : ℕ ↦
        fullA (k + 1 + j) / (fullGamma (k + 1 + j)) ^ (fullEps (k + 1 + j))) :=
      Summable.of_nonneg_of_le
        (fun j ↦ div_nonneg (fullA_pos _).le (Real.rpow_nonneg (fullGamma_pos _).le _))
        (fun j ↦ fullA_div_gamma_tail k j) (summable_half_pow_succ.mul_right _)
    have hle1 : ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖ ≤
        ∑' j : ℕ, fullA (k + 1 + j) / (fullGamma (k + 1 + j)) ^ (fullEps (k + 1 + j)) := by
      refine hsj.tsum_le_tsum (fun j ↦ ?_) hsg
      rw [show j + (k + 1) = k + 1 + j by omega]
      exact fullTerm_norm_le_gamma (k + 1 + j) hz
    have hle2 : ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖ ≤
        (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) * ‖fullTerm k z‖ := by
      calc ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖
          ≤ (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) * fullA k /
              (2 * fullR k) ^ (fullEps k) := hle1.trans (fullTail_bound k)
        _ = (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) *
              (fullA k / (2 * fullR k) ^ (fullEps k)) := by ring
        _ ≤ (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) * ‖fullTerm k z‖ :=
            mul_le_mul_of_nonneg_left (fullTerm_norm_ge_on_ball k hz hball)
              (mul_nonneg (by linarith [fullAlpha_pos k]) hsin_pos.le)
    have hle3 : ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖ ≤ (fullP z).im := by
      have hα16 : fullAlpha k / 16 ≤ 1 := by linarith [fullAlpha_le k]
      have hprod_nn : 0 ≤ Real.sin (fullAlpha k / 2) * ‖fullTerm k z‖ :=
        mul_nonneg hsin_pos.le (norm_nonneg _)
      calc ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖
          ≤ (fullAlpha k / 16) * (Real.sin (fullAlpha k / 2) * ‖fullTerm k z‖) := by
            linarith [hle2]
        _ ≤ 1 * (Real.sin (fullAlpha k / 2) * ‖fullTerm k z‖) :=
            mul_le_mul_of_nonneg_right hα16 hprod_nn
        _ = Real.sin (fullAlpha k / 2) * ‖fullTerm k z‖ := one_mul _
        _ ≤ (fullTerm k z).im := (fullTerm_im_bounds k hz).1
        _ ≤ (fullP z).im := fullP_im_ge_term k hz
    have hinv_ge : 1 ≤ 1 / Real.sin (fullAlpha k / 2) := by
      rw [le_div_iff₀ hsin_pos, one_mul]; exact sin_fullAlpha_half_le_one k
    have him_nn : 0 ≤ (fullP z).im := (fullP_im_pos hz).le
    calc ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖
        ≤ 1 * (fullP z).im := by linarith [hle3]
      _ ≤ (1 / Real.sin (fullAlpha k / 2)) * (fullP z).im :=
          mul_le_mul_of_nonneg_right hinv_ge him_nn
  calc |(fullP z).re| ≤ ‖fullP z‖ := abs_re_le_norm (fullP z)
    _ ≤ ∑' l : ℕ, ‖fullTerm l z‖ := norm_tsum_le_tsum_norm hsn
    _ = (∑ l ∈ Finset.range (k + 1), ‖fullTerm l z‖) +
          ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖ := hsplit.symm
    _ ≤ (1 / Real.sin (fullAlpha k / 2)) * (fullP z).im +
          (1 / Real.sin (fullAlpha k / 2)) * (fullP z).im := add_le_add hpref htail
    _ = (2 / Real.sin (fullAlpha k / 2)) * (fullP z).im := by ring

private lemma fullP_dominant_step (k : ℕ) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hy : fullGamma k ≤ z.im) (hball : ‖z‖ ≤ fullR k) :
    (fullP z).im ≤ 2 * fullAlpha k * ‖fullTerm k z‖ ∧
      (Even k → (1 / 4 : ℝ) * ‖fullTerm k z‖ ≤ (fullP z).re) ∧
      (¬ Even k → (fullP z).re ≤ -(1 / 4 : ℝ) * ‖fullTerm k z‖) := by
  have hs := summable_fullTerm hz
  have hsn := summable_fullTerm_norm hz
  have hsplit : fullP z = (∑ l ∈ Finset.range k, fullTerm l z) + fullTerm k z +
      ∑' j : ℕ, fullTerm (j + (k + 1)) z := by
    dsimp only [fullP]
    rw [← hs.sum_add_tsum_nat_add (k + 1), Finset.sum_range_succ]
  set E : ℂ := (∑ l ∈ Finset.range k, fullTerm l z) + ∑' j : ℕ, fullTerm (j + (k + 1)) z
  have hP_eq : fullP z = fullTerm k z + E := by rw [hsplit]; dsimp only [E]; ring
  have hpk_ge := fullTerm_norm_ge_on_ball k hz hball
  have hpref_err : ‖∑ l ∈ Finset.range k, fullTerm l z‖ ≤
      (fullAlpha k / 16) * ‖fullTerm k z‖ := by
    calc ‖∑ l ∈ Finset.range k, fullTerm l z‖
        ≤ ∑ l ∈ Finset.range k, ‖fullTerm l z‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range k, fullA l / (fullGamma k) ^ (fullEps l) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [fullTerm_norm_eq l hz]
          have hnorm_ge : fullGamma k ≤ ‖z + (fullGamma l : ℂ) * I‖ := by
            have him_ge : fullGamma k ≤ (z + (fullGamma l : ℂ) * I).im := by
              simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, I_im, mul_one]
              linarith [fullGamma_pos l]
            exact him_ge.trans ((le_abs_self _).trans (abs_im_le_norm _))
          exact div_le_div_of_nonneg_left (fullA_pos l).le
            (Real.rpow_pos_of_pos (fullGamma_pos k) _)
            (Real.rpow_le_rpow (fullGamma_pos k).le hnorm_ge (fullEps_pos l).le)
      _ ≤ (fullAlpha k / 16) * fullA k / (2 * fullR k) ^ (fullEps k) := fullPrefix_bound k
      _ = (fullAlpha k / 16) * (fullA k / (2 * fullR k) ^ (fullEps k)) := by ring
      _ ≤ (fullAlpha k / 16) * ‖fullTerm k z‖ :=
          mul_le_mul_of_nonneg_left hpk_ge (by linarith [fullAlpha_pos k])
  have htail_err : ‖∑' j : ℕ, fullTerm (j + (k + 1)) z‖ ≤
      (fullAlpha k / 16) * ‖fullTerm k z‖ := by
    have hsj : Summable (fun j : ℕ ↦ ‖fullTerm (j + (k + 1)) z‖) :=
      hsn.comp_injective (add_left_injective (k + 1))
    have hsg : Summable (fun j : ℕ ↦
        fullA (k + 1 + j) / (fullGamma (k + 1 + j)) ^ (fullEps (k + 1 + j))) :=
      Summable.of_nonneg_of_le
        (fun j ↦ div_nonneg (fullA_pos _).le (Real.rpow_nonneg (fullGamma_pos _).le _))
        (fun j ↦ fullA_div_gamma_tail k j) (summable_half_pow_succ.mul_right _)
    calc ‖∑' j : ℕ, fullTerm (j + (k + 1)) z‖
        ≤ ∑' j : ℕ, ‖fullTerm (j + (k + 1)) z‖ := norm_tsum_le_tsum_norm hsj
      _ ≤ ∑' j : ℕ, fullA (k + 1 + j) / (fullGamma (k + 1 + j)) ^ (fullEps (k + 1 + j)) := by
          refine hsj.tsum_le_tsum (fun j ↦ ?_) hsg
          rw [show j + (k + 1) = k + 1 + j by omega]
          exact fullTerm_norm_le_gamma (k + 1 + j) hz
      _ ≤ (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) * fullA k /
            (2 * fullR k) ^ (fullEps k) := fullTail_bound k
      _ = (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) *
            (fullA k / (2 * fullR k) ^ (fullEps k)) := by ring
      _ ≤ (fullAlpha k / 16) * 1 * ‖fullTerm k z‖ := by
          have h1 : (fullAlpha k / 16) * Real.sin (fullAlpha k / 2) ≤ (fullAlpha k / 16) * 1 :=
            mul_le_mul_of_nonneg_left (sin_fullAlpha_half_le_one k) (by linarith [fullAlpha_pos k])
          have h2nn : 0 ≤ fullA k / (2 * fullR k) ^ (fullEps k) := by
            dsimp only [fullR]
            exact div_nonneg (fullA_pos k).le
              (Real.rpow_nonneg (mul_nonneg (by norm_num)
                (mul_nonneg (fullC_pos k).le (sq_nonneg _))) _)
          exact mul_le_mul h1 hpk_ge h2nn (by linarith [fullAlpha_pos k])
      _ = (fullAlpha k / 16) * ‖fullTerm k z‖ := by ring
  have hE_norm : ‖E‖ ≤ (fullAlpha k / 8) * ‖fullTerm k z‖ := by
    have htri := norm_add_le (∑ l ∈ Finset.range k, fullTerm l z)
      (∑' j : ℕ, fullTerm (j + (k + 1)) z)
    linarith
  have hE_le_quarter : ‖E‖ ≤ (1 / 4 : ℝ) * ‖fullTerm k z‖ := by
    have hα8 : fullAlpha k / 8 ≤ 1 / 4 := by linarith [fullAlpha_le k]
    exact hE_norm.trans (mul_le_mul_of_nonneg_right hα8 (norm_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · rw [hP_eq, add_im]
    have h1 := (fullTerm_im_bounds k hz).2
    have h2 := ((le_abs_self _).trans (abs_im_le_norm E)).trans hE_norm
    nlinarith [fullAlpha_pos k, norm_nonneg (fullTerm k z)]
  · intro hev
    rw [hP_eq, add_re]
    have h1 := fullTerm_re_even k hev hz
    have h2 : -E.re ≤ (1 / 4 : ℝ) * ‖fullTerm k z‖ :=
      ((neg_le_abs _).trans (abs_re_le_norm E)).trans hE_le_quarter
    linarith
  · intro hodd
    rw [hP_eq, add_re]
    have h1 := fullTerm_re_odd k hodd hz
    have h2 : E.re ≤ (1 / 4 : ℝ) * ‖fullTerm k z‖ :=
      ((le_abs_self _).trans (abs_re_le_norm E)).trans hE_le_quarter
    linarith

/-- There exists an explicit parabolic self-map `f : ℍ → ℍ` of zero hyperbolic step with
Denjoy–Wolff point `∞` whose slope set is the full interval `[0, π]` for all `z ∈ ℍ`. -/
theorem exists_parabolic_zeroStep_slopeSet_full :
    ∃ f : ℂ → ℂ, HasDenjoyWolffInfty f ∧ IsUHPParabolic f ∧ IsZeroHyperbolicStep f ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, slopeSet f z = Icc (0 : ℝ) Real.pi := by
  have hself : IsUHPSelfMap fullMap :=
    isUHPSelfMap_iff.mpr ⟨differentiableOn_id.add fullP_diff, fun z hz ↦ by
      change 0 < (z + fullP z).im
      rw [add_im]
      linarith [show 0 < z.im from hz, fullP_im_pos hz]⟩
  have him_pos : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < (fullMap z - z).im := fun z hz ↦ by
    simpa [fullMap] using fullP_im_pos hz
  have hbdd : ∃ M : ℝ, ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, ‖fullMap z - z‖ ≤ M :=
    ⟨1, fun z hz ↦ by simpa [fullMap] using fullP_norm_le_one hz⟩
  have hpar : IsUHPParabolic fullMap := isUHPParabolic_of_bounded_im_pos hself him_pos hbdd
  have hdw : HasDenjoyWolffInfty fullMap := hasDenjoyWolffInfty_of_isUHPParabolic hpar
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
  let zn : ℕ → ℂ := fun n ↦ fullMap^[n] Complex.I
  have hzn_mem : ∀ n, zn n ∈ UpperHalfPlane.upperHalfPlaneSet := fun n ↦ hself.mapsTo.iterate n hI
  have hzn_step : ∀ n, zn (n + 1) = zn n + fullP (zn n) := fun n ↦
    Function.iterate_succ_apply' fullMap n Complex.I
  have hyn_strictMono : StrictMono (fun n ↦ (zn n).im) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [hzn_step n, add_im]
      linarith [fullP_im_pos (hzn_mem n)]
  have hyn_step_le1 : ∀ n, (zn (n + 1)).im - (zn n).im ≤ 1 := fun n ↦ by
    rw [hzn_step n, add_im, add_sub_cancel_left]
    exact ((le_abs_self _).trans (abs_im_le_norm _)).trans (fullP_norm_le_one (hzn_mem n))
  have hzn_norm_le : ∀ n : ℕ, ‖zn n‖ ≤ 1 + (n : ℝ) := by
    intro n
    induction n with
    | zero => simp [zn]
    | succ n ih =>
        rw [hzn_step n]
        have htri := norm_add_le (zn n) (fullP (zn n))
        have hp := fullP_norm_le_one (hzn_mem n)
        push_cast; linarith
  let c₀ : ℝ := Real.sin (fullAlpha 0 / 2) * fullA 0
  have hc₀_pos : 0 < c₀ := mul_pos (sin_fullAlpha_half_pos 0) (fullA_pos 0)
  have hyn_lower : ∀ n : ℕ,
      1 + 2 * c₀ * (√((n : ℝ) + 1 + fullGamma 0) - √(1 + fullGamma 0)) ≤ (zn n).im := by
    intro n
    induction n with
    | zero => simp [zn]
    | succ n ih =>
        rw [hzn_step n, add_im]
        have hnorm_u : ‖zn n + (fullGamma 0 : ℂ) * I‖ ≤ (n : ℝ) + 1 + fullGamma 0 := by
          calc ‖zn n + (fullGamma 0 : ℂ) * I‖
              ≤ ‖zn n‖ + ‖(fullGamma 0 : ℂ) * I‖ := norm_add_le _ _
            _ = ‖zn n‖ + fullGamma 0 := by
                rw [norm_mul, Complex.norm_real, norm_I, mul_one,
                  Real.norm_of_nonneg (fullGamma_pos 0).le]
            _ ≤ (n : ℝ) + 1 + fullGamma 0 := by linarith [hzn_norm_le n]
        have hbase_ge1 : 1 ≤ (n : ℝ) + 1 + fullGamma 0 := by
          linarith [fullGamma_pos 0, Nat.cast_nonneg (α := ℝ) n]
        have hrpow_le : ‖zn n + (fullGamma 0 : ℂ) * I‖ ^ (fullEps 0) ≤
            √((n : ℝ) + 1 + fullGamma 0) := by
          rw [Real.sqrt_eq_rpow]
          calc ‖zn n + (fullGamma 0 : ℂ) * I‖ ^ (fullEps 0)
              ≤ ((n : ℝ) + 1 + fullGamma 0) ^ (fullEps 0) :=
                Real.rpow_le_rpow (norm_nonneg _) hnorm_u (fullEps_pos 0).le
            _ ≤ ((n : ℝ) + 1 + fullGamma 0) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hbase_ge1 (fullEps_le_half 0)
        have hstep_ge : c₀ / √((n : ℝ) + 1 + fullGamma 0) ≤ (fullP (zn n)).im := by
          have h1 := (fullTerm_im_bounds 0 (hzn_mem n)).1.trans (fullP_im_ge_term 0 (hzn_mem n))
          rw [fullTerm_norm_eq 0 (hzn_mem n)] at h1
          have hden_pos : 0 < ‖zn n + (fullGamma 0 : ℂ) * I‖ ^ (fullEps 0) :=
            Real.rpow_pos_of_pos (norm_pos_iff.mpr (fullTerm_shift_ne_zero 0 (hzn_mem n))) _
          have hdiv := div_le_div_of_nonneg_left (fullA_pos 0).le hden_pos hrpow_le
          have hmul := mul_le_mul_of_nonneg_left hdiv (sin_fullAlpha_half_pos 0).le
          calc c₀ / √((n : ℝ) + 1 + fullGamma 0)
              = Real.sin (fullAlpha 0 / 2) * (fullA 0 / √((n : ℝ) + 1 + fullGamma 0)) := by
                dsimp only [c₀]; ring
            _ ≤ Real.sin (fullAlpha 0 / 2) *
                  (fullA 0 / ‖zn n + (fullGamma 0 : ℂ) * I‖ ^ (fullEps 0)) := hmul
            _ ≤ (fullP (zn n)).im := h1
        have hs1 : 0 < √((n : ℝ) + 1 + fullGamma 0) := Real.sqrt_pos.mpr (by linarith)
        have hs2 : √((n : ℝ) + 1 + fullGamma 0) ≤ √((n : ℝ) + 2 + fullGamma 0) :=
          Real.sqrt_le_sqrt (by linarith)
        have hsum_pos : 0 < √((n : ℝ) + 2 + fullGamma 0) + √((n : ℝ) + 1 + fullGamma 0) := by
          linarith
        have hdiff : √((n : ℝ) + 2 + fullGamma 0) - √((n : ℝ) + 1 + fullGamma 0) =
            1 / (√((n : ℝ) + 2 + fullGamma 0) + √((n : ℝ) + 1 + fullGamma 0)) := by
          rw [eq_div_iff hsum_pos.ne']
          nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 2 + fullGamma 0 by linarith),
            Real.mul_self_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 + fullGamma 0 by linarith)]
        have h2diff : 2 * c₀ * (√((n : ℝ) + 2 + fullGamma 0) - √((n : ℝ) + 1 + fullGamma 0)) ≤
            c₀ / √((n : ℝ) + 1 + fullGamma 0) := by
          rw [hdiff]
          have hle := one_div_le_one_div_of_le
            (by positivity : 0 < 2 * √((n : ℝ) + 1 + fullGamma 0))
            (by linarith : 2 * √((n : ℝ) + 1 + fullGamma 0) ≤
              √((n : ℝ) + 2 + fullGamma 0) + √((n : ℝ) + 1 + fullGamma 0))
          have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * c₀)
          have hsimp : 2 * c₀ * (1 / (2 * √((n : ℝ) + 1 + fullGamma 0))) =
              c₀ / √((n : ℝ) + 1 + fullGamma 0) := by
            field_simp [hs1.ne']
          rwa [hsimp] at hmul
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 + fullGamma 0 = (n : ℝ) + 2 + fullGamma 0 := by
          push_cast; ring
        rw [hcast]
        linarith
  have him_top : Tendsto (fun n ↦ (zn n).im) atTop atTop := by
    have hsqrt : Tendsto (fun n : ℕ ↦
        1 + 2 * c₀ * (√((n : ℝ) + 1 + fullGamma 0) - √(1 + fullGamma 0))) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1 + fullGamma 0)) atTop atTop :=
        (tendsto_atTop_atTop_of_monotone Real.sqrt_monotone (fun b ↦
          ⟨max b 0 ^ 2, by rw [Real.sqrt_sq (le_max_right b 0)]; exact le_max_left b 0⟩)).comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.add_atTop
        ((h1.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity))
    exact tendsto_atTop_mono hyn_lower hsqrt
  have h0 : IsZeroHyperbolicStep fullMap :=
    isZeroHyperbolicStep_of_exists_step_eq_zero hpar hI
      (uhpHyperbolicStep_eq_zero_of_subseq_im_atTop hself hbdd hI tendsto_id him_top)
  -- Bootstrap: whenever `(zn n).im ≤ (fullGamma k)^2`, we get `|(zn n).re|` and `‖zn n‖ ≤ fullR k`.
  have hboot : ∀ k n : ℕ, (zn n).im ≤ (fullGamma k) ^ 2 →
      |(zn n).re| ≤ (2 / Real.sin (fullAlpha k / 2)) * ((zn n).im - 1) := by
    intro k n
    induction n with
    | zero =>
        intro _
        simp [zn]
    | succ n ih =>
        intro hyn1
        have hyn : (zn n).im ≤ (fullGamma k) ^ 2 :=
          (hyn_strictMono (Nat.lt_succ_self n)).le.trans hyn1
        have hxn := ih hyn
        have hsin_pos : 0 < Real.sin (fullAlpha k / 2) := sin_fullAlpha_half_pos k
        have hinv_ge : 1 ≤ 1 / Real.sin (fullAlpha k / 2) := by
          rw [le_div_iff₀ hsin_pos, one_mul]; exact sin_fullAlpha_half_le_one k
        have hball : ‖zn n‖ ≤ fullR k := by
          have htri : ‖zn n‖ ≤ |(zn n).re| + |(zn n).im| := Complex.norm_le_abs_re_add_abs_im (zn n)
          rw [abs_of_pos (show 0 < (zn n).im from hzn_mem n)] at htri
          have h1 : (2 / Real.sin (fullAlpha k / 2)) * ((zn n).im - 1) ≤
              (2 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h2 : (zn n).im ≤ (1 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 := by
            have hnn : 0 ≤ (fullGamma k) ^ 2 := sq_nonneg _
            nlinarith
          have h3 : (3 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 ≤ fullR k := by
            dsimp only [fullR, fullC]
            have hnn : 0 ≤ (fullGamma k) ^ 2 / Real.sin (fullAlpha k / 2) := by positivity
            have h3e : (3 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 =
                3 * ((fullGamma k) ^ 2 / Real.sin (fullAlpha k / 2)) := by ring
            have h4e : (4 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 =
                4 * ((fullGamma k) ^ 2 / Real.sin (fullAlpha k / 2)) := by ring
            linarith
          have hsum_eq : (2 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 +
              (1 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 =
              (3 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 := by ring
          linarith
        have hstep := fullP_abs_re_le_on_ball k (hzn_mem n) hball
        rw [hzn_step n, add_re, add_im]
        calc |(zn n).re + (fullP (zn n)).re|
            ≤ |(zn n).re| + |(fullP (zn n)).re| := abs_add_le _ _
          _ ≤ (2 / Real.sin (fullAlpha k / 2)) * ((zn n).im - 1) +
                (2 / Real.sin (fullAlpha k / 2)) * (fullP (zn n)).im := add_le_add hxn hstep
          _ = (2 / Real.sin (fullAlpha k / 2)) * ((zn n).im + (fullP (zn n)).im - 1) := by ring
  have hboot_ball : ∀ k n : ℕ, (zn n).im ≤ (fullGamma k) ^ 2 → ‖zn n‖ ≤ fullR k := by
    intro k n hyn
    have hxn := hboot k n hyn
    have hsin_pos : 0 < Real.sin (fullAlpha k / 2) := sin_fullAlpha_half_pos k
    have hinv_ge : 1 ≤ 1 / Real.sin (fullAlpha k / 2) := by
      rw [le_div_iff₀ hsin_pos, one_mul]; exact sin_fullAlpha_half_le_one k
    have htri : ‖zn n‖ ≤ |(zn n).re| + |(zn n).im| := Complex.norm_le_abs_re_add_abs_im (zn n)
    rw [abs_of_pos (show 0 < (zn n).im from hzn_mem n)] at htri
    have h1 : (2 / Real.sin (fullAlpha k / 2)) * ((zn n).im - 1) ≤
        (2 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (zn n).im ≤ (1 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 := by
      nlinarith [sq_nonneg (fullGamma k)]
    have h3 : (3 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 ≤ fullR k := by
      dsimp only [fullR, fullC]
      have hnn : 0 ≤ (fullGamma k) ^ 2 / Real.sin (fullAlpha k / 2) := by positivity
      have h3e : (3 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 =
          3 * ((fullGamma k) ^ 2 / Real.sin (fullAlpha k / 2)) := by ring
      have h4e : (4 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 =
          4 * ((fullGamma k) ^ 2 / Real.sin (fullAlpha k / 2)) := by ring
      linarith
    have hsum_eq : (2 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 +
        (1 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 =
        (3 / Real.sin (fullAlpha k / 2)) * (fullGamma k) ^ 2 := by ring
    linarith
  -- Define stopping times `Nk k` (first index with `y ≥ γ_k`) and `Mk k` (first with `y > γ_k^2`).
  have hex_ge : ∀ B : ℝ, ∃ n : ℕ, B ≤ (zn n).im := fun B ↦
    (tendsto_atTop.mp him_top B).exists
  have hex_gt : ∀ B : ℝ, ∃ n : ℕ, B < (zn n).im := fun B ↦ by
    obtain ⟨n, hn⟩ := hex_ge (B + 1)
    exact ⟨n, by linarith⟩
  classical
  let Nk : ℕ → ℕ := fun k ↦ Nat.find (hex_ge (fullGamma k))
  let Mk : ℕ → ℕ := fun k ↦ Nat.find (hex_gt ((fullGamma k) ^ 2))
  have hNk_ge : ∀ k, fullGamma k ≤ (zn (Nk k)).im := fun k ↦ Nat.find_spec (hex_ge (fullGamma k))
  have hMk_gt : ∀ k, (fullGamma k) ^ 2 < (zn (Mk k)).im := fun k ↦
    Nat.find_spec (hex_gt ((fullGamma k) ^ 2))
  have hNk_le : ∀ k, (zn (Nk k)).im ≤ fullGamma k + 1 := by
    intro k
    have hpos : 0 < Nk k := by
      by_contra h0'
      have h0eq : Nk k = 0 := by omega
      have h := hNk_ge k
      rw [h0eq] at h
      simp only [zn, Function.iterate_zero_apply, I_im] at h
      linarith [fullGamma_ge_sixteen k]
    have hprev : (zn (Nk k - 1)).im < fullGamma k := by
      by_contra hge
      push Not at hge
      have hmin := Nat.find_min (hex_ge (fullGamma k)) (Nat.sub_lt hpos Nat.zero_lt_one)
      exact hmin hge
    have hst := hyn_step_le1 (Nk k - 1)
    rw [Nat.sub_add_cancel hpos] at hst
    linarith
  have hMk_le : ∀ k, (zn (Mk k)).im ≤ (fullGamma k) ^ 2 + 1 := by
    intro k
    have hpos : 0 < Mk k := by
      by_contra h0'
      have h0eq : Mk k = 0 := by omega
      have h := hMk_gt k
      rw [h0eq] at h
      simp only [zn, Function.iterate_zero_apply, I_im] at h
      nlinarith [fullGamma_ge_sixteen k]
    have hprev : (zn (Mk k - 1)).im ≤ (fullGamma k) ^ 2 := by
      by_contra hgt
      push Not at hgt
      have hmin := Nat.find_min (hex_gt ((fullGamma k) ^ 2)) (Nat.sub_lt hpos Nat.zero_lt_one)
      exact hmin hgt
    have hst := hyn_step_le1 (Mk k - 1)
    rw [Nat.sub_add_cancel hpos] at hst
    linarith
  have hNk_lt_Mk : ∀ k, Nk k < Mk k := by
    intro k
    have h1 : (zn (Nk k)).im < (zn (Mk k)).im := by
      have hγ := fullGamma_ge_sixteen k
      linarith [hNk_le k, hMk_gt k, show fullGamma k + 1 < (fullGamma k) ^ 2 by nlinarith]
    exact hyn_strictMono.lt_iff_lt.mp h1
  have hMk_strictMono : StrictMono Mk := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : (zn (Mk k)).im < (zn (Mk (k + 1))).im := by
      have hγ1 := fullGamma_succ_ge k
      have hγ2 := fullGamma_ge_sixteen (k + 1)
      linarith [hMk_le k, hMk_gt (k + 1),
        show fullGamma (k + 1) ≤ (fullGamma (k + 1)) ^ 2 by nlinarith]
    exact hyn_strictMono.lt_iff_lt.mp h1
  -- Telescope on `[Nk k, Mk k)`:
  have hpush_even : ∀ k, Even k →
      (1 / (16 * fullAlpha k) - 1 / 8) * (fullGamma k) ^ 2 ≤ (zn (Mk k)).re := by
    intro k hev
    have hstep_ratio : ∀ n, Nk k ≤ n → n < Mk k →
        (1 / (8 * fullAlpha k)) * ((zn (n + 1)).im - (zn n).im) ≤
          (zn (n + 1)).re - (zn n).re := by
      intro n hge hlt
      have hyn_ge : fullGamma k ≤ (zn n).im :=
        (hNk_ge k).trans (hyn_strictMono.monotone hge)
      have hyn_le : (zn n).im ≤ (fullGamma k) ^ 2 := by
        by_contra hgt
        push Not at hgt
        exact Nat.find_min (hex_gt ((fullGamma k) ^ 2)) hlt hgt
      have hdom := fullP_dominant_step k (hzn_mem n) hyn_ge (hboot_ball k n hyn_le)
      rw [hzn_step n, add_im, add_re, add_sub_cancel_left, add_sub_cancel_left]
      have hα_pos : 0 < fullAlpha k := fullAlpha_pos k
      have hmul := mul_le_mul_of_nonneg_left hdom.1
        (show 0 ≤ 1 / (8 * fullAlpha k) by positivity)
      have hsimp : 1 / (8 * fullAlpha k) * (2 * fullAlpha k * ‖fullTerm k (zn n)‖) =
          (1 / 4 : ℝ) * ‖fullTerm k (zn n)‖ := by field_simp [hα_pos.ne']; ring
      rw [hsimp] at hmul
      exact hmul.trans (hdom.2.1 hev)
    have htele : ∀ d : ℕ, Nk k + d ≤ Mk k →
        (1 / (8 * fullAlpha k)) * ((zn (Nk k + d)).im - (zn (Nk k)).im) ≤
          (zn (Nk k + d)).re - (zn (Nk k)).re := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hle
          have h1 := ih (by omega)
          have h2 := hstep_ratio (Nk k + d) (by omega) (by omega)
          rw [show Nk k + (d + 1) = (Nk k + d) + 1 by omega]
          linarith
    have hlt_Mk := hNk_lt_Mk k
    have hgain := htele (Mk k - Nk k) (Nat.add_sub_of_le hlt_Mk.le).le
    rw [Nat.add_sub_of_le hlt_Mk.le] at hgain
    have hinit : |(zn (Nk k)).re| ≤ (1 / 8 : ℝ) * (fullGamma k) ^ 2 := by
      have hyn_le : (zn (Nk k)).im ≤ (fullGamma k) ^ 2 := by
        have hγ := fullGamma_ge_sixteen k
        linarith [hNk_le k, show fullGamma k + 1 ≤ (fullGamma k) ^ 2 by nlinarith]
      have hb := hboot k (Nk k) hyn_le
      have hsin_pos : 0 < Real.sin (fullAlpha k / 2) := sin_fullAlpha_half_pos k
      have hC_le : 4 * fullC k ≤ fullGamma k := fullGamma_ge_four_C k
      have h2sin : 2 / Real.sin (fullAlpha k / 2) ≤ fullGamma k / 8 := by
        dsimp only [fullC] at hC_le
        rw [div_le_div_iff₀ hsin_pos (by norm_num : (0 : ℝ) < 8)]
        rw [mul_div_assoc'] at hC_le
        linarith [(div_le_iff₀ hsin_pos).mp hC_le]
      calc |(zn (Nk k)).re|
          ≤ (2 / Real.sin (fullAlpha k / 2)) * ((zn (Nk k)).im - 1) := hb
        _ ≤ (2 / Real.sin (fullAlpha k / 2)) * fullGamma k :=
            mul_le_mul_of_nonneg_left (by linarith [hNk_le k]) (by positivity)
        _ ≤ (fullGamma k / 8) * fullGamma k :=
            mul_le_mul_of_nonneg_right h2sin (fullGamma_pos k).le
        _ = (1 / 8 : ℝ) * (fullGamma k) ^ 2 := by ring
    have hdy : (1 / 2 : ℝ) * (fullGamma k) ^ 2 ≤ (zn (Mk k)).im - (zn (Nk k)).im := by
      have hγ := fullGamma_ge_sixteen k
      nlinarith [hMk_gt k, hNk_le k]
    have hmul_dy : (1 / (16 * fullAlpha k)) * (fullGamma k) ^ 2 ≤
        (1 / (8 * fullAlpha k)) * ((zn (Mk k)).im - (zn (Nk k)).im) := by
      have h := mul_le_mul_of_nonneg_left hdy
        (show 0 ≤ 1 / (8 * fullAlpha k) by have := fullAlpha_pos k; positivity)
      have hsimp : 1 / (8 * fullAlpha k) * ((1 / 2 : ℝ) * (fullGamma k) ^ 2) =
          1 / (16 * fullAlpha k) * (fullGamma k) ^ 2 := by ring
      rwa [hsimp] at h
    have hxN := (neg_le_abs _).trans hinit
    linarith
  have hpush_odd : ∀ k, ¬ Even k →
      (zn (Mk k)).re ≤ -(1 / (16 * fullAlpha k) - 1 / 8) * (fullGamma k) ^ 2 := by
    intro k hodd
    have hstep_ratio : ∀ n, Nk k ≤ n → n < Mk k →
        (zn (n + 1)).re - (zn n).re ≤
          -(1 / (8 * fullAlpha k)) * ((zn (n + 1)).im - (zn n).im) := by
      intro n hge hlt
      have hyn_ge : fullGamma k ≤ (zn n).im :=
        (hNk_ge k).trans (hyn_strictMono.monotone hge)
      have hyn_le : (zn n).im ≤ (fullGamma k) ^ 2 := by
        by_contra hgt
        push Not at hgt
        exact Nat.find_min (hex_gt ((fullGamma k) ^ 2)) hlt hgt
      have hdom := fullP_dominant_step k (hzn_mem n) hyn_ge (hboot_ball k n hyn_le)
      rw [hzn_step n, add_im, add_re, add_sub_cancel_left, add_sub_cancel_left]
      have hα_pos : 0 < fullAlpha k := fullAlpha_pos k
      have hmul := mul_le_mul_of_nonneg_left hdom.1
        (show 0 ≤ 1 / (8 * fullAlpha k) by positivity)
      have hsimp : 1 / (8 * fullAlpha k) * (2 * fullAlpha k * ‖fullTerm k (zn n)‖) =
          (1 / 4 : ℝ) * ‖fullTerm k (zn n)‖ := by field_simp [hα_pos.ne']; ring
      rw [hsimp] at hmul
      linarith [hdom.2.2 hodd]
    have htele : ∀ d : ℕ, Nk k + d ≤ Mk k →
        (zn (Nk k + d)).re - (zn (Nk k)).re ≤
          -(1 / (8 * fullAlpha k)) * ((zn (Nk k + d)).im - (zn (Nk k)).im) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hle
          have h1 := ih (by omega)
          have h2 := hstep_ratio (Nk k + d) (by omega) (by omega)
          rw [show Nk k + (d + 1) = (Nk k + d) + 1 by omega]
          linarith
    have hlt_Mk := hNk_lt_Mk k
    have hgain := htele (Mk k - Nk k) (Nat.add_sub_of_le hlt_Mk.le).le
    rw [Nat.add_sub_of_le hlt_Mk.le] at hgain
    have hinit : |(zn (Nk k)).re| ≤ (1 / 8 : ℝ) * (fullGamma k) ^ 2 := by
      have hyn_le : (zn (Nk k)).im ≤ (fullGamma k) ^ 2 := by
        have hγ := fullGamma_ge_sixteen k
        linarith [hNk_le k, show fullGamma k + 1 ≤ (fullGamma k) ^ 2 by nlinarith]
      have hb := hboot k (Nk k) hyn_le
      have hsin_pos : 0 < Real.sin (fullAlpha k / 2) := sin_fullAlpha_half_pos k
      have hC_le : 4 * fullC k ≤ fullGamma k := fullGamma_ge_four_C k
      have h2sin : 2 / Real.sin (fullAlpha k / 2) ≤ fullGamma k / 8 := by
        dsimp only [fullC] at hC_le
        rw [div_le_div_iff₀ hsin_pos (by norm_num : (0 : ℝ) < 8)]
        rw [mul_div_assoc'] at hC_le
        linarith [(div_le_iff₀ hsin_pos).mp hC_le]
      calc |(zn (Nk k)).re|
          ≤ (2 / Real.sin (fullAlpha k / 2)) * ((zn (Nk k)).im - 1) := hb
        _ ≤ (2 / Real.sin (fullAlpha k / 2)) * fullGamma k :=
            mul_le_mul_of_nonneg_left (by linarith [hNk_le k]) (by positivity)
        _ ≤ (fullGamma k / 8) * fullGamma k :=
            mul_le_mul_of_nonneg_right h2sin (fullGamma_pos k).le
        _ = (1 / 8 : ℝ) * (fullGamma k) ^ 2 := by ring
    have hdy : (1 / 2 : ℝ) * (fullGamma k) ^ 2 ≤ (zn (Mk k)).im - (zn (Nk k)).im := by
      have hγ := fullGamma_ge_sixteen k
      nlinarith [hMk_gt k, hNk_le k]
    have hmul_dy : (1 / (16 * fullAlpha k)) * (fullGamma k) ^ 2 ≤
        (1 / (8 * fullAlpha k)) * ((zn (Mk k)).im - (zn (Nk k)).im) := by
      have h := mul_le_mul_of_nonneg_left hdy
        (show 0 ≤ 1 / (8 * fullAlpha k) by have := fullAlpha_pos k; positivity)
      have hsimp : 1 / (8 * fullAlpha k) * ((1 / 2 : ℝ) * (fullGamma k) ^ 2) =
          1 / (16 * fullAlpha k) * (fullGamma k) ^ 2 := by ring
      rwa [hsimp] at h
    have hxN := (le_abs_self _).trans hinit
    linarith
  -- Show `0 ∈ slopeSet fullMap I` via `m ↦ Mk (2 * m)` and `π ∈ slopeSet fullMap I` via `2 * m +
  -- 1`.
  have hzero_mem : (0 : ℝ) ∈ slopeSet fullMap Complex.I := by
    rw [mem_slopeSet_iff]
    refine ⟨⟨le_rfl, Real.pi_pos.le⟩, fun m ↦ Mk (2 * m),
      hMk_strictMono.comp (strictMono_nat_of_lt_succ fun m ↦ by omega), ?_⟩
    have hupper : Tendsto (fun m : ℕ ↦ (Real.pi / 2) * (64 * fullAlpha (2 * m))) atTop (𝓝 0) := by
      have h1 := fullAlpha_tendsto_zero.comp
        ((strictMono_nat_of_lt_succ fun m : ℕ ↦ by omega :
          StrictMono (fun m ↦ 2 * m)).tendsto_atTop)
      simpa using (h1.const_mul 64).const_mul (Real.pi / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun m ↦ Complex.arg_nonneg_iff.mpr (hzn_mem (Mk (2 * m))).le) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hα_le : fullAlpha (2 * m) ≤ 1 / 32 := by
      dsimp only [fullAlpha]
      have h : (32 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 3) := by
        calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * m + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by norm_num) h
    have hα_pos : 0 < fullAlpha (2 * m) := fullAlpha_pos (2 * m)
    have hcoeff : 1 / (32 * fullAlpha (2 * m)) ≤ 1 / (16 * fullAlpha (2 * m)) - 1 / 8 := by
      have h1 : (1 / 8 : ℝ) ≤ 1 / (32 * fullAlpha (2 * m)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : 1 / (16 * fullAlpha (2 * m)) = 2 * (1 / (32 * fullAlpha (2 * m))) := by ring
      linarith
    have hγ_pos : 0 < (fullGamma (2 * m)) ^ 2 := sq_pos_of_pos (fullGamma_pos (2 * m))
    have hre_ge : (1 / (32 * fullAlpha (2 * m))) * (fullGamma (2 * m)) ^ 2 ≤
        (zn (Mk (2 * m))).re :=
      (mul_le_mul_of_nonneg_right hcoeff hγ_pos.le).trans (hpush_even (2 * m) (even_two_mul m))
    have hre_pos : 0 < (zn (Mk (2 * m))).re :=
      (mul_pos (by positivity) hγ_pos).trans_le hre_ge
    have him_le2 : (zn (Mk (2 * m))).im ≤ 2 * (fullGamma (2 * m)) ^ 2 := by
      have hγ := fullGamma_ge_sixteen (2 * m)
      nlinarith [hMk_le (2 * m)]
    have hratio : (zn (Mk (2 * m))).im / (zn (Mk (2 * m))).re ≤ 64 * fullAlpha (2 * m) := by
      rw [div_le_iff₀ hre_pos]
      have hmul : 64 * fullAlpha (2 * m) * ((1 / (32 * fullAlpha (2 * m))) *
          (fullGamma (2 * m)) ^ 2) = 2 * (fullGamma (2 * m)) ^ 2 := by
        field_simp [hα_pos.ne']; ring
      calc (zn (Mk (2 * m))).im ≤ 2 * (fullGamma (2 * m)) ^ 2 := him_le2
        _ = 64 * fullAlpha (2 * m) * ((1 / (32 * fullAlpha (2 * m))) *
              (fullGamma (2 * m)) ^ 2) := hmul.symm
        _ ≤ 64 * fullAlpha (2 * m) * (zn (Mk (2 * m))).re :=
            mul_le_mul_of_nonneg_left hre_ge (by positivity)
    exact (arg_le_pi_div_two_mul_im_div_re hre_pos (hzn_mem (Mk (2 * m)))).trans
      (mul_le_mul_of_nonneg_left hratio (by positivity))
  have hpi_mem : Real.pi ∈ slopeSet fullMap Complex.I := by
    rw [mem_slopeSet_iff]
    refine ⟨⟨Real.pi_pos.le, le_rfl⟩, fun m ↦ Mk (2 * m + 1),
      hMk_strictMono.comp (strictMono_nat_of_lt_succ fun m ↦ by omega), ?_⟩
    have hdiff : Tendsto (fun m : ℕ ↦ Real.pi - Complex.arg (zn (Mk (2 * m + 1)))) atTop (𝓝 0) := by
      have hupper : Tendsto (fun m : ℕ ↦ (Real.pi / 2) * (64 * fullAlpha (2 * m + 1)))
          atTop (𝓝 0) := by
        have h1 := fullAlpha_tendsto_zero.comp
          ((strictMono_nat_of_lt_succ fun m : ℕ ↦ by omega :
            StrictMono (fun m ↦ 2 * m + 1)).tendsto_atTop)
        simpa using (h1.const_mul 64).const_mul (Real.pi / 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun m ↦ sub_nonneg.mpr (Complex.arg_le_pi _)) ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hα_le : fullAlpha (2 * m + 1) ≤ 1 / 32 := by
        dsimp only [fullAlpha]
        have h : (32 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1 + 3) := by
          calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
            _ ≤ (2 : ℝ) ^ (2 * m + 1 + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact one_div_le_one_div_of_le (by norm_num) h
      have hα_pos : 0 < fullAlpha (2 * m + 1) := fullAlpha_pos (2 * m + 1)
      have hcoeff : 1 / (32 * fullAlpha (2 * m + 1)) ≤
          1 / (16 * fullAlpha (2 * m + 1)) - 1 / 8 := by
        have h1 : (1 / 8 : ℝ) ≤ 1 / (32 * fullAlpha (2 * m + 1)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have h2 : 1 / (16 * fullAlpha (2 * m + 1)) = 2 * (1 / (32 * fullAlpha (2 * m + 1))) := by
          ring
        linarith
      have hγ_pos : 0 < (fullGamma (2 * m + 1)) ^ 2 := sq_pos_of_pos (fullGamma_pos (2 * m + 1))
      have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
      have hneg_re_ge : (1 / (32 * fullAlpha (2 * m + 1))) * (fullGamma (2 * m + 1)) ^ 2 ≤
          -(zn (Mk (2 * m + 1))).re := by
        have h1 := hpush_odd (2 * m + 1) hodd
        have h2 := mul_le_mul_of_nonneg_right hcoeff hγ_pos.le
        linarith
      have hre_neg : (zn (Mk (2 * m + 1))).re < 0 := by
        have hpos : 0 < (1 / (32 * fullAlpha (2 * m + 1))) * (fullGamma (2 * m + 1)) ^ 2 :=
          mul_pos (by positivity) hγ_pos
        linarith
      have him_le2 : (zn (Mk (2 * m + 1))).im ≤ 2 * (fullGamma (2 * m + 1)) ^ 2 := by
        have hγ := fullGamma_ge_sixteen (2 * m + 1)
        nlinarith [hMk_le (2 * m + 1)]
      have hratio : (zn (Mk (2 * m + 1))).im / (-(zn (Mk (2 * m + 1))).re) ≤
          64 * fullAlpha (2 * m + 1) := by
        rw [div_le_iff₀ (by linarith)]
        have hmul : 64 * fullAlpha (2 * m + 1) * ((1 / (32 * fullAlpha (2 * m + 1))) *
            (fullGamma (2 * m + 1)) ^ 2) = 2 * (fullGamma (2 * m + 1)) ^ 2 := by
          field_simp [hα_pos.ne']; ring
        calc (zn (Mk (2 * m + 1))).im ≤ 2 * (fullGamma (2 * m + 1)) ^ 2 := him_le2
          _ = 64 * fullAlpha (2 * m + 1) * ((1 / (32 * fullAlpha (2 * m + 1))) *
                (fullGamma (2 * m + 1)) ^ 2) := hmul.symm
          _ ≤ 64 * fullAlpha (2 * m + 1) * (-(zn (Mk (2 * m + 1))).re) :=
              mul_le_mul_of_nonneg_left hneg_re_ge (by positivity)
      exact (pi_sub_arg_le_pi_div_two_mul_im_div_neg_re hre_neg
        (hzn_mem (Mk (2 * m + 1)))).trans (mul_le_mul_of_nonneg_left hratio (by positivity))
    have hlim := tendsto_const_nhds (x := Real.pi).sub hdiff
    simpa using hlim
  obtain ⟨a, b, ha0, _, hbpi, hIcc⟩ :=
    slopeSet_eq_Icc_of_isUHPParabolic_isZeroHyperbolicStep hpar h0
  have ha_eq : a = 0 := by
    have h0I : (0 : ℝ) ∈ Icc a b := by rwa [← hIcc Complex.I hI]
    linarith [h0I.1]
  have hb_eq : b = Real.pi := by
    have hpiI : Real.pi ∈ Icc a b := by rwa [← hIcc Complex.I hI]
    linarith [hpiI.2]
  exact ⟨fullMap, hdw, hpar, h0, fun z hz ↦ by rw [hIcc z hz, ha_eq, hb_eq]⟩

end Papers.arxiv_2411_11975
