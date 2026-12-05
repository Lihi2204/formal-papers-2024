/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, Rajib Mandal, "The Bohr's
   Phenomenon for the class of K-quasiconformal harmonic mappings", arXiv:2411.03352,
   https://arxiv.org/abs/2411.03352v1, DOI: https://doi.org/10.1007/s10473-026-0215-1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.Bohr.Area
public import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
public import PaperLib.Analysis.Complex.Bohr.SchwarzPick
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.Bloch
public import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
public import PaperLib.Analysis.HarmonicMapping.Colonna
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import PaperLib.Analysis.HarmonicMapping.PartykaSakan
public import PaperLib.Analysis.HarmonicMapping.Quasiconformal

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counterexamples and Sharpness Refutations for `arXiv:2411.03352v1`

This module constructs explicit counterexamples and strengthened inequalities on canonical
complex-analytic and harmonic-mapping carriers addressing the mathematical discrepancies in
`Biswas-Mandal.tex`:

1. **Unnormalized scaling counterexamples
(`Papers.arxiv_2411_03352.counterexample_theorem_T1_unnormalized`,
   `Papers.arxiv_2411_03352.counterexample_theorem_T3_unnormalized`)**:
   Both `\label{T1}` (Theorem 3.1) and `\label{T3}` (Theorem 3.6) assume only that `h` is bounded
   on `Metric.ball (0 : ℂ) 1` without normalizing `‖h‖_∞ ≤ 1`, while placing `‖h‖_∞` linearly on
   the right-hand side and quadratic-in-`h` terms (`subdiskAreaIntegral h ρ / π`, and also the
   refined squared tail in `\label{T3}`) on the left-hand side. For every `1 ≤ K`, the affine
   conformal map `h(z) = 20 * z`, `g(z) = 0` (`supNorm = 20`) satisfies every stated hypothesis
   and violates both literal inequalities at `ρ = (K + 1) / (5 * K + 1)`.
2. **Non-sharpness of the claimed area coefficient
(`Papers.arxiv_2411_03352.strengthenedAreaCoeffT1`,
   `Papers.arxiv_2411_03352.strengthened_theorem_T1_le_one`,
   `Papers.arxiv_2411_03352.not_sharp_area_coeff_T1`,
   `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3`,
   `Papers.arxiv_2411_03352.strengthened_theorem_T3_le_one`,
   `Papers.arxiv_2411_03352.not_sharp_area_coeff_T3`)**:
   Even under the normalization `MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)`, the claimed
   sharp area coefficient `8 * K^2 * (3*K + 1)^2 / ((5*K + 1)^2 * (K + 1)^2)` is strictly
   improvable in `\label{T1}` for all `1 ≤ K` (up to
   `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1 K`,
   recovering `16 / 9` at `K = 1`) and in `\label{T3}` for all `1 < K` (up to
   `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3 K`).
3. **Sign discrepancy in the half-plane map
(`Papers.arxiv_2411_03352.counterexample_paper_h4_re_gt_one`)**:
   In the sharpness proof of `\label{T2}` (Theorem 3.4, line 394), the expression
   `h₄(z) = a - 2 * (1 - a) * z / (1 + z)` satisfies `h₄(-1 / 2) = 2 - a > 1` for every `a < 1`,
   violating `(h z).re < 1` on `Metric.ball (0 : ℂ) 1`.
4. **Evaluation-point discrepancy
(`Papers.arxiv_2411_03352.counterexample_theorem_T4_eval_point`)**:
   In the sharpness proof of `\label{T4}` (Theorem 3.7, lines 501–502), the text evaluates
   `h₇(z) = (a - z) / (1 - a * z)` at `z = +ρ` while writing `((a + ρ) / (1 + a * ρ)) ^ p`
   (which is `‖h₇(-ρ)‖ ^ p > ‖h₇(ρ)‖ ^ p`). At `K = 1`, `p = 1`, and `ρ = 1 / 4 > √5 - 2`,
   evaluating at `z = +(1 / 4 : ℂ)` gives `< 1` for every `a ∈ [0, 1)`.

## Main declarations

* `Papers.arxiv_2411_03352.counterexample_theorem_T1_unnormalized`: disproof of the unnormalized
  area-improved Bohr
  inequality for all `1 ≤ K` using `h(z) = 20 * z`, `g(z) = 0`.
* `Papers.arxiv_2411_03352.counterexample_theorem_T3_unnormalized`: disproof of the unnormalized
  refined
  area-improved Bohr inequality for all `1 ≤ K` using `h(z) = 20 * z`, `g(z) = 0`.
* `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1`,
  `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1_def`,
  `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1_apply`,
  `Papers.arxiv_2411_03352.improved_area_coeff_lt_strengthened_T1`,
  `Papers.arxiv_2411_03352.strengthened_theorem_T1_le_one`,
  `Papers.arxiv_2411_03352.not_sharp_area_coeff_T1`: strictly larger
  area constant for the normalized improved harmonic Bohr inequality (`1 ≤ K`).
* `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3`,
  `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3_def`,
  `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3_apply`,
  `Papers.arxiv_2411_03352.improved_area_coeff_lt_strengthened_T3`,
  `Papers.arxiv_2411_03352.strengthened_theorem_T3_le_one`,
  `Papers.arxiv_2411_03352.not_sharp_area_coeff_T3`: strictly larger
  area constant for the normalized refined improved harmonic Bohr inequality (`1 < K`).
* `Papers.arxiv_2411_03352.counterexample_paper_h4_re_gt_one`: refutation of `(h₄ z).re < 1` on
  `Metric.ball (0 : ℂ) 1` at `z = -1 / 2` for every `a < 1`.
* `Papers.arxiv_2411_03352.counterexample_theorem_T4_eval_point`: refutation of `‖h₇(ρ)‖^p =
  ((a+ρ)/(1+aρ))^p`
  and of the `+ρ` sharpness claim at `K = 1, p = 1, ρ = 1 / 4`.

## Source correspondence

In `Biswas-Mandal.tex`:

* `\label{T1}` (Theorem 3.1, lines 206–208):
  `Papers.arxiv_2411_03352.counterexample_theorem_T1_unnormalized`,
  `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1`,
  `Papers.arxiv_2411_03352.improved_area_coeff_lt_strengthened_T1`,
  `Papers.arxiv_2411_03352.strengthened_theorem_T1_le_one`,
  `Papers.arxiv_2411_03352.not_sharp_area_coeff_T1`.
* `\label{T2}` (Theorem 3.4 proof, line 394):
  `Papers.arxiv_2411_03352.counterexample_paper_h4_re_gt_one`.
* `\label{T3}` (Theorem 3.6, lines 412–415):
  `Papers.arxiv_2411_03352.counterexample_theorem_T3_unnormalized`,
  `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3`,
  `Papers.arxiv_2411_03352.improved_area_coeff_lt_strengthened_T3`,
  `Papers.arxiv_2411_03352.strengthened_theorem_T3_le_one`,
  `Papers.arxiv_2411_03352.not_sharp_area_coeff_T3`.
* `\label{T4}` (Theorem 3.7 proof, lines 501–502):
  `Papers.arxiv_2411_03352.counterexample_theorem_T4_eval_point`.

## Formalization Notes

Documents and formalizes all four statement discrepancies in `arXiv:2411.03352v1` listed above:
missing `‖h‖_∞ ≤ 1` normalization in `\label{T1}` and `\label{T3}`, non-sharpness of the claimed
area coefficient in `\label{T1}` (`1 ≤ K`) and `\label{T3}` (`1 < K`), the sign discrepancy in the
half-plane sharpness map `h₄` in `\label{T2}`, and the evaluation-point discrepancy `h₇(ρ)` vs
`h₇(-ρ)` in `\label{T4}`.
-/

@[expose] public section

namespace Papers.arxiv_2411_03352

open Complex Filter Metric Real Set Topology
open scoped ComplexConjugate

/-! ### 1. Unnormalized scaling counterexamples -/

section UnnormalizedCounterexamples

private lemma isBoundedHolomorphicOn_twenty_mul_id :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z : ℂ ↦ (20 : ℂ) * z) := by
  refine ⟨differentiableOn_id.const_mul (20 : ℂ), 20, by norm_num, fun z hz ↦ ?_⟩
  rw [norm_mul, Complex.norm_ofNat]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  linarith

private lemma supNorm_twenty_mul_id :
    BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) (fun z : ℂ ↦ (20 : ℂ) * z) = 20 := by
  refine le_antisymm
    (BoundedHolomorphicAlg.supNorm_le_of_forall_norm_le (by norm_num) fun z hz ↦ by
      rw [norm_mul, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hz]) ?_
  have hlim : Tendsto (fun r : ℝ ↦ (20 : ℝ) * r) (𝓝[<] 1) (𝓝 20) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (20 : ℝ) * r) 1 :=
      continuousAt_const.mul continuousAt_id
    simpa using hc.continuousWithinAt (s := Iio 1) |>.tendsto
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]
    exact hr.2
  have hle := BoundedHolomorphicAlg.norm_apply_le_supNorm isBoundedHolomorphicOn_twenty_mul_id hz
  rwa [norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hr.1.le] at hle

private lemma isKQuasiconformalHarmonicOn_twenty_mul_id {K : ℝ} (hK : 1 ≤ K) :
    IsKQuasiconformalHarmonicOn K
      (fun z : ℂ ↦ (20 : ℂ) * z + conj ((0 : ℂ → ℂ) z)) (ball (0 : ℂ) 1) := by
  refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero
    (analyticOnNhd_const.mul analyticOnNhd_id) analyticOnNhd_const hK
    (fun z _ ↦ ?_) (fun z _ ↦ ?_)
  · have hd : deriv (fun w : ℂ ↦ (20 : ℂ) * w) z = 20 := by
      simp
    rw [hd]
    norm_num
  · have hd0 : deriv (0 : ℂ → ℂ) z = 0 := by
      simp
    rw [hd0, norm_zero]
    exact mul_nonneg (isBeltramiCoeff_beltramiEccentricity hK).nonneg (norm_nonneg _)

private lemma taylorCoeffZero_twenty_mul_id (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ (20 : ℂ) * z) n = if n = 1 then 20 else 0 := by
  have hfun : (fun z : ℂ ↦ (20 : ℂ) * z) = fun z : ℂ ↦ (20 : ℂ) * z ^ 1 := by
    ext z
    ring
  rw [hfun, taylorCoeffZero_const_mul, taylorCoeffZero_pow]
  split_ifs <;> ring

private lemma radius_bounds_of_one_le {K : ℝ} (hK : 1 ≤ K) :
    0 < (K + 1) / (5 * K + 1) ∧
      (K + 1) / (5 * K + 1) ≤ 1 / 3 ∧
      (K + 1) / (5 * K + 1) < 1 := by
  have hK1 : 0 < K + 1 := by linarith
  have h5K1 : 0 < 5 * K + 1 := by linarith
  refine ⟨div_pos hK1 h5K1, ?_, ?_⟩
  · rw [div_le_div_iff₀ h5K1 (by norm_num)]
    linarith
  · rw [div_lt_one h5K1]
    linarith

private lemma twenty_mul_id_eval {K : ℝ} (hK : 1 ≤ K) :
    let h : ℂ → ℂ := fun z ↦ (20 : ℂ) * z
    let ρ : ℝ := (K + 1) / (5 * K + 1)
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) = 20 * ρ ∧
      (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) = 400 * ρ ^ 2 ∧
      subdiskAreaIntegral h ρ / Real.pi = 400 * ρ ^ 2 := by
  intro h ρ
  have hρ_bd := radius_bounds_of_one_le hK
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    differentiableOn_id.const_mul (20 : ℂ)
  have hlin : (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) = 20 * ρ := by
    rw [tsum_eq_single 1]
    · dsimp only [h]
      rw [taylorCoeffZero_twenty_mul_id, ite_eq_left rfl, pow_one, Complex.norm_ofNat]
    · intro n hn
      dsimp only [h]
      rw [taylorCoeffZero_twenty_mul_id, ite_eq_right hn, norm_zero, zero_mul]
  have hsq : (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) = 400 * ρ ^ 2 := by
    rw [tsum_eq_single 0]
    · dsimp only [h]
      rw [zero_add, taylorCoeffZero_twenty_mul_id, ite_eq_left rfl, Complex.norm_ofNat, mul_one]
      norm_num
    · intro n hn
      have hn1 : n + 1 ≠ 1 := by omega
      dsimp only [h]
      rw [taylorCoeffZero_twenty_mul_id, ite_eq_right hn1, norm_zero, zero_pow two_ne_zero,
        zero_mul]
  have harea : subdiskAreaIntegral h ρ / Real.pi = 400 * ρ ^ 2 := by
    rw [subdiskAreaIntegral_div_pi_eq_tsum hh_diff hρ_bd.1.le hρ_bd.2.2, tsum_eq_single 0]
    · dsimp only [h, ρ]
      rw [zero_add, Nat.cast_zero, zero_add, taylorCoeffZero_twenty_mul_id, ite_eq_left rfl,
        Complex.norm_ofNat, mul_one, one_mul]
      norm_num
    · intro n hn
      have hn1 : n + 1 ≠ 1 := by omega
      dsimp only [h]
      rw [taylorCoeffZero_twenty_mul_id, ite_eq_right hn1, norm_zero, zero_pow two_ne_zero,
        mul_zero, zero_mul]
  exact ⟨hlin, hsq, harea⟩

private lemma twenty_lt_area_term {K : ℝ} (hK : 1 ≤ K) :
    (20 : ℝ) <
      (8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
        (400 * ((K + 1) / (5 * K + 1)) ^ 2) := by
  have hK1 : K + 1 ≠ 0 := by linarith
  have h5K1 : 5 * K + 1 ≠ 0 := by linarith
  have hden_pos : 0 < (5 * K + 1) ^ 4 := by positivity
  have hrew :
      (8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
          (400 * ((K + 1) / (5 * K + 1)) ^ 2) =
        (3200 * K ^ 2 * (3 * K + 1) ^ 2) / (5 * K + 1) ^ 4 := by
    field_simp [hK1, h5K1]
    ring
  rw [hrew, lt_div_iff₀ hden_pos]
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hpoly :
      3200 * K ^ 2 * (3 * K + 1) ^ 2 - 20 * (5 * K + 1) ^ 4 =
        20 * ((815 * K ^ 3 - 20) * K + 460 * K ^ 3 + 10 * K ^ 2 - 1) := by
    ring
  nlinarith

/-- Explicit scaling counterexample to the unnormalized harmonic Bohr area inequality for every
`1 ≤ K`: taking `h(z) = 20 * z` (`supNorm = 20`) and `g(z) = 0` satisfies holomorphicity,
boundedness, `K`-quasiconformal harmonicity on `Metric.ball (0 : ℂ) 1`, and `g 0 = 0`, yet at
`ρ = (K + 1) / (5 * K + 1)` the left-hand side strictly exceeds `supNorm h`. -/
theorem counterexample_theorem_T1_unnormalized {K : ℝ} (hK : 1 ≤ K) :
    ∃ h g : ℂ → ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      g 0 = 0 ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h <
        (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ((K + 1) / (5 * K + 1)) ^ n) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ((K + 1) / (5 * K + 1)) ^ (n + 1)) +
        (8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
          (subdiskAreaIntegral h ((K + 1) / (5 * K + 1)) / Real.pi) := by
  let h : ℂ → ℂ := fun z ↦ (20 : ℂ) * z
  let g : ℂ → ℂ := 0
  have hev := twenty_mul_id_eval hK
  have hρ_pos : 0 < (K + 1) / (5 * K + 1) := (radius_bounds_of_one_le hK).1
  have hg_sum :
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ((K + 1) / (5 * K + 1)) ^ (n + 1)) = 0 := by
    simp [g]
  refine ⟨h, g, differentiableOn_id.const_mul (20 : ℂ), differentiableOn_const 0,
    isBoundedHolomorphicOn_twenty_mul_id, isKQuasiconformalHarmonicOn_twenty_mul_id hK, rfl, ?_⟩
  rw [supNorm_twenty_mul_id, hev.1, hg_sum, hev.2.2]
  linarith [twenty_lt_area_term hK]

/-- Explicit scaling counterexample to the unnormalized refined harmonic Bohr area inequality for
every `1 ≤ K`: taking `h(z) = 20 * z` (`supNorm = 20`) and `g(z) = 0` satisfies all stated
hypotheses and violates the literal inequality at `ρ = (K + 1) / (5 * K + 1)`. -/
theorem counterexample_theorem_T3_unnormalized {K : ℝ} (hK : 1 ≤ K) :
    ∃ h g : ℂ → ℂ,
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      IsBoundedHolomorphicOn (ball (0 : ℂ) 1) h ∧
      IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      g 0 = 0 ∧
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) h <
        (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ((K + 1) / (5 * K + 1)) ^ n) +
        (1 / (1 + ‖h 0‖) + ((K + 1) / (5 * K + 1)) / (1 - (K + 1) / (5 * K + 1))) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 *
            ((K + 1) / (5 * K + 1)) ^ (2 * (n + 1))) +
        (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ((K + 1) / (5 * K + 1)) ^ (n + 1)) +
        (8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2)) *
          (subdiskAreaIntegral h ((K + 1) / (5 * K + 1)) / Real.pi) := by
  let h : ℂ → ℂ := fun z ↦ (20 : ℂ) * z
  let g : ℂ → ℂ := 0
  have hev := twenty_mul_id_eval hK
  have hρ_bd := radius_bounds_of_one_le hK
  have hg_sum :
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ((K + 1) / (5 * K + 1)) ^ (n + 1)) = 0 := by
    simp [g]
  have href_nn :
      0 ≤ (1 / (1 + ‖h 0‖) + ((K + 1) / (5 * K + 1)) / (1 - (K + 1) / (5 * K + 1))) *
        (400 * ((K + 1) / (5 * K + 1)) ^ 2) := by
    have h1sub : 0 < 1 - (K + 1) / (5 * K + 1) := sub_pos.mpr hρ_bd.2.2
    positivity
  refine ⟨h, g, differentiableOn_id.const_mul (20 : ℂ), differentiableOn_const 0,
    isBoundedHolomorphicOn_twenty_mul_id, isKQuasiconformalHarmonicOn_twenty_mul_id hK, rfl, ?_⟩
  rw [supNorm_twenty_mul_id, hev.1, hev.2.1, hg_sum, hev.2.2]
  linarith [twenty_lt_area_term hK, hρ_bd.1]

end UnnormalizedCounterexamples

/-! ### 2. Strengthened area constants and sharpness refutations -/

section StrengthenedAreaConstants

/-- Strictly improved area coefficient for the normalized harmonic Bohr inequality:
$$\lambda_1(K) = \frac{8 K^2 (3K + 1)^2}{(5K + 1)^2 (K + 1)^2}
  + \frac{2 (3K + 1)^2}{(5K + 1)^2},$$
which equals `16 / 9` at `K = 1`. -/
noncomputable def strengthenedAreaCoeffT1 (K : ℝ) : ℝ :=
  8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
    2 * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2

/-- Function-level unfolding of `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1`. -/
theorem strengthenedAreaCoeffT1_def :
    strengthenedAreaCoeffT1 = fun K : ℝ ↦
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
        2 * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1`. -/
@[simp, grind =]
theorem strengthenedAreaCoeffT1_apply (K : ℝ) :
    strengthenedAreaCoeffT1 K =
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
        2 * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2 :=
  rfl

/-- Strictly improved area coefficient for the normalized refined harmonic Bohr inequality:
$$\lambda_3(K) = \frac{8 K^2 (3K + 1)^2}{(5K + 1)^2 (K + 1)^2}
  + \frac{K - 1}{K + 1} \frac{(3K + 1)^2}{(5K + 1)^2}.$$ -/
noncomputable def strengthenedAreaCoeffT3 (K : ℝ) : ℝ :=
  8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
    ((K - 1) / (K + 1)) * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2

/-- Function-level unfolding of `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3`. -/
theorem strengthenedAreaCoeffT3_def :
    strengthenedAreaCoeffT3 = fun K : ℝ ↦
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
        ((K - 1) / (K + 1)) * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3`. -/
@[simp, grind =]
theorem strengthenedAreaCoeffT3_apply (K : ℝ) :
    strengthenedAreaCoeffT3 K =
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) +
        ((K - 1) / (K + 1)) * (3 * K + 1) ^ 2 / (5 * K + 1) ^ 2 :=
  rfl

/-- For every `1 ≤ K`, `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1 K` is strictly larger than
the area
coefficient `8 * K^2 * (3*K + 1)^2 / ((5*K + 1)^2 * (K + 1)^2)`. -/
theorem improved_area_coeff_lt_strengthened_T1 {K : ℝ} (hK : 1 ≤ K) :
    8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) <
      strengthenedAreaCoeffT1 K := by
  rw [strengthenedAreaCoeffT1_apply, lt_add_iff_pos_right]
  have h3K1 : 0 < 3 * K + 1 := by linarith
  have h5K1 : 0 < 5 * K + 1 := by linarith
  positivity

/-- For every `1 < K`, `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3 K` is strictly larger than
the area
coefficient `8 * K^2 * (3*K + 1)^2 / ((5*K + 1)^2 * (K + 1)^2)`. -/
theorem improved_area_coeff_lt_strengthened_T3 {K : ℝ} (hK : 1 < K) :
    8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) <
      strengthenedAreaCoeffT3 K := by
  rw [strengthenedAreaCoeffT3_apply, lt_add_iff_pos_right]
  have hKm1 : 0 < K - 1 := by linarith
  have hK1 : 0 < K + 1 := by linarith
  have h3K1 : 0 < 3 * K + 1 := by linarith
  have h5K1 : 0 < 5 * K + 1 := by linarith
  positivity

private lemma tsum_norm_taylorCoeffZero_mono {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ρ ρ₀ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ₀) (hρ₀1 : ρ₀ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ * ρ ^ n ≤
      ∑' n : ℕ, ‖taylorCoeffZero f n‖ * ρ₀ ^ n := by
  refine (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hρ0 (hρ.trans_lt hρ₀1)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ n) (norm_nonneg _))
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf (hρ0.trans hρ) hρ₀1)

private lemma tsum_norm_taylorCoeffZero_succ_mono {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ρ ρ₀ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ₀) (hρ₀1 : ρ₀ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * ρ ^ (n + 1) ≤
      ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * ρ₀ ^ (n + 1) := by
  refine ((summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hρ0 (hρ.trans_lt hρ₀1)).comp_injective
      (add_left_injective 1)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ _) (norm_nonneg _))
    ((summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf (hρ0.trans hρ) hρ₀1).comp_injective
      (add_left_injective 1))

private lemma subdiskAreaIntegral_div_pi_mono {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ ρ₀ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ₀) (hρ₀1 : ρ₀ < 1) :
    subdiskAreaIntegral h ρ / Real.pi ≤ subdiskAreaIntegral h ρ₀ / Real.pi := by
  have hρ1 : ρ < 1 := hρ.trans_lt hρ₀1
  have hρ₀0 : 0 ≤ ρ₀ := hρ0.trans hρ
  rw [subdiskAreaIntegral_div_pi_eq_tsum hh hρ0 hρ1,
    subdiskAreaIntegral_div_pi_eq_tsum hh hρ₀0 hρ₀1]
  refine (summable_nat_mul_norm_taylorCoeffZero_sq_mul_pow hh hρ0 hρ1).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ _) (by positivity))
    (summable_nat_mul_norm_taylorCoeffZero_sq_mul_pow hh hρ₀0 hρ₀1)

private lemma hasSum_nat_add_one_mul_pow_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * x ^ n) ((1 - x) ^ 2)⁻¹ := by
  have hx_norm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hx_norm
  have h2 : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
    hasSum_geometric_of_lt_one hx0 hx1
  have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have hval : x / (1 - x) ^ 2 + (1 - x)⁻¹ = ((1 - x) ^ 2)⁻¹ := by
    field_simp [h1x_ne]
    ring
  rw [← hval]
  exact (h1.add h2).congr_fun fun n ↦ by ring

private lemma tsum_weighted_sq_sub_le {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ c₁ c₂ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc₁ : 0 ≤ c₁) (hle : c₂ ≤ c₁) :
    c₁ * (∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) -
        c₂ * (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤
      (1 - ‖h 0‖ ^ 2) ^ 2 *
        (c₁ * (ρ ^ 2 / (1 - ρ ^ 2) ^ 2) - c₂ * (ρ ^ 2 / (1 - ρ ^ 2))) := by
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hhs1 :
      HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * ρ ^ (2 * (n + 1))) (ρ ^ 2 / (1 - ρ ^ 2) ^ 2) := by
    have hbase := (hasSum_nat_add_one_mul_pow_self (sq_nonneg ρ) hρ2_lt).mul_left (ρ ^ 2)
    rw [← div_eq_mul_inv] at hbase
    refine hbase.congr_fun fun n ↦ ?_
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_mul]
    ring
  have hhs2 : HasSum (fun n : ℕ ↦ ρ ^ (2 * (n + 1))) (ρ ^ 2 / (1 - ρ ^ 2)) := by
    have hbase := (hasSum_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_left (ρ ^ 2)
    rw [← div_eq_mul_inv] at hbase
    refine hbase.congr_fun fun n ↦ ?_
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_mul]
    ring
  have ha1 :
      Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) :=
    summable_nat_mul_norm_taylorCoeffZero_sq_mul_pow hh hρ0 hρ1
  have ha2 : Summable (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) := by
    have hs := (summable_norm_taylorCoeffZero_sq_mul_pow hh hρ0 hρ1).comp_injective
      (add_left_injective 1)
    exact hs.congr fun n ↦ by simp only [Function.comp_apply]
  have hcomb_lhs :
      c₁ * (∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) -
        c₂ * (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) =
        ∑' n : ℕ, (c₁ * (n + 1 : ℝ) - c₂) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 *
          ρ ^ (2 * (n + 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (ha1.mul_left c₁).tsum_sub (ha2.mul_left c₂)]
    congr 1 with n
    ring
  have hcomb_rhs :
      (1 - ‖h 0‖ ^ 2) ^ 2 *
          (c₁ * (ρ ^ 2 / (1 - ρ ^ 2) ^ 2) - c₂ * (ρ ^ 2 / (1 - ρ ^ 2))) =
        ∑' n : ℕ, (c₁ * (n + 1 : ℝ) - c₂) * (1 - ‖h 0‖ ^ 2) ^ 2 * ρ ^ (2 * (n + 1)) := by
    rw [← hhs1.tsum_eq, ← hhs2.tsum_eq, ← tsum_mul_left, ← tsum_mul_left,
      ← (hhs1.summable.mul_left c₁).tsum_sub (hhs2.summable.mul_left c₂), ← tsum_mul_left]
    congr 1 with n
    ring
  rw [hcomb_lhs, hcomb_rhs]
  refine ((ha1.mul_left c₁).sub (ha2.mul_left c₂) |>.congr fun n ↦ by ring).tsum_le_tsum
    (fun n ↦ ?_)
    (((hhs1.summable.mul_left c₁).sub (hhs2.summable.mul_left c₂)).mul_left ((1 - ‖h 0‖ ^ 2) ^ 2)
      |>.congr fun n ↦ by ring)
  have hcoeff_pos : 0 ≤ c₁ * (n + 1 : ℝ) - c₂ := by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hwiener : ‖taylorCoeffZero h (n + 1)‖ ^ 2 ≤ (1 - ‖h 0‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_taylorCoeffZero_le_one_sub_norm_sq hh hmaps (Nat.succ_pos n)) 2
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hwiener hcoeff_pos) (pow_nonneg hρ0 _)

private lemma rho_ratio_eq_of_beltrami {K : ℝ} (hK : 1 ≤ K) :
    let k : ℝ := beltramiEccentricity K
    let ρ₀ : ℝ := (K + 1) / (5 * K + 1)
    ρ₀ = 1 / (2 * k + 3) ∧
      ρ₀ / (1 - ρ₀) = 1 / (2 * (k + 1)) ∧
      (1 + k) * (ρ₀ / (1 - ρ₀)) = 1 / 2 ∧
      ρ₀ ^ 2 / (1 - ρ₀ ^ 2) = 1 / (4 * (k + 1) * (k + 2)) ∧
      ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2 = (2 * k + 3) ^ 2 / (16 * (k + 1) ^ 2 * (k + 2) ^ 2) ∧
      strengthenedAreaCoeffT1 K = 2 * ((k + 1) ^ 2 + 1) * (k + 2) ^ 2 / (2 * k + 3) ^ 2 ∧
      strengthenedAreaCoeffT3 K = (2 * (k + 1) ^ 2 + k) * (k + 2) ^ 2 / (2 * k + 3) ^ 2 := by
  intro k ρ₀
  have hK1 : K + 1 ≠ 0 := by linarith
  have h5K1 : 5 * K + 1 ≠ 0 := by linarith
  have hk_nn : 0 ≤ k := (isBeltramiCoeff_beltramiEccentricity hK).nonneg
  have h2k3 : 2 * k + 3 ≠ 0 := by linarith
  have hk1 : k + 1 ≠ 0 := by linarith
  have hk2 : k + 2 ≠ 0 := by linarith
  have hk_eq : k = (K - 1) / (K + 1) := beltramiEccentricity_def K
  have h1 : ρ₀ = 1 / (2 * k + 3) := by
    dsimp only [ρ₀]
    rw [hk_eq]
    field_simp [hK1, h5K1]
    ring
  have h1_sub : 1 - ρ₀ = 2 * (k + 1) / (2 * k + 3) := by
    rw [h1]
    field_simp [h2k3]
    ring
  have h1_sub_sq : 1 - ρ₀ ^ 2 = 4 * (k + 1) * (k + 2) / (2 * k + 3) ^ 2 := by
    rw [h1]
    field_simp [h2k3]
    ring
  have h2 : ρ₀ / (1 - ρ₀) = 1 / (2 * (k + 1)) := by
    rw [h1_sub, h1]
    field_simp [h2k3, hk1]
  have h3 : (1 + k) * (ρ₀ / (1 - ρ₀)) = 1 / 2 := by
    rw [h2]
    field_simp [hk1]
    ring
  have h4 : ρ₀ ^ 2 / (1 - ρ₀ ^ 2) = 1 / (4 * (k + 1) * (k + 2)) := by
    rw [h1_sub_sq, h1]
    field_simp [h2k3, hk1, hk2]
  have h5 : ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2 = (2 * k + 3) ^ 2 / (16 * (k + 1) ^ 2 * (k + 2) ^ 2) := by
    rw [h1_sub_sq, h1]
    field_simp [h2k3, hk1, hk2]
    ring
  have h6 : strengthenedAreaCoeffT1 K = 2 * ((k + 1) ^ 2 + 1) * (k + 2) ^ 2 / (2 * k + 3) ^ 2 := by
    rw [strengthenedAreaCoeffT1_apply, hk_eq]
    field_simp [hK1, h5K1]
    ring
  have h7 : strengthenedAreaCoeffT3 K = (2 * (k + 1) ^ 2 + k) * (k + 2) ^ 2 / (2 * k + 3) ^ 2 := by
    rw [strengthenedAreaCoeffT3_apply, hk_eq]
    field_simp [hK1, h5K1]
    ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma sqrt_sub_le_sqrt_sub_div {A B : ℝ} (hA : 0 < A) (hBA : B ≤ A) :
    Real.sqrt (A - B) ≤ Real.sqrt A - B / (2 * Real.sqrt A) := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hrhs_nn : 0 ≤ Real.sqrt A - B / (2 * Real.sqrt A) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    nlinarith [Real.sq_sqrt hA.le]
  refine (Real.sqrt_le_iff.mpr ⟨hrhs_nn, ?_⟩)
  have hsq : (Real.sqrt A - B / (2 * Real.sqrt A)) ^ 2 =
      A - B + (B / (2 * Real.sqrt A)) ^ 2 := by
    field_simp [hsA.ne']
    nlinarith [Real.sq_sqrt hA.le]
  nlinarith [sq_nonneg (B / (2 * Real.sqrt A))]

private lemma norm_zero_lt_one_of_qc {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    ‖h 0‖ < 1 := by
  have hsp := ((isKQuasiconformalHarmonicOn_add_conj_iff
    (hh.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc).2.1
  have hderiv_pos : 0 < ‖deriv h 0‖ :=
    (norm_nonneg _).trans_lt (hsp 0 (mem_ball_self one_pos))
  have hw := norm_deriv_zero_le_one_sub_norm_sq hh hmaps
  nlinarith [norm_nonneg (h 0)]

private lemma coanalytic_tail_le_for_T3 {K : ℝ} (hK : 1 ≤ K) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖) :
    let ρ₀ : ℝ := (K + 1) / (5 * K + 1)
    let a : ℝ := ‖h 0‖
    let k : ℝ := beltramiEccentricity K
    let C : ℝ := 1 / (1 + a) + ρ₀ / (1 - ρ₀)
    (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1)) +
        C * (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) ≤
      (1 - a ^ 2) * ρ₀ / (1 - ρ₀) ∧
    (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ₀ ^ (n + 1)) ≤
      k * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) -
        (k / 2) * C * (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) := by
  intro ρ₀ a k C
  have hρ₀_bd := radius_bounds_of_one_le hK
  have hk := isBeltramiCoeff_beltramiEccentricity hK
  have ha_lt : a < 1 := norm_zero_lt_one_of_qc hh hmaps hg hqc
  have ha_nn : 0 ≤ a := norm_nonneg _
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have href := refined_bohr_tail_one_le hh hmaps hρ₀_bd.1.le hρ₀_bd.2.2
  refine ⟨href, ?_⟩
  set Q₂ : ℝ := ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))
  set S₁ : ℝ := ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1)
  set Q₁ : ℝ := ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (n + 1)
  have hQ₁_le_S₁ : Q₁ ≤ (1 - a ^ 2) * S₁ := by
    have hsq_summ := summable_norm_taylorCoeffZero_sq_mul_pow_succ hh hρ₀_bd.1.le hρ₀_bd.2.2
    have hlin_summ := (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh hρ₀_bd.1.le
      hρ₀_bd.2.2).comp_injective (add_left_injective 1)
    rw [← tsum_mul_left]
    refine hsq_summ.tsum_le_tsum (fun n ↦ ?_) (hlin_summ.mul_left (1 - a ^ 2))
    have hw := norm_taylorCoeffZero_le_one_sub_norm_sq hh hmaps (Nat.succ_pos n)
    have hpow_nn : 0 ≤ ρ₀ ^ (n + 1) := pow_nonneg hρ₀_bd.1.le _
    calc
      ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (n + 1)
          = ‖taylorCoeffZero h (n + 1)‖ * (‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1)) := by ring
      _ ≤ (1 - a ^ 2) * (‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) hpow_nn)
  have hg_sqrt := tsum_norm_taylorCoeffZero_mul_pow_le_sqrt_of_norm_deriv_le hh hg hk.nonneg
    hdom hρ₀_bd.1.le hρ₀_bd.2.2
  set A : ℝ := (1 - a ^ 2) ^ 2 * (ρ₀ / (1 - ρ₀))
  set B : ℝ := (1 - a ^ 2) * C * Q₂
  have h1ρ₀_pos : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_bd.2.2
  have hA_pos : 0 < A := by
    have hρ₀_pos := hρ₀_bd.1
    positivity
  have hQ₁_le_AB : Q₁ ≤ A - B := by
    have hS₁_le : S₁ ≤ (1 - a ^ 2) * ρ₀ / (1 - ρ₀) - C * Q₂ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hS₁_le h1a2_pos.le
    calc
      Q₁ ≤ (1 - a ^ 2) * S₁ := hQ₁_le_S₁
      _ ≤ (1 - a ^ 2) * ((1 - a ^ 2) * ρ₀ / (1 - ρ₀) - C * Q₂) := hmul
      _ = A - B := by dsimp only [A, B]; ring
  have hQ₁_nn : 0 ≤ Q₁ := tsum_nonneg fun _ ↦ by positivity
  have hBA : B ≤ A := by linarith
  have hsqrt_Q₁ :
      Real.sqrt Q₁ ≤
        (1 - a ^ 2) * Real.sqrt (ρ₀ / (1 - ρ₀)) -
          C * Q₂ / (2 * Real.sqrt (ρ₀ / (1 - ρ₀))) := by
    have hsqrt_le := (Real.sqrt_le_sqrt hQ₁_le_AB).trans (sqrt_sub_le_sqrt_sub_div hA_pos hBA)
    have hsqrt_A : Real.sqrt A = (1 - a ^ 2) * Real.sqrt (ρ₀ / (1 - ρ₀)) := by
      dsimp only [A]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1a2_pos.le]
    have hB_div :
        B / (2 * Real.sqrt A) = C * Q₂ / (2 * Real.sqrt (ρ₀ / (1 - ρ₀))) := by
      rw [hsqrt_A]
      dsimp only [B]
      field_simp [h1a2_pos.ne']
    rw [hB_div, hsqrt_A] at hsqrt_le
    exact hsqrt_le
  have hratio_pos : 0 < ρ₀ / (1 - ρ₀) := div_pos hρ₀_bd.1 h1ρ₀_pos
  have hsqrt_pos : 0 < Real.sqrt (ρ₀ / (1 - ρ₀)) := Real.sqrt_pos.mpr hratio_pos
  have hmul_sqrt := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqrt_Q₁ hk.nonneg) hsqrt_pos.le
  have hid_g :
      k * ((1 - a ^ 2) * Real.sqrt (ρ₀ / (1 - ρ₀)) -
          C * Q₂ / (2 * Real.sqrt (ρ₀ / (1 - ρ₀)))) * Real.sqrt (ρ₀ / (1 - ρ₀)) =
        k * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) - (k / 2) * C * Q₂ := by
    have hsq : Real.sqrt (ρ₀ / (1 - ρ₀)) * Real.sqrt (ρ₀ / (1 - ρ₀)) = ρ₀ / (1 - ρ₀) :=
      Real.mul_self_sqrt hratio_pos.le
    calc
      k * ((1 - a ^ 2) * Real.sqrt (ρ₀ / (1 - ρ₀)) -
            C * Q₂ / (2 * Real.sqrt (ρ₀ / (1 - ρ₀)))) * Real.sqrt (ρ₀ / (1 - ρ₀))
          = k * (1 - a ^ 2) * (Real.sqrt (ρ₀ / (1 - ρ₀)) * Real.sqrt (ρ₀ / (1 - ρ₀))) -
              (k * (C * Q₂) / 2) *
                (Real.sqrt (ρ₀ / (1 - ρ₀)) / Real.sqrt (ρ₀ / (1 - ρ₀))) := by ring
      _ = k * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) - (k / 2) * C * Q₂ := by
            rw [hsq, div_self hsqrt_pos.ne', mul_one]
            ring
  exact hg_sqrt.trans (hmul_sqrt.trans_eq hid_g)

/-- **Strengthened improved harmonic Bohr inequality**: for every `K ≥ 1`, every holomorphic
`h, g` on `Metric.ball (0 : ℂ) 1` such that `h + conj g` is a sense-preserving `K`-quasiconformal
harmonic mapping on `Metric.ball (0 : ℂ) 1` with `MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)`,
and every `0 ≤ ρ ≤ (K + 1) / (5 * K + 1)`,
$$\sum_{n=0}^\infty \|a_n(h)\|\,\rho^n + \sum_{n=1}^\infty \|b_n(g)\|\,\rho^n
  + \lambda_1(K)\,\frac{S_\rho(h)}{\pi} \le 1,$$
where `λ₁(K) = Papers.arxiv_2411_03352.strengthenedAreaCoeffT1 K` strictly exceeds the claimed
sharp area
constant. -/
theorem strengthened_theorem_T1_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (K + 1) / (5 * K + 1)) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
      strengthenedAreaCoeffT1 K * (subdiskAreaIntegral h ρ / Real.pi) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  set ρ₀ : ℝ := (K + 1) / (5 * K + 1)
  have hρ₀_bd := radius_bounds_of_one_le hK
  set k : ℝ := beltramiEccentricity K
  have hk := isBeltramiCoeff_beltramiEccentricity hK
  have hid := rho_ratio_eq_of_beltrami hK
  have hlam1_nn : 0 ≤ strengthenedAreaCoeffT1 K := by
    rw [hid.2.2.2.2.2.1]
    positivity
  have hmono_h := tsum_norm_taylorCoeffZero_mono hh hρ0 hρ hρ₀_bd.2.2
  have hmono_g := tsum_norm_taylorCoeffZero_succ_mono hg hρ0 hρ hρ₀_bd.2.2
  have hmono_area_mul :
      strengthenedAreaCoeffT1 K * (subdiskAreaIntegral h ρ / Real.pi) ≤
        strengthenedAreaCoeffT1 K * (subdiskAreaIntegral h ρ₀ / Real.pi) :=
    mul_le_mul_of_nonneg_left (subdiskAreaIntegral_div_pi_mono hh hρ0 hρ hρ₀_bd.2.2) hlam1_nn
  have hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖ :=
    ((isKQuasiconformalHarmonicOn_add_conj_iff
      (hh.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc).2.2
  have ha_lt : ‖h 0‖ < 1 := norm_zero_lt_one_of_qc hh hmaps hg hqc
  have ha_nn : 0 ≤ ‖h 0‖ := norm_nonneg _
  have hsplit_h :
      (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ₀ ^ n) =
        ‖h 0‖ + ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1) := by
    rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg
      hh hρ₀_bd.1.le hρ₀_bd.2.2).tsum_eq_zero_add]
    simp only [taylorCoeffZero_zero, pow_zero, mul_one]
    rfl
  have href := refined_bohr_tail_one_le hh hmaps hρ₀_bd.1.le hρ₀_bd.2.2
  have hg_bd := tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le hh hmaps hg hk.nonneg
    hdom hρ₀_bd.1.le hρ₀_bd.2.2
  have harea_eq :
      subdiskAreaIntegral h ρ₀ / Real.pi =
        ∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) :=
    subdiskAreaIntegral_div_pi_eq_tsum hh hρ₀_bd.1.le hρ₀_bd.2.2
  set c₂ : ℝ := 1 / (1 + ‖h 0‖) + ρ₀ / (1 - ρ₀)
  have hc₂_le : c₂ ≤ strengthenedAreaCoeffT1 K := by
    have hc₂_bd : c₂ ≤ 3 / 2 := by
      have h1 : 1 / (1 + ‖h 0‖) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have h2 : ρ₀ / (1 - ρ₀) ≤ 1 / 2 := by
        rw [hid.2.1, div_le_div_iff₀ (by linarith [hk.nonneg]) (by norm_num)]
        linarith [hk.nonneg]
      linarith
    have hlam1_ge : (16 / 9 : ℝ) ≤ strengthenedAreaCoeffT1 K := by
      have hk0 := hk.nonneg
      rw [hid.2.2.2.2.2.1, le_div_iff₀ (by positivity)]
      have hpoly :
          9 * (2 * ((k + 1) ^ 2 + 1) * (k + 2) ^ 2) - 16 * (2 * k + 3) ^ 2 =
            18 * k ^ 4 + 108 * k ^ 3 + 188 * k ^ 2 + 96 * k := by
        ring
      nlinarith [pow_nonneg hk0 3, pow_nonneg hk0 4, sq_nonneg k]
    linarith
  have htail := tsum_weighted_sq_sub_le hh hmaps hρ₀_bd.1.le hρ₀_bd.2.2 hlam1_nn hc₂_le
  set a : ℝ := ‖h 0‖
  have hid_alg :
      a + (1 + k) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) +
          (1 - a ^ 2) ^ 2 *
            (strengthenedAreaCoeffT1 K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
              c₂ * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) - 1 =
        -((1 - a) ^ 3 *
            ((1 + a) * ((k + 1) ^ 2 + (k + 1) + 1) + 2 * (k + 1) * (k + 2))) /
          (8 * (k + 1) * (k + 2)) := by
    dsimp only [c₂]
    rw [hid.2.1, hid.2.2.2.1, hid.2.2.2.2.1, hid.2.2.2.2.2.1]
    have h1a : 1 + a ≠ 0 := by linarith
    have hk1 : k + 1 ≠ 0 := by linarith [hk.nonneg]
    have hk2 : k + 2 ≠ 0 := by linarith [hk.nonneg]
    have h2k3 : 2 * k + 3 ≠ 0 := by linarith [hk.nonneg]
    have hterm1 : (1 + k) * (1 - a ^ 2) * (1 / (2 * (k + 1))) = (1 - a ^ 2) / 2 := by
      field_simp [hk1]
      ring
    have hterm2 :
        2 * ((k + 1) ^ 2 + 1) * (k + 2) ^ 2 / (2 * k + 3) ^ 2 *
            ((2 * k + 3) ^ 2 / (16 * (k + 1) ^ 2 * (k + 2) ^ 2)) =
          ((k + 1) ^ 2 + 1) / (8 * (k + 1) ^ 2) := by
      field_simp [h2k3, hk1, hk2]
      ring
    have hterm3 :
        (1 - a ^ 2) ^ 2 * ((1 / (1 + a) + 1 / (2 * (k + 1))) * (1 / (4 * (k + 1) * (k + 2)))) =
          (1 - a) ^ 2 * (1 + a) * (2 * (k + 1) + (1 + a)) /
            (8 * (k + 1) ^ 2 * (k + 2)) := by
      field_simp [h1a, hk1, hk2]
      ring
    rw [hterm1, hterm2, mul_sub, hterm3]
    field_simp [hk1, hk2]
    ring
  have halg_nonpos :
      a + (1 + k) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) +
          (1 - a ^ 2) ^ 2 *
            (strengthenedAreaCoeffT1 K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
              c₂ * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) ≤ 1 := by
    have hk0 := hk.nonneg
    have hnum_nn :
        0 ≤ (1 - a) ^ 3 *
          ((1 + a) * ((k + 1) ^ 2 + (k + 1) + 1) + 2 * (k + 1) * (k + 2)) := by
      have h1sub_a : 0 ≤ 1 - a := by linarith
      have h1add_a : 0 ≤ 1 + a := by linarith
      positivity
    have hden_pos : 0 < 8 * (k + 1) * (k + 2) := by positivity
    have hdiv_nonpos :
        -((1 - a) ^ 3 *
            ((1 + a) * ((k + 1) ^ 2 + (k + 1) + 1) + 2 * (k + 1) * (k + 2))) /
          (8 * (k + 1) * (k + 2)) ≤ 0 := by
      rw [neg_div, neg_nonpos]
      exact div_nonneg hnum_nn hden_pos.le
    linarith [hid_alg, hdiv_nonpos]
  have hsum_h_le :
      ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1) ≤
        (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) -
          c₂ * ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) := by
    have href' :
        ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1) +
          c₂ * ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) ≤
        (1 - a ^ 2) * ρ₀ / (1 - ρ₀) := href
    linarith [show (1 - a ^ 2) * ρ₀ / (1 - ρ₀) = (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) by ring]
  have hsum_g_le :
      ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ₀ ^ (n + 1) ≤
        k * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) := by
    have hg' :
        ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ₀ ^ (n + 1) ≤
          k * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) := hg_bd
    exact hg'
  have htail' :
      strengthenedAreaCoeffT1 K * (subdiskAreaIntegral h ρ₀ / Real.pi) -
          c₂ * ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) ≤
        (1 - a ^ 2) ^ 2 *
          (strengthenedAreaCoeffT1 K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
            c₂ * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) := by
    rw [harea_eq]
    exact htail
  have h1k_id :
      (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) + k * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) =
        (1 + k) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) := by ring
  linarith [hmono_h, hmono_g, hmono_area_mul, hsplit_h, hsum_h_le, hsum_g_le, htail',
    halg_nonpos, h1k_id]

/-- **Strengthened refined improved harmonic Bohr inequality**: for every `K ≥ 1`, every
holomorphic `h, g` on `Metric.ball (0 : ℂ) 1` such that `h + conj g` is a sense-preserving
`K`-quasiconformal harmonic mapping on `Metric.ball (0 : ℂ) 1` with
`MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)`, and every `0 ≤ ρ ≤ (K + 1) / (5 * K + 1)`,
$$\sum_{n=0}^\infty \|a_n(h)\|\,\rho^n
  + \left(\frac{1}{1 + \|h(0)\|} + \frac{\rho}{1 - \rho}\right)
    \sum_{n=1}^\infty \|a_n(h)\|^2\,\rho^{2n}
  + \sum_{n=1}^\infty \|b_n(g)\|\,\rho^n
  + \lambda_3(K)\,\frac{S_\rho(h)}{\pi} \le 1,$$
where `λ₃(K) = Papers.arxiv_2411_03352.strengthenedAreaCoeffT3 K` strictly exceeds the claimed
sharp area
constant whenever `1 < K`. -/
theorem strengthened_theorem_T3_le_one {K : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hqc : IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (K + 1) / (5 * K + 1)) :
    (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
      (1 / (1 + ‖h 0‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) +
      (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
      strengthenedAreaCoeffT3 K * (subdiskAreaIntegral h ρ / Real.pi) ≤ 1 := by
  have hK : 1 ≤ K := hqc.one_le
  set ρ₀ : ℝ := (K + 1) / (5 * K + 1)
  have hρ₀_bd := radius_bounds_of_one_le hK
  have hρ1 : ρ < 1 := hρ.trans_lt hρ₀_bd.2.2
  set k : ℝ := beltramiEccentricity K
  have hk := isBeltramiCoeff_beltramiEccentricity hK
  have hid := rho_ratio_eq_of_beltrami hK
  have hlam3_nn : 0 ≤ strengthenedAreaCoeffT3 K := by
    rw [hid.2.2.2.2.2.2]
    have hk0 := hk.nonneg
    positivity
  have hmono_h := tsum_norm_taylorCoeffZero_mono hh hρ0 hρ hρ₀_bd.2.2
  have hmono_ref :
      (1 / (1 + ‖h 0‖) + ρ / (1 - ρ)) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤
        (1 / (1 + ‖h 0‖) + ρ₀ / (1 - ρ₀)) *
          (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) := by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have h1ρ₀ : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_bd.2.2
    have hfac : 1 / (1 + ‖h 0‖) + ρ / (1 - ρ) ≤ 1 / (1 + ‖h 0‖) + ρ₀ / (1 - ρ₀) := by
      have hdiv : ρ / (1 - ρ) ≤ ρ₀ / (1 - ρ₀) := by
        rw [div_le_div_iff₀ h1ρ h1ρ₀]
        nlinarith
      linarith
    have hsum_le :
        (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤
          ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) := by
      have hs : Summable (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) :=
        (summable_norm_taylorCoeffZero_sq_mul_pow hh hρ0 hρ1).comp_injective (add_left_injective 1)
      have hs₀ : Summable (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1))) :=
        (summable_norm_taylorCoeffZero_sq_mul_pow hh hρ₀_bd.1.le
          hρ₀_bd.2.2).comp_injective (add_left_injective 1)
      refine hs.tsum_le_tsum (fun n ↦ ?_) hs₀
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ _) (sq_nonneg _)
    refine mul_le_mul hfac hsum_le (tsum_nonneg fun _ ↦ by positivity) ?_
    positivity
  have hmono_g := tsum_norm_taylorCoeffZero_succ_mono hg hρ0 hρ hρ₀_bd.2.2
  have hmono_area_mul :
      strengthenedAreaCoeffT3 K * (subdiskAreaIntegral h ρ / Real.pi) ≤
        strengthenedAreaCoeffT3 K * (subdiskAreaIntegral h ρ₀ / Real.pi) :=
    mul_le_mul_of_nonneg_left (subdiskAreaIntegral_div_pi_mono hh hρ0 hρ hρ₀_bd.2.2) hlam3_nn
  have hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖ :=
    ((isKQuasiconformalHarmonicOn_add_conj_iff
      (hh.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball)).mp hqc).2.2
  have ha_lt : ‖h 0‖ < 1 := norm_zero_lt_one_of_qc hh hmaps hg hqc
  set a : ℝ := ‖h 0‖
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hsplit_h :
      (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ₀ ^ n) =
        a + ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1) := by
    rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg
      hh hρ₀_bd.1.le hρ₀_bd.2.2).tsum_eq_zero_add]
    simp only [taylorCoeffZero_zero, pow_zero, mul_one]
    rfl
  obtain ⟨href, hg_bd⟩ := coanalytic_tail_le_for_T3 hK hh hmaps hg hqc hdom
  set C : ℝ := 1 / (1 + a) + ρ₀ / (1 - ρ₀)
  have harea_eq :
      subdiskAreaIntegral h ρ₀ / Real.pi =
        ∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) :=
    subdiskAreaIntegral_div_pi_eq_tsum hh hρ₀_bd.1.le hρ₀_bd.2.2
  have hkC_le : (k / 2) * C ≤ strengthenedAreaCoeffT3 K := by
    have hC_bd : C ≤ 3 / 2 := by
      have h1 : 1 / (1 + a) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have h2 : ρ₀ / (1 - ρ₀) ≤ 1 / 2 := by
        rw [hid.2.1, div_le_div_iff₀ (by linarith [hk.nonneg]) (by norm_num)]
        linarith [hk.nonneg]
      dsimp only [C]
      linarith
    have hkC_bd : (k / 2) * C ≤ 3 / 4 := by
      nlinarith [hk.nonneg, hk.lt_one]
    have hlam3_ge : (8 / 9 : ℝ) ≤ strengthenedAreaCoeffT3 K := by
      have hk0 := hk.nonneg
      rw [hid.2.2.2.2.2.2, le_div_iff₀ (by positivity)]
      have hpoly :
          9 * ((2 * (k + 1) ^ 2 + k) * (k + 2) ^ 2) - 8 * (2 * k + 3) ^ 2 =
            18 * k ^ 4 + 117 * k ^ 3 + 238 * k ^ 2 + 156 * k := by
        ring
      nlinarith [pow_nonneg hk0 3, pow_nonneg hk0 4, sq_nonneg k]
    linarith
  have htail := tsum_weighted_sq_sub_le hh hmaps hρ₀_bd.1.le hρ₀_bd.2.2 hlam3_nn hkC_le
  have hid_alg :
      a + (1 + k) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) +
          (1 - a ^ 2) ^ 2 *
            (strengthenedAreaCoeffT3 K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
              (k / 2) * C * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) - 1 =
        -((1 - a) ^ 3 *
            ((1 + a) * (2 * (k + 1) ^ 2 + 3 * (k + 1) - 1) + 4 * (k + 1) * (k + 2))) /
          (16 * (k + 1) * (k + 2)) := by
    dsimp only [C]
    rw [hid.2.1, hid.2.2.2.1, hid.2.2.2.2.1, hid.2.2.2.2.2.2]
    have h1a : 1 + a ≠ 0 := by linarith
    have hk1 : k + 1 ≠ 0 := by linarith [hk.nonneg]
    have hk2 : k + 2 ≠ 0 := by linarith [hk.nonneg]
    have h2k3 : 2 * k + 3 ≠ 0 := by linarith [hk.nonneg]
    have hlhs :
        a + (1 + k) * (1 - a ^ 2) * (1 / (2 * (k + 1))) +
            (1 - a ^ 2) ^ 2 *
              ((2 * (k + 1) ^ 2 + k) * (k + 2) ^ 2 / (2 * k + 3) ^ 2 *
                  ((2 * k + 3) ^ 2 / (16 * (k + 1) ^ 2 * (k + 2) ^ 2)) -
                k / 2 * (1 / (1 + a) + 1 / (2 * (k + 1))) * (1 / (4 * (k + 1) * (k + 2)))) - 1 =
          -((1 - a) ^ 3 *
              ((1 + a) * (2 * (k + 1) ^ 2 + 3 * (k + 1) - 1) + 4 * (k + 1) * (k + 2))) /
            (16 * (k + 1) * (k + 2)) := by
      have hterm1 : (1 + k) * (1 - a ^ 2) * (1 / (2 * (k + 1))) = (1 - a ^ 2) / 2 := by
        field_simp [hk1]
        ring
      have hterm2 :
          (2 * (k + 1) ^ 2 + k) * (k + 2) ^ 2 / (2 * k + 3) ^ 2 *
              ((2 * k + 3) ^ 2 / (16 * (k + 1) ^ 2 * (k + 2) ^ 2)) =
            (2 * (k + 1) ^ 2 + k) / (16 * (k + 1) ^ 2) := by
        field_simp [h2k3, hk1, hk2]
      have hterm3 :
          (1 - a ^ 2) ^ 2 *
              (k / 2 * (1 / (1 + a) + 1 / (2 * (k + 1))) * (1 / (4 * (k + 1) * (k + 2)))) =
            k * (1 - a) ^ 2 * (1 + a) * (2 * (k + 1) + (1 + a)) /
              (16 * (k + 1) ^ 2 * (k + 2)) := by
        field_simp [h1a, hk1, hk2]
        ring
      rw [hterm1, hterm2, mul_sub, hterm3]
      field_simp [hk1, hk2]
      ring
    exact hlhs
  have halg_nonpos :
      a + (1 + k) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) +
          (1 - a ^ 2) ^ 2 *
            (strengthenedAreaCoeffT3 K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
              (k / 2) * C * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) ≤ 1 := by
    have hk0 := hk.nonneg
    have hquad_pos : 0 ≤ 2 * (k + 1) ^ 2 + 3 * (k + 1) - 1 := by nlinarith
    have hnum_nn :
        0 ≤ (1 - a) ^ 3 *
          ((1 + a) * (2 * (k + 1) ^ 2 + 3 * (k + 1) - 1) + 4 * (k + 1) * (k + 2)) := by
      have h1sub_a : 0 ≤ 1 - a := by linarith
      have h1add_a : 0 ≤ 1 + a := by linarith
      positivity
    have hden_pos : 0 < 16 * (k + 1) * (k + 2) := by positivity
    have hdiv_nonpos :
        -((1 - a) ^ 3 *
            ((1 + a) * (2 * (k + 1) ^ 2 + 3 * (k + 1) - 1) + 4 * (k + 1) * (k + 2))) /
          (16 * (k + 1) * (k + 2)) ≤ 0 := by
      rw [neg_div, neg_nonpos]
      exact div_nonneg hnum_nn hden_pos.le
    linarith [hid_alg, hdiv_nonpos]
  have href' :
      ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1) +
          C * ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) ≤
        (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) := by
    have href0 :
        ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ * ρ₀ ^ (n + 1) +
            C * ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) ≤
          (1 - a ^ 2) * ρ₀ / (1 - ρ₀) := href
    linarith [show (1 - a ^ 2) * ρ₀ / (1 - ρ₀) = (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) by ring]
  have hg_bd' :
      ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ₀ ^ (n + 1) ≤
        k * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) -
          (k / 2) * C * ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) := hg_bd
  have htail' :
      strengthenedAreaCoeffT3 K * (subdiskAreaIntegral h ρ₀ / Real.pi) -
          (k / 2) * C * ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ₀ ^ (2 * (n + 1)) ≤
        (1 - a ^ 2) ^ 2 *
          (strengthenedAreaCoeffT3 K * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2) ^ 2) -
            (k / 2) * C * (ρ₀ ^ 2 / (1 - ρ₀ ^ 2))) := by
    rw [harea_eq]
    exact htail
  have h1k_id :
      (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) + k * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) =
        (1 + k) * (1 - a ^ 2) * (ρ₀ / (1 - ρ₀)) := by ring
  linarith [hmono_h, hmono_ref, hmono_g, hmono_area_mul, hsplit_h, href', hg_bd', htail',
    halg_nonpos, h1k_id]

/-- Refutation of sharpness of the area constant `8 * K^2 * (3*K + 1)^2 / ((5*K + 1)^2 * (K + 1)^2)`
in the normalized improved harmonic Bohr inequality for every `1 ≤ K`. -/
theorem not_sharp_area_coeff_T1 {K : ℝ} (hK : 1 ≤ K) :
    ∃ lam' : ℝ,
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) < lam' ∧
      ∀ (h g : ℂ → ℂ),
        DifferentiableOn ℂ h (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
        IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) →
        MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) →
        g 0 = 0 →
        ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ (K + 1) / (5 * K + 1) →
          (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
            (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
            lam' * (subdiskAreaIntegral h ρ / Real.pi) ≤ 1 :=
  ⟨strengthenedAreaCoeffT1 K, improved_area_coeff_lt_strengthened_T1 hK,
    fun _ _ hh hg hqc hmaps _ _ hρ0 hρ ↦ strengthened_theorem_T1_le_one hh hg hqc hmaps hρ0 hρ⟩

/-- Refutation of sharpness of the area constant `8 * K^2 * (3*K + 1)^2 / ((5*K + 1)^2 * (K + 1)^2)`
in the normalized refined improved harmonic Bohr inequality for every `1 < K`. -/
theorem not_sharp_area_coeff_T3 {K : ℝ} (hK : 1 < K) :
    ∃ lam' : ℝ,
      8 * K ^ 2 * (3 * K + 1) ^ 2 / ((5 * K + 1) ^ 2 * (K + 1) ^ 2) < lam' ∧
      ∀ (h g : ℂ → ℂ),
        DifferentiableOn ℂ h (ball (0 : ℂ) 1) →
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
        IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) →
        MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) →
        g 0 = 0 →
        ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ (K + 1) / (5 * K + 1) →
          (∑' n : ℕ, ‖taylorCoeffZero h n‖ * ρ ^ n) +
            (1 / (1 + ‖h 0‖) + ρ / (1 - ρ)) *
              (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) +
            (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) +
            lam' * (subdiskAreaIntegral h ρ / Real.pi) ≤ 1 :=
  ⟨strengthenedAreaCoeffT3 K, improved_area_coeff_lt_strengthened_T3 hK,
    fun _ _ hh hg hqc hmaps _ _ hρ0 hρ ↦ strengthened_theorem_T3_le_one hh hg hqc hmaps hρ0 hρ⟩

end StrengthenedAreaConstants

/-! ### 3. Sign discrepancy in the half-plane extremal candidate `h₄` -/

section HalfPlaneSignDiscrepancy

/-- Counterexample refuting the half-plane condition `∀ z ∈ ball (0 : ℂ) 1, (h₄ z).re < 1` for
the candidate map `h₄(z) = a - 2 * (1 - a) * (z / (1 + z))`: for every `a < 1`, the interior point
`-(1 / 2 : ℂ)` lies in `Metric.ball (0 : ℂ) 1` and satisfies `h₄(-(1 / 2 : ℂ)) = 2 - a`, hence
`1 < (h₄(-(1 / 2 : ℂ))).re`. -/
theorem counterexample_paper_h4_re_gt_one {a : ℝ} (ha : a < 1) :
    (-(1 / 2 : ℂ)) ∈ ball (0 : ℂ) 1 ∧
      ((a : ℂ) - 2 * (1 - (a : ℂ)) * ((-(1 / 2 : ℂ)) / (1 + -(1 / 2 : ℂ)))) =
        ((2 - a : ℝ) : ℂ) ∧
      1 < ((a : ℂ) - 2 * (1 - (a : ℂ)) *
        ((-(1 / 2 : ℂ)) / (1 + -(1 / 2 : ℂ)))).re ∧
      ¬ ∀ z ∈ ball (0 : ℂ) 1,
        ((a : ℂ) - 2 * (1 - (a : ℂ)) * (z / (1 + z))).re < 1 := by
  have hmem : (-(1 / 2 : ℂ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have heq :
      ((a : ℂ) - 2 * (1 - (a : ℂ)) * ((-(1 / 2 : ℂ)) / (1 + -(1 / 2 : ℂ)))) =
        ((2 - a : ℝ) : ℂ) := by
    push_cast
    ring
  have hgt :
      1 < ((a : ℂ) - 2 * (1 - (a : ℂ)) *
        ((-(1 / 2 : ℂ)) / (1 + -(1 / 2 : ℂ)))).re := by
    rw [heq, Complex.ofReal_re]
    linarith
  refine ⟨hmem, heq, hgt, fun hball ↦ ?_⟩
  linarith [hball (-(1 / 2 : ℂ)) hmem]

end HalfPlaneSignDiscrepancy

/-! ### 4. Evaluation-point discrepancy in the refined Bohr–Rogosinski sharpness map `h₇` -/

section RefinedBohrRogosinskiEvalPoint

/-- Counterexample refuting the claim that evaluating the real Blaschke involution
`h₇(z) = (a - z) / (1 - a * z)` at `z = +ρ` yields `((a + ρ) / (1 + a * ρ)) ^ p` and exceeds
`1` past the critical refined Bohr–Rogosinski radius:
1. For every `a ∈ (0, 1)`, `ρ ∈ (0, 1)`, and `0 < p`,
   `‖h₇(ρ)‖ ^ p < ((a + ρ) / (1 + a * ρ)) ^ p = ‖h₇(-ρ)‖ ^ p`.
2. At `K = 1` and `p = 1`, `ρ = 1 / 4` strictly exceeds the conformal refined Bohr–Rogosinski
   radius `√5 - 2`, yet for every `a ∈ [0, 1)` the conformal pair `(h₇, 0)` evaluated at
   `z = +(1 / 4 : ℂ)` still has refined Bohr–Rogosinski sum strictly less than `1`. -/
theorem counterexample_theorem_T4_eval_point :
    (∀ {a ρ p : ℝ}, 0 < a → a < 1 → 0 < ρ → ρ < 1 → 0 < p →
      ‖blaschkeInvol a (ρ : ℂ)‖ ^ p < ((a + ρ) / (1 + a * ρ)) ^ p) ∧
    (∀ {a : ℝ}, 0 ≤ a → a < 1 →
      IsKQuasiconformalHarmonicOn 1 (fun w ↦ blaschkeInvol a w + conj ((0 : ℂ → ℂ) w))
        (ball (0 : ℂ) 1) ∧
      1 / 4 > Real.sqrt 5 - 2 ∧
      ‖blaschkeInvol a (1 / 4 : ℂ)‖ ^ (1 : ℝ) +
        (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ *
          ‖(1 / 4 : ℂ)‖ ^ (n + 1)) +
        (1 / (1 + ‖blaschkeInvol a 0‖) + ‖(1 / 4 : ℂ)‖ / (1 - ‖(1 / 4 : ℂ)‖)) *
          (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 *
            ‖(1 / 4 : ℂ)‖ ^ (2 * (n + 1))) +
        (∑' n : ℕ, ‖taylorCoeffZero (0 : ℂ → ℂ) (n + 1)‖ * ‖(1 / 4 : ℂ)‖ ^ (n + 1)) < 1) := by
  refine ⟨?_, ?_⟩
  · intro a ρ p ha0 ha1 hρ0 hρ1 hp
    have h1aρ : 0 < 1 - a * ρ := by nlinarith
    have h1paρ : 0 < 1 + a * ρ := by positivity
    have heval : blaschkeInvol a (ρ : ℂ) = (((a - ρ) / (1 - a * ρ) : ℝ) : ℂ) := by
      rw [blaschkeInvol_apply]
      push_cast
      ring
    have hnorm_pos : ‖blaschkeInvol a (ρ : ℂ)‖ = |a - ρ| / (1 - a * ρ) := by
      rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h1aρ]
    have hlt_base : ‖blaschkeInvol a (ρ : ℂ)‖ < (a + ρ) / (1 + a * ρ) := by
      rw [hnorm_pos, div_lt_div_iff₀ h1aρ h1paρ]
      rcases le_total ρ a with hρa | haρ
      · rw [abs_of_nonneg (sub_nonneg.mpr hρa)]
        have hdiff : (a + ρ) * (1 - a * ρ) - (a - ρ) * (1 + a * ρ) = 2 * ρ * (1 - a ^ 2) := by
          ring
        have hpos : 0 < 2 * ρ * (1 - a ^ 2) := mul_pos (by positivity) (by nlinarith)
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr haρ)]
        have hdiff :
            (a + ρ) * (1 - a * ρ) - -(a - ρ) * (1 + a * ρ) = 2 * a * (1 - ρ ^ 2) := by
          ring
        have hpos : 0 < 2 * a * (1 - ρ ^ 2) := mul_pos (by positivity) (by nlinarith)
        linarith
    exact Real.rpow_lt_rpow (norm_nonneg _) hlt_base hp
  · intro a ha0 ha1
    have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
    have hqc :
        IsKQuasiconformalHarmonicOn 1 (fun w ↦ blaschkeInvol a w + conj ((0 : ℂ → ℂ) w))
          (ball (0 : ℂ) 1) := by
      refine isKQuasiconformalHarmonicOn_add_conj_of_deriv_ne_zero
        ((differentiableOn_blaschkeInvol ha_abs).analyticOnNhd isOpen_ball)
        analyticOnNhd_const le_rfl (fun z hz ↦ ?_) (fun z _ ↦ by simp [beltramiEccentricity_one])
      have hden_ne : (1 : ℂ) - (a : ℂ) * z ≠ 0 := by
        have hlt : ‖(a : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          nlinarith [abs_nonneg a, norm_nonneg z]
        intro h0
        have h1 : ‖(1 : ℂ)‖ = ‖(a : ℂ) * z‖ := congrArg norm (sub_eq_zero.mp h0)
        rw [norm_one] at h1
        linarith
      rw [(hasDerivAt_blaschkeInvol a hden_ne).deriv]
      have ha2_ne : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
        rw [show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by nlinarith)
      exact neg_ne_zero.mpr (div_ne_zero ha2_ne (pow_ne_zero 2 hden_ne))
    have hrad_gt : Real.sqrt 5 - 2 < 1 / 4 := by
      have hsq : Real.sqrt 5 < 9 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    have hz_norm : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    have htail := refined_bohr_tail_one_blaschkeInvol_eq ha_abs (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    have h0_norm : ‖blaschkeInvol a 0‖ = a := by
      rw [blaschkeInvol_zero_right, Complex.norm_of_nonneg ha0]
    rw [h0_norm] at htail
    have hg0 : (∑' n : ℕ, ‖taylorCoeffZero (0 : ℂ → ℂ) (n + 1)‖ * (1 / 4 : ℝ) ^ (n + 1)) = 0 := by
      simp
    have heval : blaschkeInvol a (1 / 4 : ℂ) = (((4 * a - 1) / (4 - a) : ℝ) : ℂ) := by
      rw [blaschkeInvol_apply]
      push_cast
      have h4a_ne : (4 : ℂ) - (a : ℂ) ≠ 0 := by
        rw [show (4 : ℂ) - (a : ℂ) = ((4 - a : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      have h1a_ne : (1 : ℂ) - (a : ℂ) * (1 / 4) ≠ 0 := by
        rw [show (1 : ℂ) - (a : ℂ) * (1 / 4) = (((4 - a) / 4 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [h4a_ne, h1a_ne]
    have hnorm_q : ‖blaschkeInvol a (1 / 4 : ℂ)‖ = |4 * a - 1| / (4 - a) := by
      rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by linarith : (0 : ℝ) < 4 - a)]
    have hsum_lt : |4 * a - 1| / (4 - a) + (1 - a ^ 2) / 3 < 1 := by
      have h4a_pos : 0 < 4 - a := by linarith
      rcases le_total a (1 / 4) with ha_le | ha_gt
      · have hq_le : |4 * a - 1| / (4 - a) ≤ 1 / 4 := by
          rw [abs_of_nonpos (by linarith), div_le_iff₀ h4a_pos]
          linarith
        have htail_le : (1 - a ^ 2) / 3 ≤ 1 / 3 := by nlinarith [sq_nonneg a]
        linarith
      · rw [abs_of_nonneg (by linarith), div_add_div _ _ h4a_pos.ne' (by norm_num),
          div_lt_one (by linarith)]
        nlinarith [sq_nonneg a]
    refine ⟨hqc, hrad_gt, ?_⟩
    rw [hz_norm, hnorm_q, Real.rpow_one, hg0, add_zero, add_assoc, h0_norm, htail]
    linarith [show (1 - a ^ 2) * (1 / 4) / (1 - 1 / 4) = (1 - a ^ 2) / 3 by ring]

end RefinedBohrRogosinskiEvalPoint

end Papers.arxiv_2411_03352
