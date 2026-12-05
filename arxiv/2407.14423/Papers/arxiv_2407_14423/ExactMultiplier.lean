module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drabek, Stephen B Robinson, Shohreh
   Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
   Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423,
   https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel Drábek, Stephen B. Robinson, and
Shohreh Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423 (v1),
https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2407_14423/README.md.
-/

public import Papers.arxiv_2407_14423.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact-Multiplier Variational Iteration Convergence for the Klein-Gordon Problem

Formalization of the analyticity of the Airy spatial profile and separated exact Klein-Gordon
solution, the smoothness, initial value problem, and Green's identity for the exact Lagrange
multiplier `λ(r, s)`, and the uniform convergence theorem for the full-multiplier VIM iteration
scheme from Pavel Drábek, Stephen B. Robinson, and Shohreh Gholizadeh Siahmazgi, *On the
Convergence of the Variational Iteration Method for Klein-Gordon Problems with Variable
Coefficients II* (`arXiv:2407.14423v1`).

## Main declarations

* `Papers.arxiv_2407_14423.abs_airyCoeff_le_one`,
  `Papers.arxiv_2407_14423.abs_airyCoeff_le_pow_div_factorial`,
  `Papers.arxiv_2407_14423.summable_airyCoeff_mul_pow`,
* `Papers.arxiv_2407_14423.hasSum_airyProfile`, `Papers.arxiv_2407_14423.contDiff_airyProfile`,
  `Papers.arxiv_2407_14423.deriv_airyProfile_zero`,
  `Papers.arxiv_2407_14423.airyResidual_airyProfile`: coefficient estimates, global convergence,
  real analyticity, initial slope, and Airy ODE verification for `airyProfile`.
* `Papers.arxiv_2407_14423.kleinGordonResidual_kleinGordonSol`,
  `Papers.arxiv_2407_14423.deriv_kleinGordonSol_zero_left`: verification that `kleinGordonSol`
  solves the variable-coefficient Klein-Gordon initial value problem.
* `Papers.arxiv_2407_14423.abs_lagrangeCoeff_le`,
  `Papers.arxiv_2407_14423.summable_lagrangeCoeff_mul_sub_pow`,
  `Papers.arxiv_2407_14423.hasSum_lagrangeMultiplier`,
  `Papers.arxiv_2407_14423.contDiff_lagrangeMultiplier`,
  `Papers.arxiv_2407_14423.contDiff_lagrangeMultiplier_right`,
  `Papers.arxiv_2407_14423.lagrangeMultiplier_ode`,
  `Papers.arxiv_2407_14423.deriv_lagrangeMultiplier_diag`: coefficient bounds, convergence, joint
  real analyticity, and ODE IVP characterization for `lagrangeMultiplier`.
* `Papers.arxiv_2407_14423.greens_identity_lagrangeMultiplier_general`,
  `Papers.arxiv_2407_14423.greens_identity_lagrangeMultiplier`: Green's inverse identity for the
  auxiliary spatial Airy operator on `C^2` functions.
* `Papers.arxiv_2407_14423.contDiff_vimProfileIter`,
  `Papers.arxiv_2407_14423.vimProfileIter_at_zero`,
  `Papers.arxiv_2407_14423.deriv_vimProfileIter_at_zero`,
  `Papers.arxiv_2407_14423.vimProfileIter_sub_airyProfile_succ`,
  `Papers.arxiv_2407_14423.vimIter_eq_exp_mul_profile`,
  `Papers.arxiv_2407_14423.abs_vimProfileIter_sub_airyProfile_le`,
  `Papers.arxiv_2407_14423.tendstoUniformlyOn_vimProfileIter`,
  `Papers.arxiv_2407_14423.tendstoUniformlyOn_vimIter`: regularity, boundary normalization,
  Volterra error recurrence, separation of variables, factorial error decay, and uniform
  convergence on `[-R, R] × ℝ` for the exact-multiplier VIM iterates.

## Source correspondence

* `main.tex` (`arXiv:2407.14423v1`):
  - Section 1 (`\eqref{IVP}`, `\eqref{solution}`, `\eqref{recursionrelation1}`, ll. 77–96):
    `abs_airyCoeff_le_one`, `abs_airyCoeff_le_pow_div_factorial`, `summable_airyCoeff_mul_pow`,
    `hasSum_airyProfile`, `contDiff_airyProfile`, `deriv_airyProfile_zero`,
    `airyResidual_airyProfile`, `kleinGordonResidual_kleinGordonSol`,
    `deriv_kleinGordonSol_zero_left`.
  - Sections 1, 2.2–2.3, & 3.1 (`\eqref{lambda}`, `\eqref{recursionrelation2}`,
    `\eqref{InverseEquality}`, ll. 98–106, 203–205, 270–291):
    `abs_lagrangeCoeff_le`, `summable_lagrangeCoeff_mul_sub_pow`, `hasSum_lagrangeMultiplier`,
    `contDiff_lagrangeMultiplier`, `contDiff_lagrangeMultiplier_right`, `lagrangeMultiplier_ode`,
    `deriv_lagrangeMultiplier_diag`, `greens_identity_lagrangeMultiplier_general`,
    `greens_identity_lagrangeMultiplier`.
  - Sections 1 & 4.1 (`\label{convergence1}`, ll. 122–124, 434–465):
    `contDiff_vimProfileIter`, `vimProfileIter_at_zero`, `deriv_vimProfileIter_at_zero`,
    `vimProfileIter_sub_airyProfile_succ`, `vimIter_eq_exp_mul_profile`,
    `abs_vimProfileIter_sub_airyProfile_le`, `tendstoUniformlyOn_vimProfileIter`,
    `tendstoUniformlyOn_vimIter`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_14423

/-! ### Private factorial and power-series helpers -/

private lemma half_factorial_mul_ge {k : ℕ} (hk : 3 ≤ k) :
    2 * (k / 2).factorial ≤ ((k - 3) / 2).factorial * (k * (k - 1)) ∧
      2 * (k / 2).factorial ≤ ((k - 2) / 2).factorial * (k * (k - 1)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
    have hdiv1 : 2 * (q + 2) / 2 = q + 2 := by omega
    have hdiv2 : (2 * (q + 2) - 2) / 2 = q + 1 := by omega
    have hdiv3 : (2 * (q + 2) - 3) / 2 = q := by omega
    rw [hdiv1, hdiv2, hdiv3, Nat.factorial_succ (q + 1), Nat.factorial_succ q]
    have hsub1 : 2 * (q + 2) - 1 = 2 * q + 3 := by omega
    have h1 : 2 * ((q + 2) * (q + 1)) ≤ 2 * (q + 2) * (2 * (q + 2) - 1) := by
      rw [hsub1]; nlinarith
    have h2 : 2 * (q + 2) ≤ 2 * (q + 2) * (2 * (q + 2) - 1) := by
      rw [hsub1]; nlinarith
    have hg1 : 2 * ((q + 1 + 1) * ((q + 1) * q.factorial)) ≤
        q.factorial * (2 * (q + 2) * (2 * (q + 2) - 1)) := by
      calc
        2 * ((q + 1 + 1) * ((q + 1) * q.factorial))
            = 2 * ((q + 2) * (q + 1)) * q.factorial := by ring
        _ ≤ 2 * (q + 2) * (2 * (q + 2) - 1) * q.factorial := Nat.mul_le_mul_right _ h1
        _ = q.factorial * (2 * (q + 2) * (2 * (q + 2) - 1)) := by ring
    have hg2 : 2 * ((q + 1 + 1) * ((q + 1) * q.factorial)) ≤
        (q + 1) * q.factorial * (2 * (q + 2) * (2 * (q + 2) - 1)) := by
      calc
        2 * ((q + 1 + 1) * ((q + 1) * q.factorial))
            = 2 * (q + 2) * ((q + 1) * q.factorial) := by ring
        _ ≤ 2 * (q + 2) * (2 * (q + 2) - 1) * ((q + 1) * q.factorial) := Nat.mul_le_mul_right _ h2
        _ = (q + 1) * q.factorial * (2 * (q + 2) * (2 * (q + 2) - 1)) := by ring
    exact ⟨hg1, hg2⟩
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hdiv1 : (2 * (q + 1) + 1) / 2 = q + 1 := by omega
    have hdiv2 : (2 * (q + 1) + 1 - 2) / 2 = q := by omega
    have hdiv3 : (2 * (q + 1) + 1 - 3) / 2 = q := by omega
    rw [hdiv1, hdiv2, hdiv3, Nat.factorial_succ q]
    have hsub2 : 2 * (q + 1) + 1 - 1 = 2 * q + 2 := by omega
    have h1 : 2 * (q + 1) ≤ (2 * (q + 1) + 1) * (2 * (q + 1) + 1 - 1) := by
      rw [hsub2]; nlinarith
    have hmain : 2 * ((q + 1) * q.factorial) ≤
        q.factorial * ((2 * (q + 1) + 1) * (2 * (q + 1) + 1 - 1)) := by
      nlinarith [Nat.mul_le_mul_right q.factorial h1]
    exact ⟨hmain, hmain⟩

private lemma half_factorial_mul_ge_real {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) * ((k / 2).factorial : ℝ) ≤
        (((k - 3) / 2).factorial : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ∧
      (2 : ℝ) * ((k / 2).factorial : ℝ) ≤
        (((k - 2) / 2).factorial : ℝ) * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
  exact ⟨mod_cast (half_factorial_mul_ge hk).1, mod_cast (half_factorial_mul_ge hk).2⟩

private lemma add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    calc
      k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h2 _
      _ = 2 ^ (k + 1) := by ring

private lemma summable_pow_div_half_factorial (c : ℝ) :
    Summable (fun k : ℕ ↦ c ^ k / ((k / 2).factorial : ℝ)) := by
  have he : Summable (fun k : ℕ ↦ c ^ (2 * k) / (((2 * k) / 2).factorial : ℝ)) := by
    refine (Real.summable_pow_div_factorial (c ^ 2)).congr fun k ↦ ?_
    have hdiv : 2 * k / 2 = k := by omega
    rw [hdiv, pow_mul]
  have ho : Summable (fun k : ℕ ↦ c ^ (2 * k + 1) / (((2 * k + 1) / 2).factorial : ℝ)) := by
    refine ((Real.summable_pow_div_factorial (c ^ 2)).mul_left c).congr fun k ↦ ?_
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv, pow_succ c (2 * k), pow_mul c 2 k]
    ring
  exact he.even_add_odd ho

private lemma seriesFun_summable {a : ℕ → ℝ} {A C : ℝ}
    (ha : ∀ k : ℕ, |a k| ≤ A * C ^ k / ((k / 2).factorial : ℝ)) (r₀ s : ℝ) :
    Summable (fun k : ℕ ↦ a k * (s - r₀) ^ k) := by
  refine Summable.of_norm_bounded ((summable_pow_div_half_factorial (C * |s - r₀|)).mul_left A)
    fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine (mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (abs_nonneg _) k)).trans_eq ?_
  rw [mul_pow]
  ring

private lemma seriesFun_analyticOnNhd {a : ℕ → ℝ} {A C : ℝ}
    (ha : ∀ k : ℕ, |a k| ≤ A * C ^ k / ((k / 2).factorial : ℝ)) (r₀ : ℝ) :
    AnalyticOnNhd ℝ (fun s : ℝ ↦ ∑' k : ℕ, a k * (s - r₀) ^ k) Set.univ := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦ ?_
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_pow_div_half_factorial (C * (r : ℝ))).mul_left A)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (ha k) (pow_nonneg r.coe_nonneg k)).trans_eq ?_
    rw [mul_pow]
    ring
  have hfps : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    have h0 : (0 : ENNReal) < p.radius := hrad ▸ WithTop.top_pos
    simpa [hrad] using p.hasFPowerSeriesOnBall h0
  have hsum_an : AnalyticOnNhd ℝ p.sum Set.univ := fun _ _ ↦ hfps.analyticAt_of_mem (by simp)
  have hcomp : AnalyticOnNhd ℝ (fun s : ℝ ↦ p.sum (s - r₀)) Set.univ :=
    hsum_an.comp (analyticOnNhd_id.sub analyticOnNhd_const) (Set.mapsTo_univ _ _)
  refine hcomp.congr isOpen_univ fun s _ ↦ ?_
  rw [show p.sum (s - r₀) = FormalMultilinearSeries.ofScalarsSum a (s - r₀) from rfl,
    FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]

private lemma seriesFun_hasDerivAt {a : ℕ → ℝ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ k : ℕ, |a k| ≤ A * C ^ k / ((k / 2).factorial : ℝ)) (r₀ s : ℝ) :
    HasDerivAt (fun y ↦ ∑' k : ℕ, a k * (y - r₀) ^ k)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * a (k + 1) * (s - r₀) ^ k) s := by
  let R : ℝ := |s - r₀| + 1
  have hR : 0 < R := by positivity
  let t : Set ℝ := Metric.ball r₀ R
  let g : ℕ → ℝ → ℝ := fun k y ↦ a k * (y - r₀) ^ k
  let g' : ℕ → ℝ → ℝ := fun k y ↦
    if k = 0 then 0 else (k : ℝ) * a k * (y - r₀) ^ (k - 1)
  let u : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else (A * C) * ((2 * C * R) ^ (k - 1) / (((k - 1) / 2).factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun k : ℕ ↦ u (k + 1)) =
        fun k : ℕ ↦ (A * C) * ((2 * C * R) ^ k / ((k / 2).factorial : ℝ)) := by
      ext k; simp [u]
    rw [hshift]
    exact (summable_pow_div_half_factorial (2 * C * R)).mul_left (A * C)
  have hg : ∀ (k : ℕ) (y : ℝ), y ∈ t → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero => simpa [g, g'] using hasDerivAt_const y (a 0)
    | succ m =>
      have hmul := (((hasDerivAt_id y).sub_const r₀).pow (m + 1)).const_mul (a (m + 1))
      simpa [g, g', mul_assoc, mul_left_comm, mul_comm] using hmul
  have hg_bound : ∀ (k : ℕ) (y : ℝ), y ∈ t → ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ m =>
      have hy_dist : |y - r₀| < R := by simpa [t, Metric.mem_ball, Real.dist_eq] using hy
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := mod_cast add_one_le_two_pow m
      have hfac_le : ((m / 2).factorial : ℝ) ≤ (((m + 1) / 2).factorial : ℝ) :=
        mod_cast Nat.factorial_le (by omega)
      have hfac_pos : (0 : ℝ) < ((m / 2).factorial : ℝ) := by positivity
      have ha_m1 : |a (m + 1)| ≤ A * C ^ (m + 1) / ((m / 2).factorial : ℝ) :=
        (ha (m + 1)).trans (div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le)
      have hnorm : ‖g' (m + 1) y‖ = ((m + 1 : ℕ) : ℝ) * |a (m + 1)| * |y - r₀| ^ m := by
        dsimp only [g']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      rw [hnorm]
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hmul1 : ((m + 1 : ℕ) : ℝ) * |a (m + 1)| ≤
          (2 : ℝ) ^ m * (A * C ^ (m + 1) / ((m / 2).factorial : ℝ)) :=
        mul_le_mul hm_le ha_m1 (abs_nonneg _) (by positivity)
      have hmul2 := mul_le_mul hmul1 (pow_le_pow_left₀ (abs_nonneg _) hy_dist.le m)
        (pow_nonneg (abs_nonneg _) m) (by positivity)
      refine hmul2.trans_eq ?_
      rw [pow_succ, mul_pow, mul_pow]
      ring
  have hs_mem : s ∈ t := Metric.mem_ball.mpr (by rw [Real.dist_eq]; linarith)
  have hr₀_mem : r₀ ∈ t := Metric.mem_ball_self hR
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball r₀ R).isPreconnected hg hg_bound hr₀_mem
    (seriesFun_summable ha r₀ r₀) hs_mem
  have hg'_sum : Summable (fun k : ℕ ↦ g' k s) :=
    Summable.of_norm_bounded hu fun k ↦ hg_bound k s hs_mem
  rw [hg'_sum.tsum_eq_zero_add] at hd
  simpa [g, g'] using hd

private lemma seriesFun_deriv_coeff_bound {a : ℕ → ℝ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ k : ℕ, |a k| ≤ A * C ^ k / ((k / 2).factorial : ℝ)) (k : ℕ) :
    |((k + 1 : ℕ) : ℝ) * a (k + 1)| ≤ (A * C) * (2 * C) ^ k / ((k / 2).factorial : ℝ) := by
  have hm_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := mod_cast add_one_le_two_pow k
  have hfac_le : ((k / 2).factorial : ℝ) ≤ (((k + 1) / 2).factorial : ℝ) :=
    mod_cast Nat.factorial_le (by omega)
  have hfac_pos : (0 : ℝ) < ((k / 2).factorial : ℝ) := by positivity
  rw [abs_mul, Nat.abs_cast]
  have ha_k1 : |a (k + 1)| ≤ A * C ^ (k + 1) / ((k / 2).factorial : ℝ) :=
    (ha (k + 1)).trans (div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le)
  have hbound : ((k + 1 : ℕ) : ℝ) * |a (k + 1)| ≤
      (2 : ℝ) ^ k * (A * C ^ (k + 1) / ((k / 2).factorial : ℝ)) :=
    mul_le_mul hm_le ha_k1 (abs_nonneg _) (by positivity)
  refine hbound.trans_eq ?_
  rw [pow_succ, mul_pow]
  ring

private lemma seriesFun_deriv_eq {a : ℕ → ℝ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ k : ℕ, |a k| ≤ A * C ^ k / ((k / 2).factorial : ℝ)) (r₀ : ℝ) :
    deriv (fun y ↦ ∑' k : ℕ, a k * (y - r₀) ^ k) =
      fun s ↦ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * a (k + 1) * (s - r₀) ^ k :=
  funext fun s ↦ (seriesFun_hasDerivAt hA hC ha r₀ s).deriv

private lemma seriesFun_second_deriv_eq {a : ℕ → ℝ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ k : ℕ, |a k| ≤ A * C ^ k / ((k / 2).factorial : ℝ)) (r₀ s : ℝ) :
    deriv (deriv (fun y ↦ ∑' k : ℕ, a k * (y - r₀) ^ k)) s =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * a (k + 2) * (s - r₀) ^ k := by
  rw [seriesFun_deriv_eq hA hC ha r₀]
  have hb := seriesFun_hasDerivAt (mul_nonneg hA hC) (mul_nonneg (by norm_num) hC)
    (seriesFun_deriv_coeff_bound hA hC ha) r₀ s
  refine hb.deriv.trans (tsum_congr fun k ↦ ?_)
  push_cast
  ring

private lemma seriesFun_second_deriv_summable {a : ℕ → ℝ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : ∀ k : ℕ, |a k| ≤ A * C ^ k / ((k / 2).factorial : ℝ)) (r₀ s : ℝ) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * a (k + 2) * (s - r₀) ^ k) := by
  have hb1 := seriesFun_deriv_coeff_bound hA hC ha
  have hb2 := seriesFun_deriv_coeff_bound (mul_nonneg hA hC) (mul_nonneg (by norm_num) hC) hb1
  have hsum := seriesFun_summable hb2 r₀ s
  refine hsum.congr fun k ↦ ?_
  push_cast
  ring

/-! ### Airy power series analyticity and Klein-Gordon IVP -/

/-- Magnitude bound `|a_k| ≤ 1` for all Airy power-series coefficients. -/
theorem abs_airyCoeff_le_one (k : ℕ) : |airyCoeff k| ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [airyCoeff_zero]
    | 1 => simp [airyCoeff_one]
    | 2 => rw [airyCoeff_two]; norm_num
    | m + 3 =>
      have hm0 := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      rw [airyCoeff_add_three, abs_div, abs_neg]
      have hden : (6 : ℝ) ≤ |(((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))| := by
        rw [abs_of_pos (by positivity)]
        have h1 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := mod_cast (by omega : 3 ≤ m + 3)
        have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := mod_cast (by omega : 2 ≤ m + 2)
        nlinarith
      have hnum : |airyCoeff m + airyCoeff (m + 1)| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      exact (div_le_div₀ (by norm_num) hnum (by norm_num) hden).trans (by norm_num)

/-- Factorial decay bound `|a_k| ≤ 2^k / (k / 2)!` for Airy power-series coefficients. -/
theorem abs_airyCoeff_le_pow_div_factorial (k : ℕ) :
    |airyCoeff k| ≤ (2 : ℝ) ^ k / ((k / 2).factorial : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [airyCoeff_zero]
    | 1 => rw [airyCoeff_one]; norm_num
    | 2 => rw [airyCoeff_two]; norm_num
    | m + 3 =>
      have hfac := half_factorial_mul_ge_real (k := m + 3) (by omega)
      have hfac3 : (2 : ℝ) * (((m + 3) / 2).factorial : ℝ) ≤
          ((m / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
        simpa [Nat.add_sub_cancel] using hfac.1
      have hfac2 : (2 : ℝ) * (((m + 3) / 2).factorial : ℝ) ≤
          (((m + 1) / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
        simpa [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] using hfac.2
      have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      have hden_pos : (0 : ℝ) < (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by positivity
      have ht1 : |airyCoeff m| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ m / (2 * (((m + 3) / 2).factorial : ℝ)) := by
        calc
          |airyCoeff m| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
              ≤ ((2 : ℝ) ^ m / ((m / 2).factorial : ℝ)) /
                (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right ih0 hden_pos.le
          _ = (2 : ℝ) ^ m / (((m / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) :=
              div_div _ _ _
          _ ≤ (2 : ℝ) ^ m / (2 * (((m + 3) / 2).factorial : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hfac3
      have ht2 : |airyCoeff (m + 1)| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (m + 1) / (2 * (((m + 3) / 2).factorial : ℝ)) := by
        calc
          |airyCoeff (m + 1)| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
              ≤ ((2 : ℝ) ^ (m + 1) / (((m + 1) / 2).factorial : ℝ)) /
                (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right ih1 hden_pos.le
          _ = (2 : ℝ) ^ (m + 1) /
                ((((m + 1) / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) :=
              div_div _ _ _
          _ ≤ (2 : ℝ) ^ (m + 1) / (2 * (((m + 3) / 2).factorial : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hfac2
      rw [airyCoeff_add_three, abs_div, abs_neg, abs_of_pos hden_pos]
      calc
        |airyCoeff m + airyCoeff (m + 1)| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
            ≤ (|airyCoeff m| + |airyCoeff (m + 1)|) / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (abs_add_le _ _) hden_pos.le
        _ = |airyCoeff m| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) +
              |airyCoeff (m + 1)| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := add_div _ _ _
        _ ≤ ((2 : ℝ) ^ m + (2 : ℝ) ^ (m + 1)) / (2 * (((m + 3) / 2).factorial : ℝ)) := by
            rw [add_div]; exact add_le_add ht1 ht2
        _ ≤ (2 : ℝ) ^ (m + 3) / (((m + 3) / 2).factorial : ℝ) := by
            have hpow : (2 : ℝ) ^ m + (2 : ℝ) ^ (m + 1) ≤ 2 * (2 : ℝ) ^ (m + 3) := by
              have hp1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
              have hp3 : (2 : ℝ) ^ (m + 3) = 8 * (2 : ℝ) ^ m := by ring
              have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
              linarith [hp1, hp3]
            calc
              ((2 : ℝ) ^ m + (2 : ℝ) ^ (m + 1)) / (2 * (((m + 3) / 2).factorial : ℝ))
                  ≤ (2 * (2 : ℝ) ^ (m + 3)) / (2 * (((m + 3) / 2).factorial : ℝ)) :=
                  div_le_div_of_nonneg_right hpow (by positivity)
              _ = (2 : ℝ) ^ (m + 3) / (((m + 3) / 2).factorial : ℝ) := by ring

private lemma abs_airyCoeff_bound (k : ℕ) :
    |airyCoeff k| ≤ 1 * (2 : ℝ) ^ k / ((k / 2).factorial : ℝ) := by
  simpa only [one_mul] using abs_airyCoeff_le_pow_div_factorial k

/-- Summability of the Airy power series `∑' k, a_k r^k` for every real `r`. -/
theorem summable_airyCoeff_mul_pow (r : ℝ) : Summable (fun k : ℕ ↦ airyCoeff k * r ^ k) := by
  simpa only [sub_zero] using seriesFun_summable abs_airyCoeff_bound 0 r

/-- Summation identity `HasSum (fun k ↦ a_k r^k) (airyProfile r)` for all `r : ℝ`. -/
theorem hasSum_airyProfile (r : ℝ) :
    HasSum (fun k : ℕ ↦ airyCoeff k * r ^ k) (airyProfile r) := by
  rw [airyProfile_def]
  exact (summable_airyCoeff_mul_pow r).hasSum

/-- Global real analyticity `ContDiff ℝ ⊤` of `airyProfile`. -/
theorem contDiff_airyProfile : ContDiff ℝ ⊤ airyProfile := by
  have hfun : airyProfile = fun r : ℝ ↦ ∑' k : ℕ, airyCoeff k * (r - 0) ^ k := by
    ext r; simp [airyProfile_def]
  rw [hfun]
  exact (seriesFun_analyticOnNhd abs_airyCoeff_bound 0).contDiff

/-- Vanishing of the initial spatial slope `deriv airyProfile 0 = 0`. -/
theorem deriv_airyProfile_zero : deriv airyProfile 0 = 0 := by
  have hfun : airyProfile = fun r : ℝ ↦ ∑' k : ℕ, airyCoeff k * (r - 0) ^ k := by
    ext r; simp [airyProfile_def]
  rw [hfun, seriesFun_deriv_eq zero_le_one (by norm_num) abs_airyCoeff_bound 0]
  have hterm : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * airyCoeff (k + 1) * (0 - 0 : ℝ) ^ k = 0 := by
    intro k
    cases k with
    | zero => simp [airyCoeff_one]
    | succ m => simp
  exact (tsum_congr hterm).trans tsum_zero

/-- Verification that `airyProfile` satisfies the separated Airy ODE
`φ''(r) + r φ(r) + φ(r) = 0`. -/
theorem airyResidual_airyProfile (r : ℝ) : airyResidual airyProfile r = 0 := by
  have hfun : airyProfile = fun y : ℝ ↦ ∑' k : ℕ, airyCoeff k * (y - 0) ^ k := by
    ext y; simp [airyProfile_def]
  have hd2 : deriv (deriv airyProfile) r =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * airyCoeff (k + 2) * r ^ k := by
    rw [hfun]
    simpa only [sub_zero] using
      seriesFun_second_deriv_eq zero_le_one (by norm_num) abs_airyCoeff_bound 0 r
  have hd2_sum : Summable (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * airyCoeff (k + 2) * r ^ k) := by
    simpa only [sub_zero] using
      seriesFun_second_deriv_summable zero_le_one (by norm_num) abs_airyCoeff_bound 0 r
  have hr_sum : Summable (fun k : ℕ ↦ r * (airyCoeff k * r ^ k)) :=
    (summable_airyCoeff_mul_pow r).mul_left r
  have hp_sum := summable_airyCoeff_mul_pow r
  have hterm_rec : ∀ j : ℕ,
      ((j + 1 + 2 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) * airyCoeff (j + 1 + 2) * r ^ (j + 1) =
        -(airyCoeff j + airyCoeff (j + 1)) * r ^ (j + 1) := by
    intro j
    have hden : (((j + 3 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega, airyCoeff_add_three j]
    field_simp [hden]
  have hsplit_d2 :
      deriv (deriv airyProfile) r =
        -1 + ∑' k : ℕ, -(airyCoeff k + airyCoeff (k + 1)) * r ^ (k + 1) := by
    rw [hd2, hd2_sum.tsum_eq_zero_add]
    have h0 : ((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * airyCoeff (0 + 2) * r ^ 0 = -1 := by
      rw [show (0 + 2 : ℕ) = 2 by rfl, airyCoeff_two]; norm_num
    rw [h0]
    congr 1
    exact tsum_congr hterm_rec
  have hsplit_p : airyProfile r = 1 + ∑' k : ℕ, airyCoeff (k + 1) * r ^ (k + 1) := by
    rw [airyProfile_def, hp_sum.tsum_eq_zero_add]; simp [airyCoeff_zero]
  have hsplit_rp : r * airyProfile r = ∑' k : ℕ, airyCoeff k * r ^ (k + 1) := by
    rw [airyProfile_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ]; ring
  have hs1 : Summable (fun k : ℕ ↦ -(airyCoeff k + airyCoeff (k + 1)) * r ^ (k + 1)) :=
    ((summable_nat_add_iff 1).mpr hd2_sum).congr hterm_rec
  have hs2 : Summable (fun k : ℕ ↦ airyCoeff k * r ^ (k + 1)) :=
    hr_sum.congr fun k ↦ by rw [pow_succ]; ring
  have hs3 : Summable (fun k : ℕ ↦ airyCoeff (k + 1) * r ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hp_sum
  rw [airyResidual_def, hsplit_d2, hsplit_rp, hsplit_p]
  have hcomb :
      (∑' k : ℕ, -(airyCoeff k + airyCoeff (k + 1)) * r ^ (k + 1)) +
        (∑' k : ℕ, airyCoeff k * r ^ (k + 1)) +
        (∑' k : ℕ, airyCoeff (k + 1) * r ^ (k + 1)) = 0 := by
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
    have hzero : (fun k : ℕ ↦
        -(airyCoeff k + airyCoeff (k + 1)) * r ^ (k + 1) +
          airyCoeff k * r ^ (k + 1) + airyCoeff (k + 1) * r ^ (k + 1)) = fun _ ↦ 0 := by
      ext k; ring
    rw [hzero, tsum_zero]
  linarith [hcomb]

private lemma hasDerivAt_cexp_I_mul (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * (τ : ℂ)) Complex.I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
    (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).scomp t hlin

/-- Verification that `kleinGordonSol` satisfies `u_{rr} - u_{tt} + r u = 0` everywhere. -/
theorem kleinGordonResidual_kleinGordonSol (r t : ℝ) :
    kleinGordonResidual kleinGordonSol r t = 0 := by
  have h1 : ContDiff ℝ 2 airyProfile := contDiff_airyProfile.of_le (mod_cast le_top)
  have hdr1 : ∀ s : ℝ, HasDerivAt (fun s' ↦ kleinGordonSol s' t)
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.ofReal (deriv airyProfile s)) s := by
    intro s
    have hda := (h1.differentiable (by norm_num) s).hasDerivAt
    simpa only [kleinGordonSol_def] using
      hda.ofReal_comp.const_mul (Complex.exp (Complex.I * (t : ℂ)))
  have hderiv_r : (fun s ↦ deriv (fun s' ↦ kleinGordonSol s' t) s) =
      fun s ↦ Complex.exp (Complex.I * (t : ℂ)) * Complex.ofReal (deriv airyProfile s) :=
    funext fun s ↦ (hdr1 s).deriv
  have hdr2 : HasDerivAt (fun s ↦ deriv (fun s' ↦ kleinGordonSol s' t) s)
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.ofReal (deriv (deriv airyProfile) r)) r := by
    rw [hderiv_r]
    exact (h1.differentiable_deriv_two r).hasDerivAt.ofReal_comp.const_mul _
  have hdt1 : ∀ τ : ℝ, HasDerivAt (fun τ' ↦ kleinGordonSol r τ')
      (Complex.I * Complex.exp (Complex.I * (τ : ℂ)) * (airyProfile r : ℂ)) τ := fun τ ↦ by
    simpa only [kleinGordonSol_def] using (hasDerivAt_cexp_I_mul τ).mul_const (airyProfile r : ℂ)
  have hderiv_t : (fun τ : ℝ ↦ deriv (fun τ' ↦ kleinGordonSol r τ') τ) =
      fun τ : ℝ ↦ Complex.I * Complex.exp (Complex.I * (τ : ℂ)) * (airyProfile r : ℂ) :=
    funext fun τ ↦ (hdt1 τ).deriv
  have hdt2 : HasDerivAt (fun τ ↦ deriv (fun τ' ↦ kleinGordonSol r τ') τ)
      (Complex.I * (Complex.I * Complex.exp (Complex.I * (t : ℂ))) * (airyProfile r : ℂ)) t := by
    rw [hderiv_t]
    simpa only [mul_assoc] using
      ((hasDerivAt_cexp_I_mul t).const_mul Complex.I).mul_const (airyProfile r : ℂ)
  rw [kleinGordonResidual_def, hdr2.deriv, hdt2.deriv, kleinGordonSol_def]
  have hres : Complex.ofReal (deriv (deriv airyProfile) r + r * airyProfile r + airyProfile r) =
      0 := by
    rw [← airyResidual_def, airyResidual_airyProfile, Complex.ofReal_zero]
  simp only [Complex.ofReal_add, Complex.ofReal_mul] at hres
  have hcast_r : (r : ℂ) = Complex.ofReal r := rfl
  have hcast_a : (airyProfile r : ℂ) = Complex.ofReal (airyProfile r) := rfl
  rw [hcast_r, hcast_a]
  calc
    Complex.exp (Complex.I * Complex.ofReal t) * Complex.ofReal (deriv (deriv airyProfile) r) -
        Complex.I * (Complex.I * Complex.exp (Complex.I * Complex.ofReal t)) *
          Complex.ofReal (airyProfile r) +
        Complex.ofReal r *
          (Complex.exp (Complex.I * Complex.ofReal t) * Complex.ofReal (airyProfile r))
        = Complex.exp (Complex.I * Complex.ofReal t) *
            (Complex.ofReal (deriv (deriv airyProfile) r) +
              Complex.ofReal r * Complex.ofReal (airyProfile r) +
              Complex.ofReal (airyProfile r)) := by
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -Complex.exp (Complex.I * Complex.ofReal t) *
            Complex.ofReal (airyProfile r) * hI2
    _ = 0 := by rw [hres, mul_zero]

/-- Vanishing of the initial spatial derivative `u_r(0, t) = 0` for `kleinGordonSol`. -/
theorem deriv_kleinGordonSol_zero_left (t : ℝ) :
    deriv (fun r ↦ kleinGordonSol r t) 0 = 0 := by
  have h1 : ContDiff ℝ 2 airyProfile := contDiff_airyProfile.of_le (mod_cast le_top)
  have hda := (h1.differentiable (by norm_num) 0).hasDerivAt
  have hd : HasDerivAt (fun r ↦ kleinGordonSol r t)
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.ofReal (deriv airyProfile 0)) 0 := by
    simpa only [kleinGordonSol_def] using
      hda.ofReal_comp.const_mul (Complex.exp (Complex.I * (t : ℂ)))
  rw [hd.deriv, deriv_airyProfile_zero, Complex.ofReal_zero, mul_zero]

/-! ### Lagrange multiplier smoothness, ODE IVP, and Green's identity -/

/-- Factorial growth bound `|α_k(r)| ≤ (1 + |r|)^k / (k / 2)!` for Lagrange coefficients. -/
theorem abs_lagrangeCoeff_le (k : ℕ) (r : ℝ) :
    |lagrangeCoeff k r| ≤ (1 + |r|) ^ k / ((k / 2).factorial : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [lagrangeCoeff_zero]
    | 1 => rw [lagrangeCoeff_one]; norm_num
    | 2 => rw [lagrangeCoeff_two, abs_zero]; positivity
    | m + 3 =>
      have hfac := half_factorial_mul_ge_real (k := m + 3) (by omega)
      have hfac3 : (2 : ℝ) * (((m + 3) / 2).factorial : ℝ) ≤
          ((m / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
        simpa [Nat.add_sub_cancel] using hfac.1
      have hfac2 : (2 : ℝ) * (((m + 3) / 2).factorial : ℝ) ≤
          (((m + 1) / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
        simpa [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega] using hfac.2
      have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      have h1r : 1 ≤ 1 + |r| := le_add_of_nonneg_right (abs_nonneg r)
      have hden_pos : (0 : ℝ) < (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by positivity
      have hpow3 : (1 + |r|) ^ m ≤ (1 + |r|) ^ (m + 3) := pow_le_pow_right₀ h1r (by omega)
      have hpow2 : |r| * (1 + |r|) ^ (m + 1) ≤ (1 + |r|) ^ (m + 3) := by
        calc
          |r| * (1 + |r|) ^ (m + 1) ≤ (1 + |r|) * (1 + |r|) ^ (m + 1) := by gcongr; linarith
          _ = (1 + |r|) ^ (m + 2) := by ring
          _ ≤ (1 + |r|) ^ (m + 3) := pow_le_pow_right₀ h1r (by omega)
      have ht1 : |lagrangeCoeff m r| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤
          (1 + |r|) ^ (m + 3) / (2 * (((m + 3) / 2).factorial : ℝ)) := by
        calc
          |lagrangeCoeff m r| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
              ≤ ((1 + |r|) ^ m / ((m / 2).factorial : ℝ)) /
                (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right ih0 hden_pos.le
          _ = (1 + |r|) ^ m /
                (((m / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) :=
              div_div _ _ _
          _ ≤ (1 + |r|) ^ (m + 3) / (2 * (((m + 3) / 2).factorial : ℝ)) :=
              div_le_div₀ (by positivity) hpow3 (by positivity) hfac3
      have ht2 : |r * lagrangeCoeff (m + 1) r| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤
          (1 + |r|) ^ (m + 3) / (2 * (((m + 3) / 2).factorial : ℝ)) := by
        calc
          |r * lagrangeCoeff (m + 1) r| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
              ≤ (|r| * ((1 + |r|) ^ (m + 1) / (((m + 1) / 2).factorial : ℝ))) /
                (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
                rw [abs_mul]; gcongr
          _ = (|r| * (1 + |r|) ^ (m + 1)) /
                ((((m + 1) / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) := by
                ring
          _ ≤ (1 + |r|) ^ (m + 3) / (2 * (((m + 3) / 2).factorial : ℝ)) :=
              div_le_div₀ (by positivity) hpow2 (by positivity) hfac2
      rw [lagrangeCoeff_add_three, abs_div, abs_neg, abs_of_pos hden_pos]
      calc
        |lagrangeCoeff m r + r * lagrangeCoeff (m + 1) r| /
            (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
            ≤ (|lagrangeCoeff m r| + |r * lagrangeCoeff (m + 1) r|) /
                (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (abs_add_le _ _) hden_pos.le
        _ = |lagrangeCoeff m r| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) +
              |r * lagrangeCoeff (m + 1) r| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
            add_div _ _ _
        _ ≤ (1 + |r|) ^ (m + 3) / (2 * (((m + 3) / 2).factorial : ℝ)) +
              (1 + |r|) ^ (m + 3) / (2 * (((m + 3) / 2).factorial : ℝ)) :=
            add_le_add ht1 ht2
        _ = (1 + |r|) ^ (m + 3) / (((m + 3) / 2).factorial : ℝ) := by ring

private lemma abs_lagrangeCoeff_bound (r : ℝ) (k : ℕ) :
    |lagrangeCoeff k r| ≤ 1 * (1 + |r|) ^ k / ((k / 2).factorial : ℝ) := by
  simpa only [one_mul] using abs_lagrangeCoeff_le k r

/-- Summability of the Lagrange multiplier series `∑' k, α_k(r) (s - r)^k` for all `r, s`. -/
theorem summable_lagrangeCoeff_mul_sub_pow (r s : ℝ) :
    Summable (fun k : ℕ ↦ lagrangeCoeff k r * (s - r) ^ k) :=
  seriesFun_summable (abs_lagrangeCoeff_bound r) r s

/-- Summation identity `HasSum (fun k ↦ α_k(r) (s - r)^k) (lagrangeMultiplier r s)`. -/
theorem hasSum_lagrangeMultiplier (r s : ℝ) :
    HasSum (fun k : ℕ ↦ lagrangeCoeff k r * (s - r) ^ k) (lagrangeMultiplier r s) := by
  rw [lagrangeMultiplier_def]
  exact (summable_lagrangeCoeff_mul_sub_pow r s).hasSum

/-- Analyticity in the second argument `s ↦ λ(r, s)` for each fixed `r : ℝ`. -/
theorem contDiff_lagrangeMultiplier_right (r : ℝ) : ContDiff ℝ ⊤ (lagrangeMultiplier r) := by
  have hfun : lagrangeMultiplier r = fun s : ℝ ↦ ∑' k : ℕ, lagrangeCoeff k r * (s - r) ^ k :=
    funext fun s ↦ lagrangeMultiplier_def r s
  rw [hfun]
  exact (seriesFun_analyticOnNhd (abs_lagrangeCoeff_bound r) r).contDiff

/-- Value of the diagonal first derivative `λ_s(r, r) = 1`. -/
theorem deriv_lagrangeMultiplier_diag (r : ℝ) : deriv (lagrangeMultiplier r) r = 1 := by
  have hfun : lagrangeMultiplier r = fun s : ℝ ↦ ∑' k : ℕ, lagrangeCoeff k r * (s - r) ^ k :=
    funext fun s ↦ lagrangeMultiplier_def r s
  rw [hfun, seriesFun_deriv_eq zero_le_one (by positivity) (abs_lagrangeCoeff_bound r) r]
  have hterm : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) * lagrangeCoeff (k + 1) r * (r - r) ^ k = if k = 0 then 1 else 0 := by
    intro k
    cases k with
    | zero => simp [lagrangeCoeff_one]
    | succ m => simp
  simp_rw [hterm]
  exact tsum_ite_eq 0 (fun _ ↦ (1 : ℝ))

/-- Differential equation `λ_{ss}(r, s) + s λ(r, s) = 0` satisfied by the Lagrange multiplier. -/
theorem lagrangeMultiplier_ode (r s : ℝ) :
    deriv (deriv (lagrangeMultiplier r)) s + s * lagrangeMultiplier r s = 0 := by
  have hfun : lagrangeMultiplier r = fun y : ℝ ↦ ∑' k : ℕ, lagrangeCoeff k r * (y - r) ^ k :=
    funext fun y ↦ lagrangeMultiplier_def r y
  have hd2 : deriv (deriv (lagrangeMultiplier r)) s =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * lagrangeCoeff (k + 2) r *
        (s - r) ^ k := by
    rw [hfun]
    exact seriesFun_second_deriv_eq zero_le_one (by positivity) (abs_lagrangeCoeff_bound r) r s
  have hd2_sum : Summable (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * lagrangeCoeff (k + 2) r * (s - r) ^ k) :=
    seriesFun_second_deriv_summable zero_le_one (by positivity) (abs_lagrangeCoeff_bound r) r s
  have hlam_sum := summable_lagrangeCoeff_mul_sub_pow r s
  have hterm_rec : ∀ j : ℕ,
      ((j + 1 + 2 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) * lagrangeCoeff (j + 1 + 2) r *
        (s - r) ^ (j + 1) =
        -(lagrangeCoeff j r + r * lagrangeCoeff (j + 1) r) * (s - r) ^ (j + 1) := by
    intro j
    have hden : (((j + 3 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega,
      lagrangeCoeff_add_three j r]
    field_simp [hden]
  have hsplit_d2 :
      deriv (deriv (lagrangeMultiplier r)) s =
        ∑' j : ℕ, -(lagrangeCoeff j r + r * lagrangeCoeff (j + 1) r) * (s - r) ^ (j + 1) := by
    rw [hd2, hd2_sum.tsum_eq_zero_add]
    have h0 : ((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * lagrangeCoeff (0 + 2) r *
        (s - r) ^ 0 = 0 := by
      rw [show (0 + 2 : ℕ) = 2 by rfl, lagrangeCoeff_two]; norm_num
    rw [h0, zero_add]
    exact tsum_congr hterm_rec
  have hsplit_sub :
      (s - r) * lagrangeMultiplier r s = ∑' j : ℕ, lagrangeCoeff j r * (s - r) ^ (j + 1) := by
    rw [lagrangeMultiplier_def, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [pow_succ]; ring
  have hsplit_r :
      r * lagrangeMultiplier r s = ∑' j : ℕ, r * lagrangeCoeff (j + 1) r * (s - r) ^ (j + 1) := by
    rw [lagrangeMultiplier_def, hlam_sum.tsum_eq_zero_add, lagrangeCoeff_zero, zero_mul, zero_add,
      ← tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  have hs1 : Summable (fun j : ℕ ↦
      -(lagrangeCoeff j r + r * lagrangeCoeff (j + 1) r) * (s - r) ^ (j + 1)) :=
    ((summable_nat_add_iff 1).mpr hd2_sum).congr hterm_rec
  have hs2 : Summable (fun j : ℕ ↦ lagrangeCoeff j r * (s - r) ^ (j + 1)) :=
    (hlam_sum.mul_left (s - r)).congr fun j ↦ by rw [pow_succ]; ring
  have hs3 : Summable (fun j : ℕ ↦ r * lagrangeCoeff (j + 1) r * (s - r) ^ (j + 1)) :=
    (((summable_nat_add_iff 1).mpr hlam_sum).mul_left r).congr fun j ↦ by ring
  have hs_eq : s * lagrangeMultiplier r s =
      (s - r) * lagrangeMultiplier r s + r * lagrangeMultiplier r s := by ring
  rw [hsplit_d2, hs_eq, hsplit_sub, hsplit_r, ← add_assoc, ← hs1.tsum_add hs2,
    ← (hs1.add hs2).tsum_add hs3]
  have hzero : (fun j : ℕ ↦
      -(lagrangeCoeff j r + r * lagrangeCoeff (j + 1) r) * (s - r) ^ (j + 1) +
        lagrangeCoeff j r * (s - r) ^ (j + 1) +
        r * lagrangeCoeff (j + 1) r * (s - r) ^ (j + 1)) = fun _ ↦ 0 := by
    ext j; ring
  rw [hzero, tsum_zero]

private def airyNullCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | k + 3 => -airyNullCoeff k / (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))

private lemma abs_airyNullCoeff_le (k : ℕ) :
    |airyNullCoeff k| ≤ 1 * (1 : ℝ) ^ k / ((k / 2).factorial : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [airyNullCoeff]
    | 1 => simp [airyNullCoeff]
    | 2 => simp [airyNullCoeff]
    | m + 3 =>
      have hfac := (half_factorial_mul_ge_real (k := m + 3) (by omega)).1
      have hfac3 : (((m + 3) / 2).factorial : ℝ) ≤
          ((m / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
        have hnat : (2 : ℝ) * (((m + 3) / 2).factorial : ℝ) ≤
            ((m / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
          simpa [Nat.add_sub_cancel] using hfac
        linarith [(by positivity : (0 : ℝ) ≤ (((m + 3) / 2).factorial : ℝ))]
      have ih0 := ih m (by omega)
      have hden_pos : (0 : ℝ) < (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by positivity
      rw [airyNullCoeff, abs_div, abs_neg, abs_of_pos hden_pos]
      calc
        |airyNullCoeff m| / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))
            ≤ (1 * (1 : ℝ) ^ m / ((m / 2).factorial : ℝ)) /
              (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right ih0 hden_pos.le
        _ = 1 / (((m / 2).factorial : ℝ) * (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) := by
            rw [div_div, one_mul, one_pow]
        _ ≤ 1 / (((m + 3) / 2).factorial : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac3
        _ = 1 * (1 : ℝ) ^ (m + 3) / (((m + 3) / 2).factorial : ℝ) := by simp

private def airyNull (s : ℝ) : ℝ := ∑' k : ℕ, airyNullCoeff k * (s - 0) ^ k

private lemma airyNull_def : airyNull = fun s : ℝ ↦ ∑' k : ℕ, airyNullCoeff k * (s - 0) ^ k := rfl

private lemma airyNull_analytic : AnalyticOnNhd ℝ airyNull Set.univ :=
  seriesFun_analyticOnNhd abs_airyNullCoeff_le 0

private lemma airyNull_zero : airyNull 0 = 1 := by
  rw [airyNull]
  have hterm : ∀ k : ℕ, airyNullCoeff k * (0 - 0 : ℝ) ^ k = if k = 0 then 1 else 0 := by
    intro k
    cases k with
    | zero => simp [airyNullCoeff]
    | succ m => simp
  simp_rw [hterm]
  exact tsum_ite_eq 0 (fun _ ↦ (1 : ℝ))

private lemma deriv_airyNull_zero : deriv airyNull 0 = 0 := by
  rw [airyNull_def, seriesFun_deriv_eq zero_le_one zero_le_one abs_airyNullCoeff_le 0]
  have hterm : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * airyNullCoeff (k + 1) * (0 - 0 : ℝ) ^ k = 0 := by
    intro k
    cases k with
    | zero => simp [airyNullCoeff]
    | succ m => simp
  exact (tsum_congr hterm).trans tsum_zero

private lemma airyNull_ode (s : ℝ) : deriv (deriv airyNull) s + s * airyNull s = 0 := by
  have hd2 : deriv (deriv airyNull) s =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * airyNullCoeff (k + 2) * s ^ k := by
    rw [airyNull_def]
    simpa only [sub_zero] using
      seriesFun_second_deriv_eq zero_le_one zero_le_one abs_airyNullCoeff_le 0 s
  have hd2_sum : Summable (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * airyNullCoeff (k + 2) * s ^ k) := by
    simpa only [sub_zero] using
      seriesFun_second_deriv_summable zero_le_one zero_le_one abs_airyNullCoeff_le 0 s
  have han_sum : Summable (fun k : ℕ ↦ airyNullCoeff k * s ^ k) := by
    simpa only [sub_zero] using seriesFun_summable abs_airyNullCoeff_le 0 s
  have hterm_rec : ∀ j : ℕ,
      ((j + 1 + 2 : ℕ) : ℝ) * ((j + 1 + 1 : ℕ) : ℝ) * airyNullCoeff (j + 1 + 2) * s ^ (j + 1) =
        -airyNullCoeff j * s ^ (j + 1) := by
    intro j
    have hrec : airyNullCoeff (j + 3) =
        -airyNullCoeff j / (((j + 3 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := rfl
    have hden : (((j + 3 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega, hrec]
    field_simp [hden]
  have hsplit_d2 : deriv (deriv airyNull) s = ∑' j : ℕ, -airyNullCoeff j * s ^ (j + 1) := by
    rw [hd2, hd2_sum.tsum_eq_zero_add]
    have h0 : ((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * airyNullCoeff (0 + 2) * s ^ 0 = 0 := by
      simp [airyNullCoeff]
    rw [h0, zero_add]
    exact tsum_congr hterm_rec
  have hsplit_s : s * airyNull s = ∑' j : ℕ, airyNullCoeff j * s ^ (j + 1) := by
    rw [airyNull_def, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by simp only [sub_zero, pow_succ]; ring
  have hs1 : Summable (fun j : ℕ ↦ -airyNullCoeff j * s ^ (j + 1)) :=
    (han_sum.mul_left s).neg.congr fun j ↦ by rw [pow_succ]; ring
  have hs2 : Summable (fun j : ℕ ↦ airyNullCoeff j * s ^ (j + 1)) :=
    (han_sum.mul_left s).congr fun j ↦ by rw [pow_succ]; ring
  rw [hsplit_d2, hsplit_s, ← hs1.tsum_add hs2]
  have hzero : (fun j : ℕ ↦ -airyNullCoeff j * s ^ (j + 1) + airyNullCoeff j * s ^ (j + 1)) =
      fun _ ↦ 0 := by
    ext j; ring
  rw [hzero, tsum_zero]

private lemma eq_zero_of_airy_ivp {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z) {r : ℝ}
    (hz0 : z r = 0) (hz0' : deriv z r = 0)
    (hode : ∀ s : ℝ, deriv (deriv z) s + s * z s = 0) (s₀ : ℝ) : z s₀ = 0 := by
  let M : ℝ := 1 + max |r| |s₀|
  let E : ℝ → ℝ := fun s ↦ z s ^ 2 + deriv z s ^ 2
  have hz_diff := hz.differentiable (by norm_num)
  have hzd_diff := hz.differentiable_deriv_two
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (2 * (1 - s) * z s * deriv z s) s := by
    intro s
    have hd1 : HasDerivAt (fun x ↦ z x ^ 2) (2 * z s * deriv z s) s := by
      simpa using (hz_diff s).hasDerivAt.fun_pow 2
    have hd2 : HasDerivAt (fun x ↦ deriv z x ^ 2) (2 * deriv z s * deriv (deriv z) s) s := by
      simpa using (hzd_diff s).hasDerivAt.fun_pow 2
    have hode_s : deriv (deriv z) s = -s * z s := by linarith [hode s]
    convert hd1.add hd2 using 1
    rw [hode_s]; ring
  have hE_bound : ∀ s ∈ Set.uIcc r s₀, |2 * (1 - s) * z s * deriv z s| ≤ M * E s := by
    intro s hs
    have hs_abs : |s| ≤ max |r| |s₀| := by
      rcases Set.mem_uIcc.mp hs with ⟨hrs, hsr⟩ | ⟨hsr, hrs⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le r, le_max_left |r| |s₀|],
          by linarith [le_abs_self s₀, le_max_right |r| |s₀|]⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le s₀, le_max_right |r| |s₀|],
          by linarith [le_abs_self r, le_max_left |r| |s₀|]⟩
    have h1s : |1 - s| ≤ M := (abs_sub 1 s).trans (by norm_num; linarith [hs_abs])
    have h2prod : 2 * |z s| * |deriv z s| ≤ E s := by
      have hsq : 0 ≤ (|z s| - |deriv z s|) ^ 2 := sq_nonneg _
      have hEz : E s = |z s| ^ 2 + |deriv z s| ^ 2 := by simp [E, sq_abs]
      linarith [hsq, hEz]
    calc
      |2 * (1 - s) * z s * deriv z s| = |1 - s| * (2 * |z s| * |deriv z s|) := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ M * (2 * |z s| * |deriv z s|) := mul_le_mul_of_nonneg_right h1s (by positivity)
      _ ≤ M * E s := mul_le_mul_of_nonneg_left h2prod (by positivity)
  have hEr : E r = 0 := by simp [E, hz0, hz0']
  have hE_diff : Differentiable ℝ E :=
    (hz_diff.fun_pow 2).add (hzd_diff.fun_pow 2)
  have hE_eq_zero : E s₀ = 0 := by
    rcases le_total r s₀ with hrs | hsr
    · let g : ℝ → ℝ := fun s ↦ Real.exp (-M * s) * E s
      have hg_diff : Differentiable ℝ g := ((differentiable_id.const_mul (-M)).exp).mul hE_diff
      have hg_deriv : ∀ s ∈ interior (Set.Icc r s₀), deriv g s ≤ 0 := by
        intro s hs
        have hde : HasDerivAt (fun x ↦ Real.exp (-M * x)) (Real.exp (-M * s) * (-M)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-M)).exp
        rw [(hde.fun_mul (hE_deriv s)).deriv]
        have hb := (abs_le.mp (hE_bound s (Set.Icc_subset_uIcc (interior_subset hs)))).2
        have hexp_pos : 0 ≤ Real.exp (-M * s) := (Real.exp_pos _).le
        nlinarith
      have hle := (antitoneOn_of_deriv_nonpos (convex_Icc r s₀) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn hg_deriv)
        (Set.left_mem_Icc.mpr hrs) (Set.right_mem_Icc.mpr hrs) hrs
      have hgs_zero : g s₀ = 0 :=
        le_antisymm (by simpa [g, hEr] using hle) (mul_nonneg (Real.exp_pos _).le (by positivity))
      exact (mul_eq_zero.mp hgs_zero).resolve_left (Real.exp_pos _).ne'
    · let g : ℝ → ℝ := fun s ↦ Real.exp (M * s) * E s
      have hg_diff : Differentiable ℝ g := ((differentiable_id.const_mul M).exp).mul hE_diff
      have hg_deriv : ∀ s ∈ interior (Set.Icc s₀ r), 0 ≤ deriv g s := by
        intro s hs
        have hde : HasDerivAt (fun x ↦ Real.exp (M * x)) (Real.exp (M * s) * M) s := by
          simpa using ((hasDerivAt_id s).const_mul M).exp
        rw [(hde.fun_mul (hE_deriv s)).deriv]
        have hb := (abs_le.mp (hE_bound s (Set.Icc_subset_uIcc' (interior_subset hs)))).1
        have hexp_pos : 0 ≤ Real.exp (M * s) := (Real.exp_pos _).le
        nlinarith
      have hle := (monotoneOn_of_deriv_nonneg (convex_Icc s₀ r) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn hg_deriv)
        (Set.left_mem_Icc.mpr hsr) (Set.right_mem_Icc.mpr hsr) hsr
      have hgs_zero : g s₀ = 0 :=
        le_antisymm (by simpa [g, hEr] using hle) (mul_nonneg (Real.exp_pos _).le (by positivity))
      exact (mul_eq_zero.mp hgs_zero).resolve_left (Real.exp_pos _).ne'
  have hz_sq : z s₀ ^ 2 = 0 := by
    have h1 : 0 ≤ z s₀ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ deriv z s₀ ^ 2 := sq_nonneg _
    have hE_def : z s₀ ^ 2 + deriv z s₀ ^ 2 = 0 := hE_eq_zero
    linarith
  exact sq_eq_zero_iff.mp hz_sq

private lemma lagrangeMultiplier_eq_airyNull_det (r s : ℝ) :
    lagrangeMultiplier r s =
      airyNull r * lagrangeMultiplier 0 s - lagrangeMultiplier 0 r * airyNull s := by
  have hc0 : ContDiff ℝ 2 (lagrangeMultiplier 0) :=
    (contDiff_lagrangeMultiplier_right 0).of_le (mod_cast le_top)
  have hcN : ContDiff ℝ 2 airyNull := airyNull_analytic.contDiff.of_le (mod_cast le_top)
  let W : ℝ → ℝ := fun x ↦ airyNull x * deriv (lagrangeMultiplier 0) x -
    deriv airyNull x * lagrangeMultiplier 0 x
  have hW_deriv : ∀ x : ℝ, HasDerivAt W 0 x := fun x ↦ by
    have h1 := ((hcN.differentiable (by norm_num) x).hasDerivAt).mul
      (hc0.differentiable_deriv_two x).hasDerivAt
    have h2 := ((hcN.differentiable_deriv_two x).hasDerivAt).mul
      (hc0.differentiable (by norm_num) x).hasDerivAt
    have hode0 : deriv (deriv (lagrangeMultiplier 0)) x = -x * lagrangeMultiplier 0 x := by
      linarith [lagrangeMultiplier_ode 0 x]
    have hodeN : deriv (deriv airyNull) x = -x * airyNull x := by linarith [airyNull_ode x]
    convert h1.sub h2 using 1
    rw [hode0, hodeN]; ring
  have hWr : W r = 1 :=
    (is_const_of_deriv_eq_zero (fun x ↦ (hW_deriv x).differentiableAt)
      (fun x ↦ (hW_deriv x).deriv) r 0).trans (by
      simp [W, airyNull_zero, deriv_airyNull_zero, deriv_lagrangeMultiplier_diag,
        lagrangeMultiplier_diag])
  let F : ℝ → ℝ := fun x ↦ airyNull r * lagrangeMultiplier 0 x - lagrangeMultiplier 0 r * airyNull x
  have hcF : ContDiff ℝ 2 F :=
    (hc0.const_smul (airyNull r)).sub (hcN.const_smul (lagrangeMultiplier 0 r))
  have hcr : ContDiff ℝ 2 (lagrangeMultiplier r) :=
    (contDiff_lagrangeMultiplier_right r).of_le (mod_cast le_top)
  let z : ℝ → ℝ := fun x ↦ F x - lagrangeMultiplier r x
  have hz0 : z r = 0 := by simp [z, F, lagrangeMultiplier_diag]; ring
  have hFd : ∀ x : ℝ, HasDerivAt F
      (airyNull r * deriv (lagrangeMultiplier 0) x - lagrangeMultiplier 0 r * deriv airyNull x) x :=
    fun x ↦ ((hc0.differentiable (by norm_num) x).hasDerivAt.const_mul (airyNull r)).sub
      ((hcN.differentiable (by norm_num) x).hasDerivAt.const_mul (lagrangeMultiplier 0 r))
  have hFd_eq : deriv F = fun x ↦
      airyNull r * deriv (lagrangeMultiplier 0) x - lagrangeMultiplier 0 r * deriv airyNull x :=
    funext fun x ↦ (hFd x).deriv
  have hzd : deriv z r = 0 := by
    have hsub := (hFd r).fun_sub (hcr.differentiable (by norm_num) r).hasDerivAt
    rw [hsub.deriv, deriv_lagrangeMultiplier_diag,
      mul_comm (lagrangeMultiplier 0 r) (deriv airyNull r)]
    simpa [W] using sub_eq_zero.mpr hWr
  have hz_ode : ∀ x : ℝ, deriv (deriv z) x + x * z x = 0 := by
    intro x
    have hFd2 : HasDerivAt (deriv F)
        (airyNull r * deriv (deriv (lagrangeMultiplier 0)) x -
          lagrangeMultiplier 0 r * deriv (deriv airyNull) x) x := by
      rw [hFd_eq]
      exact ((hc0.differentiable_deriv_two x).hasDerivAt.const_mul (airyNull r)).sub
        ((hcN.differentiable_deriv_two x).hasDerivAt.const_mul (lagrangeMultiplier 0 r))
    have hdz_eq : deriv z = fun y ↦ deriv F y - deriv (lagrangeMultiplier r) y := by
      ext y
      have hFy : deriv F y =
          airyNull r * deriv (lagrangeMultiplier 0) y - lagrangeMultiplier 0 r * deriv airyNull y :=
        (hFd y).deriv
      rw [hFy]
      exact ((hFd y).fun_sub (hcr.differentiable (by norm_num) y).hasDerivAt).deriv
    have hzd2 : HasDerivAt (deriv z)
        ((airyNull r * deriv (deriv (lagrangeMultiplier 0)) x -
          lagrangeMultiplier 0 r * deriv (deriv airyNull) x) -
          deriv (deriv (lagrangeMultiplier r)) x) x := by
      rw [hdz_eq]
      exact hFd2.fun_sub (hcr.differentiable_deriv_two x).hasDerivAt
    rw [hzd2.deriv]
    have h1 := lagrangeMultiplier_ode 0 x
    have h2 := airyNull_ode x
    have h3 := lagrangeMultiplier_ode r x
    calc
      airyNull r * deriv (deriv (lagrangeMultiplier 0)) x -
          lagrangeMultiplier 0 r * deriv (deriv airyNull) x -
          deriv (deriv (lagrangeMultiplier r)) x + x * z x
          = airyNull r * (deriv (deriv (lagrangeMultiplier 0)) x + x * lagrangeMultiplier 0 x) -
              lagrangeMultiplier 0 r * (deriv (deriv airyNull) x + x * airyNull x) -
              (deriv (deriv (lagrangeMultiplier r)) x + x * lagrangeMultiplier r x) := by
            dsimp only [z, F]; ring
      _ = 0 := by rw [h1, h2, h3]; ring
  have hz_zero := eq_zero_of_airy_ivp (hcF.sub hcr) hz0 hzd hz_ode s
  dsimp only [z, F] at hz_zero
  linarith

/-- Global joint real analyticity `ContDiff ℝ ⊤` of `(r, s) ↦ λ(r, s)`. -/
theorem contDiff_lagrangeMultiplier : ContDiff ℝ ⊤ (Function.uncurry lagrangeMultiplier) := by
  have han0 : AnalyticOnNhd ℝ (lagrangeMultiplier 0) Set.univ := by
    have hfun : lagrangeMultiplier 0 = fun s : ℝ ↦ ∑' k : ℕ, lagrangeCoeff k 0 * (s - 0) ^ k :=
      funext fun s ↦ lagrangeMultiplier_def 0 s
    rw [hfun]
    exact seriesFun_analyticOnNhd (abs_lagrangeCoeff_bound 0) 0
  have han_det : AnalyticOnNhd ℝ
      (fun p : ℝ × ℝ ↦ airyNull p.1 * lagrangeMultiplier 0 p.2 -
        lagrangeMultiplier 0 p.1 * airyNull p.2) Set.univ := by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ
    exact ((airyNull_analytic.comp hfst (Set.mapsTo_univ _ _)).mul
      (han0.comp hsnd (Set.mapsTo_univ _ _))).sub
      ((han0.comp hfst (Set.mapsTo_univ _ _)).mul
      (airyNull_analytic.comp hsnd (Set.mapsTo_univ _ _)))
  have heq : Function.uncurry lagrangeMultiplier =
      fun p : ℝ × ℝ ↦ airyNull p.1 * lagrangeMultiplier 0 p.2 -
        lagrangeMultiplier 0 p.1 * airyNull p.2 := by
    ext ⟨r, s⟩; exact lagrangeMultiplier_eq_airyNull_det r s
  rw [heq]
  exact han_det.contDiff

/-- General Green's identity for `lagrangeMultiplier` and `airyAuxOp` on `C^2` functions. -/
theorem greens_identity_lagrangeMultiplier_general {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (r : ℝ) :
    v r + ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * airyAuxOp v s =
      deriv (lagrangeMultiplier r) 0 * v 0 - lagrangeMultiplier r 0 * deriv v 0 := by
  have hlam : ContDiff ℝ 2 (lagrangeMultiplier r) :=
    (contDiff_lagrangeMultiplier_right r).of_le (mod_cast le_top)
  let W : ℝ → ℝ := fun s ↦ lagrangeMultiplier r s * deriv v s - deriv (lagrangeMultiplier r) s * v s
  have hW_deriv : ∀ s ∈ Set.uIcc 0 r,
      HasDerivAt W (lagrangeMultiplier r s * airyAuxOp v s) s := by
    intro s _
    have h1 := ((hlam.differentiable (by norm_num) s).hasDerivAt).mul
      (hv.differentiable_deriv_two s).hasDerivAt
    have h2 := ((hlam.differentiable_deriv_two s).hasDerivAt).mul
      (hv.differentiable (by norm_num) s).hasDerivAt
    have hode : deriv (deriv (lagrangeMultiplier r)) s = -s * lagrangeMultiplier r s := by
      linarith [lagrangeMultiplier_ode r s]
    convert h1.sub h2 using 1
    rw [airyAuxOp_def, hode]; ring
  have hcont : Continuous (fun s ↦ lagrangeMultiplier r s * airyAuxOp v s) := by
    have h1 : ContDiff ℝ ((1 : ℕ∞) + 1) v := by simpa [one_add_one_eq_two] using hv
    have haux : Continuous (airyAuxOp v) := by
      rw [funext (fun s ↦ airyAuxOp_def v s)]
      exact (h1.deriv'.continuous_deriv le_rfl).add (continuous_id.mul hv.continuous)
    exact hlam.continuous.mul haux
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv (hcont.intervalIntegrable 0 r)]
  have hWr : W r = -v r := by simp [W, lagrangeMultiplier_diag, deriv_lagrangeMultiplier_diag]
  rw [hWr]
  dsimp only [W]
  ring

/-- Green's identity `v(r) + ∫₀^r λ(r, s) (v''(s) + s v(s)) ds = 0` for homogeneous Cauchy data. -/
theorem greens_identity_lagrangeMultiplier {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hv0 : v 0 = 0) (hv0' : deriv v 0 = 0) (r : ℝ) :
    v r + ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * airyAuxOp v s = 0 := by
  rw [greens_identity_lagrangeMultiplier_general hv r, hv0, hv0', mul_zero, mul_zero, sub_zero]

/-! ### Full-multiplier VIM iterates and Theorem 1 -/

private lemma lagrangeIntegral_eq_mul (g : ℝ → ℝ) (r : ℝ) :
    (∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * g s) =
      r * ∫ τ in (0 : ℝ)..1, lagrangeMultiplier r (r * τ) * g (r * τ) := by
  simpa [mul_zero, mul_one] using
    (intervalIntegral.mul_integral_comp_mul_left (c := r) (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ lagrangeMultiplier r s * g s)).symm

private lemma contDiff_lagrangeIntegral {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * g s) := by
  have hfun : (fun r ↦ ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * g s) =
      fun r ↦ r * ∫ τ in Set.Ioc (0 : ℝ) 1, lagrangeMultiplier r (r * τ) * g (r * τ) := by
    ext r; rw [lagrangeIntegral_eq_mul, intervalIntegral.integral_of_le zero_le_one]
  rw [hfun]
  have hlam : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry lagrangeMultiplier) :=
    contDiff_lagrangeMultiplier.of_le (by simp)
  have hker : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry fun r τ : ℝ ↦ lagrangeMultiplier r (r * τ) * g (r * τ)) :=
    (hlam.comp (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd))).mul
      (hg.comp (contDiff_fst.mul contDiff_snd))
  have hint : ContDiff ℝ (⊤ : ℕ∞)
      (fun r ↦ ∫ τ in Set.Ioc (0 : ℝ) 1, lagrangeMultiplier r (r * τ) * g (r * τ)) :=
    hker.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self (by simp)
  exact contDiff_id.mul hint

private lemma hasDerivAt_lagrangeIntegral_zero {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * g s) 0 0 := by
  let H : ℝ → ℝ := fun r ↦ ∫ τ in Set.Ioc (0 : ℝ) 1, lagrangeMultiplier r (r * τ) * g (r * τ)
  have hfun : (fun r ↦ ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * g s) = fun r ↦ r * H r := by
    ext r; rw [lagrangeIntegral_eq_mul, intervalIntegral.integral_of_le zero_le_one]
  have hH0 : H 0 = 0 := by simp [H, lagrangeMultiplier_diag]
  have hker : ContDiff ℝ (0 : ℕ∞)
      (Function.uncurry fun r τ : ℝ ↦ lagrangeMultiplier r (r * τ) * g (r * τ)) := by
    rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact (contDiff_lagrangeMultiplier.continuous.comp
      (continuous_fst.prodMk (continuous_fst.mul continuous_snd))).mul
      (hg.comp (continuous_fst.mul continuous_snd))
  have hH_cont : Continuous H :=
    contDiff_zero.mp (hker.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self (by simp))
  rw [hfun, hasDerivAt_iff_tendsto_slope]
  have hsl : Filter.Tendsto H (nhdsWithin 0 {0}ᶜ) (nhds (H 0)) :=
    hH_cont.continuousAt.continuousWithinAt
  rw [hH0] at hsl
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := hr
  simp [slope, hr0]

private lemma contDiff_infty_vimProfileIter_and_zero (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (vimProfileIter n) ∧
      vimProfileIter n 0 = 1 ∧ deriv (vimProfileIter n) 0 = 0 := by
  induction n with
  | zero =>
    have hfun : vimProfileIter 0 = fun _ ↦ (1 : ℝ) := funext fun r ↦ vimProfileIter_zero r
    refine ⟨by rw [hfun]; exact contDiff_const, vimProfileIter_zero 0, by rw [hfun]; simp⟩
  | succ n ih =>
    rcases ih with ⟨hcn, hz, hdz⟩
    have hres_cd : ContDiff ℝ (⊤ : ℕ∞) (airyResidual (vimProfileIter n)) := by
      have hd1 := (contDiff_infty_iff_deriv.mp hcn).2
      have hd2 := (contDiff_infty_iff_deriv.mp hd1).2
      have hfun : airyResidual (vimProfileIter n) =
          fun s ↦ deriv (deriv (vimProfileIter n)) s + s * vimProfileIter n s +
            vimProfileIter n s :=
        funext fun s ↦ airyResidual_def (vimProfileIter n) s
      rw [hfun]
      exact (hd2.add (contDiff_id.mul hcn)).add hcn
    have hstep_fun : vimProfileIter (n + 1) = fun r ↦ vimProfileIter n r +
        ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * airyResidual (vimProfileIter n) s :=
      funext fun r ↦ vimProfileIter_succ n r
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (vimProfileIter (n + 1)) := by
      rw [hstep_fun]; exact hcn.add (contDiff_lagrangeIntegral hres_cd)
    have h0 : vimProfileIter (n + 1) 0 = 1 := by
      rw [vimProfileIter_succ, intervalIntegral.integral_same, add_zero, hz]
    have hd0 : deriv (vimProfileIter (n + 1)) 0 = 0 := by
      have hd_n : HasDerivAt (vimProfileIter n) 0 0 := by
        simpa [hdz] using (hcn.differentiable (by simp) 0).hasDerivAt
      have hd_int := hasDerivAt_lagrangeIntegral_zero hres_cd.continuous
      rw [hstep_fun, (hd_n.fun_add hd_int).deriv, add_zero]
    exact ⟨hcd, h0, hd0⟩

/-- Twice continuous differentiability `ContDiff ℝ 2` of each spatial iterate `vimProfileIter n`. -/
theorem contDiff_vimProfileIter (n : ℕ) : ContDiff ℝ 2 (vimProfileIter n) :=
  (contDiff_infty_vimProfileIter_and_zero n).1.of_le (by simp)

/-- Initial boundary value `φ_n(0) = 1` for every spatial VIM iterate. -/
theorem vimProfileIter_at_zero (n : ℕ) : vimProfileIter n 0 = 1 :=
  (contDiff_infty_vimProfileIter_and_zero n).2.1

/-- Initial slope `φ_n'(0) = 0` for every spatial VIM iterate. -/
theorem deriv_vimProfileIter_at_zero (n : ℕ) : deriv (vimProfileIter n) 0 = 0 :=
  (contDiff_infty_vimProfileIter_and_zero n).2.2

/-- Volterra error recurrence `φ_{n+1}(r) - φ(r) = ∫₀^r λ(r, s) (φ_n(s) - φ(s)) ds`. -/
theorem vimProfileIter_sub_airyProfile_succ (n : ℕ) (r : ℝ) :
    vimProfileIter (n + 1) r - airyProfile r =
      ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * (vimProfileIter n s - airyProfile s) := by
  have hcn := contDiff_vimProfileIter n
  have hca : ContDiff ℝ 2 airyProfile := contDiff_airyProfile.of_le (mod_cast le_top)
  let e : ℝ → ℝ := fun s ↦ vimProfileIter n s - airyProfile s
  have hce : ContDiff ℝ 2 e := hcn.sub hca
  have he0 : e 0 = 0 := by simp [e, vimProfileIter_at_zero]
  have hed0 : deriv e 0 = 0 := by
    have hd := (hcn.differentiable (by norm_num) 0).hasDerivAt.fun_sub
      (hca.differentiable (by norm_num) 0).hasDerivAt
    rw [hd.deriv, deriv_vimProfileIter_at_zero, deriv_airyProfile_zero, sub_zero]
  have hres_eq : ∀ s : ℝ, airyResidual (vimProfileIter n) s = airyAuxOp e s + e s := by
    intro s
    have hd1 : deriv e = fun x ↦ deriv (vimProfileIter n) x - deriv airyProfile x :=
      funext fun x ↦ ((hcn.differentiable (by norm_num) x).hasDerivAt.fun_sub
        (hca.differentiable (by norm_num) x).hasDerivAt).deriv
    have hd2 : deriv (deriv e) s =
        deriv (deriv (vimProfileIter n)) s - deriv (deriv airyProfile) s := by
      rw [hd1]
      exact ((hcn.differentiable_deriv_two s).hasDerivAt.fun_sub
        (hca.differentiable_deriv_two s).hasDerivAt).deriv
    have h0 := airyResidual_airyProfile s
    rw [airyResidual_def] at h0
    rw [airyResidual_def, airyAuxOp_def, hd2]
    dsimp only [e]
    linarith
  have hgreen := greens_identity_lagrangeMultiplier hce he0 hed0 r
  have hint1 : IntervalIntegrable (fun s ↦ lagrangeMultiplier r s * airyAuxOp e s)
      MeasureTheory.volume 0 r := by
    have h1 : ContDiff ℝ ((1 : ℕ∞) + 1) e := by simpa [one_add_one_eq_two] using hce
    have haux : Continuous (airyAuxOp e) := by
      rw [funext (fun s ↦ airyAuxOp_def e s)]
      exact (h1.deriv'.continuous_deriv le_rfl).add (continuous_id.mul hce.continuous)
    exact ((contDiff_lagrangeMultiplier_right r).continuous.mul haux).intervalIntegrable 0 r
  have hint2 : IntervalIntegrable (fun s ↦ lagrangeMultiplier r s * e s)
      MeasureTheory.volume 0 r :=
    ((contDiff_lagrangeMultiplier_right r).continuous.mul hce.continuous).intervalIntegrable 0 r
  have hcongr :
      (fun s ↦ lagrangeMultiplier r s * airyResidual (vimProfileIter n) s) =
        fun s ↦ lagrangeMultiplier r s * airyAuxOp e s + lagrangeMultiplier r s * e s := by
    ext s; rw [hres_eq s, mul_add]
  rw [vimProfileIter_succ, hcongr, intervalIntegral.integral_add hint1 hint2]
  linarith [hgreen]

/-- Separation of variables `u_n(r, t) = exp(i t) φ_n(r)` for the full-multiplier VIM iterates. -/
theorem vimIter_eq_exp_mul_profile (n : ℕ) (r t : ℝ) :
    vimIter n r t = Complex.exp (Complex.I * (t : ℂ)) * (vimProfileIter n r : ℂ) := by
  induction n generalizing r t with
  | zero => simp [vimIter_zero, vimProfileIter_zero]
  | succ n ih =>
    have hfn : (fun s' ↦ vimIter n s' t) =
        fun s' ↦ Complex.exp (Complex.I * (t : ℂ)) * (vimProfileIter n s' : ℂ) :=
      funext fun s' ↦ ih s' t
    have hcn := contDiff_vimProfileIter n
    have hres_kg : ∀ s : ℝ,
        kleinGordonResidual (vimIter n) s t =
          Complex.exp (Complex.I * (t : ℂ)) * (airyResidual (vimProfileIter n) s : ℂ) := by
      intro s
      have hdr1 : ∀ s' : ℝ, HasDerivAt (fun x ↦ vimIter n x t)
          (Complex.exp (Complex.I * (t : ℂ)) *
            Complex.ofReal (deriv (vimProfileIter n) s')) s' := by
        intro s'; rw [hfn]
        exact (hcn.differentiable (by norm_num) s').hasDerivAt.ofReal_comp.const_mul _
      have hderiv_r : (fun s' ↦ deriv (fun x ↦ vimIter n x t) s') =
          fun s' ↦ Complex.exp (Complex.I * (t : ℂ)) *
            Complex.ofReal (deriv (vimProfileIter n) s') :=
        funext fun s' ↦ (hdr1 s').deriv
      have hdr2 : HasDerivAt (fun s' ↦ deriv (fun x ↦ vimIter n x t) s')
          (Complex.exp (Complex.I * (t : ℂ)) *
            Complex.ofReal (deriv (deriv (vimProfileIter n)) s)) s := by
        rw [hderiv_r]
        exact (hcn.differentiable_deriv_two s).hasDerivAt.ofReal_comp.const_mul _
      have hdt1 : ∀ τ : ℝ, HasDerivAt (fun τ' ↦ vimIter n s τ')
          (Complex.I * Complex.exp (Complex.I * (τ : ℂ)) * (vimProfileIter n s : ℂ)) τ := by
        intro τ
        have hfun_t : (fun τ' : ℝ ↦ vimIter n s τ') =
            fun τ' : ℝ ↦ Complex.exp (Complex.I * (τ' : ℂ)) * (vimProfileIter n s : ℂ) :=
          funext fun τ' ↦ ih s τ'
        rw [hfun_t]
        exact (hasDerivAt_cexp_I_mul τ).mul_const (vimProfileIter n s : ℂ)
      have hderiv_t : (fun τ : ℝ ↦ deriv (fun τ' ↦ vimIter n s τ') τ) =
          fun τ : ℝ ↦ Complex.I * Complex.exp (Complex.I * (τ : ℂ)) *
            (vimProfileIter n s : ℂ) :=
        funext fun τ ↦ (hdt1 τ).deriv
      have hdt2 : HasDerivAt (fun τ ↦ deriv (fun τ' ↦ vimIter n s τ') τ)
          (Complex.I * (Complex.I * Complex.exp (Complex.I * (t : ℂ))) *
            (vimProfileIter n s : ℂ)) t := by
        rw [hderiv_t]
        simpa only [mul_assoc] using
          ((hasDerivAt_cexp_I_mul t).const_mul Complex.I).mul_const (vimProfileIter n s : ℂ)
      rw [kleinGordonResidual_def, hdr2.deriv, hdt2.deriv, ih s t, airyResidual_def]
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -Complex.exp (Complex.I * (t : ℂ)) * (vimProfileIter n s : ℂ) * hI2
    have hcont_res : Continuous (airyResidual (vimProfileIter n)) := by
      have h1 : ContDiff ℝ ((1 : ℕ∞) + 1) (vimProfileIter n) := by
        simpa [one_add_one_eq_two] using hcn
      rw [funext (fun s ↦ airyResidual_def (vimProfileIter n) s)]
      exact ((h1.deriv'.continuous_deriv le_rfl).add (continuous_id.mul hcn.continuous)).add
        hcn.continuous
    have hint_real : IntervalIntegrable
        (fun s ↦ lagrangeMultiplier r s * airyResidual (vimProfileIter n) s)
        MeasureTheory.volume 0 r :=
      ((contDiff_lagrangeMultiplier_right r).continuous.mul hcont_res).intervalIntegrable 0 r
    have hcomm : Complex.ofRealCLM
        (∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * airyResidual (vimProfileIter n) s) =
        ∫ s in (0 : ℝ)..r,
          Complex.ofRealCLM (lagrangeMultiplier r s * airyResidual (vimProfileIter n) s) :=
      (Complex.ofRealCLM.intervalIntegral_comp_comm hint_real).symm
    simp only [Complex.ofRealCLM_apply] at hcomm
    have hcongr :
        (fun s ↦ (lagrangeMultiplier r s : ℂ) * kleinGordonResidual (vimIter n) s t) =
          fun s ↦ Complex.exp (Complex.I * (t : ℂ)) *
            ((lagrangeMultiplier r s * airyResidual (vimProfileIter n) s : ℝ) : ℂ) := by
      ext s; rw [hres_kg s]; push_cast; ring
    rw [vimIter_succ, ih r t, hcongr, intervalIntegral.integral_const_mul, ← hcomm]
    simp only [vimProfileIter_succ]
    push_cast
    ring

private lemma norm_integral_zero_to_le {f : ℝ → ℝ} {g : ℝ → ℝ} (r : ℝ)
    (hg : Continuous g) (hbound : ∀ s ∈ Set.uIcc 0 r, |f s| ≤ g |s|) :
    |∫ s in (0 : ℝ)..r, f s| ≤ ∫ u in (0 : ℝ)..|r|, g u := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hr
      (Filter.Eventually.of_forall fun s hs ↦ ?_) (hg.intervalIntegrable 0 r)
    have hs_mem : s ∈ Set.uIcc 0 r := Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hs)
    rw [Real.norm_eq_abs]
    exact (hbound s hs_mem).trans_eq (by rw [abs_of_nonneg hs.1.le])
  · rw [abs_of_nonpos hr]
    have hrew : (∫ s in (0 : ℝ)..r, f s) = -∫ u in (0 : ℝ)..(-r), f (-u) := by
      rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
      simp
    rw [hrew, abs_neg, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun u hu ↦ ?_) (hg.intervalIntegrable 0 (-r))
    have hu_mem : -u ∈ Set.uIcc 0 r := by
      rw [Set.uIcc_of_ge hr]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hu_abs : |-u| = u := by rw [abs_neg, abs_of_nonneg hu.1.le]
    rw [Real.norm_eq_abs]
    exact (hbound (-u) hu_mem).trans_eq (by rw [hu_abs])

/-- Factorial Volterra error estimate `|φ_n(r) - φ(r)| ≤ K (M |r|)^n / n!` on `[-R, R]`. -/
theorem abs_vimProfileIter_sub_airyProfile_le {R M K : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hlam : ∀ r ∈ Set.Icc (-R) R, ∀ s ∈ Set.Icc (-R) R, |lagrangeMultiplier r s| ≤ M)
    (h0 : ∀ r ∈ Set.Icc (-R) R, |1 - airyProfile r| ≤ K)
    (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (-R) R) :
    |vimProfileIter n r - airyProfile r| ≤ K * (M * |r|) ^ n / (n.factorial : ℝ) := by
  induction n generalizing r with
  | zero => simpa [vimProfileIter_zero] using h0 r hr
  | succ n ih =>
    rw [vimProfileIter_sub_airyProfile_succ]
    have hcont_g : Continuous (fun u : ℝ ↦ M * (K * (M * u) ^ n / (n.factorial : ℝ))) :=
      continuous_const.mul
        ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
    have hbound : ∀ s ∈ Set.uIcc 0 r,
        |lagrangeMultiplier r s * (vimProfileIter n s - airyProfile s)| ≤
          M * (K * (M * |s|) ^ n / (n.factorial : ℝ)) := by
      intro s hs
      have hs_Icc := Set.uIcc_subset_Icc h0_mem hr hs
      have hrhs_nn : 0 ≤ K * (M * |s|) ^ n / (n.factorial : ℝ) :=
        div_nonneg (mul_nonneg hK (pow_nonneg (mul_nonneg hM (abs_nonneg s)) n))
          (Nat.cast_nonneg _)
      rw [abs_mul, mul_comm |lagrangeMultiplier r s|, mul_comm M]
      exact mul_le_mul (ih hs_Icc) (hlam r hr s hs_Icc) (abs_nonneg _) hrhs_nn
    have hle := norm_integral_zero_to_le r hcont_g hbound
    have hint_pow : (∫ u in (0 : ℝ)..|r|, M * (K * (M * u) ^ n / (n.factorial : ℝ))) =
        K * (M * |r|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hcongr : (fun u : ℝ ↦ M * (K * (M * u) ^ n / (n.factorial : ℝ))) =
          fun u : ℝ ↦ (K * M ^ (n + 1) / (n.factorial : ℝ)) * u ^ n := by
        ext u; rw [mul_pow, pow_succ]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, Nat.factorial_succ]
      push_cast
      rw [mul_pow, pow_succ]
      field_simp
    exact hle.trans_eq hint_pow

/-- Uniform convergence of the spatial iterates `φ_n` to `airyProfile` on `[-R, R]`. -/
theorem tendstoUniformlyOn_vimProfileIter {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn vimProfileIter airyProfile Filter.atTop (Set.Icc (-R) R) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hS_ne : S.Nonempty := ⟨(0, 0), ⟨by linarith, hR.le⟩, ⟨by linarith, hR.le⟩⟩
  obtain ⟨⟨r₀, s₀⟩, _, hmax_lam⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hS_ne
    contDiff_lagrangeMultiplier.continuous.abs.continuousOn
  let M : ℝ := |lagrangeMultiplier r₀ s₀|
  have hlam : ∀ r ∈ Set.Icc (-R) R, ∀ s ∈ Set.Icc (-R) R, |lagrangeMultiplier r s| ≤ M :=
    fun r hr s hs ↦ hmax_lam (Set.mk_mem_prod hr hs)
  have hI_ne : (Set.Icc (-R) R).Nonempty := ⟨0, ⟨by linarith, hR.le⟩⟩
  obtain ⟨r₁, _, hmax_0⟩ := isCompact_Icc.exists_isMaxOn hI_ne
    (continuous_const.sub contDiff_airyProfile.continuous).abs.continuousOn
  let K : ℝ := |1 - airyProfile r₁|
  have htend : Filter.Tendsto (fun n : ℕ ↦ K * (M * R) ^ n / (n.factorial : ℝ))
      Filter.atTop (nhds 0) := by
    have hsum := (Real.summable_pow_div_factorial (M * R)).tendsto_atTop_zero.const_mul K
    simpa [mul_div_assoc] using hsum
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn r hr ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hr_abs : |r| ≤ R := abs_le.mpr hr
  have hbound : K * (M * |r|) ^ n / (n.factorial : ℝ) ≤ K * (M * R) ^ n / (n.factorial : ℝ) := by
    gcongr
  exact (abs_vimProfileIter_sub_airyProfile_le hR.le (abs_nonneg _) (abs_nonneg _) hlam
    (fun s hs ↦ hmax_0 hs) n hr).trans_lt (hbound.trans_lt (hN n hn))

/-- Uniform convergence of `u_n(r, t)` to `kleinGordonSol r t` on `[-R, R] × ℝ`. -/
theorem tendstoUniformlyOn_vimIter {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ vimIter n p.1 p.2)
      (fun p : ℝ × ℝ ↦ kleinGordonSol p.1 p.2)
      Filter.atTop (Set.Icc (-R) R ×ˢ Set.univ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  have hprof := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_vimProfileIter hR)
  intro ε hε
  filter_upwards [hprof ε hε] with n hn ⟨r, t⟩ hp
  have hdist : dist (kleinGordonSol r t) (vimIter n r t) =
      dist (airyProfile r) (vimProfileIter n r) := by
    rw [kleinGordonSol_def, vimIter_eq_exp_mul_profile, Complex.dist_eq, Real.dist_eq,
      ← mul_sub, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hdist]
  exact hn r hp.1

end Papers.arxiv_2407_14423

end
